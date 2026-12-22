import Audit017
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def componentVertices (H : SimpleGraph V) (q : H.ConnectedComponent) : Finset V :=
  univ.filter (fun x => H.connectedComponentMk x = q)

noncomputable def componentCounts (H : SimpleGraph V) (q : H.ConnectedComponent) : Finset ℕ :=
  (componentVertices H q).image (triangleCount H)

/-- Every union of choices of removable sets in distinct components is removable. -/
theorem component_union_removable (H : SimpleGraph V) (Q : Finset H.ConnectedComponent)
    (S : H.ConnectedComponent → Finset V)
    (hsub : ∀ q ∈ Q, S q ⊆ componentVertices H q)
    (hrem : ∀ q ∈ Q, Removable H (S q)) : Removable H (Q.biUnion S) := by
  classical
  intro x hx
  obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
  have cx : H.connectedComponentMk x = q := (mem_filter.mp (hsub q hq hx)).2
  apply (hrem q hq x hx).trans
  apply card_le_card
  intro y hy
  obtain ⟨hny,hadj⟩ := mem_filter.mp hy
  apply mem_filter.mpr
  refine ⟨mem_compl.mpr ?_,hadj⟩
  intro hy'
  obtain ⟨j,hj,hyj⟩ := mem_biUnion.mp hy'
  have cy := (mem_filter.mp (hsub j hj hyj)).2
  have cq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
  have ej : j = q := cy.symm.trans (cq.symm.trans cx)
  exact (mem_compl.mp hny) (ej ▸ hyj)

/-- The manuscript's local +1 absorbs a possible global value zero.  The
hypothesis is required only for components containing a vertex of positive count. -/
theorem component_bridge (H : SimpleGraph V) (hpos : ∃ v, 0 < triangleCount H v)
    (hlocal : ∀ q : H.ConnectedComponent,
      (∃ x ∈ componentVertices H q, 0 < triangleCount H x) →
      ∃ S : Finset V, S ⊆ componentVertices H q ∧ Removable H S ∧
        (componentCounts H q).card + 1 ≤ 2*S.card) : t H ≤ 2*M H := by
  classical
  let Q := (univ.filter (fun v => 0 < triangleCount H v)).image H.connectedComponentMk
  have hQ : ∀ q, q ∈ Q ↔ ∃ x ∈ componentVertices H q, 0 < triangleCount H x := by
    intro q
    constructor
    · intro h
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      exact ⟨x, mem_filter.mpr ⟨mem_univ _,e⟩,(mem_filter.mp hx).2⟩
    · rintro ⟨x,hx,hv⟩
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hv⟩,(mem_filter.mp hx).2⟩
  have ne : Q.Nonempty := by
    obtain ⟨v,hv⟩ := hpos
    exact ⟨_,(hQ _).2 ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩,hv⟩⟩
  let S (q : H.ConnectedComponent) : Finset V :=
    if hq : q ∈ Q then Classical.choose (hlocal q ((hQ q).1 hq)) else ∅
  have hspec : ∀ q ∈ Q, S q ⊆ componentVertices H q ∧ Removable H (S q) ∧
        (componentCounts H q).card + 1 ≤ 2*(S q).card := by
    intro q hq
    simpa [S, hq] using (Classical.choose_spec (hlocal q ((hQ q).1 hq)))
  have hrem := component_union_removable H Q S (fun q h => (hspec q h).1)
      (fun q h => (hspec q h).2.1)
  have hM := (rem_iff_le_M H _).2 ⟨Q.biUnion S,hrem, le_rfl⟩
  have hd : (↑Q : Set H.ConnectedComponent).PairwiseDisjoint S := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact hij (((mem_filter.mp ((hspec i hi).1 hxi)).2).symm.trans
      (mem_filter.mp ((hspec j hj).1 hxj)).2)
  rw [Finset.card_biUnion hd] at hM
  have hcover : univ.image (triangleCount H) ⊆ insert 0 (Q.biUnion (componentCounts H)) := by
    intro k hk
    obtain ⟨v,_,rfl⟩ := mem_image.mp hk
    by_cases hz : triangleCount H v = 0
    · exact mem_insert.mpr (Or.inl hz)
    · have hv : v ∈ componentVertices H (H.connectedComponentMk v) :=
        mem_filter.mpr ⟨mem_univ _,rfl⟩
      exact mem_insert.mpr <| Or.inr <| mem_biUnion.mpr
        ⟨_,(hQ _).2 ⟨v,hv,Nat.pos_of_ne_zero hz⟩,mem_image.mpr ⟨v,hv,rfl⟩⟩
  have h₁ := card_le_card hcover
  have h₂ := card_insert_le 0 (Q.biUnion (componentCounts H))
  have h₃ := Finset.card_biUnion_le (s := Q) (t := componentCounts H)
  have h₄ := Finset.sum_le_sum (s := Q) (fun q hq => (hspec q hq).2.2)
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,
    ← Finset.mul_sum] at h₄
  have h₅ := Finset.card_pos.mpr ne
  change (univ.image (triangleCount H)).card ≤ 2 * M H
  omega

#print axioms component_bridge

/-- An elementary cut fact, independent of the triangle conjecture. -/
theorem exists_crossing (G : SimpleGraph V) (hg : G.Connected) (S : Finset V)
    (hs : S.Nonempty) (hc : S.card < Fintype.card V) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  classical
  by_contra! hclosed
  have step {u v : V} (hu : u ∈ S) (h : G.Adj u v) : v ∈ S := by
    by_contra hv
    exact hclosed u hu v hv h
  have walk {u v : V} (p : G.Walk u v) : u ∈ S → v ∈ S := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (step hx h)
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card (show S.card < (univ : Finset V).card by simpa)
  obtain ⟨p⟩ := hg a b
  exact hb (walk p ha)

/-- Every connected graph on at least three vertices has a removable singleton. -/
theorem connected_M_pos (G : SimpleGraph V) (hg : G.Connected) (hn : 2 < Fintype.card V) :
    1 ≤ M G := by
  classical
  let a : V := Classical.choice hg.nonempty
  obtain ⟨a',ha',b,hb,hab⟩ := exists_crossing G hg {a} ⟨a,by simp⟩ (by simp; omega)
  obtain rfl : a' = a := by simpa using ha'
  have hba : b ≠ a := by simpa using hb
  have hi : ({a,b} : Finset V).card < Fintype.card V := lt_of_le_of_lt card_le_two hn
  obtain ⟨u,hu,v,hv,huv⟩ := exists_crossing G hg {a,b} ⟨a,by simp⟩ hi
  have ht : ∀ {x y z : V}, G.Adj x y → G.Adj x z → y ≠ z → 1 ≤ M G := by
    intro x y z hxy hxz hyz
    apply (rem_iff_le_M _ _).2
    refine ⟨{x},?_,by simp⟩
    intro w hw
    obtain rfl : w = x := by simpa using hw
    apply Finset.one_lt_card.mpr
    exact ⟨y, mem_filter.mpr ⟨by simpa using hxy.ne.symm, hxy⟩,
      z, mem_filter.mpr ⟨by simpa using hxz.ne.symm,hxz⟩,hyz⟩
  have huv' : u = a ∨ u = b := by simpa using hu
  have hv' : v ≠ a ∧ v ≠ b := by simpa using hv
  rcases huv' with rfl|rfl
  · exact ht hab huv hv'.2.symm
  · exact ht hab.symm huv hv'.1.symm

/-- Strong per-component statement, expressed in ambient finsets. No lower bound
is assumed for isolated vertices or any component without a triangle. -/
def ComponentTarget (H : SimpleGraph V) : Prop := ∀ q : H.ConnectedComponent,
    (∃ x ∈ componentVertices H q, 0 < triangleCount H x) →
    ∃ S : Finset V, S ⊆ componentVertices H q ∧ Removable H S ∧
      (componentCounts H q).card + 1 ≤ 2 * S.card

/-- Global bridge including the triangle-free case. Its sole open mathematical
input is precisely the strong local target for components of the triangle core. -/
theorem full_of_componentTarget (G : SimpleGraph V) (hg : G.Connected)
    (hn : 2 < Fintype.card V) (hlocal : ComponentTarget (triCore G)) :
    γ G + (t G + 1)/2 ≤ Fintype.card V := by
  classical
  apply (bound_iff G).2
  rw [← core_counts]
  by_cases hp : ∃ x, 0 < triangleCount (triCore G) x
  · exact (component_bridge (triCore G) hp hlocal).trans (Nat.mul_le_mul_left 2 (core_M_le G))
  · have hall : ∀ x, triangleCount (triCore G) x = 0 := fun x => by
      have h := not_exists.mp hp x
      omega
    have hle : (univ.image (triangleCount (triCore G))).card ≤ 1 :=
      Finset.card_le_one.mpr (by
        intro x hx y hy
        obtain ⟨u,_,rfl⟩ := mem_image.mp hx
        obtain ⟨v,_,rfl⟩ := mem_image.mp hy
        rw [hall u, hall v])
    have hm := connected_M_pos G hg hn
    unfold t
    omega

#print axioms connected_M_pos
#print axioms full_of_componentTarget

/-- Triangles counted at a vertex are exactly the triangles counted
inside its component. The bijection is projection of a finite triple. -/
theorem component_triangleCount (H : SimpleGraph V) (q : H.ConnectedComponent)
    (x : q) : triangleCount q.toSimpleGraph x = triangleCount H x.val := by
  classical
  let e : q ↪ V := Function.Embedding.subtype (· ∈ q)
  unfold triangleCount
  apply card_bij (fun s _ => s.map e)
  · intro s hs
    obtain ⟨hc,hx⟩ := mem_filter.mp hs
    apply mem_filter.mpr
    exact ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
      ((SimpleGraph.isNClique_induce_iff q.supp s 3).mp (SimpleGraph.mem_cliqueFinset_iff.mp hc)),
      mem_map_of_mem e hx⟩
  · intro s _ t _ he
    exact Finset.map_injective e he
  · intro s hs
    obtain ⟨hc,hx⟩ := mem_filter.mp hs
    have hcl := SimpleGraph.mem_cliqueFinset_iff.mp hc
    have hall (v : V) (hv : v ∈ s) : v ∈ q := by
      by_cases hi : x.val = v
      · exact hi ▸ x.property
      · exact q.mem_supp_of_adj_mem_supp x.property (hcl.isClique hx hv hi)
    let k := s.subtype (· ∈ q)
    have he : k.map e = s := Finset.subtype_map_of_mem hall
    refine ⟨k,mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ?_,mem_subtype.mpr hx⟩,he⟩
    apply (SimpleGraph.isNClique_induce_iff q.supp k 3).2
    exact he.symm ▸ hcl

theorem component_t (H : SimpleGraph V) (q : H.ConnectedComponent) :
    t q.toSimpleGraph = (componentCounts H q).card := by
  classical
  unfold t componentCounts
  congr 1
  ext k
  constructor
  · intro hk
    obtain ⟨x,_,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨x.val,mem_filter.mpr ⟨mem_univ _,x.property⟩,(component_triangleCount H q x).symm⟩
  · intro hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨⟨x,(mem_filter.mp hx).2⟩,mem_univ _,component_triangleCount H q _⟩

/-- Projecting a removable subset of one component is removable in
the whole graph; its size does not change. -/
theorem component_lift_removable (H : SimpleGraph V) (q : H.ConnectedComponent)
    {S : Finset q} (hs : Removable q.toSimpleGraph S) :
    Removable H (S.map (.subtype (· ∈ q))) := by
  classical
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  apply (hs a ha).trans
  unfold d
  apply Finset.card_le_card_of_injOn (fun b : q => b.val)
  · intro b hb
    obtain ⟨hbs,hab⟩ := mem_filter.mp hb
    apply mem_filter.mpr
    refine ⟨mem_compl.mpr ?_,hab⟩
    intro hb'
    obtain ⟨v,hv,ev⟩ := mem_map.mp hb'
    have e : v = b := Subtype.ext ev
    exact (mem_compl.mp hbs) (e ▸ hv)
  · exact Subtype.val_injective.injOn
#print axioms component_triangleCount
#print axioms component_lift_removable

/-- Manuscript (1) alone gives the ambient local certificate used above. -/
theorem componentTarget_of_strong (H : SimpleGraph V)
    (hlocal : ∀ q : H.ConnectedComponent, (∃ x : q, 0 < triangleCount q.toSimpleGraph x) →
      t q.toSimpleGraph + 1 ≤ 2 * M q.toSimpleGraph) : ComponentTarget H := by
  classical
  intro q hp
  obtain ⟨v,hv,hp⟩ := hp
  let x : q := ⟨v,(mem_filter.mp hv).2⟩
  have hh := hlocal q ⟨x,by rw [component_triangleCount]; exact hp⟩
  obtain ⟨S,hs,hk⟩ := (rem_iff_le_M q.toSimpleGraph _).1 (le_refl _)
  refine ⟨S.map (.subtype (· ∈ q)),?_,component_lift_removable H q hs,?_⟩
  · intro y hy
    obtain ⟨b,_,rfl⟩ := mem_map.mp hy
    exact mem_filter.mpr ⟨mem_univ _,b.property⟩
  · rw [Finset.card_map, ← component_t]
    omega

/-- Domain of Part I's local inequality: every edge is supported on a triangle. -/
def EdgeTriangle {W : Type*} (J : SimpleGraph W) : Prop :=
  ∀ ⦃x y⦄, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z

omit [Fintype V] [DecidableEq V] in
theorem core_component_edgeTriangle (G : SimpleGraph V) (q : (triCore G).ConnectedComponent) :
    EdgeTriangle q.toSimpleGraph := by
  intro x y hxy
  have h : (triCore G).Adj x.val y.val := hxy
  obtain ⟨hab,z,haz,hbz⟩ := h
  have hx : (triCore G).Adj x.val z := ⟨haz,y.val,hab,hbz.symm⟩
  have hy : (triCore G).Adj y.val z := ⟨hbz,x.val,hab.symm,haz.symm⟩
  exact ⟨⟨z,q.mem_supp_of_adj_mem_supp x.property hx⟩,hx,hy⟩

universe u
/-- Direct handoff: prove (1) on a connected graph with a triangle whose
every edge belongs to a triangle. No classification hypotheses are hidden. -/
theorem full_of_strong_local {W : Type u} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hg : G.Connected) (hn : 2 < Fintype.card W)
    (localStrong : ∀ {U : Type u} [Fintype U] [DecidableEq U], ∀ J : SimpleGraph U,
      J.Connected → EdgeTriangle J → (∃ x, 0 < triangleCount J x) → t J + 1 ≤ 2 * M J) :
    γ G + (t G + 1)/2 ≤ Fintype.card W := by
  apply full_of_componentTarget G hg hn
  apply componentTarget_of_strong
  intro q
  exact localStrong q.toSimpleGraph q.connected_toSimpleGraph (core_component_edgeTriangle G q)

#print axioms full_of_strong_local
end Audit017
