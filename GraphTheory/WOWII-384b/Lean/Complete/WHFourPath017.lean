import WTerminalSwap017
import PartIIEnd017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If the ordinary upper bound is attained at h=4, the A-graph is
the path x-z-u-y; x,z form W and y,u form U. The C-bound and center
conclusion of lines 196–209 are the two explicitly supplied inputs. -/
theorem high_ordinary_A_path (G : SimpleGraph V) {B U W : Finset V}
    {w l r b p f q x : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (only : ∀ t, G.Adj w t → t=l ∨ t=r)
    (hdis : Disjoint U W) (hxa : x ∈ Bᶜ.erase w)
    (hn : x ∉ special G B w) (ht : 2*h-2 ≤ triangleCount G x)
    (hR : (univ.erase w : Finset V).card = 2*h+1)
    (hi : Set.InjOn (triangleCount G) (univ.erase w : Finset V))
    (lo : ∀ v ∈ univ.erase w, 2 ≤ triangleCount G v)
    (hc : h=4 → ∀ c ∈ B, c ∉ ({l,r}:Finset V) → triangleCount G c ≤ 5)
    (hfull : U ⊆ special G B w → ∃ t ∈ ({l,r}:Finset V), ¬ G.Adj x t) :
    ∃ y u z, x ≠ z ∧ y ≠ u ∧
      U={y,u} ∧ W={x,z} ∧ Bᶜ.erase w = {x,z,y,u} ∧
      y ∉ special G B w ∧ u ∈ special G B w ∧ z ∈ special G B w ∧
      (univ.filter (G.Adj x)).erase b = insert z (B.erase b) ∧
      (∀ t ∈ B.erase b, G.Adj x t ∧ G.Adj z t) ∧
      (∀ t ∈ Bᶜ.erase w, G.Adj x t ↔ t=z) ∧
      (∀ t ∈ Bᶜ.erase w, G.Adj y t ↔ t=u) ∧
      G.Adj u z ∧ G.Adj u y ∧ G.Adj x z ∧
      (edges G (Bᶜ.erase w)).card = 3 := by
  classical
  let A := Bᶜ.erase w
  let X := special G B w
  let P : Finset V := {l,r}
  have bJ : b ∈ blockers G P B := D.jEq.symm ▸ (by simp)
  have fJ : f ∈ blockers G P B := D.jEq.symm ▸ (by simp)
  obtain ⟨h4,ee⟩ := disjoint_high_ordinary_edges G D only hdis hxa hn ht
  obtain ⟨xW,eB,z,zW,xz,hNx,see⟩ := disjoint_high_ordinary_W G D only hdis hxa hn ht
  obtain ⟨z',zW',xz',zS,see'⟩ := disjoint_high_W_mate_special G D only hdis hxa hn ht hi
  have zEq : z' = z := by
    have nn : z' ∈ univ.filter (G.Adj x) := mem_filter.mpr ⟨mem_univ _,xz'⟩
    rw [hNx] at nn
    exact (mem_insert.mp nn).resolve_right (fun h =>
      (mem_compl.mp (mem_of_mem_erase (D.wA zW'))) (mem_of_mem_erase h))
  subst z'
  have Wpair : W = {x,z} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset xW (singleton_subset_iff.mpr zW)
    · rw [D.w2]
      simp [xz.ne]
  have noFull : ¬ U ⊆ X := by
    intro hf
    obtain ⟨t,ht,hn⟩ := hfull hf
    have htB := D.res.opt.pins ht
    have tnb : t ≠ b := fun e => (mem_blockers.mp bJ).2.1 (e ▸ ht)
    exact hn (see t (mem_erase.mpr ⟨tnb,htB⟩)).1
  have highU : ∃ u ∈ U, u ∈ X := by
    by_contra! no
    have allX : X ⊆ {z} := by
      intro v hv
      rcases mem_union.mp (D.xCover hv) with hvU | hvW
      · exact False.elim (no v hvU hv)
      · rw [Wpair] at hvW
        simpa using (mem_insert.mp hvW).resolve_left (fun e => hn (e ▸ hv))
    let E := insert z P
    have eC : E.card ≤ 3 := by
      have hpC : P.card ≤ 2 := by unfold P; apply card_insert_le
      exact (card_insert_le _ _).trans (by omega)
    obtain ⟨v,hv,hmax⟩ := large_count_after_exceptions (triangleCount G) (univ.erase w) E hi lo
      (by have := D.h4; omega)
    obtain ⟨hvR,hvE⟩ := mem_sdiff.mp hv
    have vC : v ∉ P := fun g => hvE (mem_insert_of_mem g)
    have vX : v ∉ X := fun g => hvE (mem_insert.mpr (Or.inl (mem_singleton.mp (allX g))))
    by_cases vB : v ∈ B
    · have hval := hc h4 v vB vC
      omega
    · have vA : v ∈ A := mem_erase.mpr ⟨(mem_erase.mp hvR).1,mem_compl.mpr vB⟩
      have hd := ordinary_ear_by_compl G D.res.opt only vA vX
      have hnorm : triangleCount G v + 2 ≤ (edges G B).card + B.card := by
        by_cases vu : v ∈ U
        · have vf : ¬ G.Adj v f := fun he => disjoint_left.mp hdis vu
              (D.wDef.symm ▸ mem_filter.mpr ⟨mem_compl.mpr vB,he.symm⟩)
          exact triangle_bound_of_missing G B v f q (mem_blockers.mp fJ).1 D.qB D.fq vf hd
        · have vb : ¬ G.Adj v b := fun he => vu (D.uDef.symm ▸ mem_filter.mpr ⟨mem_compl.mpr vB,he.symm⟩)
          exact triangle_bound_of_missing G B v b p (mem_blockers.mp bJ).1 D.pB D.bp vb hd
      have := D.cardB
      omega
  obtain ⟨u,hu,huX⟩ := highU
  obtain ⟨y,hy,hyX⟩ := not_subset.mp noFull
  have yu : y ≠ u := fun e => hyX (e.symm ▸ huX)
  have Upair : U = {y,u} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hy (singleton_subset_iff.mpr hu)
    · rw [D.u2]; simp [yu]
  have Aeq : A = {x,z,y,u} := by
    have yx : y ≠ x := fun e => disjoint_left.mp hdis hy (e.symm ▸ xW)
    have yz : y ≠ z := fun e => disjoint_left.mp hdis hy (e.symm ▸ zW)
    have ux : u ≠ x := fun e => disjoint_left.mp hdis hu (e.symm ▸ xW)
    have uz : u ≠ z := fun e => disjoint_left.mp hdis hu (e.symm ▸ zW)
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hxa (insert_subset (D.wA zW) (insert_subset (D.uA hy)
        (singleton_subset_iff.mpr (D.uA hu))))
    · have hcA : A.card = 4 := D.cardA.trans h4
      rw [hcA]
      simp [xz.ne,yu,yx.symm,yz.symm,ux.symm,uz.symm]
  have xNB : ∀ t ∈ A, G.Adj x t ↔ t=z := by
    intro t ht
    constructor
    · intro adj
      have hh : t ∈ univ.filter (G.Adj x) := mem_filter.mpr ⟨mem_univ _,adj⟩
      rw [hNx] at hh
      exact (mem_insert.mp hh).resolve_right (fun h => (mem_compl.mp (mem_of_mem_erase ht))
        (mem_of_mem_erase h))
    · intro e; rwa [e]
  have yuAdj : G.Adj u y := by
    by_contra no
    have rel : A.filter (G.Adj u) ⊆ {z} := by
      intro v hv
      obtain ⟨ha,he⟩ := mem_filter.mp hv
      rw [Aeq] at ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|ha
      · exact False.elim ((show u ≠ z from fun e => disjoint_left.mp hdis hu (e.symm ▸ zW))
          ((xNB u (D.uA hu)).1 he.symm))
      rcases ha with rfl|ha
      · simp
      rcases ha with rfl|rfl
      · exact False.elim (no he)
      · exact False.elim (G.irrefl he)
    have hc' := card_le_card rel
    rw [card_singleton] at hc'
    have h := (mem_filter.mp huX).2
    change (A.filter (G.Adj u)).card ≤ 1 at hc'
    exact (not_le_of_gt h) (by omega)
  have uzAdj : G.Adj u z := by
    by_contra no
    have rel : A.filter (G.Adj u) ⊆ {y} := by
      intro v hv
      obtain ⟨ha,he⟩ := mem_filter.mp hv
      rw [Aeq] at ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|ha
      · exact False.elim ((show u ≠ z from fun e => disjoint_left.mp hdis hu (e.symm ▸ zW))
          ((xNB u (D.uA hu)).1 he.symm))
      rcases ha with rfl|ha
      · exact False.elim (no he)
      rcases ha with rfl|rfl
      · simp
      · exact False.elim (G.irrefl he)
    have hc' := card_le_card rel
    rw [card_singleton] at hc'
    have h := (mem_filter.mp huX).2
    change (A.filter (G.Adj u)).card ≤ 1 at hc'
    exact (not_le_of_gt h) (by omega)
  have yNB : ∀ t ∈ A, G.Adj y t ↔ t=u := by
    intro t ht
    have hyD : d G A y ≤ 1 := by
      by_contra! hh
      exact hyX (mem_filter.mpr ⟨D.uA hy,hh⟩)
    exact ⟨fun he => card_le_one.mp hyD t (mem_filter.mpr ⟨ht,he⟩) u
      (mem_filter.mpr ⟨D.uA hu,yuAdj.symm⟩),fun e => e.symm ▸ yuAdj.symm⟩
  have pPath : edges G A = ({({x,z}:Finset V), {z,u}, {u,y}} : Finset (Finset V)) := by
    apply Subset.antisymm
    · intro S hS
      have hcl := SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp hS).1
      have ins := (mem_filter.mp hS).2
      obtain ⟨a,c,ac,rfl⟩ := card_eq_two.mp hcl.card_eq
      have ha : a ∈ A := ins (by simp)
      have hc : c ∈ A := ins (by simp)
      have had := hcl.isClique (by simp) (by simp) ac
      by_cases h1 : a=x
      · subst a
        have e := (xNB c hc).1 had
        simp [e]
      by_cases h2 : c=x
      · subst c
        have e := (xNB a ha).1 had.symm
        subst a
        simp [Finset.pair_comm z x]
      by_cases h3 : a=y
      · subst a
        have e := (yNB c hc).1 had
        subst c
        simp [Finset.pair_comm y u]
      by_cases h4 : c=y
      · subst c
        have e := (yNB a ha).1 had.symm
        simp [e]
      have aZu : a=z ∨ a=u := by simpa [Aeq,h1,h3] using ha
      have cZu : c=z ∨ c=u := by simpa [Aeq,h2,h4] using hc
      rcases aZu with ha1|ha1 <;> rcases cZu with hc1|hc1
      · exact False.elim (ac (ha1.trans hc1.symm))
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (by rw [ha1,hc1]))))
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (by rw [ha1,hc1]; exact Finset.pair_comm _ _))))
      · exact False.elim (ac (ha1.trans hc1.symm))
    · intro S hS
      have edge_mem (a c : V) (ha : a ∈ A) (hc : c ∈ A) (h : G.Adj a c) :
           ({a,c}:Finset V) ∈ edges G A := by
        have hcl : G.IsNClique 2 {a,c} := ⟨by simpa [h.ne] using h,by simp [h.ne]⟩
        exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr hcl,
          insert_subset ha (singleton_subset_iff.mpr hc)⟩
      simp only [mem_insert,mem_singleton] at hS
      rcases hS with rfl|rfl|rfl
      exacts [edge_mem x z hxa (D.wA zW) xz,edge_mem z u (D.wA zW) (D.uA hu) uzAdj.symm,
        edge_mem u y (D.uA hu) (D.uA hy) yuAdj]
  have eCount : (edges G A).card = 3 := by
    have xu : x ≠ u := fun e => disjoint_left.mp hdis hu (e ▸ xW)
    have zu : z ≠ u := uzAdj.ne.symm
    have xy : x ≠ y := fun e => disjoint_left.mp hdis hy (e ▸ xW)
    have zy : z ≠ y := fun e => disjoint_left.mp hdis hy (e ▸ zW)
    have e1 : ({x,z}:Finset V) ≠ {z,u} := by
      intro e; have : x ∈ ({z,u}:Finset V) := e ▸ (by simp); simp [xz.ne,xu] at this
    have e2 : ({x,z}:Finset V) ≠ {u,y} := by
      intro e; have : x ∈ ({u,y}:Finset V) := e ▸ (by simp); simp [xu,xy] at this
    have e3 : ({z,u}:Finset V) ≠ {u,y} := by
      intro e; have : z ∈ ({u,y}:Finset V) := e ▸ (by simp); simp [zu,zy] at this
    simp [pPath,e1,e2,e3]
  have bNx : b ∉ univ.filter (G.Adj x) := by
    intro h
    exact disjoint_left.mp hdis (D.uDef.symm ▸ mem_filter.mpr
      ⟨mem_of_mem_erase hxa,(mem_filter.mp h).2.symm⟩) xW
  have hfil := erase_eq_of_notMem bNx
  exact ⟨y,u,z,xz.ne,yu,Upair,Wpair,Aeq,hyX,huX,zS,hfil.trans hNx,see,xNB,yNB,uzAdj,yuAdj,xz,eCount⟩

#print axioms high_ordinary_A_path
end Audit017.Unique
