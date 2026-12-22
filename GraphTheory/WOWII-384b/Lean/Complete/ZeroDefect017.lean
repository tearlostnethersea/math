import UniqueClass017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The clique-set edge count increases exactly by the number of new neighbors. -/
theorem edges_insert_exact (G : SimpleGraph V) {S : Finset V} {z : V} (hz : z ∉ S) :
    (Pair.edges G (insert z S)).card = (Pair.edges G S).card + d G S z := by
  classical
  let N := S.filter (G.Adj z)
  let F := N.image fun y : V => ({z,y} : Finset V)
  have eqF : F.card = N.card := card_image_of_injOn (by
    intro y hy u hu eq
    have yz := (mem_filter.mp (show y ∈ N from hy)).2.ne.symm
    change ({z,y} : Finset V) = {z,u} at eq
    have hm : y ∈ ({z,u} : Finset V) := by rw [← eq]; simp
    simpa [yz] using hm)
  have old := Pair.edges_mono G (subset_insert z S)
  have sub : F ⊆ Pair.edges G (insert z S) := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨ys,zy⟩ := mem_filter.mp hy
    apply mem_filter.mpr
    refine ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_,card_pair zy.ne⟩,?_⟩
    · simpa using (SimpleGraph.isClique_pair.mpr (fun _ => zy))
    · exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem ys))
  have ds : Disjoint (Pair.edges G S) F := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    exact hz ((mem_filter.mp he).2 (by simp))
  have le := card_le_card (union_subset old sub)
  rw [card_union_of_disjoint ds,eqF] at le
  exact le_antisymm (Pair.edges_insert_le G S z) le

/-- Relates the two independently used normalizations of induced edges. -/
theorem twiceEdges_eq_two_edges (G : SimpleGraph V) (S : Finset V) :
    twiceEdges G S = 2 * (Pair.edges G S).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have ne := Pair.edges_le_choose G (∅ : Finset V)
    simp at ne
    simp [twiceEdges,ne]
  | @insert z S hz ih =>
    rw [twiceEdges_insert G hz,edges_insert_exact G hz,ih]
    omega

/-- The two centers supply at most one base edge; each free vertex contributes
at most one further edge. This bound survives arbitrary deletion of free vertices. -/
theorem edges_le_treeCap {G : SimpleGraph V} {B : Finset V} {a b : V} (hab : a ≠ b)
    (hlow : ∀ x ∈ B, x ∉ ({a,b} : Finset V) → d G B x ≤ 1) (D : Finset V)
    (db : D ⊆ B) (p : ({a,b} : Finset V) ⊆ D) : (Pair.edges G D).card + 1 ≤ D.card := by
  classical
  induction D using Finset.strongInductionOn with | _ D ih =>
  by_cases eq : D ⊆ {a,b}
  · have E := Pair.edges_le_choose G D
    have card := card_pair hab
    have de := Subset.antisymm eq p
    rw [de,card] at E ⊢; simp at E; omega
  obtain ⟨x,hx,xp⟩ := not_subset.mp eq
  have p' : ({a,b} : Finset V) ⊆ D.erase x :=
    fun u hu => mem_erase.mpr ⟨fun e => xp (e ▸ hu),p hu⟩
  have prev := ih (D.erase x) (erase_ssubset hx) ((erase_subset _ _).trans db) p'
  have est := Pair.edges_insert_le G (D.erase x) x
  rw [insert_erase hx] at est
  have low := (d_mono G ((erase_subset x D).trans db) x).trans (hlow x (db hx) xp)
  have ec := card_erase_add_one hx
  omega

/-- In a saturated induced subgraph every free vertex has an internal neighbor. -/
theorem free_positive_of_saturated {G : SimpleGraph V} {B D : Finset V} {a b x : V}
    (hab : a ≠ b) (hlow : ∀ x ∈ B, x ∉ ({a,b} : Finset V) → d G B x ≤ 1)
    (db : D ⊆ B) (p : ({a,b} : Finset V) ⊆ D) (hx : x ∈ D) (xp : x ∉ ({a,b} : Finset V))
    (sat : (Pair.edges G D).card + 1 = D.card) : 1 ≤ d G D x := by
  classical
  have pp : ({a,b} : Finset V) ⊆ D.erase x :=
    fun u hu => mem_erase.mpr ⟨fun e => xp (e ▸ hu),p hu⟩
  have prev := edges_le_treeCap hab hlow (D.erase x) ((erase_subset _ _).trans db) pp
  have est := Pair.edges_insert_le G (D.erase x) x
  rw [insert_erase hx] at est
  have de := d_mono G (erase_subset x D) x
  have ec := card_erase_add_one hx
  omega

#print axioms twiceEdges_eq_two_edges
#print axioms edges_le_treeCap

/-- In the zero-defect case every free vertex in B is a leaf adjacent to exactly
one center; all permitted vertices outside B see a center too. -/
theorem zero_defect_structure (G : SimpleGraph V) {B Q : Finset V} {a b : V}
    (hab : a ≠ b) (o : Optimal G {a,b} Q B) (sat : (Pair.edges G B).card + 1 = B.card) :
    (∀ x ∈ B, x ∉ ({a,b} : Finset V) →
      d G B x = 1 ∧ ∀ y ∈ B, G.Adj x y → y ∈ ({a,b} : Finset V)) ∧
    (∀ x ∈ Q, x ∉ B → G.Adj x a ∨ G.Adj x b) := by
  classical
  let P : Finset V := {a,b}
  have p : P ⊆ B := o.pins
  have low := (optimal_free_bounds o).2
  constructor
  · intro x hx xp
    have pos := free_positive_of_saturated hab low Subset.rfl p hx xp sat
    have up := low x hx xp
    refine ⟨by omega,?_⟩
    intro y hy xy
    by_contra yp
    have pp : P ⊆ B.erase x := fun u hu => mem_erase.mpr ⟨fun e => xp (e ▸ hu),p hu⟩
    have ec := card_erase_add_one hx
    have ub := edges_le_treeCap hab low (B.erase x) (erase_subset _ _) pp
    have ei := edges_insert_exact G (notMem_erase x B)
    rw [insert_erase hx] at ei
    have dm := d_mono G (erase_subset x B) x
    have subeq : (Pair.edges G (B.erase x)).card + 1 = (B.erase x).card := by omega
    have yD := mem_erase.mpr ⟨xy.ne.symm,hy⟩
    have prev := free_positive_of_saturated hab low (erase_subset _ _) pp yD yp subeq
    have yu := low y hy yp
    have de := d_insert G (notMem_erase x B) y
    rw [insert_erase hx] at de; simp [xy] at de
    omega
  · intro x xq xn
    by_contra! no
    have xp : x ∉ P := fun hx => xn (p hx)
    have d0 : d G P x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨yp,xy⟩ := mem_filter.mp hy
      simp only [P,mem_insert,mem_singleton] at yp
      rcases yp with rfl|rfl <;> tauto
    have pb : P ⊆ Q := p.trans o.domain
    have min := o.min (insert x P) (subset_insert _ _) (insert_subset xq pb)
    rw [psi_step G xp,d0] at min
    have pd : P.card = 2 := card_pair hab
    have pe := Pair.edges_le_choose G P
    rw [pd] at pe; simp at pe
    unfold ψ at min
    rw [twiceEdges_eq_two_edges G B,twiceEdges_eq_two_edges G P,pd] at min
    omega

#print axioms zero_defect_structure
end Audit017.Unique
