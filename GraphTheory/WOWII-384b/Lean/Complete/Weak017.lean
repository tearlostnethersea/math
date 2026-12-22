import Global017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weak pointwise-component hypothesis; there is no +1. -/
def WeakComponentBound (H : SimpleGraph V) : Prop := ∀ q : H.ConnectedComponent,
    (∃ x : q, 0 < triangleCount q.toSimpleGraph x) → t q.toSimpleGraph ≤ 2 * M q.toSimpleGraph

noncomputable def positiveValues (H : SimpleGraph V) : Finset ℕ :=
  (univ.image (triangleCount H)).erase 0

/-- Even the weak component inequalities suffice for *all* nonzero values at once. -/
theorem positiveValues_le_twice_M (H : SimpleGraph V) (hw : WeakComponentBound H) :
    (positiveValues H).card ≤ 2 * M H := by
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
  have haveSets (q : H.ConnectedComponent) (hq : q ∈ Q) :
      ∃ S : Finset V, S ⊆ componentVertices H q ∧ Removable H S ∧ (componentCounts H q).card ≤ 2*S.card := by
    obtain ⟨v,hv,hpos⟩ := (hQ q).mp hq
    let x : q := ⟨v,(mem_filter.mp hv).2⟩
    have h := hw q ⟨x,by rw [component_triangleCount]; exact hpos⟩
    obtain ⟨S,hs,hk⟩ := (rem_iff_le_M q.toSimpleGraph _).1 (le_refl _)
    refine ⟨S.map (.subtype (· ∈ q)),?_,component_lift_removable H q hs,?_⟩
    · intro y hy
      obtain ⟨b,_,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _,b.property⟩
    · rw [Finset.card_map, ← component_t]
      omega
  let S (q : H.ConnectedComponent) : Finset V :=
    if hq : q ∈ Q then Classical.choose (haveSets q hq) else ∅
  have hspec : ∀ q ∈ Q, S q ⊆ componentVertices H q ∧ Removable H (S q) ∧
        (componentCounts H q).card ≤ 2*(S q).card := by
    intro q hq
    simpa [S, hq] using (Classical.choose_spec (haveSets q hq))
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
  have hcover : positiveValues H ⊆ Q.biUnion (componentCounts H) := by
    intro k hk
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hk
    obtain ⟨v,_,rfl⟩ := mem_image.mp hm
    have hv : v ∈ componentVertices H (H.connectedComponentMk v) :=
      mem_filter.mpr ⟨mem_univ _,rfl⟩
    exact mem_biUnion.mpr
      ⟨_,(hQ _).2 ⟨v,hv,Nat.pos_of_ne_zero hne⟩,mem_image.mpr ⟨v,hv,rfl⟩⟩
  have h₁ := card_le_card hcover
  have h₂ := Finset.card_biUnion_le (s := Q) (t := componentCounts H)
  have h₃ := Finset.sum_le_sum (s := Q) (fun q hq => (hspec q hq).2.2)
  simp only [← Finset.mul_sum] at h₃
  omega

/-- With weak local results any excess is at most the singleton count zero. -/
theorem one_off_of_weak_components (H : SimpleGraph V) (hw : WeakComponentBound H) :
    t H ≤ 2 * M H + 1 := by
  classical
  have h := positiveValues_le_twice_M H hw
  unfold t positiveValues at *
  by_cases hz : 0 ∈ univ.image (triangleCount H)
  · rw [card_erase_of_mem hz] at h
    omega
  · rw [erase_eq_of_notMem hz] at h
    omega

theorem exact_of_weak_components (H : SimpleGraph V) (hw : WeakComponentBound H)
    (h : Even (t H) ∨ ∀ x, 0 < triangleCount H x) : t H ≤ 2 * M H := by
  classical
  rcases h with ⟨k,hk⟩|hpos
  · have := one_off_of_weak_components H hw
    omega
  · have hz : 0 ∉ univ.image (triangleCount H) := by
      intro h
      obtain ⟨x,_,hx⟩ := mem_image.mp h
      have := hpos x
      omega
    simpa only [positiveValues,erase_eq_of_notMem hz,t] using positiveValues_le_twice_M H hw

/-- Apart from the class with zero present and an odd total count of
values, no strong local +1 is needed. -/
theorem original_of_core_weak (G : SimpleGraph V) (hw : WeakComponentBound (triCore G))
    (h : Even (t G) ∨ ∀ x, 0 < triangleCount G x) :
    γ G + (t G + 1)/2 ≤ Fintype.card V := by
  apply (bound_iff G).2
  rw [← core_counts]
  apply (Nat.mul_le_mul_left 2 (core_M_le G)).trans'
  apply exact_of_weak_components _ hw
  rcases h with h|h
  · exact Or.inl (core_counts G ▸ h)
  · exact Or.inr fun x => by simpa only [triangleCount, core_triangles] using h x

#print axioms original_of_core_weak
end Audit017
