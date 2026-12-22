import Classes017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def activeComponents (H : SimpleGraph V) : Finset H.ConnectedComponent :=
  (univ.filter (fun v => 0 < triangleCount H v)).image H.connectedComponentMk

theorem mem_active_iff (H : SimpleGraph V) (q : H.ConnectedComponent) :
    q ∈ activeComponents H ↔ ∃ x : q, 0 < triangleCount q.toSimpleGraph x := by
  classical
  constructor
  · rintro h
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    refine ⟨⟨v,he⟩,?_⟩
    rw [component_triangleCount]
    exact (mem_filter.mp hv).2
  · rintro ⟨x,hx⟩
    rw [component_triangleCount] at hx
    exact mem_image.mpr ⟨x.val, mem_filter.mpr ⟨mem_univ _,hx⟩,x.property⟩

/-- Maximal removable sets in arbitrarily many components can be attained
all at once. The assertion does not need connectivity of H. -/
theorem sum_component_M (H : SimpleGraph V) (Q : Finset H.ConnectedComponent) :
    ∑ q ∈ Q, M q.toSimpleGraph ≤ M H := by
  classical
  let K (q : H.ConnectedComponent) : Finset q :=
    Classical.choose ((rem_iff_le_M q.toSimpleGraph _).1 (le_refl _))
  have hK (q : H.ConnectedComponent) : Removable q.toSimpleGraph (K q) ∧
      M q.toSimpleGraph ≤ (K q).card :=
    Classical.choose_spec ((rem_iff_le_M q.toSimpleGraph _).1 (le_refl _))
  let S (q : H.ConnectedComponent) : Finset V := (K q).map (.subtype (· ∈ q))
  have hs (q : H.ConnectedComponent) : S q ⊆ componentVertices H q := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hx
    exact mem_filter.mpr ⟨mem_univ _,v.property⟩
  have hr (q : H.ConnectedComponent) : Removable H (S q) :=
    component_lift_removable H q (hK q).1
  have hu := component_union_removable H Q S (fun q _ => hs q) (fun q _ => hr q)
  have hM := (rem_iff_le_M H _).2 ⟨Q.biUnion S,hu, le_rfl⟩
  have hd : (↑Q : Set H.ConnectedComponent).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact hij (((mem_filter.mp (hs i hxi)).2).symm.trans (mem_filter.mp (hs j hxj)).2)
  rw [Finset.card_biUnion hd] at hM
  exact (Finset.sum_le_sum (s := Q) (fun q _ => by simpa [S] using (hK q).2)).trans hM

theorem positive_covered (H : SimpleGraph V) :
    positiveValues H ⊆ (activeComponents H).biUnion (componentCounts H) := by
  intro k hk
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hk
  obtain ⟨v,_,rfl⟩ := mem_image.mp hm
  let q := H.connectedComponentMk v
  have hv : v ∈ componentVertices H q := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact mem_biUnion.mpr ⟨q,mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hne⟩,rfl⟩,
    mem_image.mpr ⟨v,hv,rfl⟩⟩

/-- A duplicate between distinct sets saves at least one compared with
the sum of cardinalities, with no restriction on other overlaps. -/
theorem card_biUnion_lt_of_duplicate {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Q : Finset α) (F : α → Finset β)
    {p q : α} (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q)
    {k : β} (hpv : k ∈ F p) (hqv : k ∈ F q) :
    (Q.biUnion F).card < ∑ i ∈ Q, (F i).card := by
  classical
  let F' i := if i=p then (F i).erase k else F i
  have sub : Q.biUnion F ⊆ Q.biUnion F' := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
    by_cases e : i = p
    · subst i
      by_cases ek : y = k
      · subst y
        exact mem_biUnion.mpr ⟨q,hq,by simpa [F',hne.symm] using hqv⟩
      · exact mem_biUnion.mpr ⟨p,hp,by simpa [F',ek] using hy⟩
    · exact mem_biUnion.mpr ⟨i,hi,by simpa [F',e] using hy⟩
  have le (i : α) : (F' i).card ≤ (F i).card := by
    by_cases e : i=p
    · simpa [F',e] using (card_le_card (erase_subset k (F p)))
    · simp [F',e]
  have lt : (F' p).card < (F p).card := by simp [F',card_erase_lt_of_mem hpv]
  exact (card_le_card sub).trans_lt (Finset.card_biUnion_le.trans_lt
    (Finset.sum_lt_sum (fun i _ => le i) ⟨p,hp,lt⟩))

/-- A component already attaining (1), OR overlap in any one count value of
different active components, saves the extra unit which might be needed for zero. -/
def ComponentSaving (H : SimpleGraph V) : Prop :=
    (∃ q ∈ activeComponents H, t q.toSimpleGraph < 2 * M q.toSimpleGraph) ∨
    ∃ p ∈ activeComponents H, ∃ q ∈ activeComponents H, p ≠ q ∧
      ∃ k, k ∈ componentCounts H p ∧ k ∈ componentCounts H q

theorem bound_of_componentSaving (H : SimpleGraph V) (hw : WeakComponentBound H)
    (hsave : ComponentSaving H) : t H ≤ 2 * M H := by
  classical
  let Q := activeComponents H
  let F := componentCounts H
  have h₁ : ∀ q ∈ Q, (F q).card ≤ 2 * M q.toSimpleGraph := by
    intro q hq
    simpa [F,← component_t] using hw q ((mem_active_iff H q).1 hq)
  have h₂ := sum_component_M H Q
  have hu := card_le_card (positive_covered H)
  change (positiveValues H).card ≤ (Q.biUnion F).card at hu
  have hp : (positiveValues H).card < 2 * M H := by
    rcases hsave with ⟨q,hq,hgt⟩|⟨p,hp,q,hq,hne,k,hpv,hqv⟩
    · have hh : ∑ j ∈ Q, (F j).card < ∑ j ∈ Q, 2*M j.toSimpleGraph :=
        Finset.sum_lt_sum h₁ ⟨q,hq,by simpa [F,← component_t] using hgt⟩
      rw [← Finset.mul_sum] at hh
      exact (hu.trans Finset.card_biUnion_le).trans_lt (hh.trans_le (Nat.mul_le_mul_left 2 h₂))
    · have h₃ := card_biUnion_lt_of_duplicate Q F hp hq hne hpv hqv
      have h₄ := Finset.sum_le_sum h₁
      rw [← Finset.mul_sum] at h₄
      exact hu.trans_lt (h₃.trans_le (h₄.trans (Nat.mul_le_mul_left 2 h₂)))
  unfold t positiveValues at *
  by_cases hz : 0 ∈ univ.image (triangleCount H)
  · rw [card_erase_of_mem hz] at hp
    omega
  · rw [erase_eq_of_notMem hz] at hp
    exact hp.le

theorem original_of_componentSaving (G : SimpleGraph V) (hsave : ComponentSaving (triCore G)) :
    γ G + (t G + 1)/2 ≤ Fintype.card V := by
  apply (bound_iff G).2
  rw [← core_counts]
  exact (bound_of_componentSaving _ (core_weak_always G) hsave).trans
    (Nat.mul_le_mul_left 2 (core_M_le G))

#print axioms original_of_componentSaving

/-- Exact necessary conditions for any counterexample (not sufficient).
Every active component is tight, and distinct active components have
disjoint sets of values. This does not assert injectivity inside a component. -/
theorem counterexample_shape (G : SimpleGraph V)
    (hbad : ¬ (γ G + (t G + 1)/2 ≤ Fintype.card V)) :
    t G = 2 * M G + 1 ∧ (∃ x, triangleCount G x = 0) ∧
    (∀ q ∈ activeComponents (triCore G), t q.toSimpleGraph = 2 * M q.toSimpleGraph) ∧
    (∀ p ∈ activeComponents (triCore G), ∀ q ∈ activeComponents (triCore G), p ≠ q →
      Disjoint (componentCounts (triCore G) p) (componentCounts (triCore G) q)) := by
  classical
  have h₁ := all_graphs_one_off G
  have h₂ : ¬ t G ≤ 2 * M G := fun h => hbad ((bound_iff G).2 h)
  have hz : ∃ x, triangleCount G x = 0 := by
    by_contra! hp
    exact hbad (original_even_or_all_positive G (Or.inr fun v => Nat.pos_of_ne_zero (hp v)))
  have ns : ¬ ComponentSaving (triCore G) := fun h => hbad (original_of_componentSaving G h)
  refine ⟨by omega,hz,?_,?_⟩
  · intro q hq
    have h := core_weak_always G q ((mem_active_iff _ q).1 hq)
    exact h.antisymm (Nat.le_of_not_gt (fun hgt => ns (Or.inl ⟨q,hq,hgt⟩)))
  · intro p hp q hq hpq
    exact Finset.disjoint_left.mpr (fun {x} hx hy =>
      ns (Or.inr ⟨p,hp,q,hq,hpq,x,hx,hy⟩))

#print axioms counterexample_shape
end Audit017
