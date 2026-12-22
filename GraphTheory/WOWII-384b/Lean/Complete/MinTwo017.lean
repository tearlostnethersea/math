import PendantExterior017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full original conjectured inequality, on all finite connected
graphs of minimum degree at least two (without any restriction on n or t). -/
theorem original_min_degree_two (G : SimpleGraph V) (hg : G.Connected)
    (hn : 2 < Fintype.card V) (hd : ∀ x, 2 ≤ d G univ x) :
    γ G + (t G+1)/2 ≤ Fintype.card V := by
  classical
  by_cases hz : ∃ x, triangleCount G x = 0
  · obtain ⟨x,hx⟩ := hz
    exact original_nonleaf_zero G hg hn x hx (hd x)
  · exact original_even_or_all_positive G (Or.inr fun x => Nat.pos_of_ne_zero (fun h => hz ⟨x,h⟩))

/-- Exact zero-count statement for every possible counterexample: such
vertices exist and every one has degree exactly one in the original graph. -/
theorem counterexample_zero_are_leaves (G : SimpleGraph V) (hg : G.Connected)
    (hn : 2 < Fintype.card V) (bad : ¬(γ G + (t G+1)/2 ≤ Fintype.card V)) :
    (∃ x, triangleCount G x = 0) ∧ ∀ y, triangleCount G y = 0 → d G univ y = 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨(counterexample_shape G bad).2.1,?_⟩
  intro y hy
  obtain ⟨x,yx⟩ := hg.preconnected.exists_adj_of_nontrivial y
  have low : 0 < d G univ y := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,yx⟩⟩
  have high : ¬ 2 ≤ d G univ y := fun h => bad (original_nonleaf_zero G hg hn y hy h)
  omega
#print axioms original_min_degree_two
#print axioms counterexample_zero_are_leaves
end Audit017
