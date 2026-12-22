import ExactWOW384b

/-! A witness for the bound, stated without any project-defined graph predicates. -/
namespace Review017
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (hn : 2 < Fintype.card V) :
    ∃ D : Finset V,
      (∀ v ∉ D, 2 ≤ (D.filter (G.Adj v)).card) ∧
      (D.card : ℤ) ≤ ⌊(Fintype.card V : ℝ) -
        ((Finset.univ.image (fun v : V =>
          ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card)).card : ℝ) / 2⌋ := by
  have h := WOW384bSpec.conjecture384b G conn hn
  let nums := {n | ∃ D : Finset V, WOW384bSpec.IsKDominating G 2 D ∧ D.card = n}
  have ne : nums.Nonempty := by
    exact ⟨_, Finset.univ, by simp [WOW384bSpec.IsKDominating], rfl⟩
  obtain ⟨D,good,hD⟩ := Nat.sInf_mem ne
  refine ⟨D,good,?_⟩
  rw [hD]
  exact h

#print axioms Audit017.core_triangles
#print axioms Audit017.Unique.exchange144
#print axioms Audit017.Unique.positive_one_blocker_impossible
#print axioms Audit017.Unique.two_blocker_residual_impossible
#print axioms WOW384bSpec.conjecture384b
#print axioms bound
end Review017

namespace Review017
open Audit017 Audit017.Pair Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Manuscript line 14, with the size hypothesis explicit.
The use of integers here avoids silently truncating a negative RHS. -/
theorem edge_cap (G : SimpleGraph V) (D : Finset V) (s : ℕ)
    (high : (D.filter (fun v => 1 < d G D v)).card ≤ s)
    (fit : s ≤ D.card) :
    ((edges G D).card : ℤ) ≤ (D.card : ℤ) - s + s.choose 2 := by
  obtain ⟨X, hx, sub, size⟩ := exists_subsuperset_card_eq (filter_subset _ D) high fit
  have low : ∀ z ∈ D, z ∉ X → d G D z ≤ 1 := by
    intro z zd zx
    exact le_of_not_gt (fun gt => zx (hx (mem_filter.mpr ⟨zd,gt⟩)))
  have e := edge_bound_from_high_subset G D X sub low
  have c := edges_le_choose G X
  rw [size] at e c
  omega

/-- The unrestricted inequality fails at the empty induced subgraph and s = 1. -/
theorem empty_edge_counterexample (G : SimpleGraph V) :
    let D : Finset V := ∅
    let s : ℕ := 1
    (D.filter (fun v => 1 < d G D v)).card ≤ s ∧
    ¬ (((edges G D).card : ℤ) ≤ (D.card : ℤ) - s + s.choose 2) := by
  dsimp only
  have c : Nat.choose 1 2 = 0 := by decide
  rw [filter_empty, card_empty, c]
  omega

#print axioms edge_cap
#print axioms empty_edge_counterexample
end Review017
