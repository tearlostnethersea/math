import DefinitionsBridge017
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
namespace Audit017
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Equivalence between the real-floor display in the original 384b statement and
our natural-arithmetic equivalent. This includes odd local-count cardinalities. -/
theorem original_floor_iff_nat (G : SimpleGraph V) :
    (γ G : ℤ) ≤ ⌊(Fintype.card V : ℝ) - (t G : ℝ)/2⌋ ↔
    γ G + (t G+1)/2 ≤ Fintype.card V := by
  rw [Int.le_floor]
  push_cast
  constructor
  · intro hc
    have h : 2*(γ G : ℝ) + (t G : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by linarith
    have z : 2*γ G+t G ≤ 2*Fintype.card V := by exact_mod_cast h
    omega
  · intro hc
    have z : 2*γ G+t G ≤ 2*Fintype.card V := by omega
    have h : 2*(γ G : ℝ) + (t G : ℝ) ≤ 2*(Fintype.card V : ℝ) := by exact_mod_cast z
    linarith
#print axioms original_floor_iff_nat
end Audit017

namespace WOW384bSpec
variable {α : Type*} [Fintype α] [DecidableEq α]
/-- The exact conclusion of the public 384b statement, with the public definitions
mirrored above; this imports no conjectural declaration, nor any upstream proof. -/
theorem benchmark_iff_natural (G : SimpleGraph α) [DecidableRel G.Adj] :
    (let T := Finset.univ.image (numTrianglesAtVertex G)
     (kDominationNumber G 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋) ↔
    Audit017.γ G + (Audit017.t G+1)/2 ≤ Fintype.card α := by
  dsimp only
  rw [gamma_exact, image_card_exact]
  exact Audit017.original_floor_iff_nat G
#print axioms benchmark_iff_natural
end WOW384bSpec
