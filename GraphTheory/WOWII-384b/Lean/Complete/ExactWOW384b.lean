import FloorBridge017
import WOW384b

namespace WOW384bSpec
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The published benchmark's floor statement, using its mirrored
2-domination and triangle-count definitions. -/
theorem conjecture384b (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (kDominationNumber G 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ :=
  (benchmark_iff_natural G).2 (Audit017.wow384b G h hn)

#print axioms conjecture384b
end WOW384bSpec
