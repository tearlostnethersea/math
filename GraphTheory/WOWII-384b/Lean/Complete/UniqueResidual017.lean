import UniqueStop017
import SmallPath017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All of IV.2 (d=0) and IV.3 (j=0) are now discharged. For h≥3 a putative
failure of STRICT component slack must supply a positive-defect extremal partition
with exactly one or two concrete blockers. -/
theorem unique_positive_blocker_or_strict (G : SimpleGraph V) {w a b : V} (hab : a ≠ b)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ u, u ≠ w → 3 ≤ d G univ u) {h : ℕ} (hh : 3 ≤ h)
    (hR : (univ.erase w : Finset V).card = 2*h+1)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u) :
    t G + 1 ≤ 2*M G ∨ ∃ B, PositiveBlockerResidual G w a b h B := by
  obtain ok|other|⟨rfl,B,o,_,_,bm,bal,sat,three⟩ :=
    unique_ear_final_reduction G hab hwa hwb hwonly supp hdeg hh hR inj tri
  · exact Or.inl ok
  · exact Or.inr other
  · exact False.elim (zero_defect_three_small_impossible G hab hwa hwb hwonly supp hdeg o sat bm bal hR inj tri three)

#print axioms unique_positive_blocker_or_strict
end Audit017.Unique
