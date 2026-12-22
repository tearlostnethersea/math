import TripleDone017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete d=0 conclusion for h≥4 from the actual graph. For h=3 the sole
unexcluded configuration has three eligible vertices inducing a path. -/
theorem zero_defect_eliminate_large (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (hab : a ≠ b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (o : Optimal G {a,b} (univ.erase w) B) (sat : (Pair.edges G B).card + 1 = B.card)
    (bm : B.card = M G) (bal : Bᶜ.card = B.card) {h : ℕ} (hh : 4 ≤ h)
    (hR : (univ.erase w : Finset V).card = 2*h+1)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u) : False := by
  classical
  let Y := (Bᶜ.erase w).filter (fun x => 2 ≤ d G (moveBase B w a b)ᶜ x)
  have cap : Y.card ≤ 3 := zero_defect_eligible_card G hab hwa hwb hwonly hdeg o sat bm inj tri
  by_cases small : Y.card ≤ 2
  · exact zero_defect_few_eligible_impossible G hab hwa hwb hwonly o sat bal (by omega : 3 ≤ h) hR inj tri small
  · exact zero_defect_three_large_impossible G hab hwa hwb hwonly supp hdeg o sat bm bal hh hR inj tri
      (by change Y.card = 3; omega)

/-- The remaining condition is about a concrete extremal partition (with an actual
one- or two-blocker set and positive defect), not a reformulation of the goal. -/
structure PositiveBlockerResidual (G : SimpleGraph V) (w a b : V) (h : ℕ) (B : Finset V) : Prop where
  opt : Optimal G {a,b} (univ.erase w) B
  remB : Removable G B
  remCompl : Removable G Bᶜ
  maxB : B.card = M G
  maxCompl : Bᶜ.card = M G
  positiveDefect : (Pair.edges G B).card < h
  blockerCount : (blockers G {a,b} B).card = 1 ∨ (blockers G {a,b} B).card = 2
  twoWitness : (blockers G {a,b} B).card = 2 →
    ∃ u ∈ blockers G {a,b} B, ∃ v ∈ blockers G {a,b} B,
      u ≠ v ∧ triangleCount G u = 2 ∧ triangleCount G v = 3 ∧ ¬ G.Adj u v
  cover : (special G B w).card ≤ 2*(blockers G {a,b} B).card + (tight G {a,b} B).card

/-- Actual strict component target or concrete IV.4–8 obstruction. Valid already
for h=3, except that the still-independent three-eligible, two-leaf endgame is
returned explicitly. No assumption of the desired strong bound is an input. -/
theorem unique_ear_final_reduction (G : SimpleGraph V) {w a b : V} (hab : a ≠ b)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ u, u ≠ w → 3 ≤ d G univ u) {h : ℕ} (hh : 3 ≤ h)
    (hR : (univ.erase w : Finset V).card = 2*h+1)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u) :
    t G + 1 ≤ 2*M G ∨
    (∃ B, PositiveBlockerResidual G w a b h B) ∨
    (h = 3 ∧ ∃ B, Optimal G {a,b} (univ.erase w) B ∧ Removable G B ∧ Removable G Bᶜ ∧
      B.card = M G ∧ Bᶜ.card = B.card ∧ (Pair.edges G B).card + 1 = B.card ∧
      ((Bᶜ.erase w).filter (fun x => 2 ≤ d G (moveBase B w a b)ᶜ x)).card = 3) := by
  classical
  obtain hi | ⟨B,o,r,rc,bm,cm,cover⟩ :=
      unique_ear_extremal_or_slack G hab hwa hwb hwonly supp hdeg
  · have tc : t G ≤ Fintype.card V := card_image_le
    left; omega
  have bal := cm.trans bm.symm
  have bN : B.card = h+1 := by
    have bc := card_compl_add_card B
    have rr := card_erase_add_one (mem_univ w)
    rw [card_univ] at rr
    omega
  have equp := edges_le_treeCap hab (optimal_free_bounds o).2 B Subset.rfl o.pins
  by_cases defPos : (Pair.edges G B).card < h
  · right; left
    obtain ⟨cap,tw⟩ := blockers_classified G o inj tri
    have nz : (blockers G {a,b} B).card ≠ 0 := by
      intro eq
      exact jzero_positive_defect_impossible G hab hwa hwb hwonly hdeg o r bm bal hh hR
        (card_eq_zero.mp eq) defPos inj tri
    exact ⟨B,o,r,rc,bm,cm,defPos,by omega,tw,cover⟩
  have sat : (Pair.edges G B).card + 1 = B.card := by omega
  by_cases hl : 4 ≤ h
  · exact False.elim (zero_defect_eliminate_large G hab hwa hwb hwonly supp hdeg o sat bm bal hl hR inj tri)
  let Y := (Bᶜ.erase w).filter (fun x => 2 ≤ d G (moveBase B w a b)ᶜ x)
  have cap : Y.card ≤ 3 := zero_defect_eligible_card G hab hwa hwb hwonly hdeg o sat bm inj tri
  have nsmall : ¬ Y.card ≤ 2 := zero_defect_few_eligible_impossible G hab hwa hwb hwonly o sat bal hh hR inj tri
  exact Or.inr (Or.inr ⟨by omega,B,o,r,rc,bm,bal,sat,by change Y.card = 3; omega⟩)

#print axioms zero_defect_eliminate_large
#print axioms unique_ear_final_reduction
end Audit017.Unique
