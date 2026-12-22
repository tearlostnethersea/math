import Wall.Results
import Mathlib.Combinatorics.SimpleGraph.Clique

/- Run from the adjacent Lean project with
   lake env lean ../WOWII-302/Exact302.lean
   Only the 22-vertex graph is used here. -/
namespace Review302
open Wall Wall.C302 SimpleGraph Finset
open scoped Classical

variable {W : Type} [Fintype W]

-- Independent subsets of the open neighborhood in H.
def admissible (H : SimpleGraph W) (v : W) (S : Finset W) : Prop :=
  (↑S : Set W) ⊆ H.neighborSet v ∧ H.IsIndepSet (↑S : Set W)

noncomputable def lambdaAt (H : SimpleGraph W) (v : W) : ℕ :=
  (univ.powerset.filter (admissible H v)).sup card

noncomputable def freqMax (H : SimpleGraph W) : ℕ :=
  (univ.filter fun v => lambdaAt H v = univ.sup (lambdaAt H)).card

def conjecture302 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (hc : H.Connected),
    2 < Fintype.card W →
    gammaT H ≤ univ.inf' (Finset.univ_nonempty_iff.mpr hc.nonempty) (evens H) + freqMax Hᶜ

omit [Fintype W] in
theorem translate (H : SimpleGraph W) (v : W) :
    admissible Hᶜ v = LocalSet H v := by
  funext S
  apply propext
  constructor
  · rintro ⟨hs, hi⟩
    constructor
    · intro w hw
      obtain ⟨hne, hn⟩ := (H.compl_adj v w).mp (hs hw)
      exact ⟨hne.symm, hn⟩
    · intro w hw u hu hne
      by_contra hn
      exact hi hw hu hne ((H.compl_adj w u).mpr ⟨hne,hn⟩)
  · rintro ⟨hs, hc⟩
    constructor
    · intro w hw
      exact (H.compl_adj v w).mpr ⟨(hs w hw).1.symm, (hs w hw).2⟩
    · intro w hw u hu hne hadj
      exact ((H.compl_adj w u).mp hadj).2 (hc w hw u hu hne)

theorem lambda_eq (H : SimpleGraph W) : lambdaAt Hᶜ = localAlpha H := by
  funext v
  unfold lambdaAt localAlpha
  simp only [translate]

theorem count_eq (H : SimpleGraph W) : freqMax Hᶜ = multiplicity H := by
  unfold freqMax multiplicity
  rw [lambda_eq]

theorem maximumNine : univ.sup (lambdaAt Gᶜ) = 9 := by
  rw [lambda_eq]
  have h9 : core.card = 9 := by decide
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    unfold localAlpha
    apply Finset.sup_le
    intro S hS
    have h := (mem_filter.mp hS).2
    by_cases hs : S ⊆ core
    · exact (card_le_card hs).trans h9.le
    obtain ⟨u,hu,hout⟩ := Finset.not_subset.mp hs
    have inc : S ⊆ univ.filter (fun w => u = w ∨ G.Adj u w) := by
      intro w hw
      exact mem_filter.mpr ⟨mem_univ _, or_iff_not_imp_left.mpr (h.2 u hu w hw)⟩
    exact (card_le_card inc).trans ((small u hout).le.trans h9.le)
  · have hm : core ∈ univ.powerset.filter (LocalSet G 9) :=
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),core_local⟩
    exact h9.ge.trans ((le_sup (f := card) hm).trans
      (le_sup (f := localAlpha G) (mem_univ 9)))

theorem edgeCount : G.edgeFinset.card = 60 := by
  have h : ∑ v, G.degree v = 120 := by
    simp only [degree, neighborFinset_eq_filter]
    decide +kernel
  rw [G.sum_degrees_eq_twice_card_edges] at h
  omega

theorem witness : G.Connected ∧ Fintype.card V = 22 ∧ G.edgeFinset.card = 60 ∧ gammaT G = 8 ∧
    univ.inf' univ_nonempty (evens G) = 6 ∧ univ.sup (lambdaAt Gᶜ) = 9 ∧
    freqMax Gᶜ = 1 :=
  ⟨conn, by decide, edgeCount, exact_total, exact_even, maximumNine, (count_eq G).trans mult_one⟩

theorem refute302 : ¬ conjecture302 := by
  intro h
  have bad := h V G conn (by decide)
  rw [exact_total, exact_even, count_eq, mult_one] at bad
  exact (by decide : ¬ (8 ≤ 6 + 1)) bad

#print conjecture302
#print Wall.Total
#print Wall.gammaT
#print Wall.C302.evens
#print admissible
#print lambdaAt
#print freqMax
#check witness
#check refute302
#print axioms witness
#print axioms refute302
end Review302
