import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A saturated factorial cutoff below the next square. -/
namespace LandauSaturated

def small (n m : ℕ) := Nat.gcd m (n.factorial ^ 3)

theorem factorialAvoids {p n : ℕ} (hp : Nat.Prime p) (lt : n < p) :
    ¬p ∣ n.factorial := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ]
    exact hp.not_dvd_mul (fun h => (Nat.not_le.mpr lt) (Nat.le_of_dvd (by omega) h))
      (ih (by omega))

theorem largeFactor {n m p d : ℕ} (h : m = d*p) (hd : 0 < d)
    (le : d ≤ n) (hp : Nat.Prime p) (lt : n < p) :
    small n m = d := by
  have ha : ¬p ∣ small n m := by
    intro bad
    exact factorialAvoids hp lt
      (hp.dvd_of_dvd_pow (bad.trans (Nat.gcd_dvd_right _ _)))
  have cop := (hp.coprime_iff_not_dvd.mpr ha).symm
  apply Nat.dvd_antisymm
  · apply cop.dvd_of_dvd_mul_right
    rw [← h]
    exact Nat.gcd_dvd_left _ _
  · apply Nat.dvd_gcd
    · rw [h]; exact dvd_mul_right _ _
    · exact (Nat.dvd_factorial hd le).trans (dvd_pow_self _ (by decide : 3 ≠ 0))

/-- A nontrivial factor of the residual cannot extend the first gcd
while staying below the cutoff. -/
theorem overflow {n m g a b : ℕ} (e : g = Nat.gcd m n.factorial)
    (pos : 0 < g) (h : m = g*(a*b)) (ha : 1 < a) : n < g*a := by
  by_contra! low
  have le : g*a ≤ g := by
    apply Nat.le_of_dvd pos
    rw [e] at h pos low ⊢
    apply Nat.dvd_gcd
    · exact ⟨b, h.trans (mul_assoc _ _ _).symm⟩
    · exact Nat.dvd_factorial (Nat.mul_pos pos (by omega)) low
  exact (not_lt_of_ge le) (by simpa using Nat.mul_lt_mul_of_pos_left ha pos)

/-- If the first residual is composite, its two factors both fit into
the factorial. The third copy holds the initial gcd. -/
theorem compositeResidual {n m g a b : ℕ} (e : g = Nat.gcd m n.factorial)
    (pos : 0 < g) (h : m = g*(a*b)) (ha : 1 < a) (hb : 1 < b)
    (cap : m < (n+1)^2) : small n m = m := by
  have cut {x y : ℕ} (eq : m = g*(x*y)) (hx : 1 < x) : y ≤ n := by
    have high := overflow e pos eq hx
    by_contra! hy
    have bd := Nat.mul_le_mul (show n+1 ≤ g*x from high) (show n+1 ≤ y from hy)
    rw [mul_assoc, ← eq, ← pow_two] at bd
    exact (not_le.mpr cap) bd
  have ea : a ≤ n := cut (by rw [mul_comm b a]; exact h) hb
  have eb : b ≤ n := cut h ha
  have dg : g ∣ n.factorial := by rw [e]; exact Nat.gcd_dvd_right _ _
  have div : m ∣ n.factorial^3 := by
    rw [h, show n.factorial^3 = n.factorial*(n.factorial*n.factorial) by ring]
    exact Nat.mul_dvd_mul dg (Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) ea)
      (Nat.dvd_factorial (by omega) eb))
  exact Nat.gcd_eq_left div

theorem cutoff {n m : ℕ} (hm : 0 < m) (cap : m < (n+1)^2) :
    small n m = m ∨ ∃ p, Nat.Prime p ∧ n < p ∧ m = small n m * p := by
  let g := Nat.gcd m n.factorial
  have pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  obtain ⟨r, he⟩ : g ∣ m := Nat.gcd_dvd_left _ _
  have dg : g ∣ n.factorial := Nat.gcd_dvd_right _ _
  by_cases le : r ≤ n
  · have hr : 0 < r := Nat.pos_of_ne_zero (by intro eq; rw [eq, mul_zero] at he; omega)
    have div : m ∣ n.factorial ^ 3 := by
      rw [he, pow_succ, pow_two, mul_assoc]
      exact Nat.mul_dvd_mul dg (dvd_mul_of_dvd_left (Nat.dvd_factorial hr le) _)
    exact Or.inl (Nat.gcd_eq_left div)
  have hn : 0 < n := by by_contra! h; rw [show n = 0 by omega] at cap; simp at cap; omega
  by_cases hp : Nat.Prime r
  · right
    have fit : g ≤ n := by
      by_contra! high
      have bad := Nat.mul_le_mul (show n+1 ≤ g from high) (show n+1 ≤ r by omega)
      rw [← he, ← pow_two] at bad
      exact (not_le.mpr cap) bad
    exact ⟨r, hp, by omega, by rw [largeFactor he pos fit hp (by omega)]; exact he⟩
  obtain ⟨a,b,ha,hb,eq⟩ := (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ r by omega)).mp hp
  have aa : 1 < a := by
    by_contra! h
    rcases (show a = 0 ∨ a = 1 by omega) with h0 | h1
    · simp [h0] at eq; omega
    · simp [h1] at eq; omega
  have bb : 1 < b := by
    by_contra! h
    rcases (show b = 0 ∨ b = 1 by omega) with h0 | h1
    · simp [h0] at eq; omega
    · simp [h1] at eq; omega
  exact Or.inl (compositeResidual (g := g) rfl pos (by rw [eq]; exact he) aa bb cap)

theorem fixedRow {n : ℕ} (hn : 1 ≤ n) :
    small n (n^2+1) = 1 ↔ Nat.Prime (n^2+1) := by
  have h : n < n^2+1 := by nlinarith
  constructor
  · intro one
    rcases cutoff (by omega : 0 < n^2+1) (show n^2+1 < (n+1)^2 by nlinarith) with e | ⟨p,hp,_,e⟩
    · omega
    · rw [one,one_mul] at e
      rw [e]; exact hp
  · intro hp
    exact largeFactor (by simp : n^2+1 = 1*(n^2+1)) (by decide) hn hp h

#print axioms factorialAvoids
#print axioms largeFactor
#print axioms overflow
#print axioms compositeResidual
#print axioms cutoff
#print axioms fixedRow
end LandauSaturated
