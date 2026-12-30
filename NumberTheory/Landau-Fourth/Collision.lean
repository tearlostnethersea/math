import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local collision detector for the fixed polynomial n²+1.
Products below are formal identities, never evaluated over a search range. -/
namespace LandauCollision
open Finset
def line (n : ℕ) := n^2 + 1
def prior (n H : ℕ) := ∏ j ∈ range H, line (n - 2*(j+1))
def common (n H : ℕ) := Nat.gcd (line n) (prior n H)

theorem cross {n j : ℕ} (h : 2*j ≤ n) :
    line (n-2*j) + 4*j*(n-j) = line n := by
  unfold line
  have e : n-j = (n-2*j)+j := by omega
  have f : n = n-2*j+2*j := by omega
  rw [e]
  conv => rhs; rw [f]
  ring

theorem witnessed {n H d : ℕ} (size : 2*H ≤ n) (hd : d ∣ line n)
    (pos : 0 < d) (le : d ≤ H) : d ∣ common n H := by
  have h : d ∣ line (n-2*d) := by
    have e : d ∣ 4*d*(n-d) := dvd_mul_of_dvd_left (dvd_mul_left d 4) _
    exact (Nat.dvd_add_iff_left e).mpr (by rw [cross (by omega)]; exact hd)
  apply Nat.dvd_gcd hd
  unfold prior
  have mem : d-1 ∈ range H := mem_range.mpr (by omega)
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun j => line (n-2*(j+1))) mem)
  simpa [Nat.sub_add_cancel pos] using h

theorem primeRow {n H : ℕ} (size : 2*H ≤ n) (hp : (line n).Prime) :
    common n H = 1 := by
  have avoid : ¬line n ∣ prior n H := by
    suffices key : ∀ s : Finset ℕ, s ⊆ range H →
        ¬ line n ∣ ∏ j ∈ s, line (n - 2*(j+1)) from key _ (Subset.refl _)
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hp.ne_one]
    | @insert j s hj ih =>
      intro sub h
      rw [prod_insert hj] at h
      rcases hp.dvd_mul.mp h with bad | rest
      · have lt : j < H := mem_range.mp (sub (mem_insert_self _ _))
        have hsmall : n-2*(j+1) < n := by omega
        have bd := Nat.le_of_dvd (show 0 < line (n-2*(j+1)) by unfold line; omega) bad
        unfold line at bd
        nlinarith
      · exact ih ((subset_insert _ _).trans sub) rest
  rcases (Nat.prime_def.mp hp).2 _ (Nat.gcd_dvd_left (line n) (prior n H)) with h | h
  · exact h
  · exact False.elim (avoid (h ▸ Nat.gcd_dvd_right (line n) (prior n H)))

theorem factorsAbove {n H : ℕ} (size : 2*H ≤ n) (none : common n H = 1)
    {d : ℕ} (hd : d ∣ line n) (big : 1 < d) : H < d := by
  by_contra! h
  have h' := witnessed size hd (by omega) h
  rw [none,Nat.dvd_one] at h'
  omega

theorem onlyTwo {n H : ℕ} (size : 2*H ≤ n) (cube : line n ≤ H^3)
    (none : common n H = 1) (np : ¬(line n).Prime) (hn : 1 < line n) :
    ∃ p q, p.Prime ∧ q.Prime ∧ H < p ∧ H < q ∧ p*q = line n := by
  have split {m : ℕ} (hm : 1 < m) (h : ¬m.Prime) :
      ∃ a b, 1 < a ∧ 1 < b ∧ a*b=m := by
    obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq hm).mp h
    have l : 1 < a := by
      by_contra hn'
      have t : a = 0 ∨ a = 1 := by omega
      rcases t with rfl | rfl <;> simp at e <;> omega
    have r : 1 < b := by
      by_contra hn'
      have t : b = 0 ∨ b = 1 := by omega
      rcases t with rfl | rfl <;> simp at e <;> omega
    exact ⟨a,b,l,r,e⟩
  have primeLeft (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (he : a*b = line n) : a.Prime := by
    by_contra h
    obtain ⟨u,v,hu,hv,eq⟩ := split ha h
    rw [← eq] at he
    have du : u ∣ line n := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have dv : v ∣ line n := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have db : b ∣ line n := by rw [← he]; exact dvd_mul_left _ _
    have small := Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (factorsAbove size none du hu) (factorsAbove size none dv hv))
      (factorsAbove size none db hb)
    rw [he,← pow_two,← pow_succ] at small
    exact Nat.not_lt.mpr cube small
  obtain ⟨p,q,hp,hq,e⟩ := split hn np
  exact ⟨p,q,primeLeft p q hp hq e,primeLeft q p hq hp ((Nat.mul_comm _ _).trans e),
    factorsAbove size none (by rw [← e]; exact dvd_mul_right _ _) hp,
    factorsAbove size none (by rw [← e]; exact dvd_mul_left _ _) hq,e⟩

#print axioms cross
#print axioms witnessed
#print axioms primeRow
#print axioms factorsAbove
#print axioms onlyTwo
end LandauCollision
