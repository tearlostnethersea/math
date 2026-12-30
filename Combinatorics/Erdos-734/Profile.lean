import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The exact dual of the nonnegative block-weight test for a finite size list.
The existence of the threshold and the asymptotic estimates are proved on paper. -/
namespace BlockProfile
open Finset

variable {ι : Type*} (s : Finset ι) (k : ι → ℝ)

def score (z : ι → ℝ) := ∑ i ∈ s, k i * z i

def energy (z : ι → ℝ) :=
  (∑ i ∈ s, z i)^2 + ∑ i ∈ s, (k i - 1) * z i ^ 2

def valid (v : ℝ) := ∀ z : ι → ℝ, (∀ i ∈ s, 0 ≤ z i) →
  (score s k z)^2 ≤ v * energy s k z

theorem nonneg (hk : ∀ i ∈ s, 1 ≤ k i) (z : ι → ℝ) :
    0 ≤ energy s k z := by
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun i hi =>
    mul_nonneg (sub_nonneg.mpr (hk i hi)) (sq_nonneg _))

theorem expand (z w : ι → ℝ) (a b : ℝ) :
    energy s k (fun i => a*z i - b*w i) =
    a^2 * energy s k z - 2*a*b * ((∑ i ∈ s, z i) * (∑ i ∈ s, w i) +
      ∑ i ∈ s, (k i-1)*z i*w i) + b^2 * energy s k w := by
  unfold energy
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  have e : (∑ i ∈ s, (k i-1)*(a*z i-b*w i)^2) =
      a^2 * (∑ i ∈ s, (k i-1)*z i^2) -
      2*a*b * (∑ i ∈ s, (k i-1)*z i*w i) +
      b^2 * (∑ i ∈ s, (k i-1)*w i^2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [e]
  ring

/-- No division is needed even when one energy is zero. -/
theorem bilinear (hk : ∀ i ∈ s, 1 ≤ k i) (z w : ι → ℝ) :
    ((∑ i ∈ s, z i) * (∑ i ∈ s, w i) + ∑ i ∈ s, (k i-1)*z i*w i)^2 ≤
      energy s k z * energy s k w := by
  let c := (∑ i ∈ s, z i) * (∑ i ∈ s, w i) + ∑ i ∈ s, (k i-1)*z i*w i
  have h (a b : ℝ) : 0 ≤ a^2 * energy s k z - 2*a*b*c + b^2 * energy s k w := by
    unfold c
    rw [← expand]
    exact nonneg s k hk _
  change c^2 ≤ _
  by_cases hp : energy s k w = 0
  · have hh := h c (energy s k z + 1)
    rw [hp] at hh ⊢
    nlinarith [mul_nonneg (sq_nonneg c) (nonneg s k hk z)]
  · have hh := h (energy s k w) c
    have hpos := lt_of_le_of_ne (nonneg s k hk w) (Ne.symm hp)
    apply le_of_mul_le_mul_left _ hpos
    nlinarith only [hh]

/-- The threshold weights majorize the score of every nonnegative test. -/
theorem certificate (hk : ∀ i ∈ s, 1 ≤ k i) (w : ι → ℝ)
    (cap : ∀ i ∈ s, k i ≤ (∑ j ∈ s, w j) + (k i - 1)*w i)
    {v : ℝ} (budget : energy s k w ≤ v) : valid s k v := by
  intro z hz
  have h0 : 0 ≤ score s k z := sum_nonneg fun i hi =>
    mul_nonneg (by linarith [hk i hi]) (hz i hi)
  have h1 : score s k z ≤ (∑ i ∈ s, z i) * (∑ i ∈ s, w i) +
      ∑ i ∈ s, (k i-1)*z i*w i := by
    unfold score
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    nlinarith only [mul_le_mul_of_nonneg_right (cap i hi) (hz i hi)]
  calc
    _ ≤ _ := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := bilinear s k hk z w
    _ ≤ _ := by rw [mul_comm v]; exact mul_le_mul_of_nonneg_left budget (nonneg s k hk z)

/-- Complementary slackness makes the one test necessary as well. -/
theorem exactTest (hk : ∀ i ∈ s, 1 ≤ k i) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (cap : ∀ i ∈ s, k i ≤ (∑ j ∈ s, w j) + (k i - 1)*w i)
    (sat : ∀ i ∈ s, k i*w i = ((∑ j ∈ s, w j) + (k i - 1)*w i)*w i)
    {v : ℝ} (hv : 0 ≤ v) : valid s k v ↔ energy s k w ≤ v := by
  refine ⟨fun h => ?_, certificate s k hk w cap⟩
  have eq : score s k w = energy s k w := by
    unfold score energy
    rw [pow_two, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [sat i hi]
    ring
  have hh := h w hw
  rw [eq] at hh
  by_contra! bad
  nlinarith only [hh, mul_lt_mul_of_pos_right bad (lt_of_le_of_lt hv bad)]

#print axioms nonneg
#print axioms expand
#print axioms bilinear
#print axioms certificate
#print axioms exactTest
end BlockProfile
