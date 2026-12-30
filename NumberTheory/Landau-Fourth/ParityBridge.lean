import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Algebraic checks for the continuous three-factor obstruction.
The analytic sieve, integrals and measure disintegration are separate paper proofs. -/
namespace ParityBridge

/-- Clearing denominators in the critical ratio test. -/
def signTest (a b : ℕ) :=
  (a^2+b^2)^5 > b^2 * a^3 * (a+b)^5

theorem bracket :
    signTest 35454309 27045691 ∧
    (17727^2 + 13523^2 : ℕ)^5 < 13523^2 * 17727^3 * (17727+13523)^5 := by
  norm_num [signTest]

theorem ratioWindow (b k : ℝ)
    (b0 : 54091382 / 100000000 ≤ b) (b1 : b ≤ 54092/100000)
    (k0 : 7901/10000 ≤ k) (k1 : k ≤ 7902/10000) :
    0 < k - 2/3 ∧ k - 2/3 < 2/3 - b ∧
    2/3 - b < (1 + 1/50)*(k - 2/3) := by
  constructor
  · linarith
  constructor <;> linarith

/-- The truncation covers every triple of log sizes with sum two. -/
theorem cover (a b c k : ℝ) (he : a+b+c = 2) :
    3*k - 2 ≤ max (k-a) 0 + max (k-b) 0 + max (k-c) 0 := by
  linarith [le_max_left (k-a) (0:ℝ), le_max_left (k-b) (0:ℝ),
    le_max_left (k-c) (0:ℝ)]

/-- A conditional finite weighted version of the marginal argument. -/
theorem dual {ι : Type*} (s : Finset ι) (mass x y z : ι → ℝ) (w : ℝ → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ mass i)
    (cost : ∀ i ∈ s, 1 ≤ w (x i) + w (y i) + w (z i)) :
    (∑ i ∈ s, mass i) ≤ ∑ i ∈ s, mass i * (w (x i) + w (y i) + w (z i)) := by
  exact Finset.sum_le_sum fun i hi => le_mul_of_one_le_right (hp i hi) (cost i hi)

/-- Bounds on x times the logarithm are supplied by three tangent lines. -/
theorem densityPositive (x u v h : ℝ) (hx : 0 < x)
    (inner : x ≤ 1/2 → 66/100 - 70/100*x - 22/10*h ≤ u)
    (outer : 1/2 ≤ x → 875/1000*x - 44/100*(1-x) ≤ u)
    (tan1 : h ≤ 2*x + 3/100) (tan2 : h ≤ 12/10*x + 6/100)
    (tan3 : h ≤ 1/4 - 3/10*x)
    (v0 : |v| ≤ 42/100)
    (v1 : 3/100 ≤ x → |v| ≤ 16/100)
    (v2 : 6/100 ≤ x → |v| ≤ 7/100) :
    0 < u + v ∧ 0 < u - v := by
  have huv : |v| < u := by
    rcases le_total x (3/100) with h1 | h1
    · linarith [inner (by linarith)]
    rcases le_total x (6/100) with h2 | h2
    · linarith [inner (by linarith), v1 h1]
    rcases le_total x (1/2) with h3 | h3
    · linarith [inner h3, v2 h2]
    · linarith [outer h3, v2 h2]
  obtain ⟨a,b⟩ := abs_lt.mp huv
  constructor <;> linarith

/-- Beyond the first moment: t is the log fraction of the small part. -/
def score (t : ℝ) := (1-t)*(1-4*t)

/-- If one log-size exceeds half, all other log-sizes are counted.
Otherwise the entire mass is counted. This version allows multiplicities. -/
noncomputable def short (a : ℝ) := if a ≤ 1/2 then a else 0

theorem short_mass (l : List ℝ) (lo : ∀ a ∈ l, 1/4 < a)
    (hs : l.sum = 1) (hl : 2 ≤ l.length) :
    1/4 ≤ (l.map short).sum ∧ (l.map short).sum ≤ 1/2 ∨ (l.map short).sum = 1 := by
  by_cases large : ∃ a ∈ l, 1/2 < a
  · obtain ⟨a,ha,ha'⟩ := large
    obtain ⟨l₁,l₂,rfl⟩ := List.append_of_mem ha
    let rest := l₁ ++ l₂
    have sr : rest.sum + a = 1 := by
      simp only [List.sum_append,List.sum_cons] at hs
      unfold rest
      rw [List.sum_append]
      linarith
    have lr : ∀ b ∈ rest, 1/4 < b := by
      intro b hb
      apply lo
      simp only [rest,List.mem_append] at hb
      simp only [List.mem_append,List.mem_cons]
      exact hb.imp_right Or.inr
    have nn : ∀ b ∈ rest, 0 ≤ b := fun b h => by linarith [lr b h]
    have le : ∀ b ∈ rest, b ≤ rest.sum := by
      intro b hb
      exact List.single_le_sum nn b hb
    have sm : rest.map short = rest := by
      refine Eq.trans ?_ (List.map_id rest)
      apply List.map_congr_left
      intro b hb
      exact ite_eq_left (by linarith [le b hb] : b ≤ 1/2)
    have has : rest ≠ [] := by
      intro h
      have h' := congrArg List.length h
      simp only [rest,List.length_append,List.length_nil] at h'
      simp only [List.length_append,List.length_cons] at hl
      omega
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil rest has
    have e : ((l₁ ++ a :: l₂).map short).sum = rest.sum := by
      calc
        _ = (rest.map short).sum := by
          simp only [rest,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
          rw [show short a = 0 from ite_eq_right (not_le.mpr ha'), zero_add]
        _ = _ := by rw [sm]
    rw [e]
    exact Or.inl ⟨le_trans (lr b hb).le (le b hb), by linarith⟩
  · push Not at large
    have e : l.map short = l :=
      (List.map_congr_left (g := id) (fun b hb => ite_eq_left (large b hb))).trans (List.map_id _)
    exact Or.inr (by rw [e, hs])

theorem gap (t : ℝ) (ht : 1/4 ≤ t ∧ t ≤ 1/2 ∨ t = 1) :
    -(1/2) ≤ score t ∧ score t ≤ 0 := by
  unfold score
  rcases ht with ⟨hl,hu⟩ | h
  · constructor
    · nlinarith [mul_nonneg (show 0 ≤ 1/2 - t by linarith)
        (show 0 ≤ 3 - 4*t by linarith)]
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · subst t
    norm_num

theorem moment_lower {ι : Type*} (s : Finset ι) (t : ι → ℝ) (P : ι → Prop)
    [DecidablePred P] (hp : ∀ i ∈ s, P i → t i = 0)
    (hc : ∀ i ∈ s, ¬ P i → 1/4 ≤ t i ∧ t i ≤ 1/2 ∨ t i = 1) :
    (s.card : ℝ) - 5 * (∑ i ∈ s, t i) + 4 * (∑ i ∈ s, t i ^ 2) ≤
      ((s.filter P).card : ℝ) := by
  have a : ∑ i ∈ s, score (t i) ≤ ∑ i ∈ s, if P i then (1:ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : P i
    · simp [h, hp i hi h, score]
    · simpa [h] using (gap _ (hc i hi h)).2
  have iden (v : ℝ) : score v = 1 - 5*v + 4*v^2 := by unfold score; ring
  simp only [iden, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at a
  exact a

#print axioms bracket
#print axioms ratioWindow
#print axioms cover
#print axioms dual
#print axioms densityPositive
#print axioms short_mass
#print axioms gap
#print axioms moment_lower
end ParityBridge
