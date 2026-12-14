import Std

/- Local algebra checks for note 02. No assumption of Schanuel's conjecture. -/
namespace PowerTriples
variable {R : Type} [Lean.Grind.CommRing R]

theorem cross (A B C : R) :
    (1 - A - A*B)*(C + A) - (1 - C - C*A)*(A + B) =
      (C - B)*(1 + A^2) - (A^2 - B*C) := by grind

theorem exceptional (A B : R)
    (h : (A^2 - B)*(1 + A^2) = A^2 - B*A^2) : B = A^4 := by
  grind

theorem factor (T : R) :
    (1 - T^2 - T^3)*(1 - T + T^2) = 1 - T - T^5 := by grind

theorem pair_of_sums (T : R) (h : T^2 + T^3 = 1) :
    T^2 + T^3 = 1 ∧ T + T^5 = 1 := by
  have hz : 1 - T^2 - T^3 = 0 := by grind
  have hf := factor T
  rw [hz] at hf
  exact ⟨h, by grind⟩

-- After substituting r = 2^α and converting powers of two to powers of r.
theorem example_triples (r : R) (h : r^3 = r + 1) :
    1 + r = r^3 ∧ 1 + r^4 = r^5 := by
  constructor
  · grind
  · have h₁ := congrArg (fun v : R => v * r) h
    have h₂ := congrArg (fun v : R => v * r^2) h
    grind

#print axioms cross
#print axioms exceptional
#print axioms pair_of_sums
#print axioms example_triples
end PowerTriples
