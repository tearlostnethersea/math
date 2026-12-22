import RemainingBranches017
import PartIIComplete017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Part II is closed by the strict-majority theorem. Hence every remaining
component failure must have exactly one ear, not zero, two, or many. -/
theorem component_from_unique_alone (G : SimpleGraph V)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (noIso : ∀ x, 0 < d G univ x) (nonempty : Nonempty V)
    (single : ∀ w : V, (∀ y, d G univ y = 2 ↔ y=w) →
      let R := univ.filter (fun x => 3 ≤ d G univ x)
      2*M G = R.card+1 → t G = R.card+1 → Set.InjOn (triangleCount G) R → False) :
    t G + 1 ≤ 2*M G := by
  apply component_from_unique_and_double_blocker G supp noIso nonempty single
  intro J _ m _ _ _ mp jc hd ht inj cap _
  obtain ⟨S,sJ,sR,cs⟩ := Pair.partII_majority G J m mp jc hd ht inj
  have h := cap S sJ sR
  omega

/-- If the number of degree-two vertices differs from one, the strong bound
now needs no unproved mathematical hypotheses. -/
theorem strong_component_nonunique_ears (G : SimpleGraph V)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (noIso : ∀ x, 0 < d G univ x) (nonempty : Nonempty V)
    (noSingle : (univ.filter (fun x => d G univ x = 2)).card ≠ 1) :
    t G + 1 ≤ 2*M G := by
  apply component_from_unique_alone G supp noIso nonempty
  intro w uniq _ _ _ _
  apply noSingle
  have eq : univ.filter (fun x => d G univ x = 2) = {w} := by ext x; simpa using uniq x
  simp [eq]

#print axioms strong_component_nonunique_ears
end Audit017
