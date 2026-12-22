import UniqueRemainder017
import OneBlockAll017
import TwoBlockerClosure017

namespace Audit017
open Finset
open scoped Classical
universe u

/-- WoW II 384b. For every finite simple connected graph on at least
three vertices, its 2-domination number is at most
floor(n - t/2), where t is the number of distinct triangle counts,
including zero if present. The displayed Nat inequality uses
ceil(t/2) = (t+1)/2. No graph enumeration is used. -/
theorem wow384b {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hConnected : G.Connected) (hOrder : 2 < Fintype.card V) :
    γ G + (t G + 1) / 2 ≤ Fintype.card V := by
  apply original_from_positive_blockers G hConnected hOrder
  intro W _ _ H _ he w a b h B _ hab wa wb only deg hR hh inj tri R
  have support : ∀ i j, H.Adj i j → ∃ z, H.Adj i z ∧ H.Adj j z := fun _ _ ha => he ha
  rcases R.blockerCount with jc | jc
  · exact Unique.positive_one_blocker_impossible H R jc hab wa wb only support deg inj tri hR hh
  · exact Unique.two_blocker_residual_impossible H hab wa wb only support deg R hR inj tri jc

/-- A direct form of the same bound written with natural subtraction. -/
theorem wow384b_nat_sub {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hConnected : G.Connected) (hOrder : 2 < Fintype.card V) :
    γ G ≤ Fintype.card V - (t G + 1) / 2 := by
  have := wow384b G hConnected hOrder
  omega

#print axioms wow384b
#print axioms wow384b_nat_sub
end Audit017
