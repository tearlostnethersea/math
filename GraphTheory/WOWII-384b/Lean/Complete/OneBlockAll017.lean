import MateSwap017
import EightyTwoLast017
import H3Unique017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- No one-blocker positive residual occurs, for any h≥3. -/
theorem positive_one_blocker_impossible (G : SimpleGraph V) {B : Finset V} {w a b : V} {h : ℕ}
    (R : PositiveBlockerResidual G w a b h B) (jc : (blockers G {a,b} B).card=1)
    (ab : a≠b) (wa : G.Adj w a) (wb : G.Adj w b)
    (only : ∀ u, G.Adj w u → u=a ∨ u=b)
    (supp : ∀ u v, G.Adj u v → ∃ z,G.Adj u z ∧ G.Adj v z)
    (deg : ∀ y, y≠w → 3 ≤ d G univ y)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u∈(univ.erase w : Finset V),2≤triangleCount G u)
    (hR : (univ.erase w : Finset V).card=2*h+1) (hh : 3≤h) : False := by
  classical
  by_cases h3 : h=3
  · subst h
    exact h3_positive_residual_impossible G ab wa wb only supp deg hR inj tri R
  obtain ⟨h4,hB,hA,f,p,x,y,bk,fN,fA,xy,pC,_,three,_,sub,cl,pa,f3,_⟩ :=
    iv82_only_last_mate G R jc ab wa wb only supp deg inj tri hR (by omega)
  subst h
  have wp (i : V) : G.Adj w i ↔ i∈({a,b}:Finset V) := by
    simp only [mem_insert,mem_singleton]
    exact ⟨only i,fun e => e.elim (fun e => e ▸ wa) (fun e => e ▸ wb)⟩
  exact mate_terminal_swap G R bk deg ab wp supp (mem_sdiff.mp pC).2 fN fA xy hB hA three sub cl pa f3 inj tri
#print axioms positive_one_blocker_impossible
end Audit017.Unique
