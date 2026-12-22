import EarLastMate017
import WHClose017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- IV.5.2: the disjoint-neighbor two-blocker residual cannot occur.
All counterexample geometry is extracted from the actual extremal
partition. No extra case classifications or counting caps are assumed. -/
theorem ear_disjoint_impossible (G : SimpleGraph V) {B U W : Finset V}
    {w l r b p f q : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W) (lr : l≠r)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ k ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G k)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (R : (univ.erase w : Finset V).card=2*h+1) (dis : Disjoint U W) : False := by
  classical
  obtain ⟨h4,x,y,u,z,_,_,_,xzN,_,Upair,Wpair,Aeq,_,_,_,_,see,xNB,yNB,uz,uy,xz,e3⟩ :=
    ear_disjoint_path G D lr inj lo wl wr wo supp R dis
  subst h
  obtain ⟨qC,pP,B5⟩ := ear_terminal_mate_layout G D inj lo wo dis Aeq Upair Wpair uy xzN see e3
  exact terminal_q_case_impossible G D wo inj lo rfl lr wl wr qC pP B5 Aeq Upair Wpair dis xz uz uy xNB yNB see
#print axioms ear_disjoint_impossible
end Audit017.Unique
