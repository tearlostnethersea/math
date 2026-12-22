import EightyTwoCases017
import OneBlockEightReduce017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One-blocker positive residual on at least four A vertices forces the
specific terminal graph of IV.8.2 (line 281). Every other possible
attainment of the high count has already been ruled out. -/
theorem iv82_only_last_mate (G : SimpleGraph V) {B : Finset V} {w a b : V} {h : ℕ}
    (R : PositiveBlockerResidual G w a b h B) (jc : (blockers G {a,b} B).card=1)
    (ab : a ≠ b) (wa : G.Adj w a) (wb : G.Adj w b)
    (only : ∀ u, G.Adj w u → u=a ∨ u=b)
    (supp : ∀ u v, G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (deg : ∀ y, y≠w → 3 ≤ d G univ y)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (hR : (univ.erase w : Finset V).card=2*h+1) (hh : 4≤h) :
    h=4 ∧ B.card=5 ∧ (Bᶜ.erase w).card=4 ∧
    ∃ f p u v, blockers G {a,b} B={f} ∧ B.filter (G.Adj f)={p} ∧
      (Bᶜ.erase w).filter (G.Adj f)={u,v} ∧ u≠v ∧ p∈B\{a,b} ∧
      (edges G (Bᶜ.erase w)).card=4 ∧ (special G B w).card=3 ∧ (tight G {a,b} B).card=1 ∧
      ({u,v}:Finset V) ⊆ special G B w ∧ G.IsClique (special G B w) ∧
      (∀ i∈Bᶜ.erase w,G.Adj p i) ∧ triangleCount G f=3 ∧
      (∀ c∈B,c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
         ∀ i∈Bᶜ.erase w,G.Adj f i → G.Adj c i → OneExceptional G B w a b f c) := by
  classical
  obtain ⟨f,p,u,v,bk,nB,nA,uv,s3,few,eh,restrict,z,need,alt⟩ :=
    one_block_eight_reduce G R jc ab wa wb only supp deg inj tri hR hh
  have wp (i : V) : G.Adj w i ↔ i∈({a,b}:Finset V) := by
    simp only [mem_insert,mem_singleton]
    exact ⟨only i,fun iE => iE.elim (fun e => e ▸ wa) (fun e => e ▸ wb)⟩
  have edgeAB : G.Adj a b := by
    obtain ⟨y,wy,ay⟩ := supp w a wa
    rcases only y wy with rfl|rfl
    · exact False.elim (ay.ne rfl)
    · exact ay
  have pm : p∈B.filter (G.Adj f) := by simp [nB]
  have bBal := R.maxCompl.trans R.maxB.symm
  have allN := card_compl_add_card B
  have rr := card_erase_add_one (mem_univ w)
  rw [card_univ] at rr
  have wB : w∉B := fun e => notMem_erase w _ (R.opt.domain e)
  have aa := card_erase_add_one (mem_compl.mpr wB)
  have bN : B.card=h+1 := by omega
  have aN : (Bᶜ.erase w).card=h := by omega
  rcases alt with ⟨zA,zOrd⟩|⟨rfl,pC⟩
  · exact False.elim (iv82_ordinary_impossible G edgeAB R bk bN hh deg wp
      (mem_filter.mp pm).1 (mem_filter.mp pm).2 restrict inj tri zA zOrd need)
  · obtain ⟨h4,ee,ss,tt,us,cl,see,fc⟩ :=
      iv82_mate_threshold G R bk hh aN wp (mem_sdiff.mp pC).2 nB nA uv s3 few eh need
    exact ⟨h4,by omega,by omega,f,_,u,v,bk,nB,nA,uv,pC,ee,ss,tt,us,cl,see,fc,restrict⟩
#print axioms iv82_only_last_mate
end Audit017.Unique
