import OutsideOne017
import TightFour017
import TripleDone017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Extremal noncentral mate: the third special vertex pins a tight center
with exactly two triangles and no neighbors among the blocker's endpoints. -/
theorem mate_terminal_tight (G : SimpleGraph V) {B : Finset V} {w a b f p x y : V}
    (res : PositiveBlockerResidual G w a b 4 B) (block : blockers G {a,b} B={f})
    (deg : ∀ k, k≠w → 3 ≤ d G univ k) (ab : a≠b)
    (wp : ∀ k, G.Adj w k ↔ k ∈ ({a,b}:Finset V))
    (pP : p∉({a,b}:Finset V)) (fN : B.filter (G.Adj f)={p})
    (fA : (Bᶜ.erase w).filter (G.Adj f)={x,y}) (hB : B.card=5)
    (three : (special G B w).card=3) (f3 : triangleCount G f=3)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ k∈(univ.erase w : Finset V),2≤triangleCount G k) :
    ∃ t∈({a,b}:Finset V), ∃z∈Bᶜ.erase w, G.Adj t z ∧ z≠x ∧ z≠y ∧
        (∀ k∈Bᶜ.erase w, G.Adj t k → k=z) ∧ triangleCount G t=2 := by
  classical
  let P : Finset V := {a,b}
  let A := Bᶜ.erase w
  let X := special G B w
  have nsub : ¬ X ⊆ ({x,y}:Finset V) := by
    intro e; have le := card_le_card e; have bd := card_insert_le x ({y}:Finset V)
    change X.card=3 at three
    simp only [card_singleton] at bd
    omega
  obtain ⟨z,zs,zu⟩ := not_subset.mp nsub
  have zx : z≠x := fun eq => zu (by simp [eq])
  have zy : z≠y := fun eq => zu (by simp [eq])
  obtain ⟨za,zd⟩ := mem_filter.mp zs
  have zc := (mem_erase.mp za).2
  have nf : ¬G.Adj f z := fun e => zu (fA ▸ mem_filter.mpr ⟨za,e⟩)
  have free := (optimal_free_bounds res.opt).2
  have wn : w∉B := fun e => notMem_erase _ _ (res.opt.domain e)
  have jf : f∈blockers G P B := by simp [P,block]
  obtain ⟨fB,fP,fd,_⟩ := mem_blockers.mp jf
  have ⟨pB,fp⟩ := mem_filter.mp (show p∈B.filter (G.Adj f) by simp [fN])
  obtain ⟨t,tz,tj|⟨tp,td⟩⟩ := special_cover G res.remB res.maxB (mem_compl.mp zc)
    (zd.trans (d_mono G (erase_subset w Bᶜ) z)) free
    (fun k kb _ => deg k (mem_erase.mp (res.opt.domain kb)).1)
  · rw [block] at tj; exact False.elim (nf (mem_singleton.mp tj ▸ tz))
  have tB := res.opt.pins tp
  have wt := (wp t).2 tp
  have tf : t≠f := fun e => fP (e ▸ tp)
  have tnp : t≠p := fun e => pP (e ▸ tp)
  have only : ∀ k∈A, G.Adj t k → k=z := by
    intro k ka tk
    exact (tight_two_exhaust G td.le (mem_compl.mpr wn) zc (mem_erase.mp za).1.symm wt.symm tz k
      (mem_erase.mp ka).2 tk).resolve_left (mem_erase.mp ka).1
  have tfNo : ¬G.Adj t f := fun e => tnp (mem_singleton.mp (fN ▸ mem_filter.mpr ⟨tB,e.symm⟩))
  have tpNo : ¬G.Adj t p := fun e => tf (card_le_one.mp (free p pB pP) t (mem_filter.mpr ⟨tB,e.symm⟩) f (mem_filter.mpr ⟨fB,fp.symm⟩))
  have sub : B.filter (G.Adj t) ⊆ ((B.erase t).erase p).erase f := by
    intro k hk
    have ⟨kb,tk⟩ := mem_filter.mp hk
    exact mem_erase.mpr ⟨fun e => tfNo (e ▸ tk), mem_erase.mpr ⟨fun e => tpNo (e ▸ tk),
      mem_erase.mpr ⟨tk.ne.symm,kb⟩⟩⟩
  have cap := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨fp.ne,mem_erase.mpr ⟨tf.symm,fB⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨tnp.symm,pB⟩),card_erase_of_mem tB,hB] at cap
  change d G B t≤2 at cap
  have low : ∀ k∈B,k≠a → k≠b → d G B k≤1 := fun k kb ka kbb => free k kb (by simp [ka,kbb])
  have wo : ∀ k, G.Adj w k → k=a ∨ k=b := fun k e => by simpa using (wp k).1 e
  have aB := res.opt.pins (show a∈P by simp [P]); have bB := res.opt.pins (show b∈P by simp [P])
  have up : triangleCount G t ≤ d G B t+1 := by
    rcases mem_insert.mp tp with ta|tb
    · subst t; exact (tight_center_two_bounds G aB bB wn wt wo low td za tz).2
    · have eq := mem_singleton.mp tb; subst t
      exact (tight_center_two_bounds G bB aB wn wt (fun k e => (wo k e).symm)
        (fun k kb kbb ka => low k kb ka kbb) td za tz).2
  have lo := tri t (res.opt.domain tB)
  have not3 : triangleCount G t≠3 := fun e => tf (inj (res.opt.domain tB) (res.opt.domain fB) (e.trans f3.symm))
  exact ⟨t,tp,z,za,tz,zx,zy,only,by omega⟩
#print axioms mate_terminal_tight
end Audit017.Unique
