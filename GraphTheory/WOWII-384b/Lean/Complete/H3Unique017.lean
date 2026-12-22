import H3Fix017
import UniqueStop017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full IV.6, stated on the graph and its extremal partition. -/
theorem h3_one_blocker_impossible (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (hab : a≠b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ k, G.Adj w k → k=a ∨ k=b)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ k, k≠w → 3 ≤ d G univ k)
    (o : Optimal G {a,b} (univ.erase w) B) (rem : Removable G B)
    (bm : B.card=M G) (bal : Bᶜ.card=B.card)
    (hR : (univ.erase w : Finset V).card = 7)
    (hj : (blockers G {a,b} B).card=1) (he : (Pair.edges G B).card < 3)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ k∈(univ.erase w : Finset V), 2≤triangleCount G k) : False := by
  obtain ⟨k,wk,ak⟩ := supp w a hwa
  have ab : G.Adj a b := (hwonly k wk).elim (fun e => False.elim (ak.ne e.symm)) (fun e => e ▸ ak)
  obtain ⟨_,_,_,_,_,_,_,H⟩ := h3_extract G hab hwa hwb ab hwonly hdeg o rem bm bal hR hj he inj tri
  exact h3_layout_impossible G H

/-- With exactly two free vertices and two blockers, they cannot be mutual mates:
each has a distinct incident edge in B, in addition to the center edge. -/
theorem h3_two_blockers_impossible (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (_hab : a ≠ b) (ab : G.Adj a b) (H : PositiveBlockerResidual G w a b 3 B)
    (hj : (blockers G {a,b} B).card=2) : False := by
  classical
  obtain ⟨f,hf,g,hg,nfg,_,_,nedge⟩ := H.twoWitness hj
  obtain ⟨fb,fp,_,fd⟩ := mem_blockers.mp hf
  obtain ⟨gb,gp,_,gd⟩ := mem_blockers.mp hg
  obtain ⟨p,hp⟩ := card_pos.mp fd
  obtain ⟨q,hq⟩ := card_pos.mp gd
  obtain ⟨pb,fap⟩ := mem_filter.mp hp
  obtain ⟨qb,gaq⟩ := mem_filter.mp hq
  have eMem : ∀ i j, G.Adj i j → i∈B → j∈B → ({i,j}:Finset V)∈Pair.edges G B := by
    intro i j gI iB jB; exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨by simpa [gI.ne] using gI,by simp [gI.ne]⟩,insert_subset iB (singleton_subset_iff.mpr jB)⟩
  have e1 := eMem a b ab (H.opt.pins (by simp)) (H.opt.pins (by simp))
  have e2 := eMem f p fap fb pb
  have e3 := eMem g q gaq gb qb
  have n12 : ({a,b}:Finset V) ≠ {f,p} := fun e => fp (Eq.mpr (congrArg (fun S:Finset V => f∈S) e) (by simp))
  have n13 : ({a,b}:Finset V) ≠ {g,q} := fun e => gp (Eq.mpr (congrArg (fun S:Finset V => g∈S) e) (by simp))
  have n23 : ({f,p}:Finset V) ≠ {g,q} := by
    intro e
    have hm : f∈({g,q}:Finset V) := e ▸ (by simp : f∈({f,p}:Finset V))
    simp only [mem_insert,mem_singleton] at hm
    exact hm.elim nfg (fun e => nedge (e ▸ gaq.symm))
  have c := card_le_card (insert_subset e1 (insert_subset e2 (singleton_subset_iff.mpr e3)))
  rw [card_triple_eq_three_iff.mpr ⟨n12,n13,n23⟩] at c
  exact (Nat.not_le_of_lt H.positiveDefect) c

theorem h3_positive_residual_impossible (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (hab : a≠b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ k, G.Adj w k → k=a ∨ k=b)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ k, k≠w → 3 ≤ d G univ k)
    (hR : (univ.erase w : Finset V).card = 7)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ k∈(univ.erase w : Finset V), 2≤triangleCount G k)
    (H : PositiveBlockerResidual G w a b 3 B) : False := by
  rcases H.blockerCount with hj|hj
  · exact h3_one_blocker_impossible G hab hwa hwb hwonly supp hdeg H.opt H.remB H.maxB (H.maxCompl.trans H.maxB.symm) hR hj H.positiveDefect inj tri
  · obtain ⟨k,wk,ak⟩ := supp w a hwa
    have ab : G.Adj a b := (hwonly k wk).elim (fun e => False.elim (ak.ne e.symm)) (fun e => e ▸ ak)
    exact h3_two_blockers_impossible G hab ab H hj

#print axioms h3_one_blocker_impossible
#print axioms h3_positive_residual_impossible
end Audit017.Unique
