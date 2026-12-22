import SpecialOne017
namespace Audit017.Unique
open Finset
open Audit017.Pair
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- IV.7, from the original tight partition with one blocker: at most
one special vertex is outside its actual two A-neighbors. -/
theorem one_block_outside_special_le_one (G : SimpleGraph V) {B : Finset V} {w a b f : V} {h : ℕ}
    (res : PositiveBlockerResidual G w a b h B) (block : blockers G {a,b} B={f})
    (deg : ∀ k, k≠w → 3 ≤ d G univ k) (hab : a≠b) (wa : G.Adj w a) (wb : G.Adj w b)
    (wo : ∀ k, G.Adj w k → k=a ∨ k=b)
    (supp : ∀ i j,G.Adj i j → ∃ z,G.Adj i z ∧ G.Adj j z)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ k∈(univ.erase w : Finset V),2≤triangleCount G k) :
    ((special G B w) \ ((Bᶜ.erase w).filter (G.Adj f))).card ≤ 1 := by
  classical
  let P : Finset V := {a,b}
  let A := Bᶜ.erase w
  let U := A.filter (G.Adj f)
  let O := special G B w \ U
  let L := fun t => (B \ P).filter (G.Adj t)
  have jf : f∈blockers G P B := block ▸ mem_singleton_self _
  obtain ⟨fB,fP,fd,fpos⟩ := mem_blockers.mp jf
  have free := (optimal_free_bounds res.opt).2
  obtain ⟨p,hp⟩ := card_pos.mp fpos
  obtain ⟨pB,fp⟩ := mem_filter.mp hp
  have hw : w∉B := fun e => notMem_erase _ _ (res.opt.domain e)
  have wc : w∈Bᶜ := mem_compl.mpr hw
  have fwn : ¬G.Adj w f := by intro e; rcases wo f e with eq|eq <;> exact fP (by simp [P,eq])
  have fc := d_split G B f; have dBf := free f fB fP
  have aef := d_insert G (notMem_erase w Bᶜ) f; rw [insert_erase wc] at aef; simp only [fwn,ite_false,add_zero] at aef
  have u2 : U.card=2 := by change d G (Bᶜ.erase w) f=2; omega
  obtain ⟨x,y,xy,eU⟩ := card_eq_two.mp u2
  have xu : x∈U := eU ▸ (by simp)
  have yu : y∈U := eU ▸ (by simp)
  obtain ⟨xa,fx⟩ := mem_filter.mp xu; obtain ⟨ya,fy⟩ := mem_filter.mp yu
  have aB := res.opt.pins (show a∈P by simp [P]); have bB := res.opt.pins (show b∈P by simp [P])
  have wp : ∀ t∈P, G.Adj w t := by intro t ht; rcases mem_insert.mp ht with eq|eq; exact eq ▸ wa; exact mem_singleton.mp eq ▸ wb
  have outside : ∀ v∈O, v∈A ∧ ¬G.Adj f v := by
    intro v hv; obtain ⟨vs,vu⟩ := mem_sdiff.mp hv
    have va : v∈A := (mem_filter.mp vs).1
    exact ⟨va,fun h => vu (mem_filter.mpr ⟨va,h⟩)⟩
  have center : ∀ v∈O, ∃t∈P,G.Adj t v ∧ ∀z∈A,G.Adj t z → z=v := by
    intro v hv; have ⟨va,nf⟩ := outside v hv
    have dA := (mem_filter.mp (mem_sdiff.mp hv).1).2
    have hi := dA.trans (d_mono G (erase_subset w Bᶜ) v)
    have vc := (mem_erase.mp va).2
    obtain ⟨t,tv,hj|⟨tp,dt⟩⟩ := special_cover G res.remB res.maxB (mem_compl.mp vc) hi free
      (fun z zb _ => deg z (mem_erase.mp (res.opt.domain zb)).1)
    · rw [block] at hj; exact False.elim (nf (mem_singleton.mp hj ▸ tv))
    · refine ⟨t,tp,tv,?_⟩
      intro z za tz
      exact (tight_two_exhaust G dt.le wc vc (mem_erase.mp va).1.symm (wp t tp).symm tv z
        (mem_erase.mp za).2 tz).resolve_left (mem_erase.mp za).1
  change O.card ≤ 1
  by_contra! many
  obtain ⟨v,hv,n,hn,vn⟩ := one_lt_card.mp many
  obtain ⟨t,tp,tv,uv⟩ := center v hv
  obtain ⟨r,rp,rn,un⟩ := center n hn
  have va := (outside v hv).1; have na := (outside n hn).1
  have tr : t≠r := fun e => vn (un v va (e ▸ tv))
  have tB := res.opt.pins tp; have rB := res.opt.pins rp
  have pair : P={t,r} := (eq_of_subset_of_card_le (insert_subset tp (singleton_subset_iff.mpr rp)) (by simp [P,hab,tr])).symm
  have rv : ¬G.Adj v r := fun e => vn (un v va e.symm)
  have nt : ¬G.Adj n t := fun e => vn (uv n na e.symm).symm
  have tc := distinct_tight_cap G pair tr tB rB aB bB wo va rv uv free
  have rc := distinct_tight_cap G (pair.trans (pair_comm ..)) tr.symm rB tB aB bB wo na nt un free
  change triangleCount G t≤(L t).card+1 at tc
  change triangleCount G r≤(L r).card+1 at rc
  have tneq : triangleCount G t ≠ triangleCount G f := fun e => fP (inj (res.opt.domain tB) (res.opt.domain fB) e ▸ tp)
  have rneq : triangleCount G r ≠ triangleCount G f := fun e => fP (inj (res.opt.domain rB) (res.opt.domain fB) e ▸ rp)
  have trneq : triangleCount G t ≠ triangleCount G r := fun e => tr (inj (res.opt.domain tB) (res.opt.domain rB) e)
  have tlo := tri t (res.opt.domain tB)
  have rlo := tri r (res.opt.domain rB)
  have flo := tri f (res.opt.domain fB)
  have fhi := cubic_triangles_le G f fd
  have wt := one_center_two_leaves_three G res block deg hab wa wb wo supp inj tri pB fp xa ya fx fy xy tp va tv uv (outside v hv).2
  have wr := one_center_two_leaves_three G res block deg hab wa wb wo supp inj tri pB fp xa ya fx fy xy rp na rn un (outside n hn).2
  have aw : ∀ k∈A, k∈univ.erase w := fun k ka => mem_erase.mpr ⟨(mem_erase.mp ka).1,mem_univ _⟩
  by_cases f3 : triangleCount G f=3
  · have m : 2≤(L t).card ∨ 2≤(L r).card := by clear * - tc rc tlo rlo trneq; omega
    rcases m with m|m
    · obtain ⟨_,_,_,_,_,z,za,_,_,_,tz⟩ := wt m
      exact mem_compl.mp (mem_erase.mp za).2 ((inj (aw z za) (res.opt.domain fB) (tz.trans f3.symm)) ▸ fB)
    · obtain ⟨_,_,_,_,_,z,za,_,_,_,tz⟩ := wr m
      exact mem_compl.mp (mem_erase.mp za).2 ((inj (aw z za) (res.opt.domain fB) (tz.trans f3.symm)) ▸ fB)
  · have t2 : 2≤(L t).card := by clear * - flo fhi f3 tlo tc tneq; omega
    have r2 : 2≤(L r).card := by clear * - flo fhi f3 rlo rc rneq; omega
    obtain ⟨i,hi,j,hj,ij,z,za,iz,jz,db,tz⟩ := wt t2
    obtain ⟨k,hk,l,hl,kl,z',za',kz',lz',_,tz'⟩ := wr r2
    have eq := inj (aw z za) (aw z' za') (tz.trans tz'.symm)
    subst z'
    have dis : ∀ i∈L t, ∀ k∈L r, i≠k := by
      intro i hi k hk e; subst k
      obtain ⟨ic,ti⟩ := mem_filter.mp hi; obtain ⟨ib,ip⟩ := mem_sdiff.mp ic
      have ri := (mem_filter.mp hk).2
      exact tr (card_le_one.mp (free i ib ip) t (mem_filter.mpr ⟨tB,ti.symm⟩) r (mem_filter.mpr ⟨rB,ri.symm⟩))
    have tsub : ∀ s∈L t, G.Adj s z → s∈B.filter (G.Adj z) := fun s hs ad => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hs).1).1,ad.symm⟩
    have rsub : ∀ s∈L r, G.Adj s z → s∈B.filter (G.Adj z) := fun s hs ad => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hs).1).1,ad.symm⟩
    have le := card_le_card (insert_subset (tsub i hi iz) (insert_subset (tsub j hj jz) (insert_subset (rsub k hk kz') (singleton_subset_iff.mpr (rsub l hl lz')))))
    simp [ij,kl,dis i hi k hk,dis i hi l hl,dis j hj k hk,dis j hj l hl] at le
    change _ ≤ d G B z at le; clear * - le db; omega
#print axioms one_block_outside_special_le_one
end Audit017.Unique
