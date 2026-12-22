import DoubleEndExchange017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {B : Finset V} {w a b f p c x y : V} {h : ℕ}

/-- Under the double-end exchange bound, c has at most one neighbor
among the A-neighbors of x: neither x itself nor the nonneighbor y
is counted, and both were already counted among c's three A-neighbors. -/
theorem double_endpoint_cap (H : OneBlockData G B w a b f p c x y h)
    (na : ¬G.Adj x y) (cx : G.Adj c x) (cy : G.Adj c y) :
    triangleCount G x ≤ (edges G (Bᶜ.erase w)).card+3 := by
  classical
  let A := Bᶜ.erase w
  have na' : ¬G.Adj y x := fun a => na a.symm
  obtain ⟨_,yp,xp,xN⟩ := one_block_nonedge_end H.flip na' cy
  have nfc := (H.away xp yp).1
  have cap := (double_end_exchange H na cx cy).1
  let S := (A.filter (G.Adj x)).filter (G.Adj c)
  have xs : x∉S := fun m => (mem_filter.mp (mem_filter.mp m).1).2.ne rfl
  have ys : y∉S := fun m => na (mem_filter.mp (mem_filter.mp m).1).2
  have xys : x∉insert y S := by simp [H.ne,xs]
  have sub : insert x (insert y S) ⊆ Bᶜ.filter (G.Adj c) :=
    insert_subset (mem_filter.mpr ⟨(mem_erase.mp H.xA).2,cx⟩)
    (insert_subset (mem_filter.mpr ⟨(mem_erase.mp H.yA).2,cy⟩) (fun z hz =>
      mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp (mem_filter.mp hz).1).1).2,(mem_filter.mp hz).2⟩))
  have cc := card_le_card sub
  rw [card_insert_of_notMem xys,card_insert_of_notMem ys] at cc
  change _ ≤ d G Bᶜ c at cc
  have one : d G (A.filter (G.Adj x)) c ≤ 1 := by change S.card ≤ 1; omega
  have Aout : ∀ v∈B, v∉A := fun v vb m => mem_compl.mp (mem_erase.mp m).2 vb
  have xw : ¬G.Adj w x := fun e => mem_compl.mp (mem_erase.mp H.xA).2
    (H.res.opt.pins (by simpa using H.only x e))
  have xall : ∀v, G.Adj x v → v∈A ∨ v=f ∨ v=p ∨ v=c := by
    intro v av
    by_cases vb : v∈B
    · rcases xN v vb av with e|e|⟨e,_⟩
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inl (mem_erase.mpr ⟨fun e => xw (e ▸ av.symm),mem_compl.mpr vb⟩)
  apply nonedge_endpoint_three G H.xA (Aout f H.facts.1) (Aout p H.pB) (Aout c H.cB)
    H.fp.ne H.cp H.cf.symm (fun adj => nfc adj.symm) xall _ one
  intro v va xv fv
  rcases H.facts.2.2 v fv with rfl|rfl|rfl
  · exact (Aout _ H.pB) va
  · exact xv.ne rfl
  · exact na xv

/-- Eliminate the entire nonadjacent double-end branch; both endpoints,
whether ordinary or special, can simultaneously be returned to the set on
which the large-count pigeonhole argument is applied. -/
theorem one_block_double_end_impossible (H : OneBlockData G B w a b f p c x y h)
    (hh : 4≤h) (hr : (univ.erase w : Finset V).card=2*h+1)
    (he : (edges G (Bᶜ.erase w)).card≤h-1)
    (na : ¬G.Adj x y) (cx : G.Adj c x) (cy : G.Adj c y) : False := by
  classical
  let A := Bᶜ.erase w
  let R := (univ.erase w : Finset V)
  let X := special G B w
  let L := tight G ({a,b}:Finset V) B
  let K := ({a,b}:Finset V)
  let E := (X\{x,y}) ∪ (K\L)
  have na' : ¬G.Adj y x := fun a => na a.symm
  obtain ⟨bN,aN,_⟩ := H.sizes hr
  have hT := one_block_special_outside H
  have cs := card_sdiff_add_card_eq_card (filter_subset .. : L ⊆ K)
  change (K\L).card+L.card=K.card at cs
  have k2 : K.card=2 := card_pair H.ab
  have us := card_union_le (X\{x,y}) (K\L)
  change E.card ≤ _ at us
  change (X\{x,y}).card ≤ L.card at hT
  have e2 : E.card ≤2 := by omega
  have eR : E.card<R.card := by dsimp [R]; omega
  obtain ⟨v,hv,rv⟩ := large_count_after_exceptions (triangleCount G) R E H.inj H.tri eR
  obtain ⟨vr,ve⟩ := mem_sdiff.mp hv
  change R.card=2*h+1 at hr
  have high : 2*h ≤ triangleCount G v := by omega
  have xc := double_endpoint_cap H na cx cy
  have yc := double_endpoint_cap H.flip na' cy cx
  have cc := (double_end_exchange H na cx cy).2
  have vx : v≠x := by intro e; subst v; omega
  have vy : v≠y := by intro e; subst v; omega
  have vc : v≠c := by intro e; subst v; omega
  have nu : v∉({x,y}:Finset V) := by simp [vx,vy]
  have vX : v∉X := fun m => ve (mem_union_left _ (mem_sdiff.mpr ⟨m,nu⟩))
  have vK : v∉K\L := fun m => ve (mem_union_right _ m)
  by_cases va : v∈A
  · have vf : ¬G.Adj v f := by
      intro e
      rcases H.facts.2.2 v e.symm with e|e|e
      · exact mem_compl.mp (mem_erase.mp va).2 (e ▸ H.pB)
      · exact vx e
      · exact vy e
    have wnot : w∉B := fun m => notMem_erase w univ (H.res.opt.domain m)
    have wv : ¬G.Adj w v := fun e => mem_compl.mp (mem_erase.mp va).2
      (H.res.opt.pins (by simpa using H.only v e))
    have dA : d G A v ≤1 := by
      by_contra! bad
      exact vX (mem_filter.mpr ⟨va,bad⟩)
    have dout : d G Bᶜ v≤1 := by rw [external_degree_noear wnot wv]; exact dA
    have bound := triangle_bound_of_missing G B v f p H.facts.1 H.pB H.fp vf dout
    have pos := H.res.positiveDefect
    omega
  · rcases H.classify bN (by omega) he v vr vK va with small|⟨out,vf,vp⟩
    · omega
    · have vb : v∈B := by
        by_contra n
        exact va (mem_erase.mpr ⟨(mem_erase.mp vr).1,mem_compl.mpr n⟩)
      have xN := (one_block_nonedge_end H.flip na' cy).2.2.2
      have nvx : ¬G.Adj v x := fun e =>
        (xN v vb e.symm).elim vf (fun t => t.elim vp (fun o => vc o.1))
      have cap := swappable_omitting_cap G H.xA nvx out
      omega
#print axioms double_endpoint_cap
#print axioms one_block_double_end_impossible
end Audit017.Unique
