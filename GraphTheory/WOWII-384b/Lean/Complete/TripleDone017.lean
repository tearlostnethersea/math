import TripleLeaves017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem degree_three_witness (G : SimpleGraph V) (S : Finset V) (u : V) {p q m : V}
    (ps : p ∈ S) (qs : q ∈ S) (ms : m ∈ S) (up : G.Adj u p) (uq : G.Adj u q) (um : G.Adj u m)
    (pq : p ≠ q) (pm : p ≠ m) (qm : q ≠ m) : 3 ≤ d G S u := by
  classical
  have sub : ({p,q,m} : Finset V) ⊆ S.filter (G.Adj u) := insert_subset (mem_filter.mpr ⟨ps,up⟩)
    (insert_subset (mem_filter.mpr ⟨qs,uq⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ms,um⟩)))
  have le := card_le_card sub
  rwa [card_triple_eq_three_iff.mpr ⟨pq,pm,qm⟩] at le

/-- In a triangle-supported graph, the nonadjacent pair x,y in the neighborhood
of a cubic vertex must both meet its third neighbor p. -/
theorem cubic_nonedge_sees_third (G : SimpleGraph V) {p c x y : V}
    (deg : d G univ c = 3) (pc : G.Adj p c) (xc : G.Adj x c) (yc : G.Adj y c)
    (px : p ≠ x) (py : p ≠ y) (ne : x ≠ y) (na : ¬ G.Adj x y)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) :
    G.Adj x p ∧ G.Adj y p := by
  classical
  let N := univ.filter (G.Adj c)
  have sub : ({p,x,y} : Finset V) ⊆ N := insert_subset (mem_filter.mpr ⟨mem_univ _,pc.symm⟩)
    (insert_subset (mem_filter.mpr ⟨mem_univ _,xc.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,yc.symm⟩)))
  have eq : ({p,x,y} : Finset V) = N := eq_of_subset_of_card_le sub
    (by rw [card_triple_eq_three_iff.mpr ⟨px,py,ne⟩]; exact deg.le)
  obtain ⟨s,xs,cs⟩ := supp x c xc
  obtain ⟨t,yt,ct⟩ := supp y c yc
  have h : ∀ s, G.Adj c s → s = p ∨ s = x ∨ s = y := by
    intro u cu
    have un : u ∈ N := mem_filter.mpr ⟨mem_univ _,cu⟩
    simpa [← eq] using un
  constructor
  · rcases h s cs with rfl|rfl|rfl <;> first | assumption | contradiction | exact False.elim (xs.ne rfl)
  · rcases h t ct with rfl|rfl|rfl <;> first | assumption | exact False.elim (yt.ne rfl) | exact False.elim (na yt.symm)

theorem zero_defect_three_large_impossible (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (hab : a ≠ b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (o : Optimal G {a,b} (univ.erase w) B) (sat : (Pair.edges G B).card + 1 = B.card)
    (bm : B.card = M G) (bal : Bᶜ.card = B.card) {h : ℕ} (hh : 4 ≤ h)
    (hR : (univ.erase w : Finset V).card = 2*h+1)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (three : ((Bᶜ.erase w).filter (fun x => 2 ≤ d G (moveBase B w a b)ᶜ x)).card = 3) : False := by
  classical
  let P : Finset V := {a,b}
  let A := Bᶜ.erase w
  let C := B \ P
  let E := moveBase B w a b
  let Y := A.filter (fun x => 2 ≤ d G Eᶜ x)
  change Y.card = 3 at three
  obtain ⟨x,xY,y,yY,xy,nxy,onlygap,c,cj,ct,cn⟩ :=
    zero_defect_three_path G hab hwa hwb hwonly hdeg o sat bm inj tri three
  obtain ⟨ju,p,pp,full⟩ := three_eligible_saturation G hab hwonly o sat bal hh hR inj tri cj ct three
  have cb := (mem_blockers.mp cj).1
  have cp := (mem_blockers.mp cj).2.1
  have cd := (mem_blockers.mp cj).2.2.1
  have cc : c ∈ C := mem_sdiff.mpr ⟨cb,cp⟩
  have pca := full c cc
  have pb := o.pins pp
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have ya : Y ⊆ A := filter_subset _ _
  have aNot : ∀ {u}, u ∈ A → u ∉ B := fun h => mem_compl.mp (mem_erase.mp h).2
  have sep : ∀ {u t}, u ∈ Y → t ∈ P → u ≠ t :=
    fun yu tp e => aNot (ya yu) (e ▸ o.pins tp)
  have xne := sep xY pp
  have yne := sep yY pp
  have xc : G.Adj x c := (mem_filter.mp (show x ∈ (Bᶜ.erase w).filter (G.Adj c) by simp [cn])).2.symm
  have yc : G.Adj y c := (mem_filter.mp (show y ∈ (Bᶜ.erase w).filter (G.Adj c) by simp [cn])).2.symm
  obtain ⟨xp,yp⟩ := cubic_nonedge_sees_third G cd pca xc yc (Ne.symm xne) (Ne.symm yne) xy nxy supp
  have noSubset : ¬ Y ⊆ {x,y} := fun sub => by
    have le := card_le_card sub; rw [three,card_pair xy] at le; omega
  obtain ⟨m,mY,notpair⟩ := not_subset.mp noSubset
  have mx : m ≠ x := fun e => notpair (by simp [e])
  have my : m ≠ y := fun e => notpair (by simp [e])
  have allY : ({m,x,y} : Finset V) = Y := eq_of_subset_of_card_le
    (insert_subset mY (insert_subset xY (singleton_subset_iff.mpr yY)))
    (by rw [three,card_triple_eq_three_iff.mpr ⟨mx,my,xy⟩])
  have xm : G.Adj x m := by
    by_contra no
    have eq := onlygap x xY m mY (Ne.symm mx) no
    exact notpair (by rw [eq]; simp)
  have ym : G.Adj y m := by
    by_contra no
    have eq := onlygap y yY m mY (Ne.symm my) no
    exact notpair (by rw [eq]; simp)
  obtain ⟨q,qp,pq,only⟩ : ∃ q ∈ P, p ≠ q ∧ ∀ t ∈ P, t = p ∨ t = q := by
    rcases mem_insert.mp pp with rfl|pp'
    · exact ⟨b,by simp [P],hab,fun t ht => by simpa [P] using ht⟩
    · rcases mem_singleton.mp pp' with rfl
      exact ⟨a,by simp [P],Ne.symm hab,fun t ht => Or.symm (by simpa [P] using ht)⟩
  have qb := o.pins qp
  have pE : P ⊆ Eᶜ := fun t tp => mem_compl.mpr (fun he => (mem_insert.mp he).elim
    (fun e => hw (e ▸ o.pins tp)) (fun h => (mem_sdiff.mp h).2 tp))
  have yE : Y ⊆ Eᶜ := fun t ty => mem_compl.mpr (fun he => (mem_insert.mp he).elim
    (mem_erase.mp (ya ty)).1 (fun h => aNot (ya ty) (mem_sdiff.mp h).1))
  have adjCenter := (zero_defect_structure G hab o sat).2 m (by simp [(mem_erase.mp (ya mY)).1]) (aNot (ya mY))
  have center : ∃ t ∈ P, G.Adj m t := adjCenter.elim (fun adj => ⟨a,by simp [P],adj⟩) (fun adj => ⟨b,by simp [P],adj⟩)
  obtain ⟨r,rp,mr⟩ := center
  have mh := degree_three_witness G Eᶜ m (yE xY) (yE yY) (pE rp) xm.symm ym.symm mr xy (sep xY rp) (sep yY rp)
  have avoid : ∀ u ∈ Y, u ≠ m → G.Adj u m → G.Adj u p → ¬ G.Adj u q := by
    intro u uy un um up uq
    have hi := degree_three_witness G Eᶜ u (pE pp) (pE qp) (yE mY) up uq um pq
      (Ne.symm (sep mY pp)) (Ne.symm (sep mY qp))
    obtain ⟨v,vj,_,_,vn,_⟩ := zero_defect_pair_obstructor G hab hwa hwb hwonly hdeg o sat bm
      (ya uy) (ya mY) un (mem_filter.mp uy).2 (mem_filter.mp mY).2 (Or.inr ⟨hi,mh⟩)
    rcases ju v vj with rfl
    have eq := cn.symm.trans vn
    exact notpair (by rw [eq]; simp)
  have nxq := avoid x xY (Ne.symm mx) xm xp
  have nyq := avoid y yY (Ne.symm my) ym yp
  have noQc : ∀ z ∈ C, ¬ G.Adj q z := by
    intro z zc qz
    obtain ⟨zb,zp⟩ := mem_sdiff.mp zc
    have low := (optimal_free_bounds o).2 z zb zp
    have high : 2 ≤ d G B z := one_lt_card.mpr
      ⟨p,mem_filter.mpr ⟨pb,(full z zc).symm⟩,q,mem_filter.mpr ⟨qb,qz.symm⟩,pq⟩
    omega
  have dq : d G C q = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun z hz => noQc z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
  have qs : univ.filter (G.Adj q) ⊆ insert w {p,m} := by
    intro u hu
    have qu := (mem_filter.mp hu).2
    by_cases uw : u = w
    · simp [uw]
    by_cases ub : u ∈ B
    · by_cases up : u ∈ P
      · rcases only u up with rfl|rfl
        · simp
        · exact False.elim (qu.ne rfl)
      · exact False.elim (noQc u (mem_sdiff.mpr ⟨ub,up⟩) qu)
    have ua : u ∈ A := mem_erase.mpr ⟨uw,mem_compl.mpr ub⟩
    by_cases uy : u ∈ Y
    · rw [← allY] at uy
      simp only [mem_insert,mem_singleton] at uy
      rcases uy with rfl|rfl|rfl
      · simp
      · exact False.elim (nxq qu.symm)
      · exact False.elim (nyq qu.symm)
    have low : d G Eᶜ u ≤ 1 := by
      by_contra! e; exact uy (mem_filter.mpr ⟨ua,e⟩)
    obtain ⟨t,_,_,cov,dle⟩ := ordinary_zero_defect G hab o sat hwonly ua low
    rcases cov q qu.symm with rfl|qx
    · have lo := tri u (mem_erase.mpr ⟨uw,mem_univ _⟩)
      change triangleCount G u ≤ d G C q at dle
      omega
    · exact False.elim ((mem_sdiff.mp qx).2 qp)
  have ecap := Pair.edges_le_choose G ({p,m} : Finset V)
  rw [card_pair (Ne.symm (sep mY pp))] at ecap
  change (Pair.edges G {p,m}).card ≤ 1 at ecap
  have wm : ¬ G.Adj w m := by
    intro adj; rcases hwonly m adj with rfl|rfl <;> apply aNot (ya mY) <;> apply o.pins <;> simp
  have ws : ({p,m} : Finset V).filter (G.Adj w) ⊆ {p} := by
    intro u hu
    obtain ⟨um,wu⟩ := mem_filter.mp hu
    rcases mem_insert.mp um with rfl|m'
    · simp
    · rcases mem_singleton.mp m' with rfl; contradiction
  have d1 : d G {p,m} w ≤ 1 := by simpa [d] using card_le_card ws
  have qc := ((Pair.triangle_le_edges G q).trans (card_le_card (Pair.edges_mono G qs))).trans
    (Pair.edges_insert_le G {p,m} w)
  have qr := o.domain qb
  have cr := o.domain cb
  have lo := tri q qr
  have eq := inj qr cr (show triangleCount G q = triangleCount G c by omega)
  exact cp (eq ▸ qp)

#print axioms zero_defect_three_large_impossible
end Audit017.Unique
