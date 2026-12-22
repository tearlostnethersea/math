import EarFork017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complete line-203 case. A leaf meeting both U endpoints forces its
own count to four, rules out full W, and gives a small count at one U endpoint. -/
theorem actual_fullU_two_ends (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q c x y : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ k ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G k)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (dis : Disjoint U W) (full : U ⊆ special G B w)
    (sc : SwLeaf G B {l,r} b p f q c) (xu : x∈U) (yu : y∈U) (xy : x≠y)
    (cx : G.Adj c x) (cy : G.Adj c y) :
    5 ≤ h ∧ triangleCount G c=4 ∧ ¬ W ⊆ special G B w ∧
      (edges G (Bᶜ.erase w)).card < h ∧
      ∃ a ∈ U, triangleCount G a ≤ (edges G (Bᶜ.erase w)).card+2 := by
  classical
  let A := Bᶜ.erase w
  let X := special G B w
  let N := Bᶜ.filter (G.Adj c)
  have o := D.res.opt
  have F := disjoint_facts G D inj lo
  have H := D.shape c sc.1 sc.2.1
  obtain ⟨nxy,yp,ny⟩ := touch_other_exact G D sc xu yu xy cx
  obtain ⟨_,xp,nx⟩ := touch_other_exact G D sc yu xu xy.symm cy
  rw [ite_eq_left cy] at ny
  rw [ite_eq_left cx] at nx
  have eU : U={x,y} := (eq_of_subset_of_card_le (insert_subset xu (singleton_subset_iff.mpr yu)) (by simp [D.u2,xy])).symm
  have highB := fun z zb nb nf => (F.hi z (o.domain zb) nb nf).2
  obtain ⟨t,tb,t4,bt,td,tu,_⟩ := ear_fullU_obstruction G H F.pinHigh (optimal_free_bounds o).2 highB D.u2 D.w2 dis F.noSwap
    (fun k ku => (mem_filter.mp (full ku)).2.trans (d_mono G (erase_subset _ _) k))
  have xt : t ∈ B.filter (G.Adj x) := mem_filter.mpr ⟨tb,(tu x xu).symm⟩
  rw [nx] at xt
  have tc : t=c := by
    simp only [mem_insert,mem_singleton] at xt t4
    grind
  have N3 : N.card=3 := by change d G Bᶜ c=3; rwa [←tc]
  have un : U ⊆ N := by
    intro a au; have ta := tu a au
    exact mem_filter.mpr ⟨H.UA au,tc ▸ ta⟩
  have nxW : Disjoint N W := by
    apply disjoint_left.mpr
    intro a an aw
    exact F.avoidW c sc a aw (mem_filter.mp an).2
  have wN : w ∉ N := by
    intro wm
    have wc := (mem_filter.mp wm).2.symm
    exact sc.2.1 (by simpa using wo c wc)
  have NA : N ⊆ A := fun a an => mem_erase.mpr ⟨fun e => wN (e ▸ an),(mem_filter.mp an).1⟩
  have cap := card_le_card (union_subset NA D.wA)
  rw [card_union_of_disjoint nxW,N3,D.w2,D.cardA] at cap
  have non : ¬ N ⊆ U := by intro e; have h := card_le_card e; rw [N3,D.u2] at h; omega
  obtain ⟨z,zN,zn⟩ := not_subset.mp non
  have zA := NA zN
  have zW := disjoint_left.mp nxW zN
  have zX : z ∉ X := fun e => (mem_union.mp (D.xCover e)).elim zn zW
  have low : ∀ a ∈ A, a ∉ X → d G A a ≤ 1 := by
    intro a aa an; by_contra! hi; exact an (mem_filter.mpr ⟨aa,hi⟩)
  have ord := low z zA zX
  have Ne : N = insert z U := by
    symm; apply eq_of_subset_of_card_le (insert_subset zN un)
    rw [card_insert_of_notMem zn,D.u2,N3]
  have cnt := leaf_three_plus G xy (D.uA xu) (D.uA yu) nxy ord (by change N={z,x,y}; rw [Ne,eU]) sc.2.2.2
  have nb : c ≠ b := fun e => sc.2.2.1 (by simp [e])
  have nf : c ≠ f := fun e => sc.2.2.1 (by simp [e])
  have chi := (F.hi c (o.domain sc.1) nb nf).1
  have ce : triangleCount G c=4 := by omega
  have notfull : ¬ W ⊆ X := by
    intro ff
    obtain ⟨s,_,S⟩ := actual_fullW G D inj lo wl wr wo supp dis ff
    have cs := inj (o.domain sc.1) (o.domain (o.pins S.pin)) (ce.trans S.count.symm)
    exact sc.2.1 (cs ▸ S.pin)
  have X3 : X.card ≤ 3 := by
    have le := card_le_card D.xCover
    have uv := card_union_le U W
    rw [D.u2,D.w2] at uv
    by_contra! big
    have eq : X=U ∪ W := eq_of_subset_of_card_le D.xCover (by change (U ∪ W).card ≤ X.card; omega)
    exact notfull (eq ▸ subset_union_right)
  have nc : ¬G.IsNClique 3 X := fun cl => nxy (cl.isClique (full xu) (full yu) xy)
  have eCap := nonclique_three_edges_lt_order G (show X ⊆ A from filter_subset _ _) ⟨x,D.uA xu⟩ low X3 nc
  have hA : A.card=h := D.cardA
  have bc : ¬ G.Adj b c := by
    intro adj
    have su := (optimal_free_bounds o).2 b F.bB F.bP
    have eq := card_le_one.mp su c (mem_filter.mpr ⟨sc.1,adj⟩) p (mem_filter.mpr ⟨D.pB,D.bp⟩)
    exact sc.2.2.1 (by simp [eq])
  have endpoint : ∀ a ∈ U, ¬G.Adj z a → triangleCount G a ≤ (edges G A).card+2 := by
    intro a au za
    have ae : a=x ∨ a=y := by simpa [eU] using au
    have aN : B.filter (G.Adj a)={b,p,c} := by rcases ae with rfl|rfl <;> assumption
    have aA := D.uA au
    have aB := mem_compl.mp (mem_erase.mp aA).2
    apply double_narrow_spike G (p:=p) aA bc
    · intro k kn ak
      have kw : k ≠ w := by
        rintro rfl
        exact aB (o.pins (by simpa using wo a ak.symm))
      have kb : k ∈ B := by by_contra e; exact kn (mem_erase.mpr ⟨kw,mem_compl.mpr e⟩)
      have kk : k ∈ B.filter (G.Adj a) := mem_filter.mpr ⟨kb,ak⟩
      rw [aN] at kk
      simp only [mem_insert,mem_singleton] at kk ⊢
      rcases kk with kk|kk|kk; exact Or.inl kk; exact Or.inr (Or.inr kk); exact Or.inr (Or.inl kk)
    · intro k ka ak
      have nU : k ∉ U := by
        intro ku
        have ke : k=x ∨ k=y := by simpa [eU] using ku
        rcases ae with rfl|rfl <;> rcases ke with rfl|rfl <;>
          first | exact ak.ne rfl | exact nxy ak | exact nxy ak.symm
      refine ⟨fun bk => nU ((H.nb k (mem_erase.mp ka).2).1 bk),?_⟩
      intro ck
      have km : k ∈ N := mem_filter.mpr ⟨(mem_erase.mp ka).2,ck⟩
      rw [Ne] at km
      have kz := (mem_insert.mp km).resolve_right nU
      exact za (kz ▸ ak.symm)
  refine ⟨cap,ce,notfull,by change (edges G A).card<h; omega,?_⟩
  by_cases zx : G.Adj z x
  · have zy : ¬G.Adj z y := by
      intro zy
      have hi := witness2 G A z x y (D.uA xu) (D.uA yu) xy zx zy
      omega
    exact ⟨y,yu,endpoint y yu zy⟩
  · exact ⟨x,xu,endpoint x xu zx⟩

#print axioms actual_fullU_two_ends
end Audit017.Unique
