import TightLeaves017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two isolated vertices among at most three vertices leave no edge. -/
theorem two_of_three_isolated (G : SimpleGraph V) {I : Finset V} {x y : V}
    (cap : I.card ≤ 3) (xi : x ∈ I) (yi : y ∈ I) (xy : x ≠ y)
    (ix : ∀ t ∈ I, ¬ G.Adj x t) (iy : ∀ t ∈ I, ¬ G.Adj y t) : edges G I=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨cl,sub⟩ := mem_filter.mp he
  have h := SimpleGraph.mem_cliqueFinset_iff.mp cl
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp h.card_eq
  have ui := sub (show u ∈ ({u,v} : Finset V) by simp)
  have vi := sub (show v ∈ ({u,v} : Finset V) by simp)
  have adj : G.Adj u v := h.isClique (by simp) (by simp) uv
  have ux : u ≠ x := fun e => ix v vi (e ▸ adj)
  have uy : u ≠ y := fun e => iy v vi (e ▸ adj)
  have vx : v ≠ x := fun e => ix u ui (e ▸ adj.symm)
  have vy : v ≠ y := fun e => iy u ui (e ▸ adj.symm)
  have inc : ({u,v,x,y} : Finset V) ⊆ I :=
    insert_subset ui (insert_subset vi (insert_subset xi (singleton_subset_iff.mpr yi)))
  have le := card_le_card inc
  have un : u ∉ ({v,x,y} : Finset V) := by simp [uv,ux,uy]
  rw [card_insert_of_notMem un,card_triple_eq_three_iff.mpr ⟨vx,vy,xy⟩] at le
  omega

/-- For an ordinary vertex with independent B-neighbors, each triangle must
use the unique non-B neighbor, so its triangle count is at most its B-degree. -/
theorem ordinary_independent_neighbors (G : SimpleGraph V) {B : Finset V} {z : V}
    (ordinary : d G Bᶜ z ≤ 1) (free : edges G (B.filter (G.Adj z))=∅) :
    triangleCount G z ≤ d G B z := by
  classical
  let I := B.filter (G.Adj z)
  have sub : Iᶜ.filter (G.Adj z) ⊆ Bᶜ.filter (G.Adj z) := by
    intro u hu
    obtain ⟨ui,zu⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_compl.mpr (fun ub => mem_compl.mp ui (mem_filter.mpr ⟨ub,zu⟩)),zu⟩
  have d1 := (card_le_card sub).trans ordinary
  have hi := triangle_atmost_one_outside G I z d1
  change edges G I = ∅ at free
  simpa [free,I,d] using hi

/-- Complete IV.4: a two-blocker extremal partition has no tight center. The
swap replaces the center's unique A-neighbor by two of its own leaves. -/
theorem two_blockers_no_tight (G : SimpleGraph V) {B : Finset V} {w l r : V}
    (hwl : G.Adj w l) (hwr : G.Adj w r) (hwonly : ∀ u, G.Adj w u → u=l ∨ u=r)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (o : Optimal G {l,r} (univ.erase w) B) (rB : Removable G B) (rA : Removable G Bᶜ)
    (bm : B.card = M G) (am : Bᶜ.card = M G)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (two : (blockers G {l,r} B).card = 2) : tight G {l,r} B = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  let P : Finset V := {l,r}
  have tp := (mem_filter.mp ht).1
  have tB := o.pins tp
  have lB : l ∈ B := o.pins (by simp)
  have rB' : r ∈ B := o.pins (by simp)
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  obtain ⟨b,f,p,q,U,W,je,bt,ft,_,_,U2,W2,pB,qB,bp,fq,shape,_⟩ :=
    two_blockers_shape G hwl hwr hwonly o rB rA bm am inj lo two
  have bf : b ≠ f := by rintro rfl; omega
  have bj : b ∈ blockers G P B := by change b ∈ blockers G {l,r} B; simp [je]
  have fj : f ∈ blockers G P B := by change f ∈ blockers G {l,r} B; simp [je]
  have bB := (mem_blockers.mp bj).1
  have fB := (mem_blockers.mp fj).1
  obtain ⟨v,va,tv,uniq,_,twoL⟩ := two_blockers_tight_structure G hwl hwr hwonly o inj lo two ht
  let L := (B \ P).filter (G.Adj t)
  have sw := tight_leaves_swappable G hwl hwr hwonly supp o tp je bf bt U2 W2 shape va uniq twoL
  obtain ⟨x,xL,y,yL,xy⟩ := one_lt_card.mp (show 1 < L.card from twoL)
  obtain ⟨xv,xd,xout⟩ := sw x xL
  obtain ⟨yv,yd,yout⟩ := sw y yL
  obtain ⟨xc,tx⟩ := mem_filter.mp xL
  obtain ⟨yc,ty⟩ := mem_filter.mp yL
  obtain ⟨xB,xp⟩ := mem_sdiff.mp xc
  obtain ⟨yB,yp⟩ := mem_sdiff.mp yc
  have H := shape x xB xp
  have H' := shape y yB yp
  have xn : x ∉ Bᶜ := fun h => mem_compl.mp h xB
  have yn : y ∉ Bᶜ := fun h => mem_compl.mp h yB
  have vA := (mem_erase.mp va).2
  let S := swapTwo Bᶜ v x y
  have vout : v ∈ Sᶜ := by
    have vx : v ≠ x := fun e => xn (e ▸ vA)
    have vy : v ≠ y := fun e => yn (e ▸ vA)
    simp [S,swapTwo,vx,vy]
  have ext : ∀ {u}, u ∈ B → u ≠ x → u ≠ y → u ∈ Sᶜ := by
    intro u ub ux uy
    simp [S,swapTwo,ub,ux,uy]
  have tout := ext tB tx.ne ty.ne
  have vfne : t ≠ v := fun e => mem_compl.mp vA (e ▸ tB)
  have bad := H.noSwap v vA x xB y yB xy
  simp only [Removable,not_forall,not_le] at bad
  obtain ⟨z,zs,dz⟩ := bad
  change d G Sᶜ z < 2 at dz
  have ze : z ∈ Bᶜ.erase v := by
    rcases mem_insert.mp zs with rfl|zs
    · have hi := witness2 G Sᶜ z t v tout vout vfne tx.symm xv
      omega
    rcases mem_insert.mp zs with rfl|hz
    · have hi := witness2 G Sᶜ z t v tout vout vfne ty.symm yv
      omega
    exact hz
  obtain ⟨zv,za⟩ := mem_erase.mp ze
  have zB := mem_compl.mp za
  have ds := swapTwo_d G vA xn yn xy z
  rw [compl_compl] at ds
  change d G Sᶜ z + _ + _ = d G B z + _ at ds
  have z2 := rA z za
  rw [compl_compl] at z2
  have db3 : d G B z ≤ 3 := by
    split at ds <;> split at ds <;> split at ds <;> omega
  have touched : G.Adj x z ∨ G.Adj y z := by
    by_contra! h
    simp only [h.1,h.2,ite_false,add_zero] at ds
    split at ds <;> omega
  have zw : z ≠ w := by
    intro e
    have n : ∀ u ∈ (B \ P), ¬ G.Adj w u := by
      intro u h wu; rcases hwonly u wu with rfl|rfl <;> simp [P] at h
    exact touched.elim (fun xz => n x xc (e ▸ xz.symm)) (fun yz => n y yc (e ▸ yz.symm))
  have zA : z ∈ Bᶜ.erase w := mem_erase.mpr ⟨zw,za⟩
  have hp : (∀ u, u ∈ ({b,p,f,q}:Finset V) → u ≠ x ∧ u ≠ y) :=
    fun u um => ⟨fun e => xout (e ▸ um),fun e => yout (e ▸ um)⟩
  have bS : b ∈ Sᶜ := ext bB (hp b (by simp)).1 (hp b (by simp)).2
  have pS : p ∈ Sᶜ := ext pB (hp p (by simp)).1 (hp p (by simp)).2
  have fS : f ∈ Sᶜ := ext fB (hp f (by simp)).1 (hp f (by simp)).2
  have qS : q ∈ Sᶜ := ext qB (hp q (by simp)).1 (hp q (by simp)).2
  have notW : z ∉ W := by
    intro zu
    have hi := witness2 G Sᶜ z f q fS qS fq.ne ((H.nf z za).2 zu).symm (H.wq z zu)
    omega
  have notU : z ∉ U := by
    intro zu
    by_cases zp : G.Adj z p
    · have hi := witness2 G Sᶜ z b p bS pS bp.ne ((H.nb z za).2 zu).symm zp
      omega
    have nex : ¬ U ⊆ {z} := by intro e; have le := card_le_card e; simp [U2] at le
    obtain ⟨u,um,ne⟩ := not_subset.mp nex
    have uz : u ≠ z := by simpa using ne
    have edge := (H.uRescue z zu zp u um uz).1
    have test : ∃ a ∈ U, ∃ d ∈ U, G.Adj a d := ⟨u,um,z,zu,edge⟩
    have hx := (both_swappable_avoidances G H xB xout (by simpa using xd) U2 bt).2 test z zu
    have hy := (both_swappable_avoidances G H' yB yout (by simpa using yd) U2 bt).2 test z zu
    exact touched.elim hx hy
  have low : d G Bᶜ z ≤ 1 := by
    by_contra! hi
    obtain ⟨u,uz,uj|⟨up,ut⟩⟩ := special_cover G rB bm zB hi (optimal_free_bounds o).2
      (fun u ub _ => hdeg u (fun e => hw (e ▸ ub)))
    · rw [je] at uj
      rcases mem_insert.mp uj with rfl|uj
      · exact notU ((H.nb z za).1 uz)
      · rcases mem_singleton.mp uj with rfl
        exact notW ((H.nf z za).1 uz)
    · obtain ⟨m,_,_,sole,m4,_⟩ := two_blockers_tight_structure G hwl hwr hwonly o inj lo two
        (mem_filter.mpr ⟨up,ut⟩)
      have eq := sole z zA uz
      rw [←eq] at m4
      omega
  have zout : z ∉ blockers G {l,r} B := fun h => zB (mem_blockers.mp h).1
  have ⟨zt,z4⟩ := two_blockers_other_high G o inj lo two (mem_erase.mpr ⟨zw,mem_univ _⟩) zout
  have split := d_split G B z
  have de3 : d G B z = 3 := by omega
  have both : G.Adj x z ∧ G.Adj y z := by
    split at ds <;> split at ds <;> split at ds <;> first | exact ⟨by assumption,by assumption⟩ | omega
  have nt : ¬ G.Adj t z := fun tz => zv (uniq z zA tz)
  let I := B.filter (G.Adj z)
  have iso : ∀ u ∈ L, ∀ k ∈ I, ¬ G.Adj u k := by
    intro u ul k ki uk
    obtain ⟨uc,tu⟩ := mem_filter.mp ul
    obtain ⟨ub,up⟩ := mem_sdiff.mp uc
    obtain ⟨kb,zk⟩ := mem_filter.mp ki
    have u1 := (optimal_free_bounds o).2 u ub up
    have eq := card_le_one.mp u1 k (mem_filter.mpr ⟨kb,uk⟩) t (mem_filter.mpr ⟨tB,tu.symm⟩)
    exact nt (eq ▸ zk.symm)
  have X : x ∈ I := mem_filter.mpr ⟨xB,both.1.symm⟩
  have Y : y ∈ I := mem_filter.mpr ⟨yB,both.2.symm⟩
  have zsmall := ordinary_independent_neighbors G low (two_of_three_isolated G db3 X Y xy (iso x xL) (iso y yL))
  omega

#print axioms two_blockers_no_tight
end Audit017.Unique
