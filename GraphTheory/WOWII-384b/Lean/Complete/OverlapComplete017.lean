import OverlapEndTools017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entire IV.5.1, including the small h=4 case.  The large required value
has to occur at an ordinary point inside both pairs. Saturation excludes all
swappable leaves and forces h=4; the overlap exchange's other endpoint can
then have at most three triangles, a contradiction. -/
theorem intersecting_two_blockers_impossible (G : SimpleGraph V) {B U W : Finset V}
    {w l r b p f q : V} {h : ℕ} (D : EarDoubleData G B w l r h b p f q U W)
    (hwonly : ∀ x, G.Adj w x → x=l ∨ x=r) (lr : l ≠ r)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (hR : (univ.erase w : Finset V).card = 2*h+1) (over : (U ∩ W).Nonempty) : False := by
  classical
  let P : Finset V := {l,r}
  let R := (univ.erase w : Finset V)
  let A := Bᶜ.erase w
  let X := special G B w
  have h4 := D.h4
  have cardB := D.cardB
  have cardA : A.card=h := D.cardA
  have de := D.res.positiveDefect
  have U2 := D.u2
  have W2 := D.w2
  have o := D.res.opt
  have lB : l ∈ B := o.pins (by simp)
  have rB : r ∈ B := o.pins (by simp)
  have hw : w ∉ B := fun e => notMem_erase _ _ (o.domain e)
  have bj : b ∈ blockers G P B := by change b ∈ blockers G {l,r} B; simp [D.jEq]
  have fj : f ∈ blockers G P B := by change f ∈ blockers G {l,r} B; simp [D.jEq]
  have bB := (mem_blockers.mp bj).1
  have fB := (mem_blockers.mp fj).1
  have bP := (mem_blockers.mp bj).2.1
  have fP := (mem_blockers.mp fj).2.1
  have pB := D.pB
  have qB := D.qB
  have H := D.shape b bB bP
  have two : (blockers G {l,r} B).card = 2 := by
    rw [D.jEq,card_pair H.diff.2.1]
  have ear : ∀ z ∉ B, ¬ G.Adj w z := by
    intro z zb adj; rcases hwonly z adj with rfl|rfl <;> contradiction
  have aR : A ⊆ R := fun _ ua => mem_erase.mpr ⟨(mem_erase.mp ua).1,mem_univ _⟩
  have aC : A ⊆ Bᶜ := erase_subset _ _
  have xa : X ⊆ A := filter_subset _ _
  have low : ∀ s ∈ A, s ∉ X → d G A s ≤ 1 := by
    intro s sa sx
    by_contra! hi
    exact sx (mem_filter.mpr ⟨sa,hi⟩)
  obtain ⟨v,vBoth⟩ := over
  obtain ⟨vu,vw⟩ := mem_inter.mp vBoth
  have over : (U ∩ W).Nonempty := ⟨v,vBoth⟩
  obtain ⟨z,zu,znw,zd,vz⟩ := ear_intersect_failure_witness G H vu vw
  rw [compl_compl] at zd
  have zv : z ≠ v := fun e => znw (e ▸ vw)
  have za : z ∈ A := D.uA zu
  have va : v ∈ A := D.uA vu
  have znb := mem_compl.mp (aC za)
  have vnb := mem_compl.mp (aC va)
  have znj : z ∉ blockers G {l,r} B := fun e => znb (mem_blockers.mp e).1
  obtain ⟨t4,z4⟩ := two_blockers_other_high G o inj tri two (aR za) znj
  have ds := d_split G B z
  have ez := external_degree_noear hw (ear z znb)
  have zX : z ∈ X := mem_filter.mpr ⟨za, by omega⟩
  obtain ⟨x3,ncl⟩ := ear_intersect_special G H U2 W2 over D.xCover
  have eA := nonclique_three_edges_lt_order G xa (card_pos.mp (by omega)) low x3 ncl
  have ueq : U = {z,v} := (eq_of_subset_of_card_le (insert_subset zu (singleton_subset_iff.mpr vu))
    (by rw [card_pair zv,U2])).symm
  have zp : G.Adj z p := by
    by_contra no
    exact vz ((H.uRescue z zu no v vu (Ne.symm zv)).1)
  have zb := ((H.nb z (aC za)).2 zu).symm
  have outside : ∀ u ∉ A, G.Adj z u → u=b ∨ u=p := by
    intro u ua zau
    have uw : u ≠ w := fun e => ear z znb (e ▸ zau.symm)
    have ub : u ∈ B := by by_contra nb; exact ua (mem_erase.mpr ⟨uw,mem_compl.mpr nb⟩)
    exact tight_two_exhaust G zd.le bB pB D.bp.ne zb zp u ub zau
  have common : ∀ u ∈ A, G.Adj z u → ¬ G.Adj b u := by
    intro u ua zu bu
    have un := (H.nb u (aC ua)).1 bu
    rw [ueq] at un
    rcases mem_insert.mp un with rfl|m
    · exact zu.ne rfl
    · rcases mem_singleton.mp m with rfl; exact vz zu.symm
  have tz := narrow_spike_triangles G za zb outside common
  let T := P ∪ X.erase z
  have pc : P.card=2 := card_pair lr
  have ec := card_erase_add_one zX
  have et : T.card ≤ P.card + (X.erase z).card := card_union_le _ _
  change X.card ≤ 3 at x3
  obtain ⟨x,xr,large⟩ := large_count_after_exceptions (triangleCount G) R T inj tri
    (by change T.card < (univ.erase w : Finset V).card; omega)
  obtain ⟨xR,xn⟩ := mem_sdiff.mp xr
  change (univ.erase w : Finset V).card + 1 - T.card ≤ triangleCount G x at large
  have Tlow : 2*h - 2 ≤ triangleCount G x := by omega
  have xp : x ∉ P := fun pp => xn (mem_union_left _ pp)
  have xz : x ≠ z := by rintro rfl; omega
  have nx : x ∉ X := fun m => xn (mem_union_right _ (mem_erase.mpr ⟨xz,m⟩))
  have xb : x ∉ B := by
    intro ib
    have tc := D.cBound x ib xp
    change triangleCount G x ≤ max ((edges G A).card+2) (2*h-5) at tc
    rw [le_max_iff] at tc; omega
  have xA : x ∈ A := mem_erase.mpr ⟨(mem_erase.mp xR).1,mem_compl.mpr xb⟩
  have xlow : d G Bᶜ x ≤ 1 := by rw [external_degree_noear hw (ear x xb)]; exact low x xA nx
  have xW : x ∈ W := by
    by_contra nw
    have nu : x ∉ U := by
      intro xu; rw [ueq] at xu
      rcases mem_insert.mp xu with e|e
      · exact xz e
      · exact nw (mem_singleton.mp e ▸ vw)
    have nb : ¬ G.Adj x b := fun e => nu ((H.nb x (aC xA)).1 e.symm)
    have nf : ¬ G.Adj x f := fun e => nw ((H.nf x (aC xA)).1 e.symm)
    have df := H.diff
    have tc := ordinary_missing_two_bound G B x b p f q h cardB (by omega) bB pB fB qB
      D.bp D.fq df.2.2.1 df.2.1 (Ne.symm df.2.1) nb nf xlow
    omega
  have unionN := card_union_add_card_inter U W
  have interP := card_pos.mpr over
  have cap : (U ∪ W).card ≤ 3 := by omega
  have xu : x ∈ U ∪ W := mem_union_right _ xW
  have Xin : X ⊆ (U ∪ W).erase x := fun u ux => mem_erase.mpr ⟨fun eq => nx (eq ▸ ux),D.xCover ux⟩
  have xsize := card_le_card Xin
  have er := card_erase_add_one xu
  have large2 : 2*h-1 ≤ triangleCount G x := by omega
  have xU : x ∈ U := by
    by_contra nu
    have nb : ¬ G.Adj x b := fun e => nu ((H.nb x (aC xA)).1 e.symm)
    have tc := triangle_bound_of_missing G B x b p bB pB D.bp nb xlow
    omega
  have xv : x=v := by rw [ueq] at xU; simpa [xz] using xU
  have extra : ¬ W ⊆ {x} := by intro e; have bound := card_le_card e; simp [W2] at bound
  obtain ⟨y,yW,ny⟩ := not_subset.mp extra
  have yn : y ≠ x := by simpa using ny
  have yA := D.wA yW
  have yb := mem_compl.mp (aC yA)
  have xy : G.Adj x y := H.wClique xW yW (Ne.symm yn)
  have miss : ¬ G.Adj y b := by
    intro adj
    have yu := (H.nb y (aC yA)).1 adj.symm
    rw [ueq] at yu
    rcases mem_insert.mp yu with e|e
    · exact znw (e ▸ yW)
    · exact yn ((mem_singleton.mp e).trans xv.symm)
  obtain ⟨es,all⟩ := external_missing_saturation G cardB de bB yb xy miss xlow large2
  have none : ∀ k ∈ B, k ∉ ({l,r}:Finset V) → k ∉ ({b,p,f,q}:Finset V) → d G B k ≠ 1 := by
    intro k kb kp ko one
    have no := ear_shape_avoids_W G k (D.shape k kb kp) kb ko (by simpa using one) x xW
    have kn : k ≠ b := fun eq => ko (by simp [eq])
    exact no (all k (mem_erase.mpr ⟨kn,kb⟩)).1.symm
  have e3 := no_swappable_three_edges G pB qB bB fB D.bp D.fq H.diff.2.1 bP fP
    (optimal_free_bounds o).2 none
  have hEq : h=4 := by omega
  have capZ : d G A z ≤ 2 := by
    have subN : A.filter (G.Adj z) ⊆ (A.erase z).erase v := by
      intro u hu
      obtain ⟨ua,zu⟩ := mem_filter.mp hu
      exact mem_erase.mpr ⟨fun e => vz (e ▸ zu.symm),mem_erase.mpr ⟨zu.ne.symm,ua⟩⟩
    have bound := card_le_card subN
    have c1 := card_erase_add_one za
    have c2 := card_erase_add_one (mem_erase.mpr ⟨Ne.symm zv,va⟩)
    change d G A z ≤ ((A.erase z).erase v).card at bound
    omega
  have independent := three_special_no_local_edge G za
    (fun u au high => (show u ∈ X from mem_filter.mpr ⟨au,high⟩)) x3 ncl
  have precise := narrow_spike_precise G za zb outside common
  rw [independent] at precise
  simp only [card_empty,zero_add] at precise
  omega

#print axioms intersecting_two_blockers_impossible
end Audit017.Unique
