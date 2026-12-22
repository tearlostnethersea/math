import FourCStart017
import EarCenterResult017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With four A-vertices, a full W-pair is impossible.  The remaining U endpoint
would see at most three B-vertices and their induced graph has at most the edge bp.
If bp occurs, an external witness necessarily misses b or p. -/
theorem four_disjoint_W_not_full (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V}
    (D : EarDoubleData G B w l r 4 b p f q U W)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ z, G.Adj w z → z=l ∨ z=r)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (dis : Disjoint U W) : ¬ W ⊆ special G B w := by
  classical
  intro fullW
  let A := Bᶜ.erase w
  let X := special G B w
  let P : Finset V := {l,r}
  have F := disjoint_facts G D inj tri
  have H := D.shape b F.bB F.bP
  have o := D.res.opt
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have zero := four_no_swappable G D wo inj tri
  obtain ⟨t,_,pin⟩ := actual_fullW G D inj tri wl wr wo supp dis fullW
  have tB := o.pins pin.pin
  have tf : t ≠ f := fun e => F.fP (e ▸ pin.pin)
  have tmiss : ∀ u ∈ U, ¬ G.Adj t u := by
    intro u um tu
    have ua := D.uA um
    have e : u ∈ Bᶜ.filter (G.Adj t) := mem_filter.mpr ⟨(mem_erase.mp ua).2,tu⟩
    rw [pin.exterior] at e
    exact (mem_insert.mp e).elim (mem_erase.mp ua).1 (disjoint_left.mp dis um)
  have nu : ¬ U ⊆ X := by
    intro fullU
    obtain ⟨t',_,pu⟩ := actual_fullU_no_touch G D inj tri wl wr wo supp dis fullU
      (fun c ⟨cb,cp,co,one⟩ => False.elim (zero c cb cp co one))
    obtain ⟨u,um⟩ := card_pos.mp (show 0 < U.card by rw [D.u2]; decide)
    exact tmiss u um (pu.both t pin.pin u um)
  obtain ⟨x,xU,xn⟩ := not_subset.mp nu
  have xa := D.uA xU
  have xb := mem_compl.mp (mem_erase.mp xa).2
  have xR : x ∈ univ.erase w := mem_erase.mpr ⟨(mem_erase.mp xa).1,mem_univ _⟩
  have x4 := (F.hi x xR (fun e => xb (e ▸ F.bB)) (fun e => xb (e ▸ F.fB))).1
  have xlow : d G Bᶜ x ≤ 1 := by
    have nw : ¬ G.Adj w x := by
      intro adj; rcases wo x adj with rfl|rfl <;> apply xb <;> apply o.pins <;> simp
    rw [external_degree_noear hw nw]
    by_contra! de
    exact xn (mem_filter.mpr ⟨xa,de⟩)
  let I := B.filter (G.Adj x)
  have bi : b ∈ I := mem_filter.mpr ⟨F.bB,((H.nb x (H.UA xU)).2 xU).symm⟩
  have ti : t ∉ I := fun e => tmiss x xU (mem_filter.mp e).2.symm
  have fi : f ∉ I := fun e => disjoint_left.mp dis xU ((H.nf x (H.UA xU)).1 (mem_filter.mp e).2.symm)
  have sub : I ⊆ (B.erase t).erase f := by
    intro u ui
    exact mem_erase.mpr ⟨fun e => fi (e ▸ ui),mem_erase.mpr ⟨fun e => ti (e ▸ ui),(mem_filter.mp ui).1⟩⟩
  have capI := card_le_card sub
  have B5 := D.cardB
  have c1 := card_erase_add_one tB
  have c2 := card_erase_add_one (mem_erase.mpr ⟨Ne.symm tf,F.fB⟩)
  have I3 : I.card ≤ 3 := by omega
  have eligible := no_swappable_edge_list G D.pB D.qB F.bB F.fB D.bp D.fq H.diff.2.1 F.bP F.fP
    (optimal_free_bounds o).2 zero
  have onlyEdge : edges G I ⊆ {{b,p}} := by
    intro e he
    have inB := edges_mono G (show I⊆B from filter_subset _ _) he
    have ed := eligible inB
    have subI := (mem_filter.mp he).2
    rcases mem_insert.mp ed with e1|rest
    · subst e
      exact False.elim (ti (subI pin.pin))
    rcases mem_insert.mp rest with e2|rest
    · simp [e2]
    · rcases mem_singleton.mp rest with rfl
      exact False.elim (fi (subI (by simp)))
  have eI : (edges G I).card ≤ 1 := by simpa using card_le_card onlyEdge
  have unionA : U ∪ W = A := eq_of_subset_of_card_le (union_subset D.uA D.wA) (by
    rw [card_union_of_disjoint dis,D.u2,D.w2]; exact D.cardA.le)
  by_cases pi : p ∈ I
  · have bound := ordinary_local_cross G xlow (L:=2) (by
      intro y yb xy
      have yw : y ≠ w := by
        intro e
        have wx := e ▸ xy.symm
        rcases wo x wx with rfl|rfl <;> apply xb <;> apply o.pins <;> simp
      have ya : y ∈ A := mem_erase.mpr ⟨yw,mem_compl.mpr yb⟩
      have miss : ∃ k ∈ I, ¬ G.Adj y k := by
        rw [←unionA] at ya
        rcases mem_union.mp ya with yU|yW
        · have xp := (mem_filter.mp pi).2
          have px : p ≠ x := fun e => xb (e ▸ D.pB)
          have py : p ≠ y := fun e => yb (e ▸ D.pB)
          have no := two_tri_blocker_edge_missing G D.bp ((H.nb x (H.UA xU)).2 xU)
            ((H.nb y (H.UA yU)).2 yU) xy px py D.bCount
          exact ⟨p,pi,no.resolve_left (not_not.mpr xp)⟩
        · exact ⟨b,bi,fun e => disjoint_right.mp dis yW ((H.nb y (H.WA yW)).1 e.symm)⟩
      obtain ⟨k,ki,yk⟩ := miss
      have s : I.filter (G.Adj y) ⊆ I.erase k := fun u um =>
        mem_erase.mpr ⟨fun e => yk (e ▸ (mem_filter.mp um).2),(mem_filter.mp um).1⟩
      have d := card_le_card s
      have e := card_erase_add_one ki
      change Audit017.d G I y ≤ 2
      change Audit017.d G I y ≤ _ at d
      omega)
    change triangleCount G x ≤ (edges G I).card + 2 at bound
    omega
  · have noedge : edges G I=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e ed
      rcases mem_singleton.mp (onlyEdge ed) with rfl
      exact pi ((mem_filter.mp ed).2 (by simp))
    have bound := ordinary_local_cross G xlow (L:=3) (by
      intro y _ _
      exact (show d G I y ≤ I.card from card_filter_le _ _).trans I3)
    change triangleCount G x ≤ (edges G I).card + 3 at bound
    rw [noedge] at bound; simp at bound; omega

#print axioms four_disjoint_W_not_full
end Audit017.Unique
