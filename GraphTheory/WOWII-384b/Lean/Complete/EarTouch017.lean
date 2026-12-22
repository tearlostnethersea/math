import EarCenterResult017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A leaf meeting one U endpoint forces the opposite endpoint's exact
B-neighborhood. This is an actual failed exchange, not a size-only bound. -/
theorem touch_other_exact (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q c x y : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (sc : SwLeaf G B {l,r} b p f q c) (xu : x ∈ U) (yu : y ∈ U) (xy : x ≠ y) (cx : G.Adj c x) :
    ¬ G.Adj x y ∧ G.Adj y p ∧
    B.filter (G.Adj y) = if G.Adj c y then {b,p,c} else {b,p} := by
  classical
  have H := D.shape c sc.1 sc.2.1
  have deg : d G Bᶜᶜ c=1 := by simpa using sc.2.2.2
  have av := (both_swappable_avoidances G H sc.1 sc.2.2.1 deg D.u2 D.bCount).2
  have nxy : ¬ G.Adj x y := fun adj => av ⟨x,xu,y,yu,adj⟩ x xu cx
  have yp : G.Adj y p := by by_contra missing; exact nxy (H.uRescue y yu missing x xu xy).1
  obtain ⟨z,zu,zx,bad⟩ := blockSwap_forces_other_U G H sc.1 sc.2.2.1 deg xu cx
  have eU : U = {x,y} := (eq_of_subset_of_card_le (insert_subset xu (singleton_subset_iff.mpr yu)) (by simp [D.u2,xy])).symm
  have zy : z=y := by simpa [eU,zx] using zu
  subst z
  have bc : b ≠ c := fun e => sc.2.2.1 (by simp [←e])
  have pc : p ≠ c := fun e => sc.2.2.1 (by simp [←e])
  have dseq := swapTwo_d G (H.UA xu) (show b ∉ Bᶜ by simpa using H.bB)
    (show c ∉ Bᶜ by simpa using sc.1) bc y
  rw [compl_compl] at dseq
  have by' := (H.nb y (H.UA yu)).2 yu
  have bmem : b ∈ B.filter (G.Adj y) := mem_filter.mpr ⟨H.bB,by'.symm⟩
  have pmem : p ∈ B.filter (G.Adj y) := mem_filter.mpr ⟨H.pB,yp⟩
  refine ⟨nxy,yp,?_⟩
  by_cases cy : G.Adj c y
  · rw [ite_eq_left cy]
    have cmem : c ∈ B.filter (G.Adj y) := mem_filter.mpr ⟨sc.1,cy.symm⟩
    simp [by',cy,nxy] at dseq
    symm; apply eq_of_subset_of_card_le (insert_subset bmem (insert_subset pmem (singleton_subset_iff.mpr cmem)))
    rw [card_triple_eq_three_iff.mpr ⟨H.bp.ne,bc,pc⟩]; change d G B y ≤ 3; omega
  · rw [ite_eq_right cy]
    simp [by',cy,nxy] at dseq
    symm; apply eq_of_subset_of_card_le (insert_subset bmem (singleton_subset_iff.mpr pmem))
    rw [card_pair H.bp.ne]; change d G B y ≤ 2; omega

theorem disjoint_edges_weak (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q x y : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W) (full : U ⊆ special G B w)
    (xu : x ∈ U) (yu : y ∈ U) (xy : x ≠ y) (bad : ¬G.Adj x y) :
    (edges G (Bᶜ.erase w)).card ≤ h+1 := by
  classical
  let A := Bᶜ.erase w
  let X := special G B w
  have X4 := (card_le_card D.xCover).trans (card_union_le U W)
  rw [D.u2,D.w2] at X4
  change X.card ≤ 4 at X4
  have low : ∀ z ∈ A, z ∉ X → d G A z ≤ 1 := by
    intro z za zn; by_contra! hi; exact zn (mem_filter.mpr ⟨za,hi⟩)
  have hA : A.card = h := D.cardA
  have bound := edge_bound_from_high_subset G A X (filter_subset _ _) low
  have ecap := edges_le_choose G X
  change (edges G A).card ≤ h+1
  by_cases n4 : X.card=4
  · have ncl : ¬G.IsClique X := fun hcl => bad (hcl (full xu) (full yu) xy)
    have strict : (edges G X).card < X.card.choose 2 := by
      by_contra! big; exact ncl (isClique_of_edges_card_max G X big)
    rw [n4] at strict; change (edges G X).card < 6 at strict; omega
  · have cases : X.card=0 ∨ X.card=1 ∨ X.card=2 ∨ X.card=3 := by omega
    rcases cases with eq|eq|eq|eq <;> rw [eq] at ecap <;> (first | change (edges G X).card ≤ 0 at ecap | change (edges G X).card ≤ 1 at ecap | change (edges G X).card ≤ 3 at ecap) <;> omega

theorem swleaf_three_A (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q c : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W) (F : DisjointFacts G B w l r b p f q U W)
    (wo : ∀ k, G.Adj w k → k=l ∨ k=r) (sc : SwLeaf G B {l,r} b p f q c) :
    3 ≤ d G (Bᶜ.erase w) c := by
  have nb : c ≠ b := fun e => sc.2.2.1 (by simp [e])
  have nf : c ≠ f := fun e => sc.2.2.1 (by simp [e])
  have high := (F.hi c (D.res.opt.domain sc.1) nb nf).2
  have ds := d_split G B c
  have hn := sc.2.2.2
  have hw : w ∉ B := fun wb => notMem_erase _ _ (D.res.opt.domain wb)
  have wc : ¬ G.Adj w c := fun e => sc.2.1 (by simpa using wo c e)
  have eq := d_insert G (notMem_erase w Bᶜ) c
  rw [insert_erase (mem_compl.mpr hw)] at eq
  simp [wc] at eq
  omega

/-- A leaf missing the opposite U vertex yields the exact small-count
endpoint, the six-vertex threshold, and the A-edge estimate. -/
theorem actual_fullU_one_end (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q c x y : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ k ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G k)
    (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (dis : Disjoint U W) (full : U ⊆ special G B w)
    (sc : SwLeaf G B {l,r} b p f q c) (xu : x∈U) (yu : y∈U) (xy : x≠y)
    (cx : G.Adj c x) (cy : ¬G.Adj c y) :
    6 ≤ h ∧ (edges G (Bᶜ.erase w)).card ≤ h+1 ∧
      triangleCount G y ≤ (edges G (Bᶜ.erase w)).card+1 := by
  classical
  let A := Bᶜ.erase w
  have F := disjoint_facts G D inj lo
  have H := D.shape c sc.1 sc.2.1
  obtain ⟨nxy,yp,exacty⟩ := touch_other_exact G D sc xu yu xy cx
  rw [ite_eq_right cy] at exacty
  have notW : y ∉ W := disjoint_left.mp dis yu
  have cardI : (insert y W).card=3 := by rw [card_insert_of_notMem notW,D.w2]
  have I : insert y W ⊆ A := insert_subset (D.uA yu) D.wA
  have no : Disjoint (A.filter (G.Adj c)) (insert y W) := by
    apply disjoint_left.mpr
    intro z zc zi
    have cz := (mem_filter.mp zc).2
    rcases mem_insert.mp zi with rfl|zW
    · exact cy cz
    · exact F.avoidW c sc z zW cz
  have c3 := swleaf_three_A G D F wo sc
  have cap := card_le_card (union_subset (filter_subset (G.Adj c) A) I)
  rw [card_union_of_disjoint no,cardI] at cap
  change d G A c+3 ≤ A.card at cap
  have ca : A.card = h := D.cardA
  have h6 : 6 ≤ h := by change 3 ≤ d G A c at c3; omega
  refine ⟨h6,disjoint_edges_weak G D full xu yu xy nxy,?_⟩
  apply narrow_spike_triangles G (D.uA yu) ((H.nb y (H.UA yu)).2 yu).symm
  · intro k kn yk
    have yn : y ∉ B := mem_compl.mp (H.UA yu)
    have nw : k ≠ w := by
      rintro rfl
      have e := wo y yk.symm
      have yp' : y ∈ ({l,r}:Finset V) := by simpa using e
      exact yn (D.res.opt.pins yp')
    have kb : k ∈ B := by by_contra e; exact kn (mem_erase.mpr ⟨nw,mem_compl.mpr e⟩)
    have km : k ∈ B.filter (G.Adj y) := mem_filter.mpr ⟨kb,yk⟩
    simpa [exacty] using km
  · intro k ka yk bk
    have ku := (H.nb k (mem_erase.mp ka).2).1 bk
    have eqU : U={x,y} := (eq_of_subset_of_card_le (insert_subset xu (singleton_subset_iff.mpr yu)) (by simp [D.u2,xy])).symm
    rw [eqU] at ku
    rcases mem_insert.mp ku with rfl|ky
    · exact nxy yk.symm
    · exact yk.ne (mem_singleton.mp ky).symm

#print axioms actual_fullU_one_end
end Audit017.Unique
