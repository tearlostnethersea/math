import FourW017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- IV.5.2's h=4 free-side estimate, from the actual two-blocker data:
every noncentral B vertex has triangle count at most five. -/
theorem four_disjoint_free_le_five (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V}
    (D : EarDoubleData G B w l r 4 b p f q U W)
    (lr : l ≠ r) (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ z, G.Adj w z → z=l ∨ z=r)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (dis : Disjoint U W) : ∀ c ∈ B, c ∉ ({l,r}:Finset V) → triangleCount G c ≤ 5 := by
  classical
  let A := Bᶜ.erase w
  let X := special G B w
  let P : Finset V := {l,r}
  let C := B \ P
  have F := disjoint_facts G D inj tri
  have H := D.shape b F.bB F.bP
  have o := D.res.opt
  have wB : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have A4 : A.card=4 := D.cardA
  have B5 := D.cardB
  have xs : X ⊆ A := filter_subset _ _
  have lowA : ∀ z ∈ A, z ∉ X → d G A z ≤ 1 := by
    intro z za n; by_contra! hi; exact n (mem_filter.mpr ⟨za,hi⟩)
  obtain ⟨v,vW,vn⟩ := not_subset.mp (four_disjoint_W_not_full G D inj tri wl wr wo supp dis)
  have va : v ∈ A := D.wA vW
  have cap1 : X ⊆ A.erase v := fun x xx => mem_erase.mpr ⟨fun e => vn (e ▸ xx),xs xx⟩
  have xcap := card_le_card cap1
  have rc := card_erase_add_one va
  have x3 : X.card ≤ 3 := by omega
  by_cases small : X.card ≤ 2
  · have ea := edges_few_special G A X small lowA A Subset.rfl (card_pos.mp (by omega))
    intro c cb cp
    have t := D.cBound c cb cp
    change triangleCount G c ≤ max ((edges G A).card+2) 3 at t
    rw [le_max_iff] at t; omega
  have full : U ⊆ X := by
    by_contra dn
    obtain ⟨u,uU,un⟩ := not_subset.mp dn
    have ua : u ∈ A := D.uA uU
    have uv : u ≠ v := fun e => disjoint_left.mp dis uU (e ▸ vW)
    have s : X ⊆ (A.erase v).erase u := fun x xx => mem_erase.mpr ⟨fun e => un (e ▸ xx),cap1 xx⟩
    have xc := card_le_card s
    have e := card_erase_add_one (mem_erase.mpr ⟨uv,ua⟩)
    omega
  have xeq : X.card = 3 := by omega
  have xec := edges_le_choose G X
  rw [xeq] at xec
  change (edges G X).card ≤ 3 at xec
  have ec := edge_bound_from_high_subset G A X xs lowA
  have ea : (edges G A).card ≤ 4 := by omega
  have zero := four_no_swappable G D wo inj tri
  obtain ⟨t,_,pin⟩ := actual_fullU_no_touch G D inj tri wl wr wo supp dis full
    (fun c ⟨cb,cp,co,one⟩ => False.elim (zero c cb cp co one))
  obtain ⟨x,y,xy,ueq⟩ := card_eq_two.mp D.u2
  have xU : x ∈ U := by simp [ueq]
  have yU : y ∈ U := by simp [ueq]
  have xadj := pin.clique xU yU xy
  have xB := mem_compl.mp (H.UA xU)
  have yB := mem_compl.mp (H.UA yU)
  have missing := two_tri_blocker_edge_missing G D.bp ((H.nb x (H.UA xU)).2 xU)
    ((H.nb y (H.UA yU)).2 yU) xadj (fun e => xB (e ▸ D.pB)) (fun e => yB (e ▸ D.pB)) D.bCount
  obtain ⟨k,kU,missing⟩ : ∃ k ∈ U, ¬ G.Adj p k :=
    missing.elim (fun no => ⟨x,xU,fun e => no e.symm⟩) (fun no => ⟨y,yU,fun e => no e.symm⟩)
  have pFree : p ∉ P := fun pp => missing (pin.both p pp k kU)
  have pLow := (optimal_free_bounds o).2 p D.pB pFree
  have uniqueB : ∀ z ∈ B, G.Adj p z → z=b := fun z zb pz =>
    card_le_one.mp pLow z (mem_filter.mpr ⟨zb,pz⟩) b (mem_filter.mpr ⟨F.bB,D.bp.symm⟩)
  have wp : ¬ G.Adj w p := by intro e; rcases wo p e with rfl|rfl <;> simp [P] at pFree
  have Ac : Aᶜ = insert w B := by ext u; simp [A]
  have pout : d G Aᶜ p ≤ 1 := by rw [Ac,d_insert G wB]; simpa [wp] using pLow
  let I := A.filter (G.Adj p)
  have narrow : ∀ z ∉ A, G.Adj p z → d G I z ≤ 1 := by
    intro z za pz
    have zw : z ≠ w := fun e => wp (e ▸ pz.symm)
    have zb : z ∈ B := by by_contra nb; exact za (mem_erase.mpr ⟨zw,mem_compl.mpr nb⟩)
    have eq := uniqueB z zb pz
    subst z
    have s : I.filter (G.Adj b) ⊆ U.erase k := by
      intro u hu
      obtain ⟨ui,bu⟩ := mem_filter.mp hu
      obtain ⟨ua,pu⟩ := mem_filter.mp ui
      exact mem_erase.mpr ⟨fun e => missing (e ▸ pu),(H.nb u (mem_erase.mp ua).2).1 bu⟩
    have e := card_erase_add_one kU
    have up := card_le_card s
    change d G I b ≤ (U.erase k).card at up
    have := D.u2
    omega
  have pt := ordinary_local_cross G pout narrow
  have subI := card_le_card (edges_mono G (show I ⊆ A from filter_subset _ _))
  change triangleCount G p ≤ (edges G I).card + 1 at pt
  have p5 : triangleCount G p ≤ 5 := by omega
  have pc : P.card=2 := card_pair lr
  have cc := card_sdiff_add_card_eq_card (show P ⊆ B from o.pins)
  change C.card+P.card=B.card at cc
  have eqC : C = {b,f,p} := (eq_of_subset_of_card_le
    (insert_subset (show b ∈ C from mem_sdiff.mpr ⟨F.bB,F.bP⟩) (insert_subset (show f ∈ C from mem_sdiff.mpr ⟨F.fB,F.fP⟩)
      (singleton_subset_iff.mpr (show p ∈ C from mem_sdiff.mpr ⟨D.pB,pFree⟩))))
    (by rw [card_triple_eq_three_iff.mpr ⟨H.diff.2.1,D.bp.ne,Ne.symm H.diff.2.2.2.1⟩]; omega)).symm
  intro c cb cp
  have cm : c ∈ C := mem_sdiff.mpr ⟨cb,cp⟩
  rw [eqC] at cm
  simp only [mem_insert,mem_singleton] at cm
  have bt := D.bCount
  have ft := D.fCount
  rcases cm with rfl|rfl|rfl <;> omega

#print axioms four_disjoint_free_le_five
end Audit017.Unique
