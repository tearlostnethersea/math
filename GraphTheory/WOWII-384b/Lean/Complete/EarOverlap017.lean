import NoTight017
import PartIIEnd017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- For unique-ear IV.5.1, the overlap exchange (including a shared B-mate): overlap v forces a distinct witness in U outside W;
it has exactly two old external neighbors and is not adjacent to v. -/
theorem ear_intersect_failure_witness (G : SimpleGraph V) {A B U W : Finset V}
    {b p f q c : V} (H : EarSwapShape G A B U W b p f q c) {v : V}
    (hu : v ∈ U) (hw : v ∈ W) :
    ∃ z ∈ U, z ∉ W ∧ d G Aᶜ z = 2 ∧ ¬ G.Adj v z := by
  classical
  have diff := H.diff
  have hBA : ∀ {x : V}, x ∈ B → x ∉ A := fun hx => disjoint_right.mp H.dis hx
  have hv : v ∈ A := H.UA hu
  have hbf : b ≠ f := by grind
  have fail := H.noSwap v hv b H.bB f H.fB hbf
  simp only [Removable,not_forall,not_le] at fail
  obtain ⟨z,hz,hbad⟩ := fail
  have hvD : v ∈ (swapTwo A v b f)ᶜ := by
    have hbA := hBA H.bB; have hfA := hBA H.fB
    simp [swapTwo]
    grind
  have hpD : p ∈ (swapTwo A v b f)ᶜ := by
    have hpA := hBA H.pB
    simp [swapTwo]
    grind
  have hqD : q ∈ (swapTwo A v b f)ᶜ := by
    have hqA := hBA H.qB
    simp [swapTwo]
    grind
  have hpv : p ≠ v := fun h => hBA H.pB (h ▸ hv)
  have hqv : q ≠ v := fun h => hBA H.qB (h ▸ hv)
  have hzOld : z ∈ A.erase v := by
    rcases mem_insert.mp hz with ez | hz
    · subst z
      have := witness2 G _ b p v hpD hvD hpv H.bp ((H.nb v hv).2 hu)
      omega
    · rcases mem_insert.mp hz with ez | hz
      · subst z
        have := witness2 G _ f q v hqD hvD hqv H.fq ((H.nf v hv).2 hw)
        omega
      · exact hz
  obtain ⟨hzv,hzA⟩ := mem_erase.mp hzOld
  have hnW : z ∉ W := by
    intro hzW
    have := witness2 G _ z q v hqD hvD hqv (H.wq z hzW) (H.wClique hzW hw hzv)
    omega
  have hnf : ¬ G.Adj f z := fun h => hnW ((H.nf z hzA).1 h)
  obtain ⟨hd,hbz,hvZ⟩ := swapTwo_one_loss G hv (hBA H.fB) (hBA H.bB)
    hbf.symm H.remA hzA hnf (by simpa [swapTwo,Finset.insert_comm] using hbad)
  exact ⟨z,(H.nb z hzA).1 hbz,hnW,hd,hvZ⟩

theorem ear_neighbor_pairs_ne (G : SimpleGraph V) {A B U W : Finset V} {b p f q c : V}
    (H : EarSwapShape G A B U W b p f q c) (hu : U.Nonempty) : U ≠ W := by
  intro eq
  obtain ⟨v,hv⟩ := hu
  obtain ⟨z,hz,hn,_,_⟩ := ear_intersect_failure_witness G H hv (eq ▸ hv)
  exact hn (eq ▸ hz)

/-- For overlapping pairs, there are at most three special vertices, and
their induced graph is not a triangle. -/
theorem ear_intersect_special (G : SimpleGraph V) {A B U W X : Finset V} {b p f q c : V}
    (H : EarSwapShape G A B U W b p f q c) (hu : U.card = 2) (hw : W.card = 2)
    (hover : (U ∩ W).Nonempty) (hs : X ⊆ U ∪ W) :
    X.card ≤ 3 ∧ ¬ G.IsNClique 3 X := by
  classical
  obtain ⟨v,hv⟩ := hover
  obtain ⟨hvU,hvW⟩ := mem_inter.mp hv
  obtain ⟨z,hzU,hznW,_,hn⟩ := ear_intersect_failure_witness G H hvU hvW
  have hi := card_pos.mpr (show (U ∩ W).Nonempty from ⟨v,hv⟩)
  have uc := card_union_add_card_inter U W
  have huc : (U ∪ W).card ≤ 3 := by omega
  have hsc := card_le_card hs
  refine ⟨hsc.trans huc,?_⟩
  intro hTri
  have xe := eq_of_subset_of_card_le hs (by rw [hTri.card_eq]; exact huc)
  have hvX : v ∈ X := xe ▸ mem_union_left W hvU
  have hzX : z ∈ X := xe ▸ mem_union_left W hzU
  exact hn (hTri.isClique hvX hzX (fun e => hznW (e ▸ hvW)))


/-- In the overlap branch the A-induced edge set is a forest numerically:
at most |A|−1 edges. The estimate is for A without the ear. -/
theorem nonclique_three_edges_lt_order (G : SimpleGraph V) {A X : Finset V} (xa : X ⊆ A)
    (an : A.Nonempty) (low : ∀ u ∈ A, u ∉ X → d G A u ≤ 1) (x3 : X.card ≤ 3)
    (ncl : ¬ G.IsNClique 3 X) : (edges G A).card < A.card := by
  classical
  by_cases xl : X.card ≤ 2
  · exact edges_few_special G A X xl low A Subset.rfl an
  have xeq : X.card = 3 := by omega
  have le := edges_le_choose G X
  rw [xeq] at le; change (edges G X).card ≤ 3 at le
  have lt : (edges G X).card < 3 := by
    by_contra! big
    have ec : (edges G X).card = X.card.choose 2 := by rw [xeq]; change _=3; omega
    exact ncl ⟨isClique_of_edges_card_max G X ec.ge,xeq⟩
  have hi := edge_bound_from_high_subset G A X xa low
  omega

/-- A vertex seeing only p,b outside A, with b seeing no internal neighbor of z,
has at most e(A)+1 triangles. Key IV.5.1 cap, using the missing edge incident
with z rather than treating e(A) and d_A(z) as independent. -/
theorem narrow_spike_triangles (G : SimpleGraph V) {A : Finset V} {z b p : V}
    (za : z ∈ A) (_bz : G.Adj z b)
    (outside : ∀ u ∉ A, G.Adj z u → u=b ∨ u=p)
    (no_common : ∀ u ∈ A, G.Adj z u → ¬ G.Adj b u) : triangleCount G z ≤ (edges G A).card + 1 := by
  classical
  let I := A.filter (G.Adj z)
  let N := univ.filter (G.Adj z)
  have sub : N ⊆ insert b (insert p I) := by
    intro u un
    obtain ⟨_,zu⟩ := mem_filter.mp un
    by_cases ua : u ∈ A
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨ua,zu⟩))
    rcases outside u ua zu with rfl|rfl <;> simp
  have fi : (insert p I).filter (G.Adj b) ⊆ {p} := by
    intro u hu
    obtain ⟨un,bu⟩ := mem_filter.mp hu
    rcases mem_insert.mp un with rfl|ui
    · simp
    · exact False.elim (no_common u (mem_filter.mp ui).1 (mem_filter.mp ui).2 bu)
  have i1 : d G (insert p I) b ≤ 1 := by simpa [d] using card_le_card fi
  have ix : z ∉ I := by simp [I]
  have zi := edges_insert_exact G ix
  have di : d G I z = I.card := by
    change (I.filter (G.Adj z)).card = I.card
    rw [Finset.filter_eq_self.mpr (fun u hu => (mem_filter.mp hu).2)]
  have iA : insert z I ⊆ A := insert_subset za (filter_subset _ _)
  have iBound := card_le_card (edges_mono G iA)
  have ip : d G I p ≤ I.card := card_filter_le _ _
  have small := edges_insert_le G I p
  have big := ((triangle_le_edges G z).trans (card_le_card (edges_mono G sub))).trans
    (edges_insert_le G (insert p I) b)
  omega

#print axioms ear_intersect_failure_witness
#print axioms narrow_spike_triangles
end Audit017.Unique
