import Exchange017
namespace Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Part II line 89: overlap v forces a distinct witness in U outside W;
it has exactly two old external neighbors and is not adjacent to v. -/
theorem intersect_failure_witness (G : SimpleGraph V) {A B U W : Finset V}
    {b p f q : V} (H : DoubleShape G A B U W b p f q) {v : V}
    (hu : v ∈ U) (hw : v ∈ W) :
    ∃ z ∈ U, z ∉ W ∧ d G Aᶜ z = 2 ∧ ¬ G.Adj v z := by
  classical
  have diff := H.diff
  simp at diff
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

theorem partII_neighbor_pairs_ne (G : SimpleGraph V) {A B U W : Finset V} {b p f q : V}
    (H : DoubleShape G A B U W b p f q) (hu : U.Nonempty) : U ≠ W := by
  intro eq
  obtain ⟨v,hv⟩ := hu
  obtain ⟨z,hz,hn,_,_⟩ := intersect_failure_witness G H hv (eq ▸ hv)
  exact hn (eq ▸ hz)

/-- For overlapping pairs, there are at most three special vertices, and
their induced graph is not a triangle. -/
theorem partII_intersect_special (G : SimpleGraph V) {A B U W X : Finset V} {b p f q : V}
    (H : DoubleShape G A B U W b p f q) (hu : U.card = 2) (hw : W.card = 2)
    (hover : (U ∩ W).Nonempty) (hs : X ⊆ U ∪ W) :
    X.card ≤ 3 ∧ ¬ G.IsNClique 3 X := by
  classical
  obtain ⟨v,hv⟩ := hover
  obtain ⟨hvU,hvW⟩ := mem_inter.mp hv
  obtain ⟨z,hzU,hznW,_,hn⟩ := intersect_failure_witness G H hvU hvW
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

/-- The closing exchange in the four-by-four case, line 93. -/
theorem partII_four_not_full_U (G : SimpleGraph V) {A B U W : Finset V}
    {b p f q : V} (H : DoubleShape G A B U W b p f q)
    (hb4 : B.card = 4) (hU : U.card = 2) (hW : W.card = 2)
    (hUW : Disjoint U W) (hp : 3 ≤ d G Bᶜ p)
    (hcap : ∀ S ⊆ A ∪ B, Removable G S → S.card ≤ 4)
    (hx : ∀ z ∈ U, 2 ≤ d G Bᶜ z) : False := by
  classical
  let T := (B.erase b) ∪ U
  have hsub : T ⊆ A ∪ B := by
    intro x hx
    exact (mem_union.mp hx).elim (fun h => mem_union_right _ (mem_of_mem_erase h))
      (fun h => mem_union_left _ (H.UA h))
  have hUd : Disjoint (B.erase b) U := by
    apply disjoint_left.mpr
    intro x h1 h2
    exact disjoint_left.mp H.dis (H.UA h2) (mem_of_mem_erase h1)
  have hTcard : T.card = 5 := by
    change ((B.erase b) ∪ U).card = 5
    rw [card_union_of_disjoint hUd,card_erase_of_mem H.bB,hb4,hU]
  have hUc : U ⊆ Bᶜ := fun z hz =>
    mem_compl.mpr (fun h => disjoint_left.mp H.dis (H.UA hz) h)
  have bC : b ∉ Bᶜ \ U := fun h => (mem_compl.mp (mem_sdiff.mp h).1) H.bB
  have eq : Tᶜ = insert b (Bᶜ \ U) := by
    ext z
    by_cases zb : z = b
    · subst z
      have hn : b ∉ U := fun h => (mem_compl.mp (hUc h)) H.bB
      simp [T,hn]
    · simp [T,zb]
  have change_d (z : V) : d G Tᶜ z + d G U z =
      d G Bᶜ z + (if G.Adj b z then 1 else 0) := by
    have he : (Bᶜ \ U).filter (G.Adj z) = (Bᶜ.filter (G.Adj z)) \ (U.filter (G.Adj z)) := by
      ext v; simp; tauto
    have hs : U.filter (G.Adj z) ⊆ Bᶜ.filter (G.Adj z) :=
      fun v hv => mem_filter.mpr ⟨hUc (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
    have hec := card_sdiff_add_card_eq_card hs
    rw [← he] at hec
    change d G (Bᶜ \ U) z + d G U z = d G Bᶜ z at hec
    rw [eq,d_insert G bC]
    omega
  have allB : ({b,p,f,q} : Finset V) = B := by
    have diff := H.diff
    simp at diff
    have sub : ({b,p,f,q} : Finset V) ⊆ B := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [H.bB,H.pB,H.fB,H.qB]
    apply eq_of_subset_of_card_le sub
    rw [hb4]
    simp [*]
  have hWT : W ⊆ Tᶜ := by
    intro z hz
    refine mem_compl.mpr ?_
    intro ht
    rcases mem_union.mp ht with h | h
    · exact (mem_compl.mp (show z ∈ Bᶜ from mem_compl.mpr
        (fun hB => disjoint_left.mp H.dis (H.WA hz) hB))) (mem_of_mem_erase h)
    · exact disjoint_left.mp hUW h hz
  have fW : W ⊆ Tᶜ.filter (G.Adj f) := fun z hz =>
    mem_filter.mpr ⟨hWT hz,(H.nf z (H.WA hz)).2 hz⟩
  have qW : W ⊆ Tᶜ.filter (G.Adj q) := fun z hz =>
    mem_filter.mpr ⟨hWT hz,(H.wq z hz).symm⟩
  have hr : Removable G T := by
    intro z hz
    rcases mem_union.mp hz with h | hu
    · have hzB := mem_of_mem_erase h
      have hz4 : z ∈ ({b,p,f,q} : Finset V) := allB.symm ▸ hzB
      simp only [mem_insert,mem_singleton] at hz4
      rcases hz4 with hz | hz | hz | hz
      · exact False.elim ((mem_erase.mp h).1 hz)
      · subst z
        have hd := change_d p
        have hu : d G U p ≤ 2 := by rw [← hU]; exact card_filter_le ..
        simp [H.bp] at hd
        omega
      · subst z
        have hc := card_le_card fW
        rw [hW] at hc
        exact hc
      · subst z
        have hc := card_le_card qW
        rw [hW] at hc
        exact hc
    · have hZU : d G U z ≤ 1 := by
        have hs : U.filter (G.Adj z) ⊆ U.erase z := fun x hh =>
          mem_erase.mpr ⟨(mem_filter.mp hh).2.ne.symm,(mem_filter.mp hh).1⟩
        have hh := card_le_card hs
        rw [card_erase_of_mem hu,hU] at hh
        exact hh
      have hOld := hx z hu
      have hd := change_d z
      simp [(H.nb z (H.UA hu)).2 hu] at hd
      omega
  have h := hcap T hsub hr
  omega

#print axioms intersect_failure_witness
#print axioms partII_neighbor_pairs_ne
#print axioms partII_intersect_special
#print axioms partII_four_not_full_U
end Audit017.Pair
