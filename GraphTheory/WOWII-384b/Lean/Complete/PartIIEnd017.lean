import Disjoint017
import Intersect017
import PartIICount017
import Cubic017
namespace Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edge_bound_from_high_subset (G : SimpleGraph V) (A X : Finset V) (hXA : X ⊆ A)
    (hlow : ∀ z ∈ A, z ∉ X → d G A z ≤ 1) :
    (edges G A).card + X.card ≤ A.card + (edges G X).card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A = X
    · subst A; omega
    have hnot : ¬ A ⊆ X := fun h => he (Subset.antisymm h hXA)
    obtain ⟨z,hz,hnz⟩ := not_subset.mp hnot
    have hs : X ⊆ A.erase z := fun y hy => mem_erase.mpr ⟨fun e => hnz (e ▸ hy),hXA hy⟩
    have hm := ih (A.erase z) (erase_ssubset hz) hs
      (fun y hy hny => (d_mono G (erase_subset _ _) y).trans (hlow y (mem_of_mem_erase hy) hny))
    have hi := edges_insert_le G (A.erase z) z
    rw [insert_erase hz] at hi
    have hd := (d_mono G (erase_subset z A) z).trans (hlow z hz hnz)
    have hc := card_erase_of_mem hz
    have hc' := card_pos.mpr (show A.Nonempty from ⟨z,hz⟩)
    omega

/-- Final closure of the two-blocker obstruction on the concrete double
shape, not assuming the triangle bounds of lines 95–98. -/
theorem partII_double_shape_impossible (G : SimpleGraph V) (J A B U W X : Finset V)
    (b p f q : V) (m : ℕ)
    (H : DoubleShape G A B U W b p f q)
    (hmA : A.card = m) (hmB : B.card = m) (hJ : A ∪ B = J)
    (hcard : J.card = 2*m) (htri : ∀ x ∈ J, 2 ≤ triangleCount G x)
    (hinj : Set.InjOn (triangleCount G) J)
    (hU : U.card = 2) (hW : W.card = 2)
    (hτb : triangleCount G b = 2) (hτf : triangleCount G f = 3)
    (hcb : d G Bᶜ b = 2) (hcf : d G Bᶜ f = 2)
    (hdeg : ∀ y ∈ B, y ≠ b → y ≠ f → 4 ≤ d G univ y)
    (hcover : X ⊆ U ∪ W) (hX : X = A.filter (fun z => 2 ≤ d G Bᶜ z))
    (hcap : ∀ S ⊆ J, Removable G S → S.card ≤ m) :
    False := by
  classical
  have diff := H.diff
  simp at diff
  have incB : B ⊆ J := hJ ▸ subset_union_right
  have hfour : ({b,p,f,q} : Finset V) ⊆ B := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [H.bB,H.pB,H.fB,H.qB]
  have hmCard := card_le_card hfour
  have h4 : 4 ≤ m := by rw [hmB] at hmCard; simpa [*] using hmCard
  have Xsub : X ⊆ A := hX.symm ▸ filter_subset _ _
  have hnormal : ∀ x ∈ A, x ∉ X → d G Bᶜ x ≤ 1 := by
    intro x ha hn
    by_contra! Hbad
    exact hn (hX.symm ▸ mem_filter.mpr ⟨ha,Hbad⟩)
  have hnormalA : ∀ x ∈ A, x ∉ X → d G A x ≤ 1 :=
    fun x hx hn => (d_mono G (fun z hz => mem_compl.mpr (fun hzB =>
      disjoint_left.mp H.dis hz hzB)) x).trans (hnormal x hx hn)
  have hDegB : ∀ x ∈ B, d G B x ≤ 1 := fun x hx =>
    (d_mono G (fun z hz => mem_compl.mpr (fun hzA => disjoint_left.mp H.dis hzA hz)) _).trans (H.outsideB x hx)
  have hswB : ∀ v ∈ B, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Removable G (swapTwo B v x y) := by
    intro v hv x hx y hy hne hr
    have hSub : swapTwo B v x y ⊆ J := by
      intro z hz
      rw [← hJ]
      simp only [swapTwo,mem_insert,mem_erase] at hz
      rcases hz with rfl | rfl | hz
      exacts [mem_union_left _ hx,mem_union_left _ hy,mem_union_right _ hz.2]
    have hC := swapTwo_card hv (fun h => disjoint_left.mp H.dis hx h)
      (fun h => disjoint_left.mp H.dis hy h) hne
    have := hcap _ hSub hr
    omega
  have noFullW (hd : Disjoint U W) : ¬ W ⊆ X := by
    intro h
    apply W_not_all_exceptional G H hdeg hτb (fun x hx y hy => hinj (incB hx) (incB hy)) hU hW hd hswB
    intro x hx
    have hh : x ∈ A.filter (fun z => 2 ≤ d G Bᶜ z) := hX ▸ h hx
    exact (mem_filter.mp hh).2
  have hX3 : X.card ≤ 3 := by
    by_cases hd : Disjoint U W
    · have hsub : ¬ W ⊆ X := noFullW hd
      obtain ⟨z,hz,hzX⟩ := not_subset.mp hsub
      have ss : X ⊆ (U ∪ W).erase z := by
        intro x hx
        exact mem_erase.mpr ⟨fun eq => hzX (eq ▸ hx),hcover hx⟩
      have hC := card_le_card ss
      rw [card_erase_of_mem (mem_union_right U hz),card_union_of_disjoint hd,hU,hW] at hC
      omega
    · exact (partII_intersect_special G H hU hW (not_disjoint_iff_nonempty_inter.mp hd) hcover).1
  have hE := edge_bound_from_high_subset G A X Xsub hnormalA
  have hxEdges := edges_le_choose G X
  have hxE : (edges G X).card ≤ X.card := by
    apply hxEdges.trans
    have h : X.card = 0 ∨ X.card = 1 ∨ X.card = 2 ∨ X.card = 3 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> decide
  have he : (edges G A).card ≤ m := by omega
  have he4 : m = 4 → (edges G A).card ≤ m-1 := by
    intro h4e
    have hnot : ¬ G.IsNClique 3 X := by
      by_cases hd : Disjoint U W
      · intro hcl
        by_cases hU' : U ⊆ X
        · have hp3 : 3 ≤ d G Bᶜ p := by
            have hg := hdeg p H.pB (by grind) (by grind)
            have hd' := hDegB p H.pB
            have hh := d_split G B p
            omega
          apply partII_four_not_full_U G H (hmB.trans h4e) hU hW hd hp3
          · intro S hS hR
            rw [← h4e]
            exact hcap S (hJ ▸ hS) hR
          · intro z hz
            have hh : z ∈ A.filter (fun z => 2 ≤ d G Bᶜ z) := hX ▸ hU' hz
            exact (mem_filter.mp hh).2
        · obtain ⟨u,hu,huX⟩ := not_subset.mp hU'
          obtain ⟨v,hv,hvX⟩ := not_subset.mp (noFullW hd)
          have hne : u ≠ v := fun e => disjoint_left.mp hd hu (e.symm ▸ hv)
          have ss : X ⊆ ((U ∪ W).erase u).erase v := by
            intro x hx
            exact mem_erase.mpr ⟨fun e => hvX (e ▸ hx),
              mem_erase.mpr ⟨fun e => huX (e ▸ hx),hcover hx⟩⟩
          have hc := card_le_card ss
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_union_right U hv⟩),
            card_erase_of_mem (mem_union_left W hu),card_union_of_disjoint hd,hU,hW,hcl.card_eq] at hc
          omega
      · exact (partII_intersect_special G H hU hW (not_disjoint_iff_nonempty_inter.mp hd) hcover).2
    by_cases hx0 : X.card = 0
    · have hz : X = ∅ := card_eq_zero.mp hx0
      have hh : ∀ z ∈ A, z ∉ (∅ : Finset V) → d G A z ≤ 1 := by
        intro z hza hzn
        apply hnormalA z hza
        rwa [hz]
      have := edges_few_special G A ∅ (by simp) hh A (by rfl)
        (card_pos.mp (by omega))
      omega
    · have hXC : (edges G X).card + 1 ≤ X.card := by
        by_cases hx3 : X.card = 3
        · by_contra! hn
          apply hnot
          refine ⟨isClique_of_edges_card_max G X ?_,hx3⟩
          simp [hx3]
          omega
        · have h : X.card = 1 ∨ X.card = 2 := by omega
          rcases h with hh|hh <;> simp [hh] at hxEdges ⊢ <;> omega
      omega
  have hBb (y : V) (hy : y ∈ B) :
      triangleCount G y ≤ max ((edges G A).card + 2) (2*m-5) := by
    apply partII_b_upper G A W X U m h4 hmA H.WA hW hU.le hcover hnormalA y (H.outsideB _ hy)
    by_cases hb : y=b
    · left; simp [hb,hτb]
    by_cases hf : y=f
    · left; simp [hf,hτf]
    by_cases hbp : y=p
    · right; left
      intro z hz hzy
      have he : z = b := card_le_one.mp (H.outsideB y hy) z
        (mem_filter.mpr ⟨mem_compl.mpr hz,hzy⟩) b
        (mem_filter.mpr ⟨mem_compl.mpr (fun h => disjoint_left.mp H.dis h H.bB),hbp.symm ▸ H.bp.symm⟩)
      rw [he]
      exact (d_mono G (fun _ hz => mem_compl.mpr (fun h => disjoint_left.mp H.dis hz h)) b).trans hcb.le
    by_cases hfq : y=q
    · right; left
      intro z hz hzy
      have he : z = f := card_le_one.mp (H.outsideB y hy) z
        (mem_filter.mpr ⟨mem_compl.mpr hz,hzy⟩) f
        (mem_filter.mpr ⟨mem_compl.mpr (fun h => disjoint_left.mp H.dis h H.fB),hfq.symm ▸ H.fq.symm⟩)
      rw [he]
      exact (d_mono G (fun _ hz => mem_compl.mpr (fun h => disjoint_left.mp H.dis hz h)) f).trans hcf.le
    by_cases h0 : d G Aᶜ y = 0
    · right; left
      intro z hz he
      have : 0 < d G Aᶜ y := card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_compl.mpr hz,he⟩⟩
      omega
    right; right
    exact no_other_touches_W G H y hy (by simp [hb,hf,hbp,hfq]) (by have := H.outsideB y hy; omega)
  apply partII_two_count_contradiction G J A B X m h4 hcard hJ.ge htri hinj hX3 he he4 hBb
  · intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    exact (partII_a_upper G B m h4 hmB hDegB x (hnormal x ha hn)).1
  · intro hXeq x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    have hc : ¬ (x ∈ U ∧ x ∈ W) := by
      rintro ⟨hxu,hxw⟩
      have hI : 0 < (U ∩ W).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxu,hxw⟩⟩
      have hu := card_union_add_card_inter U W
      have he' := eq_of_subset_of_card_le hcover (by omega)
      exact hn (he'.symm ▸ mem_union_left W hxu)
    have hh := (partII_a_upper G B m h4 hmB hDegB x (hnormal x ha hn)).2
    by_cases hxu : x ∈ U
    · exact hh f H.fB q H.qB H.fq (fun h => hc ⟨hxu,(H.nf x ha).1 h.symm⟩)
    · exact hh b H.bB p H.pB H.bp (fun h => hxu ((H.nb x ha).1 h.symm))

#print axioms partII_double_shape_impossible
end Audit017.Pair
