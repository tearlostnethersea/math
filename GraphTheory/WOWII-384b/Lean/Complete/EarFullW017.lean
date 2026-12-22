import NoTight017
namespace Audit017.Unique
open Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- IV.5.2 line 196: if disjoint W is entirely special, a failed mate
exchange forces a pinned center, even when the two B-mates coincide. -/
theorem ear_fullW_center (G : SimpleGraph V) {A B U W P : Finset V} {b p f q c : V}
    (H : EarSwapShape G A B U W b p f q c)
    (pinHigh : ∀ y ∈ P, 3 ≤ d G Bᶜ y)
    (outLow : ∀ y ∈ B, y ∉ P → d G B y ≤ 1)
    (avoid : ∀ y ∈ B, y ∉ P → y ∉ ({b,p,f,q} : Finset V) → d G B y=1 → ∀ v ∈ W, ¬ G.Adj y v)
    (hdeg : ∀ y ∈ B, y ≠ b → y ≠ f → 4 ≤ d G univ y)
    (hτb : triangleCount G b = 2)
    (hinj : ∀ x ∈ B, ∀ y ∈ B, triangleCount G x = triangleCount G y → x=y)
    (hcU : U.card=2) (hcW : W.card=2) (hdis : Disjoint U W)
    (hno : ∀ v ∈ B, ∀ x ∈ A, ∀ y ∈ A, x≠y → ¬ Removable G (swapTwo B v x y))
    (hAll : ∀ v ∈ W, 2 ≤ d G Bᶜ v) :
    ∃ t ∈ P, t ∈ B ∧ t ≠ q ∧ ¬ G.Adj f t ∧ d G Bᶜ t = 3 ∧ (∀ v ∈ W, G.Adj t v) := by
  classical
  obtain ⟨v,w,hvw,hW⟩ := Finset.card_eq_two.mp hcW
  have hv : v ∈ W := hW ▸ (by simp)
  have hw : w ∈ W := hW ▸ (by simp)
  have hvA := H.WA hv; have hwA := H.WA hw
  have hBA : ∀ {z : V}, z ∈ B → z ∉ A := fun hz => Finset.disjoint_right.mp H.dis hz
  have hAB : ∀ {z : V}, z ∈ A → z ∉ B := fun hz => Finset.disjoint_left.mp H.dis hz
  have hBAc : B ⊆ Aᶜ := fun z hz => Finset.mem_compl.mpr (hBA hz)
  have diff := H.diff
  have hfv := (H.nf v hvA).2 hv
  have hfw := (H.nf w hwA).2 hw
  have hbw : ¬ G.Adj b w := fun e => Finset.disjoint_right.mp hdis hw ((H.nb w hwA).1 e)
  have hbv : ¬ G.Adj b v := fun e => Finset.disjoint_right.mp hdis hv ((H.nb v hvA).1 e)
  have hwb := fun e : G.Adj w b => hbw e.symm
  have hvb := fun e : G.Adj v b => hbv e.symm
  have hvw' : G.Adj v w := H.wClique hv hw hvw
  have h₁ := hno f H.fB v hvA w hwA hvw
  simp only [Removable,not_forall,not_le] at h₁
  obtain ⟨y,hyS,hyde⟩ := h₁
  have hd := swapTwo_d G H.fB (hAB hvA) (hAB hwA) hvw y
  have hyBf : y ∈ B.erase f := by
    rcases Finset.mem_insert.mp hyS with e | h
    · subst y; have := hAll v hv; simp [hfv,hvw'.symm] at hd; omega
    · rcases Finset.mem_insert.mp h with e | h
      · subst y; have := hAll w hw; simp [hfw,hvw'] at hd; omega
      · exact h
  obtain ⟨hyf,hyB⟩ := Finset.mem_erase.mp hyBf
  have hyb : y ≠ b := by
    intro e; subst y; rw [ite_eq_right hvb,ite_eq_right hwb] at hd
    have hx := d_split G B b
    have hdegB := (d_mono G hBAc b).trans H.outsideB.1
    have sub : U ⊆ Bᶜ.filter (G.Adj b) := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (hAB (H.UA hz)),(H.nb z (H.UA hz)).2 hz⟩
    have aux : U.card ≤ d G Bᶜ b := Finset.card_le_card sub
    omega
  by_cases ypin : y ∈ P
  · have hi := pinHigh y ypin
    have matchPin : d G Bᶜ y=3 ∧ G.Adj v y ∧ G.Adj w y ∧ ¬ G.Adj f y := by
      by_cases hvy : G.Adj v y <;> by_cases hwy : G.Adj w y <;> by_cases hfy : G.Adj f y <;> simp [hvy,hwy,hfy] at hd ⊢ <;> omega
    obtain ⟨yd,yv,yw,yf⟩ := matchPin
    refine ⟨y,ypin,hyB,(fun e => yf (e ▸ H.fq)),yf,yd,?_⟩
    intro k hk
    rw [hW] at hk
    rcases mem_insert.mp hk with rfl|hk
    · exact yv.symm
    · rcases mem_singleton.mp hk with rfl; exact yw.symm
  exfalso
  have h4 := hdeg y hyB hyb hyf
  have hdy := d_split G B y
  have hdy' := outLow y hyB ypin
  have hmatch : d G B y=1 ∧ d G Bᶜ y=3 ∧ G.Adj v y ∧ G.Adj w y ∧ ¬ G.Adj f y := by
    by_cases hvy : G.Adj v y <;> by_cases hwy : G.Adj w y <;> by_cases hfy : G.Adj f y <;> simp [hvy,hwy,hfy] at hd ⊢ <;> omega
  obtain ⟨hmatch,hyout,hvy,hwy,hnfy⟩ := hmatch
  have hnotq : y≠q := by intro e; apply hnfy; simpa [e] using H.fq
  have he : y=p := by
    by_contra e
    have hfour : y ∉ ({b,p,f,q} : Finset V) := by simp [hyb,e,hyf,hnotq]
    have hAy := (d_mono G hBAc y)
    exact avoid y hyB ypin hfour hmatch v hv hvy.symm
  subst y
  obtain ⟨s,t,hst,hU⟩ := Finset.card_eq_two.mp hcU
  have hs : s ∈ U := hU ▸ (by simp)
  have ht : t ∈ U := hU ▸ (by simp)
  have hex : ∃ z ∈ U, G.Adj z p := by
    by_cases h : G.Adj s p
    · exact ⟨s,hs,h⟩
    · exact ⟨t,ht,(H.uRescue s hs h t ht hst.symm).2⟩
  obtain ⟨z,hzU,hzp⟩ := hex
  have hzA := H.UA hzU
  have hzw : z ∉ W := Finset.disjoint_left.mp hdis hzU
  have hzv : z ≠ v := fun e => hzw (e ▸ hv)
  have hzw' : z ≠ w := fun e => hzw (e ▸ hw)
  have hbz := (H.nb z hzA).2 hzU
  have hneighborhood : univ.filter (G.Adj p) = {b,z,v,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl
      · exact H.bp.symm
      · exact hzp.symm
      · exact hvy.symm
      · exact hwy.symm
    · have hbz' := hbz.ne
      have hbv' : b ≠ v := fun e => hBA H.bB (e ▸ hvA)
      have hbw' : b ≠ w := fun e => hBA H.bB (e ▸ hwA)
      simp [hbz',hbv',hbw',hzv,hzw',hvw]
      change d G univ p ≤ 4; omega
  have hnz : ∀ k ∈ W, ¬ G.Adj k z := by
    intro k hk hkz
    have hkA := H.WA hk
    have hkp : G.Adj k p := by rw [hW] at hk; rcases Finset.mem_insert.mp hk with rfl|h; exact hvy; simpa [Finset.mem_singleton.mp h] using hwy
    have hfp : f ≠ p := by grind
    have hfail := H.noSwap k hkA f H.fB p H.pB hfp
    simp only [Removable,not_forall,not_le] at hfail
    obtain ⟨l,hlS,hld⟩ := hfail
    let T := (swapTwo A k f p)ᶜ
    have hkD : k ∈ T := by
      have h₁ := hBA H.fB; have h₂ := hBA H.pB; simp [T,swapTwo]; grind
    have hqD : q ∈ T := by simp [T,swapTwo]; have := hBA H.qB; grind
    have hbD : b ∈ T := by simp [T,swapTwo]; have := hBA H.bB; grind
    have hlA : l ∈ A.erase k := by
      rcases Finset.mem_insert.mp hlS with e | h
      · subst l
        have := witness2 G T f q k hqD hkD (by have := hBA H.qB; grind) H.fq ((H.nf k hkA).2 hk)
        change d G T f < 2 at hld; omega
      · rcases Finset.mem_insert.mp h with e|h
        · subst l
          have := witness2 G T p b k hbD hkD (by have := hBA H.bB; grind) H.bp.symm hkp.symm
          change d G T p < 2 at hld; omega
        · exact h
    obtain ⟨hlk,hlA⟩ := Finset.mem_erase.mp hlA
    have hlW : l ∉ W := by
      intro hW'
      have := witness2 G T l q k hqD hkD (by have := hBA H.qB; grind) (H.wq l hW') (H.wClique hW' hk hlk)
      change d G T l < 2 at hld; omega
    have ⟨_,hpl,hnkl⟩ := swapTwo_one_loss G hkA (hBA H.fB) (hBA H.pB) hfp H.remA hlA (fun h => hlW ((H.nf l hlA).1 h)) hld
    have hm : l ∈ univ.filter (G.Adj p) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpl⟩
    rw [hneighborhood] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have hbl := hBA H.bB
    have hlz : l=z := by grind
    exact hnkl (hlz ▸ hkz)
  have hzvw := hnz v hv
  have hzww := hnz w hw
  have hval := triangle_eq_edges G p
  rw [hneighborhood] at hval
  have hbz' := hbz.ne
  have hbv' : b ≠ v := fun e => hBA H.bB (e ▸ hvA)
  have hbw' : b ≠ w := fun e => hBA H.bB (e ▸ hwA)
  have es : (edges G {w}).card=0 := by have h := edges_le_choose G ({w} : Finset V); simpa using h
  rw [edges_insert_eq _ _ b (by simp [hbz',hbv',hbw']),edges_insert_eq _ _ z (by simp [hzv,hzw']),edges_insert_eq _ _ v (by simp [hvw]),es] at hval
  simp [d,Finset.filter_insert,Finset.filter_singleton,hbv,hbw,hbz,hvw',show ¬ G.Adj z v from (fun h => hzvw h.symm),show ¬ G.Adj z w from (fun h => hzww h.symm)] at hval
  exact H.bp.ne (hinj b H.bB p H.pB (by omega))

#print axioms ear_fullW_center
end Audit017.Unique
