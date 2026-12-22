import TwoBlock017
import Exchange017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The local geometry used in the two-cubic exchanges. U and W are the
two A-neighbors of b and f respectively; p and q are their B-mates. -/
structure EarSwapShape (G : SimpleGraph V) (A B U W : Finset V) (b p f q swappable : V) : Prop where
  dis : Disjoint A B
  bB : b ∈ B
  pB : p ∈ B
  fB : f ∈ B
  qB : q ∈ B
  diff : b ≠ p ∧ b ≠ f ∧ b ≠ q ∧ p ≠ f ∧ f ≠ q
  bp : G.Adj b p
  fq : G.Adj f q
  outsideB : d G Aᶜ b ≤ 1 ∧ d G Aᶜ f ≤ 1
  remA : Removable G A
  UA : U ⊆ A
  WA : W ⊆ A
  nb : ∀ z ∈ A, G.Adj b z ↔ z ∈ U
  nf : ∀ z ∈ A, G.Adj f z ↔ z ∈ W
  wq : ∀ z ∈ W, G.Adj z q
  wClique : G.IsClique W
  uRescue : ∀ z ∈ U, ¬ G.Adj z p → ∀ s ∈ U, s ≠ z → G.Adj s z ∧ G.Adj s p
  tightA : ∀ z ∈ A, G.Adj swappable z → d G Aᶜ z ≤ 2 → z ∈ U ∨ z ∈ W
  noSwap : ∀ v ∈ A, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ Removable G (swapTwo A v x y)

/-- Part II, line 85: no B-vertex outside the distinguished four, provided
it has an exterior-A mate, is adjacent to either K4 neighbor in W. -/
theorem ear_shape_avoids_W (G : SimpleGraph V) {A B U W : Finset V} {b p f q : V}
    (c : V) (H : EarSwapShape G A B U W b p f q c) (hc : c ∈ B)
    (hc4 : c ∉ ({b,p,f,q} : Finset V)) (hcdeg : d G Aᶜ c = 1) :
    ∀ v ∈ W, ¬ G.Adj c v := by
  classical
  have diff := H.diff
  simp at hc4
  have hBA : ∀ {z : V}, z ∈ B → z ∉ A := fun hz => Finset.disjoint_right.mp H.dis hz
  have hBAc : ∀ {z : V}, z ∈ B → z ∈ Aᶜ := fun hz => Finset.mem_compl.mpr (hBA hz)
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < d G Aᶜ c by omega)
  obtain ⟨hrC,hcr⟩ := Finset.mem_filter.mp hr
  have hrc : r ≠ c := hcr.ne.symm
  have hnb : ¬ G.Adj b c := by
    intro he
    have := Finset.card_le_one.mp (H.outsideB.1) c (Finset.mem_filter.mpr ⟨hBAc hc,he⟩) p (Finset.mem_filter.mpr ⟨hBAc H.pB,H.bp⟩)
    grind
  have hnf : ¬ G.Adj f c := by
    intro he
    have := Finset.card_le_one.mp (H.outsideB.2) c (Finset.mem_filter.mpr ⟨hBAc hc,he⟩) q (Finset.mem_filter.mpr ⟨hBAc H.qB,H.fq⟩)
    grind
  have hrb : r ≠ b := by intro h; apply hnb; simpa [h] using hcr.symm
  have hrf : r ≠ f := by intro h; apply hnf; simpa [h] using hcr.symm
  have outside : ∀ {v x y z : V}, z∉ A → z≠x → z≠y → z∈(swapTwo A v x y)ᶜ := by simp [swapTwo]; grind
  have removed : ∀ {v x y : V}, v ∈ A → x ∈ B → y ∈ B → v∈(swapTwo A v x y)ᶜ := by
    intro v x y hv hx hy; have := hBA hx; have := hBA hy; simp [swapTwo]; grind
  intro v hv hcv
  have hvA := H.WA hv
  have hfc : f ≠ c := by grind
  have fail := H.noSwap v hvA f H.fB c hc hfc
  simp only [Removable,not_forall,not_le] at fail
  obtain ⟨z,hzm,hzd⟩ := fail
  have hvD := removed hvA H.fB hc
  have hcD : r ∈ (swapTwo A v f c)ᶜ := outside (Finset.mem_compl.mp hrC) hrf hrc
  have hqD : q ∈ (swapTwo A v f c)ᶜ := outside (hBA H.qB) (by grind) (by grind)
  have hqv : q ≠ v := by have := hBA H.qB; grind
  have hrv : r ≠ v := by have := Finset.mem_compl.mp hrC; grind
  have hzA : z ∈ A.erase v := by
    rcases Finset.mem_insert.mp hzm with ez|h
    · subst z
      have := witness2 G _ f q v hqD hvD hqv H.fq ((H.nf v hvA).2 hv)
      omega
    · rcases Finset.mem_insert.mp h with ez|h
      · subst z
        have := witness2 G _ c r v hcD hvD hrv hcr hcv; omega
      · exact h
  have hzv := (Finset.mem_erase.mp hzA).1
  have hz := Finset.mem_of_mem_erase hzA
  have hzW : z ∉ W := by
    intro hw
    have := witness2 G _ z q v hqD hvD hqv (H.wq z hw) (H.wClique hw hv hzv)
    omega
  have hzf : ¬ G.Adj f z := fun he => hzW ((H.nf z hz).1 he)
  obtain ⟨htight,hcz,_⟩ := swapTwo_one_loss G hvA (hBA H.fB) (hBA hc) hfc H.remA hz hzf hzd
  have hzU := (H.tightA z hz hcz htight.le).resolve_right hzW
  have hzb := ((H.nb z hz).2 hzU).symm
  have hbc : b ≠ c := by grind
  have hznp : ¬ G.Adj z p := by
    intro hp
    have := tight_two_exhaust G htight.le (hBAc H.bB) (hBAc hc) hbc hzb hcz.symm p (hBAc H.pB) hp
    grind
  apply H.noSwap z hz b H.bB c hc hbc
  intro s hs
  have hzD := removed hz H.bB hc
  have hpD : p ∈ (swapTwo A z b c)ᶜ := outside (hBA H.pB) (by grind) (by grind)
  have hznp' : p ≠ z := by have := hBA H.pB; grind
  rcases Finset.mem_insert.mp hs with es|hs
  · subst s
    exact witness2 G _ b p z hpD hzD hznp' H.bp hzb.symm
  · rcases Finset.mem_insert.mp hs with es|hs
    · subst s
      have hrD : r ∈ (swapTwo A z b c)ᶜ := outside (Finset.mem_compl.mp hrC) hrb hrc
      exact witness2 G _ c r z hrD hzD (by have := Finset.mem_compl.mp hrC; grind) hcr hcz
    · obtain ⟨hsz,hsA⟩ := Finset.mem_erase.mp hs
      by_cases hu : s ∈ U
      · obtain ⟨hsz',hsp⟩ := H.uRescue z hzU hznp s hu hsz
        exact witness2 G _ s p z hpD hzD hznp' hsp hsz'
      by_cases hw : s ∈ W
      · have hfD : f ∈ (swapTwo A z b c)ᶜ := outside (hBA H.fB) (by grind) (by grind)
        have hqD : q ∈ (swapTwo A z b c)ᶜ := outside (hBA H.qB) (by grind) (by grind)
        exact witness2 G _ s f q hfD hqD H.fq.ne ((H.nf s hsA).2 hw).symm (H.wq s hw)
      by_contra! hbad
      have hbs : ¬ G.Adj b s := fun h => hu ((H.nb s hsA).1 h)
      have h := swapTwo_one_loss G hz (hBA H.bB) (hBA hc) hbc H.remA hsA hbs hbad
      exact (H.tightA s hsA h.2.1 h.1.le).elim hu hw

#print axioms ear_shape_avoids_W
end Audit017.Unique
