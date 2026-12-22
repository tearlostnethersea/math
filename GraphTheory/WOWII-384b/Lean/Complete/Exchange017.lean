import PartII017
namespace Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def swapTwo (A : Finset V) (v x y : V) := insert x (insert y (A.erase v))

omit [Fintype V] in
theorem swapTwo_card {A : Finset V} {v x y : V} (hv : v ∈ A) (hx : x ∉ A)
    (hy : y ∉ A) (hxy : x ≠ y) : (swapTwo A v x y).card = A.card+1 := by
  classical
  have hy' : y ∉ A.erase v := fun h => hy (Finset.mem_of_mem_erase h)
  have hx' : x ∉ insert y (A.erase v) := by simp [hx,hxy]
  rw [swapTwo,Finset.card_insert_of_notMem hx',Finset.card_insert_of_notMem hy',Finset.card_erase_of_mem hv]
  have := Finset.card_pos.mpr ⟨v,hv⟩; omega

theorem swapTwo_d (G : SimpleGraph V) {A : Finset V} {v x y : V} (hv : v ∈ A)
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) (z : V) :
    d G (swapTwo A v x y)ᶜ z + (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) =
    d G Aᶜ z + (if G.Adj v z then 1 else 0) := by
  classical
  let T := (swapTwo A v x y)ᶜ
  have hx' : x ∉ T := by simp [T,swapTwo]
  have hy' : y ∉ insert x T := by simp [T,hxy.symm,swapTwo]
  have he : insert y (insert x T) = insert v Aᶜ := by
    ext j; simp [T,swapTwo]; grind
  have hd := congrArg (fun s => d G s z) he
  rw [d_insert G hy',d_insert G hx',d_insert G (by simpa using hv : v ∉ Aᶜ)] at hd
  exact hd

omit [Fintype V] [DecidableEq V] in
/-- Two actual outside neighbors suffice; no search in the vertex set. -/
theorem witness2 (G : SimpleGraph V) (T : Finset V) (z p q : V)
    (hp : p ∈ T) (hq : q ∈ T) (hne : p ≠ q) (h1 : G.Adj z p) (h2 : G.Adj z q) :
    2 ≤ d G T z := by
  by_contra! hh
  exact hne (Finset.card_le_one.mp (by change d G T z ≤ 1; omega) p (Finset.mem_filter.mpr ⟨hp,h1⟩) q (Finset.mem_filter.mpr ⟨hq,h2⟩))

/-- A failed two-for-one exchange with one lost old neighbor certifies a tight
old degree of two; with no lost old neighbor failure is impossible. -/
theorem swapTwo_one_loss (G : SimpleGraph V) {A : Finset V} {v x y z : V}
    (hv : v ∈ A) (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
    (hrem : Removable G A) (hz : z ∈ A) (hnx : ¬ G.Adj x z)
    (hfail : d G (swapTwo A v x y)ᶜ z < 2) : d G Aᶜ z = 2 ∧ G.Adj y z ∧ ¬ G.Adj v z := by
  have h := swapTwo_d G hv hx hy hxy z
  have := hrem z hz; simp [hnx] at h
  split at h <;> split at h <;> simp_all <;> omega

omit [Fintype V] in
/-- A 2-neighborhood is exhausted by any two distinct displayed neighbors. -/
theorem tight_two_exhaust (G : SimpleGraph V) {T : Finset V} {z p q : V}
    (hcard : d G T z ≤ 2) (hp : p ∈ T) (hq : q ∈ T) (hne : p ≠ q)
    (h1 : G.Adj z p) (h2 : G.Adj z q) :
    ∀ r ∈ T, G.Adj z r → r=p ∨ r=q := by
  classical
  have hi : ({p,q} : Finset V) ⊆ T.filter (G.Adj z) := Finset.insert_subset (Finset.mem_filter.mpr ⟨hp,h1⟩) (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hq,h2⟩))
  have eq := Finset.eq_of_subset_of_card_le hi (by simpa [hne,d] using hcard)
  intro r hr he
  have h : r ∈ ({p,q} : Finset V) := eq ▸ Finset.mem_filter.mpr ⟨hr,he⟩
  simpa using h
/-- The local geometry used in the two-cubic exchanges. U and W are the
two A-neighbors of b and f respectively; p and q are their B-mates. -/
structure DoubleShape (G : SimpleGraph V) (A B U W : Finset V) (b p f q : V) : Prop where
  dis : Disjoint A B
  bB : b ∈ B
  pB : p ∈ B
  fB : f ∈ B
  qB : q ∈ B
  diff : [b,p,f,q].Pairwise (· ≠ ·)
  bp : G.Adj b p
  fq : G.Adj f q
  outsideB : ∀ z ∈ B, d G Aᶜ z ≤ 1
  remA : Removable G A
  UA : U ⊆ A
  WA : W ⊆ A
  nb : ∀ z ∈ A, G.Adj b z ↔ z ∈ U
  nf : ∀ z ∈ A, G.Adj f z ↔ z ∈ W
  wq : ∀ z ∈ W, G.Adj z q
  wClique : G.IsClique W
  uRescue : ∀ z ∈ U, ¬ G.Adj z p → ∀ s ∈ U, s ≠ z → G.Adj s z ∧ G.Adj s p
  tightA : ∀ z ∈ A, d G Aᶜ z ≤ 2 → z ∈ U ∨ z ∈ W
  noSwap : ∀ v ∈ A, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ Removable G (swapTwo A v x y)

/-- Part II, line 85: no B-vertex outside the distinguished four, provided
it has an exterior-A mate, is adjacent to either K4 neighbor in W. -/
theorem no_other_touches_W (G : SimpleGraph V) {A B U W : Finset V} {b p f q : V}
    (H : DoubleShape G A B U W b p f q) (c : V) (hc : c ∈ B)
    (hc4 : c ∉ ({b,p,f,q} : Finset V)) (hcdeg : d G Aᶜ c = 1) :
    ∀ v ∈ W, ¬ G.Adj c v := by
  classical
  have diff := H.diff
  simp at hc4 diff
  have hBA : ∀ {z : V}, z ∈ B → z ∉ A := fun hz => Finset.disjoint_right.mp H.dis hz
  have hBAc : ∀ {z : V}, z ∈ B → z ∈ Aᶜ := fun hz => Finset.mem_compl.mpr (hBA hz)
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < d G Aᶜ c by omega)
  obtain ⟨hrC,hcr⟩ := Finset.mem_filter.mp hr
  have hrc : r ≠ c := hcr.ne.symm
  have hnb : ¬ G.Adj b c := by
    intro he
    have := Finset.card_le_one.mp (H.outsideB b H.bB) c (Finset.mem_filter.mpr ⟨hBAc hc,he⟩) p (Finset.mem_filter.mpr ⟨hBAc H.pB,H.bp⟩)
    grind
  have hnf : ¬ G.Adj f c := by
    intro he
    have := Finset.card_le_one.mp (H.outsideB f H.fB) c (Finset.mem_filter.mpr ⟨hBAc hc,he⟩) q (Finset.mem_filter.mpr ⟨hBAc H.qB,H.fq⟩)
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
  have hzU := (H.tightA z hz htight.le).resolve_right hzW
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
      exact (H.tightA s hsA h.1.le).elim hu hw

#print axioms no_other_touches_W
end Audit017.Pair
