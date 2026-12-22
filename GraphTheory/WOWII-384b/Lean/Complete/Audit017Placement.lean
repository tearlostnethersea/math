import Audit017Root
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- No triangle of the graph has all its vertices in this chosen region. -/
def NoTri (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z

omit [Fintype V] in
theorem two_neighbors_in (G : SimpleGraph V) {x y z : V} {S : Finset V}
    (hy : y ∈ S) (hz : z ∈ S) (ey : G.Adj x y) (ez : G.Adj x z) (hne : y ≠ z) :
    2 ≤ d G S x := by
  classical
  have h : ({y,z} : Finset V) ⊆ S.filter (G.Adj x) := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_filter.mpr ⟨hy,ey⟩
    · obtain rfl := mem_singleton.mp hu
      exact mem_filter.mpr ⟨hz,ez⟩
  simpa [d,hne] using card_le_card h

omit [Fintype V] in
theorem noTri_of_free_degree_le_one (G : SimpleGraph V) {B K : Finset V}
    (hk : NoTri G K) (hf : ∀ x ∈ B, x ∉ K → d G B x ≤ 1) : NoTri G B := by
  intro x hx y hy z hz xy xz yz
  have pick (u v s : V) (hu : u ∈ B) (hv : v ∈ B) (hs : s ∈ B)
      (uv : G.Adj u v) (us : G.Adj u s) (vs : G.Adj v s) : u ∈ K := by
    by_contra bad
    have hh := hf u hu bad
    have h2 := two_neighbors_in G hv hs uv us vs.ne
    omega
  exact hk x (pick x y z hx hy hz xy xz yz) y (pick y x z hy hx hz xy.symm yz xz)
    z (pick z x y hz hx hy xz.symm yz.symm xy) xy xz yz

/-- A high vertex on a triangle-free side with a degree-two external neighbor
has a second external neighbor. If not, every other neighbor is forced to be
the other neighbor of the ear, contradicting high degree. -/
theorem noTri_external_ear (G : SimpleGraph V)
    (hS : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    {B : Finset V} (hn : NoTri G B) {x w : V}
    (hx : x ∈ B) (hHigh : 3 ≤ d G univ x) (hw : w ∉ B)
    (xw : G.Adj x w) (hLow : d G univ w ≤ 2) : 2 ≤ d G Bᶜ x := by
  classical
  by_contra! small
  have sole (y : V) (hxy : G.Adj x y) (hy : y ∉ B) : y = w :=
    card_le_one.mp (by change d G Bᶜ x ≤ 1; omega)
      y (mem_filter.mpr ⟨mem_compl.mpr hy,hxy⟩)
      w (mem_filter.mpr ⟨mem_compl.mpr hw,xw⟩)
  let N := univ.filter (G.Adj w)
  have xN : x ∈ N := mem_filter.mpr ⟨mem_univ _, xw.symm⟩
  have hsub : univ.filter (G.Adj x) ⊆ insert w (N.erase x) := by
    intro y hy
    have xy := (mem_filter.mp hy).2
    by_cases e : y = w
    · simp [e]
    have yB : y ∈ B := by by_contra bad; exact e (sole y xy bad)
    obtain ⟨z,xz,yz⟩ := hS x y xy
    have nz : z ∉ B := fun hz => hn x hx y yB z hz xy xz yz
    obtain rfl := sole z xz nz
    exact mem_insert_of_mem (mem_erase.mpr ⟨xy.ne', mem_filter.mpr ⟨mem_univ _,yz.symm⟩⟩)
  have h := card_le_card hsub
  have hi := card_insert_le w (N.erase x)
  have he := card_erase_of_mem xN
  change d G univ x ≤ _ at h
  change N.card ≤ 2 at hLow
  omega

/-- Reserve ears on either side. The A-side protected vertices have two
specified guaranteed exterior neighbors; the B-side protected vertices
induce no triangle and see a degree-two exterior vertex. This one split
handles arbitrary many ears, without graph enumeration. -/
theorem placement_extension (G : SimpleGraph V)
    (hS : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (R PA PB KA KB : Finset V)
    (hi : ∀ x ∈ R, 3 ≤ d G univ x)
    (hpa : Removable G PA) (hpb : Removable G PB)
    (paR : Disjoint PA R) (pbR : Disjoint PB R)
    (aR : KA ⊆ R) (bR : KB ⊆ R) (ab : Disjoint KA KB)
    (cpa : ∀ w ∈ PA, ∀ x ∈ R, G.Adj w x → x ∈ KB)
    (cpb : ∀ w ∈ PB, ∀ x ∈ R, G.Adj w x → x ∈ KA)
    (hn : NoTri G KB)
    (wa : ∀ x ∈ KA, 2 ≤ d G (KB ∪ ((R ∪ PA)ᶜ)) x)
    (wb : ∀ x ∈ KB, ∃ w, w ∉ R ∧ G.Adj x w ∧ d G univ w ≤ 2) :
    R.card + PA.card + PB.card ≤ 2 * M G := by
  classical
  let F := (R ∪ (PA ∪ PB))ᶜ
  let Q := (R \ KA) ∪ F
  let K := KB ∪ F
  have KQ : K ⊆ Q := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ (mem_sdiff.mpr ⟨bR hx,fun h => disjoint_left.mp ab h hx⟩)
    · exact mem_union_right _ hx
  obtain ⟨C,hKC,hCQ,hOut,hIn⟩ := partition G K Q KQ
  let B := R ∩ C
  let A := R \ C
  have bR' : B ⊆ R := inter_subset_left
  have bC : B ⊆ C := inter_subset_right
  have aR' : A ⊆ R := sdiff_subset
  have kaC : ∀ x ∈ KA, x ∉ C := by
    intro x h hx
    rcases mem_union.mp (hCQ hx) with hh | hh
    · exact (mem_sdiff.mp hh).2 h
    · exact (mem_compl.mp hh) (mem_union_left _ (aR h))
  have kbC : KB ⊆ C := fun _ hx => hKC (mem_union_left _ hx)
  have noAC : C ⊆ (PA ∪ A)ᶜ := by
    intro x hx
    apply mem_compl.mpr
    rintro H
    rcases mem_union.mp H with h|h
    · rcases mem_union.mp (hCQ hx) with h'|h'
      · exact disjoint_left.mp paR h (mem_sdiff.mp h').1
      · exact (mem_compl.mp h') (mem_union_right _ (mem_union_left _ h))
    · exact (mem_sdiff.mp h).2 hx
  have rA : Removable G (PA ∪ A) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · have cross : ∀ y ∈ A, ¬ G.Adj x y := by
        intro y hy e
        exact (mem_sdiff.mp hy).2 (kbC (cpa x h y (aR' hy) e))
      have inc : PAᶜ.filter (G.Adj x) ⊆ (PA ∪ A)ᶜ.filter (G.Adj x) := by
        intro y hy
        obtain ⟨h1,h2⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_compl.mpr (fun hu =>
          (mem_union.mp hu).elim (mem_compl.mp h1) (fun ay => cross y ay h2)),h2⟩
      exact (hpa x h).trans (card_le_card inc)
    · by_cases k : x ∈ KA
      · apply (wa x k).trans (d_mono G _ x)
        intro y hy
        apply mem_compl.mpr
        intro hz
        rcases mem_union.mp hy with hy|hy
        · exact (mem_compl.mp (noAC (kbC hy))) hz
        · rcases mem_union.mp hz with hz|hz
          · exact (mem_compl.mp hy) (mem_union_right _ hz)
          · exact (mem_compl.mp hy) (mem_union_left _ (aR' hz))
      · have xq : x ∈ Q := mem_union_left _ (mem_sdiff.mpr ⟨aR' h,k⟩)
        exact (hOut x xq (mem_sdiff.mp h).2).trans (d_mono G noAC x)
  have free (x : V) (hx : x ∈ B) (hk : x ∉ KB) : d G B x ≤ 1 := by
    have nF : x ∉ F := fun h => (mem_compl.mp h) (mem_union_left _ (bR' hx))
    exact (d_mono G bC x).trans (hIn x (bC hx) (by simpa [K] using ⟨hk,nF⟩))
  have noB := noTri_of_free_degree_le_one G hn free
  have rB : Removable G B := by
    intro x hx
    by_cases hk : x ∈ KB
    · obtain ⟨w,wR,xw,dw⟩ := wb x hk
      exact noTri_external_ear G hS noB hx (hi x (bR' hx)) (fun h => wR (bR' h)) xw dw
    · have lo := free x hx hk
      have ds := d_split G B x
      have hh := hi x (bR' hx)
      omega
  have remB := removable_union_cross_free G PB B hpb rB (by
    intro w hw x hx e
    exact kaC x (cpb w hw x (bR' hx) e) (bC hx))
  have ca := (rem_iff_le_M G _).2 ⟨_,rA,le_rfl⟩
  have cb := (rem_iff_le_M G _).2 ⟨_,remB,le_rfl⟩
  rw [card_union_of_disjoint (paR.mono_right aR')] at ca
  rw [card_union_of_disjoint (pbR.mono_right bR')] at cb
  have eq : R \ B = A := by ext x; simp [A,B]
  have h := card_sdiff_add_card_eq_card bR'
  rw [eq] at h
  omega

/-- Isolated vertices of an independent set retain their full degree outside the set. -/
theorem ear_independent_removable (G : SimpleGraph V) {P : Finset V}
    (hi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (hd : ∀ x ∈ P, 2 ≤ d G univ x) :
    Removable G P := by
  classical
  intro x hx
  have emp : P.filter (G.Adj x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hi x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have z : d G P x = 0 := by simp [d,emp]
  have ds := d_split G P x
  have hh := hd x hx
  omega

omit [Fintype V] in
theorem noTri_of_card_le_two (G : SimpleGraph V) {K : Finset V} (hc : K.card ≤ 2) :
    NoTri G K := by
  intro x hx y hy z hz xy xz yz
  have sub : ({x,y,z} : Finset V) ⊆ K := by intro u hu; simp only [mem_insert,mem_singleton] at hu; rcases hu with rfl|rfl|rfl <;> assumption
  have := card_le_card sub
  simp [xy.ne,xz.ne,yz.ne] at this
  omega

/-- Same-side packing for independent ears. In particular, this deals with
two disjoint pairs of supports whose four endpoints span no triangle. -/
theorem same_side_ear_packing (G : SimpleGraph V)
    (hS : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (R P K : Finset V) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
    (pr : Disjoint P R) (kR : K ⊆ R) (ind : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y)
    (de : ∀ x ∈ P, d G univ x = 2)
    (ht : ∀ x ∈ R, x ∈ K ↔ ∃ w ∈ P, G.Adj w x)
    (hn : NoTri G K) : R.card + P.card ≤ 2 * M G := by
  classical
  have hh := placement_extension G hS R P ∅ ∅ K hi
    (ear_independent_removable G ind (fun x h => (de x h).ge)) (by simp [Removable])
    pr (by simp) (by simp) kR (by simp)
    (fun w hw x hx e => (ht x hx).2 ⟨w,hw,e⟩) (by simp) hn (by simp)
    (by intro x hx
        obtain ⟨w,hw,e⟩ := (ht x (kR hx)).1 hx
        exact ⟨w, fun h => disjoint_left.mp pr hw h, e.symm,(de w hw).le⟩)
  simpa using hh

/-- If each of the protected A-side high vertices has a certified second
exterior neighbor, the two ears can be assigned to opposite sides. The
extra witness may be a B-anchor or an unused exterior ear. -/
theorem mixed_ears_certificate (G : SimpleGraph V)
    (hS : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (R KA KB : Finset V) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
    (w v : V) (dw : d G univ w = 2) (dv : d G univ v = 2) (wv : w ≠ v)
    (a : ∀ x, x ∈ KA ↔ x ∈ R ∧ G.Adj w x)
    (b : ∀ x, x ∈ KB ↔ x ∈ R ∧ G.Adj v x) (ab : Disjoint KA KB)
    (aw : ∀ x ∈ KA, ∃ z, z ≠ w ∧ G.Adj x z ∧ (z ∈ KB ∨ (z ∉ R ∧ z ≠ v))) :
    R.card + 2 ≤ 2 * M G := by
  classical
  have nr (u : V) (du : d G univ u = 2) : u ∉ R := by intro h; have := hi u h; omega
  have rem (u : V) (du : d G univ u = 2) : Removable G {u} := by
    apply ear_independent_removable
    · simp
    · simpa using du.ge
  have cardB : KB.card ≤ 2 := by
    have sub : KB ⊆ univ.filter (G.Adj v) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,((b x).1 hx).2⟩
    exact (card_le_card sub).trans dv.le
  have hh := placement_extension G hS R {v} {w} KA KB hi (rem v dv) (rem w dw)
    (disjoint_singleton_left.mpr (nr v dv)) (disjoint_singleton_left.mpr (nr w dw))
    (fun x hx => ((a x).1 hx).1) (fun x hx => ((b x).1 hx).1) ab
    (by simpa using fun x (hx : x ∈ R) (e : G.Adj v x) => (b x).2 ⟨hx,e⟩)
    (by simpa using fun x (hx : x ∈ R) (e : G.Adj w x) => (a x).2 ⟨hx,e⟩)
    (noTri_of_card_le_two G cardB)
    (by intro x hx
        obtain ⟨z,zw,xz,ext⟩ := aw x hx
        apply two_neighbors_in (y := z) (z := w) G _ _ xz (((a x).1 hx).2.symm) zw
        · rcases ext with h|⟨h1,h2⟩
          · exact mem_union_left _ h
          · exact mem_union_right _ (by simp [h1,h2])
        · exact mem_union_right _ (by simp [nr w dw,wv]))
    (fun x hx => ⟨v,nr v dv, ((b x).1 hx).2.symm, dv.le⟩)
  simpa [Nat.add_assoc] using hh

/-- If the union of two at-most-two-vertex sets spans a triangle, some
vertex on one side sees the entire other side. -/
theorem pair_union_triangle_witness (G : SimpleGraph V) {S T : Finset V}
    (sc : S.card ≤ 2) (tc : T.card ≤ 2) (hn : ¬ NoTri G (S ∪ T)) :
    (∃ z ∈ T, ∀ u ∈ S, G.Adj u z) ∨ (∃ z ∈ S, ∀ u ∈ T, G.Adj u z) := by
  classical
  have same (P D : Finset V) (pc : P.card ≤ 2) (x y z : V) (hx : x ∈ P) (hy : y ∈ P)
      (hz : z ∈ D) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
      ∃ s ∈ D, ∀ u ∈ P, G.Adj u s := by
    have sub : ({x,y} : Finset V) ⊆ P := by intro u hu; simp only [mem_insert,mem_singleton] at hu; rcases hu with rfl|rfl <;> assumption
    have eq : {x,y} = P := eq_of_subset_of_card_le sub (by simpa [xy.ne] using pc)
    exact ⟨z,hz,by rw [← eq]; simpa using ⟨xz,yz⟩⟩
  unfold NoTri at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := hn
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy <;>
    rcases mem_union.mp hz with hz|hz
  · exact False.elim (noTri_of_card_le_two G sc x hx y hy z hz xy xz yz)
  · exact Or.inl (same S T sc x y z hx hy hz xy xz yz)
  · exact Or.inl (same S T sc x z y hx hz hy xz xy yz.symm)
  · exact Or.inr (same T S tc y z x hy hz hx yz xy.symm xz.symm)
  · exact Or.inl (same S T sc y z x hy hz hx yz xy.symm xz.symm)
  · exact Or.inr (same T S tc x z y hx hz hy xz xy yz.symm)
  · exact Or.inr (same T S tc x y z hx hy hz xy xz yz)
  · exact False.elim (noTri_of_card_le_two G tc x hx y hy z hz xy xz yz)

/-- Full manuscript branch: two nonadjacent ears whose high-neighbor sets
are disjoint always give the extra two, irrespective of the four endpoints'
induced graph (also valid for smaller high-neighbor sets). -/
theorem disjoint_ear_support_bonus (G : SimpleGraph V)
    (hS : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (R : Finset V) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
    (w v : V) (dw : d G univ w = 2) (dv : d G univ v = 2)
    (wv : w ≠ v) (ne : ¬ G.Adj w v)
    (ab : Disjoint (R.filter (G.Adj w)) (R.filter (G.Adj v))) :
    R.card + 2 ≤ 2 * M G := by
  classical
  let S := R.filter (G.Adj w)
  let T := R.filter (G.Adj v)
  have A (x : V) : x ∈ S ↔ x ∈ R ∧ G.Adj w x := mem_filter
  have B (x : V) : x ∈ T ↔ x ∈ R ∧ G.Adj v x := mem_filter
  have nr (u : V) (du : d G univ u = 2) : u ∉ R := by intro h; have := hi u h; omega
  have cc (u : V) (du : d G univ u = 2) : (R.filter (G.Adj u)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (subset_univ R))).trans du.le
  by_cases nt : NoTri G (S ∪ T)
  · have pack := same_side_ear_packing G hS R {w,v} (S ∪ T) hi
      (by simp [Finset.disjoint_left, nr w dw, nr v dv])
      (by intro x hx; exact (mem_union.mp hx).elim (fun h => ((A x).1 h).1) (fun h => ((B x).1 h).1))
      (by simp [ne,show ¬ G.Adj v w from fun e => ne e.symm])
      (by simp [dw,dv]) (by intro x hx; simp [S,T,hx]) nt
    simpa [wv] using pack
  · rcases pair_union_triangle_witness G (cc w dw) (cc v dv) nt with ⟨z,hz,h⟩|⟨z,hz,h⟩
    · exact mixed_ears_certificate G hS R S T hi w v dw dv wv A B ab
        (fun x hx => ⟨z,fun e => nr w dw (e ▸ ((B z).1 hz).1),h x hx,Or.inl hz⟩)
    · exact mixed_ears_certificate G hS R T S hi v w dv dw wv.symm B A ab.symm
        (fun x hx => ⟨z,fun e => nr v dv (e ▸ ((A z).1 hz).1),h x hx,Or.inl hz⟩)

/-- Under a one-vertex tight budget, the support sets of nonadjacent ears
are two distinct pairs that meet in exactly one high vertex. In particular
*all* neighbors of either ear are high. -/
theorem tight_nonadjacent_ear_pairs (G : SimpleGraph V)
    (hS : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (R : Finset V) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
    (tight : 2 * M G ≤ R.card + 1)
    (w v : V) (dw : d G univ w = 2) (dv : d G univ v = 2)
    (wv : w ≠ v) (ne : ¬ G.Adj w v) :
    let S := R.filter (G.Adj w)
    let T := R.filter (G.Adj v)
    S.card = 2 ∧ T.card = 2 ∧ (S ∩ T).card = 1 ∧ (S ∪ T).card = 3 ∧
    (∀ x, G.Adj w x → x ∈ R) ∧ (∀ x, G.Adj v x → x ∈ R) := by
  classical
  dsimp only
  let S := R.filter (G.Adj w)
  let T := R.filter (G.Adj v)
  have hne : ¬ Disjoint S T := by
    intro h
    have := disjoint_ear_support_bonus G hS R hi w v dw dv wv ne h
    omega
  have hpos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hne)
  have nr (u : V) (du : d G univ u = 2) : u ∉ R := by intro h; have := hi u h; omega
  have sub (u : V) : R.filter (G.Adj u) ⊆ univ.filter (G.Adj u) :=
    filter_subset_filter _ (subset_univ R)
  have cs : S.card ≤ 2 := (card_le_card (sub w)).trans dw.le
  have ct : T.card ≤ 2 := (card_le_card (sub v)).trans dv.le
  have hh := tight_independent_neighborhood_bound G {w,v} R
    (by simp [disjoint_left,nr w dw,nr v dv]) (by simp [ne,show ¬ G.Adj v w from fun e => ne e.symm])
    (by simp [dw,dv]) hi tight
  have tt : touched G {w,v} R = S ∪ T := by ext x; simp [touched,S,T,and_or_left]
  rw [tt] at hh
  simp only [card_insert_of_notMem (show w ∉ ({v} : Finset V) by simpa), card_singleton] at hh
  have add := card_union_add_card_inter S T
  have whole (u : V) (du : d G univ u = 2) (ce : (R.filter (G.Adj u)).card = 2) :
      ∀ x, G.Adj u x → x ∈ R := by
    have eq := eq_of_subset_of_card_le (sub u) (by change d G univ u ≤ _; omega)
    intro x xu
    have hx : x ∈ univ.filter (G.Adj u) := mem_filter.mpr ⟨mem_univ _,xu⟩
    rw [← eq] at hx
    exact (mem_filter.mp hx).1
  change S.card = 2 ∧ T.card = 2 ∧ (S ∩ T).card = 1 ∧ (S ∪ T).card = 3 ∧ _
  exact ⟨by omega, by omega, by omega, by omega, whole w dw (by change S.card = 2; omega),
    whole v dv (by change T.card = 2; omega)⟩

/-- The manuscript's global placement dichotomy: under the tight budget
there are at most two degree-two vertices (not just at most two independent
ones). This excludes every configuration of three or more ears. -/
theorem tight_at_most_two_ears (G : SimpleGraph V)
    (hS : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (R : Finset V) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
    (tight : 2 * M G ≤ R.card + 1) :
    (univ.filter (fun x => d G univ x = 2)).card ≤ 2 := by
  classical
  let N (x : V) := R.filter (G.Adj x)
  have nr (u : V) (du : d G univ u = 2) : u ∉ R := by intro h; have := hi u h; omega
  have touch (x : V) (dx : d G univ x = 2) : (N x).Nonempty := by
    have hh := tight_independent_neighborhood_bound G {x} R (disjoint_singleton_left.mpr (nr x dx))
      (by simp) (by simpa using dx.ge) hi tight
    have tt : touched G {x} R = N x := by ext u; simp [touched,N]
    rw [tt,card_singleton] at hh
    exact card_pos.mp (by omega)
  have noAdj (x y z : V) (dx : d G univ x = 2) (dy : d G univ y = 2) (dz : d G univ z = 2)
      (xz : x ≠ z) (yz : y ≠ z) (xy : G.Adj x y) : False := by
    by_cases edge : G.Adj x z
    · obtain ⟨a,ha⟩ := touch x dx
      have har : a ∈ R := (mem_filter.mp ha).1
      have ya : y ≠ a := fun e => nr y dy (e ▸ har)
      have za : z ≠ a := fun e => nr z dz (e ▸ har)
      have gt := (two_lt_card_iff (s := univ.filter (G.Adj x))).mpr
        ⟨y,z,a,mem_filter.mpr ⟨mem_univ _,xy⟩,mem_filter.mpr ⟨mem_univ _,edge⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩,yz,ya,za⟩
      change 2 < d G univ x at gt
      omega
    · have p := tight_nonadjacent_ear_pairs G hS R hi tight x z dx dz xz edge
      exact nr y dy (p.2.2.2.2.1 y xy)
  by_contra! hn
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp hn
  have dx := (mem_filter.mp hx).2
  have dy := (mem_filter.mp hy).2
  have dz := (mem_filter.mp hz).2
  have nxy : ¬ G.Adj x y := noAdj x y z dx dy dz xz yz
  have nxz : ¬ G.Adj x z := noAdj x z y dx dz dy xy yz.symm
  have nyz : ¬ G.Adj y z := noAdj y z x dy dz dx xy.symm xz.symm
  have p := tight_nonadjacent_ear_pairs G hS R hi tight x y dx dy xy nxy
  have p' := tight_nonadjacent_ear_pairs G hS R hi tight x z dx dz xz nxz
  have h3 : (N x ∪ N y).card = 3 := p.2.2.2.1
  have h2 : (N z).card = 2 := p'.2.1
  have ine : (N x ∩ N z).Nonempty := card_pos.mp (by rw [show (N x ∩ N z).card = 1 from p'.2.2.1]; decide)
  obtain ⟨a,ha⟩ := ine
  have hi' : a ∈ (N x ∪ N y) ∩ N z := mem_inter.mpr
    ⟨mem_union_left _ (mem_inter.mp ha).1,(mem_inter.mp ha).2⟩
  have pos := card_pos.mpr ⟨a,hi'⟩
  have add := card_union_add_card_inter (N x ∪ N y) (N z)
  have hh := tight_independent_neighborhood_bound G {x,y,z} R
    (by simp [disjoint_left,nr x dx,nr y dy,nr z dz])
    (by simp [nxy,nxz,nyz,show ¬ G.Adj y x from fun e => nxy e.symm,
              show ¬ G.Adj z x from fun e => nxz e.symm,show ¬ G.Adj z y from fun e => nyz e.symm])
    (by simp [dx,dy,dz]) hi tight
  have tt : touched G {x,y,z} R = N x ∪ N y ∪ N z := by
    ext u
    simp [touched,N,and_or_left]
  rw [tt] at hh
  have ce : ({x,y,z} : Finset V).card = 3 := by simp [xy,xz,yz]
  rw [ce] at hh
  omega

/-- If putting all independent ears on one side fails, an actual obstruction
has exactly one chosen ear-neighbor, and every other neighbor is a protected
high vertex. This does not assume that the protected highs span no triangle. -/
theorem same_side_packing_or_forced_anchor (G : SimpleGraph V)
    (hS : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (R P K : Finset V) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
    (pr : Disjoint P R) (kR : K ⊆ R) (ind : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y)
    (de : ∀ x ∈ P, d G univ x = 2)
    (ht : ∀ x ∈ R, x ∈ K ↔ ∃ w ∈ P, G.Adj w x) :
    R.card + P.card ≤ 2 * M G ∨ ∃ x ∈ K, ∃ w ∈ P, G.Adj x w ∧
      (∀ v ∈ P, G.Adj x v → v = w) ∧ (∀ y, G.Adj x y → y = w ∨ y ∈ K) := by
  classical
  let F := (R ∪ P)ᶜ
  let K' := K ∪ F
  obtain ⟨C,fix,sub,outside,inside⟩ := partition G K' Pᶜ (by
    intro x hx
    apply mem_compl.mpr
    intro xp
    rcases mem_union.mp hx with h|h
    · exact disjoint_left.mp pr xp (kR h)
    · exact (mem_compl.mp h) (mem_union_right _ xp))
  let A := R \ C
  let B := R ∩ C
  have kC : K ⊆ C := fun _ hx => fix (mem_union_left _ hx)
  have bR : B ⊆ R := inter_subset_left
  have bC : B ⊆ C := inter_subset_right
  have aR : A ⊆ R := sdiff_subset
  have ext : C ⊆ Aᶜ := by intro y hy; exact mem_compl.mpr (fun e => (mem_sdiff.mp e).2 hy)
  have remA : Removable G A := by
    intro x hx
    exact (outside x (mem_compl.mpr (fun h => disjoint_left.mp pr h (aR hx))) (mem_sdiff.mp hx).2).trans
      (d_mono G ext x)
  have remPA := removable_union_cross_free G P A (ear_independent_removable G ind fun x h => (de x h).ge)
    remA (by intro w hw x hx e; exact (mem_sdiff.mp hx).2 (kC ((ht x (aR hx)).2 ⟨w,hw,e⟩)))
  have free (x : V) (hx : x ∈ B) (hk : x ∉ K) : d G B x ≤ 1 := by
    have nF : x ∉ F := fun h => (mem_compl.mp h) (mem_union_left _ (bR hx))
    exact (d_mono G bC x).trans (inside x (bC hx) (by simpa [K'] using ⟨hk,nF⟩))
  by_cases rb : Removable G B
  · left
    have ca := (rem_iff_le_M G _).2 ⟨_,remPA,le_rfl⟩
    have cb := (rem_iff_le_M G _).2 ⟨_,rb,le_rfl⟩
    rw [card_union_of_disjoint (pr.mono_right aR)] at ca
    have eq : R \ B = A := by ext x; simp [A,B]
    have count := card_sdiff_add_card_eq_card bR
    rw [eq] at count
    omega
  · right
    unfold Removable at rb
    push Not at rb
    obtain ⟨x,hx,small⟩ := rb
    have bad : x ∈ K := by
      by_contra ex
      have h := free x hx ex
      have h' := hi x (bR hx)
      have ds := d_split G B x
      omega
    obtain ⟨w,wp,wx⟩ := (ht x (bR hx)).1 bad
    have pOut (v : V) (hv : v ∈ P) : v ∉ B := fun hh => disjoint_left.mp pr hv (bR hh)
    have sole (y : V) (xy : G.Adj x y) (yb : y ∉ B) : y = w :=
      card_le_one.mp (by change d G Bᶜ x ≤ 1; omega)
        y (mem_filter.mpr ⟨mem_compl.mpr yb,xy⟩) w (mem_filter.mpr ⟨mem_compl.mpr (pOut w wp),wx.symm⟩)
    refine ⟨x,bad,w,wp,wx.symm,fun v hv xv => sole v xv (pOut v hv),?_⟩
    intro y xy
    by_cases yw : y = w
    · exact Or.inl yw
    right
    have yb : y ∈ B := by by_contra hh; exact yw (sole y xy hh)
    by_contra notK
    obtain ⟨z,xz,yz⟩ := hS x y xy
    have zw : z ≠ w := fun e => notK ((ht y (bR yb)).2 ⟨w,wp,e ▸ yz.symm⟩)
    have zb : z ∈ B := by by_contra hh; exact zw (sole z xz hh)
    have dd := two_neighbors_in G hx zb xy.symm yz xz.ne
    have fr := free y yb notK
    omega

/-- Full forced-configuration conclusion for the two nonadjacent ears:
their three supports span a triangle, and one unshared support is cubic,
with the ear and the other two supports as its entire neighbor set. -/
theorem tight_two_ear_forced_cubic (G : SimpleGraph V)
    (hS : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (R : Finset V) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
    (tight : 2 * M G ≤ R.card + 1)
    (w v : V) (dw : d G univ w = 2) (dv : d G univ v = 2)
    (wv : w ≠ v) (ne : ¬ G.Adj w v) :
    let K := R.filter (G.Adj w) ∪ R.filter (G.Adj v)
    K.card = 3 ∧ ¬ NoTri G K ∧ ∃ x ∈ K, ∃ u ∈ ({w,v} : Finset V), G.Adj x u ∧
    (∀ y ∈ ({w,v} : Finset V), G.Adj x y → y = u) ∧
    univ.filter (G.Adj x) = insert u (K.erase x) ∧ d G univ x = 3 := by
  classical
  dsimp only
  let K := R.filter (G.Adj w) ∪ R.filter (G.Adj v)
  let P := ({w,v} : Finset V)
  have pc : P.card = 2 := by simp [P,wv]
  have nr (u : V) (du : d G univ u = 2) : u ∉ R := by intro h; have := hi u h; omega
  have pr : Disjoint P R := by simp [P,disjoint_left,nr w dw,nr v dv]
  have kr : K ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
  have ind : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y := by simp [P,ne,show ¬ G.Adj v w from fun e => ne e.symm]
  have de : ∀ x ∈ P, d G univ x = 2 := by simp [P,dw,dv]
  have ht : ∀ x ∈ R, x ∈ K ↔ ∃ u ∈ P, G.Adj u x := by intro x hx; simp [P,K,hx]
  have kc : K.card = 3 := (tight_nonadjacent_ear_pairs G hS R hi tight w v dw dv wv ne).2.2.2.1
  have nt : ¬ NoTri G K := by
    intro yes
    have := same_side_ear_packing G hS R P K hi pr kr ind de ht yes
    omega
  obtain bonus | ⟨x,xk,u,up,xu,unique,neighbors⟩ := same_side_packing_or_forced_anchor G hS R P K hi pr kr ind de ht
  · omega
  have inc : univ.filter (G.Adj x) ⊆ insert u (K.erase x) := by
    intro y hy
    have xy := (mem_filter.mp hy).2
    rcases neighbors y xy with e|h
    · simp [e]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨xy.ne',h⟩)
  have nmem : u ∉ K.erase x := fun h => disjoint_left.mp pr up (kr (mem_of_mem_erase h))
  have cc : (insert u (K.erase x)).card = 3 := by
    rw [card_insert_of_notMem nmem,card_erase_of_mem xk,kc]
  have eq : univ.filter (G.Adj x) = insert u (K.erase x) :=
    eq_of_subset_of_card_le inc (by rw [cc]; exact hi x (kr xk))
  exact ⟨kc,nt,x,xk,u,up,xu,unique,eq,by change (univ.filter (G.Adj x)).card = 3; rw [eq,cc]⟩
end Audit017
