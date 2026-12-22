import Audit017Placement
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem noTri_relative_ear (G : SimpleGraph V)
    {B : Finset V} (hS : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (hn : NoTri G B) {x w : V}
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
    obtain ⟨z,xz,yz⟩ := hS x hx y yB xy
    have nz : z ∉ B := fun hz => hn x hx y yB z hz xy xz yz
    obtain rfl := sole z xz nz
    exact mem_insert_of_mem (mem_erase.mpr ⟨xy.ne', mem_filter.mpr ⟨mem_univ _,yz.symm⟩⟩)
  have h := card_le_card hsub
  have hi := card_insert_le w (N.erase x)
  have he := card_erase_of_mem xN
  change d G univ x ≤ _ at h
  change N.card ≤ 2 at hLow
  omega

theorem relative_placement (G : SimpleGraph V)
    (R PA PB KA KB : Finset V)
    (hS : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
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
      exact noTri_relative_ear G (fun x hx y hy => hS x (bR' hx) y (bR' hy)) noB hx (hi x (bR' hx)) (fun h => wR (bR' h)) xw dw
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

theorem relative_same_side (G : SimpleGraph V)
    (R P K : Finset V)
    (hS : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
    (pr : Disjoint P R) (kR : K ⊆ R) (ind : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y)
    (de : ∀ x ∈ P, d G univ x = 2)
    (ht : ∀ x ∈ R, x ∈ K ↔ ∃ w ∈ P, G.Adj w x)
    (hn : NoTri G K) : R.card + P.card ≤ 2 * M G := by
  classical
  have hh := relative_placement G R P ∅ ∅ K hS hi
    (ear_independent_removable G ind (fun x h => (de x h).ge)) (by simp [Removable])
    pr (by simp) (by simp) kR (by simp)
    (fun w hw x hx e => (ht x hx).2 ⟨w,hw,e⟩) (by simp) hn (by simp)
    (by intro x hx
        obtain ⟨w,hw,e⟩ := (ht x (kR hx)).1 hx
        exact ⟨w, fun h => disjoint_left.mp pr hw h, e.symm,(de w hw).le⟩)
  simpa using hh

theorem relative_mixed_ears (G : SimpleGraph V)
    (R KA KB : Finset V)
    (hS : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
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
  have hh := relative_placement G R {v} {w} KA KB hS hi (rem v dv) (rem w dw)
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

theorem relative_disjoint_ear_bonus (G : SimpleGraph V)
    (R : Finset V)
    (hS : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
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
  · have pack := relative_same_side G R {w,v} (S ∪ T) hS hi
      (by simp [Finset.disjoint_left, nr w dw, nr v dv])
      (by intro x hx; exact (mem_union.mp hx).elim (fun h => ((A x).1 h).1) (fun h => ((B x).1 h).1))
      (by simp [ne,show ¬ G.Adj v w from fun e => ne e.symm])
      (by simp [dw,dv]) (by intro x hx; simp [S,T,hx]) nt
    simpa [wv] using pack
  · rcases pair_union_triangle_witness G (cc w dw) (cc v dv) nt with ⟨z,hz,h⟩|⟨z,hz,h⟩
    · exact relative_mixed_ears G R S T hS hi w v dw dv wv A B ab
        (fun x hx => ⟨z,fun e => nr w dw (e ▸ ((B z).1 hz).1),h x hx,Or.inl hz⟩)
    · exact relative_mixed_ears G R T S hS hi v w dv dw wv.symm B A ab.symm
        (fun x hx => ⟨z,fun e => nr v dv (e ▸ ((A z).1 hz).1),h x hx,Or.inl hz⟩)

/-- A zero-triangle vertex of degree two can be paired with a nonadjacent
ear even when *none* of its own edges is supported. Only high–high edges
need triangle supports. Conclusion depends upon the two neighbors being
high, not adjacent, and distinct. -/
theorem zero_attachment_two_high (G : SimpleGraph V) (R : Finset V)
    (hS : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hi : ∀ x ∈ R, 3 ≤ Audit017.d G univ x)
    (w v : V) (dw : Audit017.d G univ w = 2) (dv : Audit017.d G univ v = 2)
    (wv : w ≠ v) (ne : ¬ G.Adj w v) (c d : V)
    (cr : c ∈ R) (dr : d ∈ R) (vc : G.Adj v c) (vd : G.Adj v d)
    (cd : c ≠ d) (missing : ¬ G.Adj c d) : R.card + 2 ≤ 2 * M G := by
  classical
  let S := R.filter (G.Adj w)
  let T := R.filter (G.Adj v)
  let K := S ∪ T
  by_cases dis : Disjoint S T
  · exact relative_disjoint_ear_bonus G R hS hi w v dw dv wv ne dis
  have cc (u : V) (du : Audit017.d G univ u = 2) : (R.filter (G.Adj u)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (subset_univ R))).trans du.le
  have ms : 0 < (S ∩ T).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp dis)
  have us := card_union_add_card_inter S T
  have sc : S.card ≤ 2 := cc w dw
  have tc : T.card ≤ 2 := cc v dv
  have cap : K.card ≤ 3 := by change (S ∪ T).card ≤ 3; omega
  have kc : c ∈ K := mem_union_right _ (mem_filter.mpr ⟨cr,vc⟩)
  have kd : d ∈ K := mem_union_right _ (mem_filter.mpr ⟨dr,vd⟩)
  have nt : NoTri G K := by
    intro x hx y hy z hz xy xz yz
    let C : Finset V := {x,y,z}
    have cl : G.IsNClique 3 C := SimpleGraph.is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩
    have sub : C ⊆ K := by intro a ha; simp only [C,mem_insert,mem_singleton] at ha; rcases ha with rfl|rfl|rfl <;> assumption
    have eq := eq_of_subset_of_card_le sub (cl.card_eq ▸ cap)
    exact missing (cl.isClique (eq.symm ▸ kc : c ∈ C) (eq.symm ▸ kd : d ∈ C) cd)
  have nr (u : V) (du : Audit017.d G univ u = 2) : u ∉ R := by intro hh; have := hi u hh; omega
  have pack := relative_same_side G R {w,v} K hS hi (by simp [disjoint_left,nr w dw,nr v dv])
    (union_subset (filter_subset _ _) (filter_subset _ _))
    (by simp [ne,show ¬ G.Adj v w from fun e => ne e.symm]) (by simp [dw,dv])
    (by intro x hx; simp [K,S,T,hx]) nt
  simpa [wv] using pack

#print axioms zero_attachment_two_high
end Audit017
