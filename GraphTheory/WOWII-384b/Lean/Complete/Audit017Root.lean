import Audit017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem removable_union_cross_free (G : SimpleGraph V) (S T : Finset V)
    (hs : Removable G S) (ht : Removable G T)
    (hST : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    Removable G (S ∪ T) := by
  classical
  intro x hx
  rcases mem_union.mp hx with hxS | hxT
  · have eq : ((S ∪ T)ᶜ.filter (G.Adj x)) = (Sᶜ.filter (G.Adj x)) := by
      ext y
      simp only [mem_filter, mem_compl, mem_union]
      constructor
      · rintro ⟨h, hy⟩
        exact ⟨fun hS => h (Or.inl hS), hy⟩
      · rintro ⟨hyS, hy⟩
        exact ⟨fun h => h.elim hyS (fun hyT => hST x hxS y hyT hy), hy⟩
    simpa only [d, eq] using hs x hxS
  · have eq : ((S ∪ T)ᶜ.filter (G.Adj x)) = (Tᶜ.filter (G.Adj x)) := by
      ext y
      simp only [mem_filter, mem_compl, mem_union]
      constructor
      · rintro ⟨h, hy⟩
        exact ⟨fun hT => h (Or.inr hT), hy⟩
      · rintro ⟨hyT, hy⟩
        exact ⟨fun h => h.elim (fun hyS => hST y hyS x hxT hy.symm) hyT, hy⟩
    simpa only [d, eq] using ht x hxT

/-- Manuscript (2): first reserve a removable prefix P, then split the
non-neighbors of P of degree ≥ 3 into two removable sides. -/
theorem independent_prefix_bound (G : SimpleGraph V) (P Q : Finset V)
    (hp : Removable G P) (hdis : Disjoint P Q)
    (hn : ∀ x ∈ P, ∀ y ∈ Q, ¬ G.Adj x y)
    (hd : ∀ x ∈ Q, 3 ≤ d G univ x) :
    2 * P.card + Q.card ≤ 2 * M G := by
  classical
  obtain ⟨B, hb, hr, hc⟩ := high_partition G Q hd
  have hcQ : Q \ B ⊆ Q := sdiff_subset
  have a : (P ∪ B).card ≤ M G :=
    (rem_iff_le_M G _).2 ⟨_, removable_union_cross_free G P B hp hr
      (fun x hx y hy => hn x hx y (hb hy)), le_rfl⟩
  have b : (P ∪ (Q \ B)).card ≤ M G :=
    (rem_iff_le_M G _).2 ⟨_, removable_union_cross_free G P (Q \ B) hp hc
      (fun x hx y hy => hn x hx y (hcQ hy)), le_rfl⟩
  rw [card_union_of_disjoint (hdis.mono_right hb)] at a
  rw [card_union_of_disjoint (hdis.mono_right hcQ)] at b
  have h := card_sdiff_add_card_eq_card hb
  omega

/-- Select the high-degree vertices touched by the prefix. -/
noncomputable def touched (G : SimpleGraph V) (P R : Finset V) : Finset V :=
  R.filter (fun y => ∃ x ∈ P, G.Adj x y)

theorem independent_degree_two_prefix (G : SimpleGraph V) (P R : Finset V)
    (hdis : Disjoint P R) (hInd : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y)
    (hp : ∀ x ∈ P, 2 ≤ d G univ x) (hr : ∀ x ∈ R, 3 ≤ d G univ x) :
    R.card + 2 * P.card ≤ 2 * M G + (touched G P R).card := by
  classical
  let Q := R \ touched G P R
  have hQ : Q ⊆ R := sdiff_subset
  have rem : Removable G P := by
    intro x hx
    have h₁ : d G P x = 0 := by
      have h₂ : P.filter (G.Adj x) = ∅ := by
        ext y
        simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨hy, hadj⟩
        exact hInd x hx y hy hadj
      simp [d, h₂]
    have hsum := d_split G P x
    have := hp x hx
    omega
  have hn : ∀ x ∈ P, ∀ y ∈ Q, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hQ hy, x, hx, hxy⟩)
  have h := independent_prefix_bound G P Q rem (hdis.mono_right hQ) hn
    (fun x hx => hr x (hQ hx))
  have sub : touched G P R ⊆ R := filter_subset _ _
  have hc := card_sdiff_add_card_eq_card sub
  change Q.card + _ = _ at hc
  omega

/-- The arithmetic form of manuscript (2) in a candidate tight component. -/
theorem tight_independent_neighborhood_bound (G : SimpleGraph V) (P R : Finset V)
    (hdis : Disjoint P R) (hInd : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y)
    (hp : ∀ x ∈ P, 2 ≤ d G univ x) (hr : ∀ x ∈ R, 3 ≤ d G univ x)
    (hM : 2 * M G ≤ R.card + 1) :
    2 * P.card ≤ (touched G P R).card + 1 := by
  have := independent_degree_two_prefix G P R hdis hInd hp hr
  omega

/-- A vertex of degree at most two has at most one incident triangle. -/
theorem triangleCount_le_one_of_degree_le_two (G : SimpleGraph V) (x : V)
    (hx : d G univ x ≤ 2) : triangleCount G x ≤ 1 := by
  classical
  unfold triangleCount
  apply card_le_one.mpr
  intro a ha b hb
  have hTri : ∀ S ∈ (G.cliqueFinset 3).filter (x ∈ ·),
      S.erase x = univ.filter (G.Adj x) := by
    intro S hS
    obtain ⟨hS, hxs⟩ := mem_filter.mp hS
    have c := SimpleGraph.mem_cliqueFinset_iff.mp hS
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _, c.isClique hxs (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm⟩
    · rw [card_erase_of_mem hxs, c.card_eq]
      exact hx
  have e := (hTri _ ha).trans (hTri _ hb).symm
  have ra := insert_erase (mem_filter.mp ha).2
  have rb := insert_erase (mem_filter.mp hb).2
  rw [← ra, ← rb, e]

/-- The count of distinct triangle values is bounded by the number of high
vertices plus the two possible low-degree values 0 and 1. -/
theorem distinct_counts_le_high_add_two (G : SimpleGraph V) :
    t G ≤ (univ.filter (fun x => 3 ≤ d G univ x)).card + 2 := by
  classical
  let R := univ.filter (fun x => 3 ≤ d G univ x)
  have s : univ.image (triangleCount G) ⊆ R.image (triangleCount G) ∪ {0, 1} := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    by_cases h : 3 ≤ d G univ x
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    · apply mem_union_right
      have hcut := triangleCount_le_one_of_degree_le_two G x (by omega)
      have : triangleCount G x = 0 ∨ triangleCount G x = 1 := by omega
      simpa using this
  exact (card_le_card s).trans ((card_union_le _ _).trans (by
    have h := card_image_le (s := R) (f := triangleCount G)
    simpa using Nat.add_le_add_right h 2))

/-- In a triangle-supported graph, a vertex with at least three neighbors
must see at least two distinct triangles, since all its incident edges
must be covered. -/
theorem high_triangleCount_ge_two (G : SimpleGraph V)
    (hSupport : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (x : V)
    (hx : 3 ≤ d G univ x) : 2 ≤ triangleCount G x := by
  classical
  let F := (G.cliqueFinset 3).filter (x ∈ ·)
  change 2 ≤ F.card
  by_contra! h
  have h₁ : (univ.filter (G.Adj x)).Nonempty := by
    apply card_pos.mp
    change 0 < d G univ x
    omega
  obtain ⟨y, hy⟩ := h₁
  have hxy := (mem_filter.mp hy).2
  obtain ⟨z, hxz, hyz⟩ := hSupport x y hxy
  have hs : G.IsNClique 3 {x,y,z} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩
  have hS : {x,y,z} ∈ F :=
    mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr hs, by simp⟩
  have hc : univ.filter (G.Adj x) ⊆ ({x,y,z} : Finset V).erase x := by
    intro y' hy'
    have hxy' := (mem_filter.mp hy').2
    obtain ⟨z', hxz', hyz'⟩ := hSupport x y' hxy'
    have hS' : {x,y',z'} ∈ F :=
      mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy',hxz',hyz'⟩), by simp⟩
    have e := card_le_one.mp (by omega : F.card ≤ 1) _ hS' _ hS
    have hn : y' ≠ x := fun he => G.loopless.irrefl x (he ▸ hxy')
    apply mem_erase.mpr
    refine ⟨hn, ?_⟩
    rw [← e]
    simp
  have hsC := card_erase_of_mem (s := ({x,y,z} : Finset V)) (a := x) (by simp)
  rw [hs.card_eq] at hsC
  have hB := card_le_card hc
  change d G univ x ≤ _ at hB
  omega

theorem positive_triangleCount_of_supported_edge (G : SimpleGraph V)
    (hSupport : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (x : V)
    (hx : 0 < d G univ x) : 0 < triangleCount G x := by
  classical
  obtain ⟨y, hy⟩ := card_pos.mp hx
  have hxy := (mem_filter.mp hy).2
  obtain ⟨z, hxz, hyz⟩ := hSupport x y hxy
  apply card_pos.mpr
  exact ⟨{x,y,z}, mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩), by simp⟩⟩

theorem supported_counts_le_high_add_one (G : SimpleGraph V)
    (hSupport : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hNoIso : ∀ x, 0 < d G univ x) :
    t G ≤ (univ.filter (fun x => 3 ≤ d G univ x)).card + 1 := by
  classical
  let R := univ.filter (fun x => 3 ≤ d G univ x)
  have s : univ.image (triangleCount G) ⊆ R.image (triangleCount G) ∪ {1} := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    by_cases h : 3 ≤ d G univ x
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    · apply mem_union_right
      have hcut := triangleCount_le_one_of_degree_le_two G x (by omega)
      have hp := positive_triangleCount_of_supported_edge G hSupport x (hNoIso x)
      have : triangleCount G x = 1 := by omega
      simpa using this
  exact (card_le_card s).trans ((card_union_le _ _).trans (by
    have h := card_image_le (s := R) (f := triangleCount G)
    simpa using Nat.add_le_add_right h 1))

/-- If the triangle-supported graph has an ear, the degree-three core plus
one extra vertex fits in two removable sets. Unlike the unique-ear lemma,
other degree-two vertices can be present. -/
theorem supported_ear_twice_M (G : SimpleGraph V)
    (hSupport : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (w : V) (hEar : d G univ w = 2) :
    1 + (univ.filter (fun x => 3 ≤ d G univ x)).card ≤ 2 * M G := by
  classical
  let R := univ.filter (fun x => 3 ≤ d G univ x)
  have wR : w ∉ R := by simp [R,hEar]
  let K := R.filter (G.Adj w)
  have Ksub : K ⊆ R := filter_subset _ _
  have kc : K.card ≤ 2 := by
    have sK : K ⊆ univ.filter (G.Adj w) := fun v hv =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
    have h : K.card ≤ d G univ w := card_le_card sK
    rwa [hEar] at h
  by_cases kSmall : K.card ≤ 1
  · have Pdis : Disjoint ({w} : Finset V) R := disjoint_singleton_left.mpr wR
    have ind : ∀ x ∈ ({w} : Finset V), ∀ y ∈ ({w} : Finset V), ¬ G.Adj x y := by
      intro x hx y hy
      rw [mem_singleton.mp hx, mem_singleton.mp hy]; simp
    have h := independent_degree_two_prefix G {w} R Pdis ind
      (by simp [hEar]) (fun x hx => (mem_filter.mp hx).2)
    have ht : touched G {w} R = K := by ext v; simp [touched,K]
    rw [ht,card_singleton] at h
    change 1 + R.card ≤ 2 * M G
    omega
  · let L := univ.erase w \ R
    obtain ⟨C, hp, hq, ha, hb⟩ :=
      partition G (K ∪ L) (univ.erase w) (by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact mem_erase.mpr ⟨fun e => wR (e ▸ Ksub hx), mem_univ _⟩
        · exact (mem_sdiff.mp hx).1)
    have wC : w ∉ C := fun h => (mem_erase.mp (hq h)).1 rfl
    let B := C ∩ R
    let A := insert w (R \ C)
    have bR : B ⊆ R := inter_subset_right
    have remA : Removable G A := by
      intro x hx
      have incl : C ⊆ Aᶜ := by
        intro y hy
        apply mem_compl.mpr
        intro hh
        rcases mem_insert.mp hh with e | hh
        · exact wC (e ▸ hy)
        · exact (mem_sdiff.mp hh).2 hy
      rcases mem_insert.mp hx with heq | hx
      · subst x
        have hKW : univ.filter (G.Adj w) ⊆ C := by
          have eK : K = univ.filter (G.Adj w) := by
            apply eq_of_subset_of_card_le
            · intro v hv
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
            · change d G univ w ≤ K.card
              omega
          rw [← eK]
          exact fun x hx => hp (mem_union_left _ hx)
        have he : d G univ w ≤ d G C w := by
          apply card_le_card
          intro v hv
          exact mem_filter.mpr ⟨hKW hv,(mem_filter.mp hv).2⟩
        exact (hEar.ge.trans he).trans (d_mono G incl _)
      · obtain ⟨hR, hn⟩ := mem_sdiff.mp hx
        exact (ha x (mem_erase.mpr ⟨fun e => wR (e ▸ hR),mem_univ _⟩) hn).trans
          (d_mono G incl x)
    have remB : Removable G B := by
      intro x hx
      obtain ⟨hxC,hxR⟩ := mem_inter.mp hx
      by_cases hxK : x ∈ K
      · have xw := (mem_filter.mp hxK).2.symm
        by_contra! small
        have sole : ∀ y, G.Adj x y → y ∉ B → y = w := by
          intro y hxy hy
          have ws : w ∈ (Bᶜ.filter (G.Adj x)) :=
            mem_filter.mpr ⟨mem_compl.mpr (fun hw => wR (bR hw)),xw⟩
          have ys : y ∈ (Bᶜ.filter (G.Adj x)) :=
            mem_filter.mpr ⟨mem_compl.mpr hy,hxy⟩
          exact card_le_one.mp (by change d G Bᶜ x ≤ 1; omega) y ys w ws
        have all : univ.filter (G.Adj x) ⊆ insert w (K.erase x) := by
          intro y hy
          have hxy := (mem_filter.mp hy).2
          by_cases ey : y = w
          · simp [ey]
          · have hyB : y ∈ B := by by_contra hh; exact ey (sole y hxy hh)
            have yC := (mem_inter.mp hyB).1
            have yR := (mem_inter.mp hyB).2
            have yK : y ∈ K := by
              by_contra ny
              obtain ⟨z,hxz,hyz⟩ := hSupport x y hxy
              have nz : z ≠ w := fun e => ny (mem_filter.mpr ⟨yR, (e ▸ hyz).symm⟩)
              have zB : z ∈ B := by by_contra hh; exact nz (sole z hxz hh)
              have yL : y ∉ L := fun hh => (mem_sdiff.mp hh).2 yR
              have hlow := hb y yC (by simpa using ⟨ny,yL⟩)
              have hsub : ({x,z} : Finset V) ⊆ C.filter (G.Adj y) := by
                intro v hv
                rcases mem_insert.mp hv with rfl | hv
                · exact mem_filter.mpr ⟨hxC,hxy.symm⟩
                · obtain rfl := mem_singleton.mp hv
                  exact mem_filter.mpr ⟨(mem_inter.mp zB).1,hyz⟩
              have heq : x ≠ z := fun e => G.loopless.irrefl x (e ▸ hxz)
              have hh := card_le_card hsub
              simp [heq] at hh
              change 2 ≤ d G C y at hh
              omega
            have nxy : y ≠ x := fun e => G.loopless.irrefl x (e ▸ hxy)
            exact mem_insert_of_mem (mem_erase.mpr ⟨nxy,yK⟩)
        have hk := card_le_card all
        change d G univ x ≤ _ at hk
        have nw : w ∉ K.erase x := fun hy => wR (Ksub (mem_of_mem_erase hy))
        rw [card_insert_of_notMem nw, card_erase_of_mem hxK] at hk
        have hxd : 3 ≤ d G univ x := (mem_filter.mp hxR).2
        omega
      · have hxL : x ∉ L := fun h => (mem_sdiff.mp h).2 hxR
        have hlow := hb x hxC (by simpa using ⟨hxK,hxL⟩)
        have hxD : 3 ≤ d G univ x := (mem_filter.mp hxR).2
        have hsum := d_split G C x
        have hm : Cᶜ ⊆ Bᶜ := by
          intro y hy
          exact mem_compl.mpr (fun hz => (mem_compl.mp hy) (mem_inter.mp hz).1)
        exact (show 2 ≤ d G Cᶜ x by omega).trans (d_mono G hm x)
    have ca := (rem_iff_le_M G _).2 ⟨A,remA,le_rfl⟩
    have cb := (rem_iff_le_M G _).2 ⟨B,remB,le_rfl⟩
    have eq : R \ C = R \ B := by
      ext x
      simp [B]
    have ca' : A.card = (R \ B).card + 1 := by
      have nmem : w ∉ R \ C := fun h => wR (mem_sdiff.mp h).1
      rw [show A = insert w (R \ C) from rfl, card_insert_of_notMem nmem, eq]
    have cR := card_sdiff_add_card_eq_card bR
    change 1 + R.card ≤ _
    omega

/-- A triangle-supported graph with no isolated vertices has minimum degree two. -/
theorem supported_degree_ge_two (G : SimpleGraph V)
    (hSupport : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hn : ∀ x, 0 < d G univ x) (x : V) : 2 ≤ d G univ x := by
  classical
  obtain ⟨y, hy⟩ := card_pos.mp (hn x)
  have hxy := (mem_filter.mp hy).2
  obtain ⟨z,hxz,hyz⟩ := hSupport x y hxy
  have hneq : y ≠ z := fun e => G.loopless.irrefl y (e ▸ hyz)
  have hss : ({y,z} : Finset V) ⊆ univ.filter (G.Adj x) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hy
    · rw [mem_singleton.mp hv]
      exact mem_filter.mpr ⟨mem_univ _,hxz⟩
  have h := card_le_card hss
  simpa [hneq,d] using h

/-- Full arithmetic and injectivity conclusions (40)–(42) for a component
with an ear. This is a reduction, not an exclusion of the tight state. -/
theorem supported_ear_tight_state (G : SimpleGraph V)
    (hSupport : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hn : ∀ x, 0 < d G univ x) (w : V) (hEar : d G univ w = 2)
    (hFail : 2 * M G < 1 + t G) :
    let R := univ.filter (fun x => 3 ≤ d G univ x)
    2 * M G = R.card + 1 ∧ t G = R.card + 1 ∧
      R.card % 2 = 1 ∧ Set.InjOn (triangleCount G) R := by
  classical
  dsimp only
  let R := univ.filter (fun x => 3 ≤ d G univ x)
  change 2 * M G = R.card + 1 ∧ t G = R.card + 1 ∧
      R.card % 2 = 1 ∧ Set.InjOn (triangleCount G) R
  have hLower : 1 + R.card ≤ 2 * M G := supported_ear_twice_M G hSupport w hEar
  have hImage : t G ≤ (R.image (triangleCount G)).card + 1 := by
    have s : univ.image (triangleCount G) ⊆ R.image (triangleCount G) ∪ {1} := by
      intro j hj
      obtain ⟨x, _, rfl⟩ := mem_image.mp hj
      by_cases h : 3 ≤ d G univ x
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
      · apply mem_union_right
        have hcut := triangleCount_le_one_of_degree_le_two G x (by omega)
        have hp := positive_triangleCount_of_supported_edge G hSupport x (hn x)
        have : triangleCount G x = 1 := by omega
        simpa using this
    exact (card_le_card s).trans ((card_union_le _ _).trans (by simp))
  have hUpper := card_image_le (s := R) (f := triangleCount G)
  have hth : 2 * M G = R.card + 1 := by omega
  have hC : t G = R.card + 1 := by omega
  exact ⟨hth,hC,by omega,injOn_of_card_image_eq (by omega)⟩

/-- Shared counting step in Parts II–IV: distinct integer values at least
two, after removing exceptions, must reach card(R)−card(E)+1. -/
theorem large_count_after_exceptions (f : V → ℕ) (R E : Finset V)
    (hInj : Set.InjOn f R) (hPos : ∀ x ∈ R, 2 ≤ f x)
    (hSize : E.card < R.card) :
    ∃ x ∈ R \ E, R.card + 1 - E.card ≤ f x := by
  classical
  by_contra! h
  let S := R \ E
  have hS : ∀ x ∈ S, x ∈ R := fun x hx => (mem_sdiff.mp hx).1
  have hi : Set.InjOn f S := fun _ hx _ hy hh => hInj (hS _ hx) (hS _ hy) hh
  have hs : S.image f ⊆ Icc 2 (R.card - E.card) := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨hPos x (hS x hx), by have hh := h x hx; omega⟩
  have hc := card_le_card hs
  rw [card_image_of_injOn hi, Nat.card_Icc] at hc
  have eq : S = R \ (R ∩ E) := by
    ext x
    simp [S]
  have he := card_sdiff_add_card_eq_card (inter_subset_left : R ∩ E ⊆ R)
  rw [← eq] at he
  have hE := card_le_card (inter_subset_right : R ∩ E ⊆ E)
  omega

/-- Arithmetic endgame for IV.3: lower missing-count threshold forces
a nonexceptional ordinary vertex attaining the absolute upper bound.
The local equality case is exposed rather than assumed false. -/
theorem no_blockers_count_saturation (f : V → ℕ) (R X Centers A C Tight : Finset V)
    (h : ℕ) (hh : 3 ≤ h) (hR : R.card = 2*h+1) (hCenters : Centers.card = 2)
    (hCover : R ⊆ A ∪ C ∪ Centers) (hT : Tight ⊆ Centers)
    (hX : X.card ≤ Tight.card) (hInj : Set.InjOn f R)
    (hPos : ∀ x ∈ R, 2 ≤ f x) (hA : ∀ x ∈ A \ X, f x ≤ 2*h)
    (hC : ∀ x ∈ C, f x ≤ 2*h-1) (hTc : ∀ x ∈ Tight, f x ≤ h+1) :
    X.card = Tight.card ∧ ∃ x ∈ A \ X, x ∈ R ∧ f x = 2*h := by
  classical
  let E := X ∪ (Centers \ Tight)
  have ec := card_union_le X (Centers \ Tight)
  have et := card_sdiff_add_card_eq_card hT
  have ec' : E.card + Tight.card ≤ X.card + 2 := by change E.card ≤ _ at ec; omega
  have eSmall : E.card < R.card := by omega
  obtain ⟨x,hx,hi⟩ := large_count_after_exceptions f R E hInj hPos eSmall
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
  have nx : x ∉ X := fun h => hn (mem_union_left _ h)
  have nC : x ∉ Centers \ Tight := fun h => hn (mem_union_right _ h)
  have hmin : 2*h + Tight.card ≤ f x + X.card := by omega
  have hLo : 2*h ≤ f x := by omega
  have hNoC : x ∉ C := fun hc => by have := hC x hc; omega
  have hNoCenter : x ∉ Centers := by
    intro hc
    have ht : x ∈ Tight := by
      by_contra hnT
      exact nC (mem_sdiff.mpr ⟨hc,hnT⟩)
    have := hTc x ht
    omega
  have hxA : x ∈ A \ X := by
    refine mem_sdiff.mpr ⟨?_,nx⟩
    simpa [hNoC,hNoCenter] using hCover hr
  have hHi := hA x hxA
  exact ⟨by omega,x,hxA,hr,by omega⟩

/-- Swapping vertices with identical neighbors away from the swapped
pair preserves the triangle count (whether or not the pair is adjacent). -/
theorem triangleCount_eq_of_twins (G : SimpleGraph V) (x y : V)
    (ht : ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)) :
    triangleCount G x = triangleCount G y := by
  classical
  by_cases e : x = y
  · rw [e]
  let E := (Equiv.swap x y).toEmbedding
  have pres : ∀ a b, G.Adj (E a) (E b) ↔ G.Adj a b := by
    intro a b
    by_cases ha : a = x
    · subst a
      by_cases hb : b = x
      · subst b; simp [E]
      by_cases hc : b = y
      · subst b
        simpa [E] using (show G.Adj y x ↔ G.Adj x y from ⟨fun h => h.symm, fun h => h.symm⟩)
      simp only [E, Equiv.toEmbedding_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hb hc]
      exact (ht b hb hc).symm
    by_cases hc : a = y
    · subst a
      by_cases hb : b = x
      · subst b
        simpa [E] using (show G.Adj x y ↔ G.Adj y x from ⟨fun h => h.symm, fun h => h.symm⟩)
      by_cases hc : b = y
      · subst b; simp [E]
      simp only [E, Equiv.toEmbedding_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hb hc]
      exact ht b hb hc
    by_cases hb : b = x
    · subst b
      simp only [E, Equiv.toEmbedding_apply, Equiv.swap_apply_of_ne_of_ne ha hc, Equiv.swap_apply_left]
      exact ⟨fun h => ((ht a ha hc).mpr h.symm).symm, fun h => ((ht a ha hc).mp h.symm).symm⟩
    by_cases hd : b = y
    · subst b
      simp only [E, Equiv.toEmbedding_apply, Equiv.swap_apply_of_ne_of_ne ha hc, Equiv.swap_apply_right]
      exact ⟨fun h => ((ht a ha hc).mp h.symm).symm, fun h => ((ht a ha hc).mpr h.symm).symm⟩
    simp [E,Equiv.swap_apply_of_ne_of_ne ha hc,Equiv.swap_apply_of_ne_of_ne hb hd]
  have mapCli : ∀ {S : Finset V}, G.IsNClique 3 S → G.IsNClique 3 (S.map E) := by
    intro S hS
    refine ⟨?_,(card_map E).trans hS.card_eq⟩
    intro a ha b hb hne
    change a ∈ S.map E at ha
    change b ∈ S.map E at hb
    obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_map.mp hb
    exact (pres a' b').mpr (hS.isClique ha' hb' (fun h => hne (congrArg E h)))
  have al : ∀ (a b : V), E a = b → triangleCount G a ≤ triangleCount G b := by
    intro a b he
    unfold triangleCount
    apply card_le_card_of_injOn (fun S => S.map E)
    · intro S hS
      obtain ⟨hc,ha⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr (mapCli
        (SimpleGraph.mem_cliqueFinset_iff.mp hc)),he ▸ mem_map_of_mem E ha⟩
    · exact (map_injective E).injOn
  exact le_antisymm (al x y (by simp [E])) (al y x (by simp [E]))

end Audit017
#print axioms Audit017.independent_prefix_bound
#print axioms Audit017.tight_independent_neighborhood_bound
#print axioms Audit017.distinct_counts_le_high_add_two
#print axioms Audit017.high_triangleCount_ge_two
#print axioms Audit017.supported_counts_le_high_add_one
#print axioms Audit017.supported_ear_twice_M
#print axioms Audit017.supported_ear_tight_state
#print axioms Audit017.large_count_after_exceptions
#print axioms Audit017.no_blockers_count_saturation
#print axioms Audit017.triangleCount_eq_of_twins
