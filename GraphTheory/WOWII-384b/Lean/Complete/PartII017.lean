import Pair017
namespace Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every possible obstruction to the strict majority for distinct triangle counts ≥2
has at least two exceptional A-vertices, each covered by tight cubic blockers in B.
There are only one or two possible blockers, each covering at most two exceptions. -/
theorem partII_obstruction (G : SimpleGraph V) (J : Finset V) (m : ℕ)
    (hm : 0 < m) (hcard : J.card = 2*m) (hdeg : ∀ x ∈ J, 3 ≤ d G univ x)
    (htri : ∀ x ∈ J, 2 ≤ triangleCount G x)
    (hdist : Set.InjOn (triangleCount G) (↑J))
    (hcap : ∀ S ⊆ J, Removable G S → S.card ≤ m) :
    ∃ A B X K : Finset V, A ∪ B = J ∧ Disjoint A B ∧ A.card=m ∧ B.card=m ∧
      Removable G A ∧ Removable G B ∧ (∀ z ∈ B, d G Aᶜ z ≤ 1) ∧
      X = A.filter (fun z => 2 ≤ d G Bᶜ z) ∧
      K = B.filter (fun z => d G univ z=3 ∧ d G Bᶜ z=2) ∧
      X ⊆ K.biUnion (fun z => Bᶜ.filter (G.Adj z)) ∧
      2 ≤ X.card ∧ X.card ≤ 2*K.card ∧ 1 ≤ K.card ∧ K.card ≤ 2 := by
  classical
  obtain ⟨Z,hF,_,hin,hout⟩ := partition G Jᶜ univ (Finset.subset_univ _)
  let A := Zᶜ
  let B := Z ∩ J
  have hAJ : A ⊆ J := by
    intro x hx
    by_contra hn
    exact Finset.mem_compl.mp hx (hF (Finset.mem_compl.mpr hn))
  have hBJ : B ⊆ J := Finset.inter_subset_right
  have hBZ : B ⊆ Z := Finset.inter_subset_left
  have hdis : Disjoint A B := Finset.disjoint_left.mpr (fun _ hx h => Finset.mem_compl.mp hx (hBZ h))
  have hAB : A ∪ B = J := by
    ext x
    constructor
    · intro hx; exact (Finset.mem_union.mp hx).elim (fun h => hAJ h) (fun h => hBJ h)
    · intro hx
      by_cases he : x ∈ Z
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he,hx⟩)
      · exact Finset.mem_union_left _ (Finset.mem_compl.mpr he)
  have hAc : Aᶜ = Z := compl_compl _
  have hArem : Removable G A := by
    intro x hx; rw [hAc]; exact hin x (mem_univ _) (Finset.mem_compl.mp hx)
  have hBy : ∀ y ∈ B, d G Aᶜ y ≤ 1 := by
    intro y hy; rw [hAc]
    exact hout y (hBZ hy) (by simpa using hBJ hy)
  have hBdeg : ∀ y ∈ B, d G B y ≤ 1 := by
    intro y hy; exact (d_mono G hBZ y).trans (hAc ▸ hBy y hy)
  have hBrem : Removable G B := by
    intro y hy; have := hdeg y (hBJ hy); have := hBdeg y hy; have := d_split G B y; omega
  have h₁ := hcap A hAJ hArem
  have h₂ := hcap B hBJ hBrem
  have hc := Finset.card_union_of_disjoint hdis
  rw [hAB,hcard] at hc
  have ha : A.card = m := by omega
  have hb : B.card = m := by omega
  let X := A.filter (fun x => 2 ≤ d G Bᶜ x)
  have hXA : X ⊆ A := Finset.filter_subset _ _
  have hwit : ∀ x ∈ X, ∃ y ∈ B, G.Adj x y ∧ d G univ y = 3 ∧ d G Bᶜ y = 2 := by
    intro x hx
    have hxb : x ∉ B := Finset.disjoint_left.mp hdis (hXA hx)
    have hf : ¬ Removable G (insert x B) := by
      intro h
      have hh := hcap _ (Finset.insert_subset (hAJ (hXA hx)) hBJ) h
      rw [Finset.card_insert_of_notMem hxb] at hh
      omega
    obtain ⟨y,hy,had,hd⟩ := blocking_witness G B hxb hBrem (Finset.mem_filter.mp hx).2 hf
    have := hdeg y (hBJ hy); have := d_split G B y; have := hBdeg y hy
    exact ⟨y,hy,had,by omega,hd⟩

  let K := B.filter (fun z => d G univ z=3 ∧ d G Bᶜ z=2)
  have hKB : K ⊆ B := Finset.filter_subset _ _
  have hcov : X ⊆ K.biUnion (fun z => Bᶜ.filter (G.Adj z)) := by
    intro x hx
    obtain ⟨y,hy,had,hg,ho⟩ := hwit x hx
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hg,ho⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis (hXA hx)),had.symm⟩⟩
  have hmaxX : X.card ≤ 2*K.card := by
    have h := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le)
    calc X.card ≤ ∑ y ∈ K, (Bᶜ.filter (G.Adj y)).card := h
      _ = ∑ _ ∈ K, 2 := Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2.2)
      _ = 2*K.card := by simp [Nat.mul_comm]
  have hmaxK : K.card ≤ 2 := by
    have hi : K.image (triangleCount G) ⊆ Finset.Icc 2 3 := by
      intro n hn
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨htri z (hBJ (hKB hz)),cubic_triangles_le G z (Finset.mem_filter.mp hz).2.1⟩
    have h := Finset.card_le_card hi
    rw [Finset.card_image_of_injOn (fun _ hx _ hy he => hdist (hBJ (hKB hx)) (hBJ (hKB hy)) he),Nat.card_Icc] at h
    omega
  have hminX : 2 ≤ X.card := by
    by_contra! hsz
    have hX : X.card ≤ 2 := by omega
    have lowA : ∀ x ∈ A, x ∉ X → d G A x ≤ 1 := by
      intro x hx hn
      have h : ¬ 2 ≤ d G Bᶜ x := fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩)
      have hsub : A ⊆ Bᶜ := fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis hz)
      have := d_mono G hsub x; omega
    have ea := edges_few_special G A X hX lowA A (fun _ h => h) (Finset.card_pos.mp (by omega))
    have eb := edges_few_special G B ∅ (by simp) (fun z hz _ => hBdeg z hz) B (fun _ h => h) (Finset.card_pos.mp (by omega))
    have hbound : ∀ x ∈ J \ X, triangleCount G x ≤ 2*m-1 := by
      intro x hx
      obtain ⟨hxj,hxx⟩ := Finset.mem_sdiff.mp hx
      rw [← hAB] at hxj
      rcases Finset.mem_union.mp hxj with hxa|hxb
      · have hlow : d G Bᶜ x ≤ 1 := by
          by_contra! h
          exact hxx (Finset.mem_filter.mpr ⟨hxa,h⟩)
        have := triangle_atmost_one_outside G B x hlow
        omega
      · have := triangle_atmost_one_outside G A x (hBy x hxb)
        omega

    have hi : (J \ X).image (triangleCount G) ⊆ Finset.Icc 2 (2*m-1) := by
      intro n hn
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨htri z (Finset.mem_sdiff.mp hz).1,hbound z hz⟩
    have hh := Finset.card_le_card hi
    rw [Nat.card_Icc,Finset.card_image_of_injOn (by intro x hx y hy he; exact hdist (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 he)] at hh
    have := Finset.card_sdiff_add_card_eq_card (hXA.trans hAJ)
    omega
  exact ⟨A,B,X,K,hAB,hdis,ha,hb,hArem,hBrem,hBy,rfl,rfl,hcov,hminX,hmaxX,by omega,hmaxK⟩

/-- Complete no-cubic subcase of Part II, even for arbitrary residual sets J. -/
theorem partII_no_cubic (G : SimpleGraph V) (J : Finset V) (m : ℕ)
    (hm : 0 < m) (hcard : J.card = 2*m) (hdeg : ∀ x ∈ J, 4 ≤ d G univ x)
    (htri : ∀ x ∈ J, 2 ≤ triangleCount G x) (hdist : Set.InjOn (triangleCount G) (↑J)) :
    ∃ S ⊆ J, Removable G S ∧ m < S.card := by
  classical
  by_contra! hcap
  obtain ⟨A,B,_,K,hab,_,_,_,_,_,_,_,hk,_,_,_,hmin,_⟩ :=
    partII_obstruction G J m hm hcard (fun z hz => (hdeg z hz).trans' (by decide)) htri hdist hcap
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  rw [hk] at hz
  obtain ⟨hb,hd,_⟩ := Finset.mem_filter.mp hz
  have hj : z∈J := hab ▸ Finset.mem_union_right A hb
  have := hdeg z hj
  omega

#print axioms partII_obstruction
#print axioms partII_no_cubic
/-- Exact count of the new edges when a fresh vertex is inserted. -/
theorem edges_insert_eq (G : SimpleGraph V) (S : Finset V) (q : V) (hq : q ∉ S) :
    (edges G (insert q S)).card = (edges G S).card + d G S q := by
  classical
  let N := S.filter (G.Adj q)
  let H := N.image (fun z => ({q,z} : Finset V))
  have hi : H.card = d G S q := by
    apply Finset.card_image_of_injOn
    intro p hp r hr eq
    have hp' : q ≠ p := (Finset.mem_filter.mp hp).2.ne
    have hr' : q ≠ r := (Finset.mem_filter.mp hr).2.ne
    have e := congrArg (fun s : Finset V => s.erase q) eq
    simpa [Finset.erase_insert,hp',hr'] using e
  have hd : Disjoint (edges G S) H := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hf
    exact hq ((Finset.mem_filter.mp he).2 (by simp))
  have hmono := edges_mono G (Finset.subset_insert q S)
  have hsub : edges G S ∪ H ⊆ edges G (insert q S) := by
    apply Finset.union_subset hmono
    intro e he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hz,ha⟩ := Finset.mem_filter.mp hz
    have hcl : G.IsNClique 2 {q,z} := ⟨by simpa [ha.ne] using ha,by simp [ha.ne]⟩
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr hcl,by simp [hz]⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,hi] at hh
  exact le_antisymm (edges_insert_le G S q) hh

/-- Equality at the triangle bound with at most one exterior neighbor forces the
vertex and its unique exterior neighbor to see the whole opposite set. -/
theorem saturated (G : SimpleGraph V) (A : Finset V) (c : V) (hpos : A.Nonempty)
    (hout : d G Aᶜ c ≤ 1) (hsat : (edges G A).card + A.card ≤ triangleCount G c) :
    ∃ q ∈ Aᶜ, G.Adj c q ∧ univ.filter (G.Adj c) = insert q A ∧
        ∀ z ∈ A, G.Adj c z ∧ G.Adj q z := by
  classical
  let N := univ.filter (G.Adj c)
  let I := A.filter (G.Adj c)
  let O := Aᶜ.filter (G.Adj c)
  have hIo : I ⊆ A := Finset.filter_subset _ _
  have hNo : N ⊆ I ∪ O := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,(Finset.mem_filter.mp hx).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ha,(Finset.mem_filter.mp hx).2⟩)
  have ht := triangle_eq_edges G c
  change triangleCount G c = (edges G N).card at ht
  have hex : O.Nonempty := by
    by_contra! he
    have hem := he
    rw [hem,Finset.union_empty] at hNo
    have := Finset.card_le_card (edges_mono G (hNo.trans hIo))
    have := Finset.card_pos.mpr hpos; omega
  obtain ⟨q,hq⟩ := hex
  have ho : O = {q} := by
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hq)
    intro z hz
    exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hout z hz q hq)
  have hqa := Finset.mem_compl.mp (Finset.mem_filter.mp hq).1
  have hqi : q ∉ I := fun h => hqa (hIo h)
  have hN : N = insert q I := by
    rw [ho,Finset.union_singleton] at hNo
    apply Finset.Subset.antisymm hNo
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_insert.mp hz).elim
      (fun h => h ▸ (Finset.mem_filter.mp hq).2) (fun h => (Finset.mem_filter.mp h).2)⟩
  have ht' := ht
  rw [hN,edges_insert_eq G I q hqi] at ht'
  have hIE := Finset.card_le_card (edges_mono G hIo)
  have hIC := Finset.card_le_card hIo
  have hQ : d G I q ≤ I.card := Finset.card_filter_le ..
  have hIA : I = A := Finset.eq_of_subset_of_card_le hIo (by omega)
  have hNq : A.filter (G.Adj q) = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
    change A.card ≤ d G A q; rw [←hIA]; omega)
  refine ⟨q,(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2,hIA ▸ hN,?_⟩
  intro z hz
  exact ⟨(Finset.mem_filter.mp (hIA ▸ hz : z ∈ I)).2,(Finset.mem_filter.mp (Eq.mpr (congrArg (fun T : Finset V => z ∈ T) hNq) hz)).2⟩
/-- In the even tight partition of II a single cubic blocker is impossible.
No condition on vertices outside J is needed. -/
theorem partII_single_impossible (G : SimpleGraph V) (J A B X K : Finset V) (m : ℕ)
    (hcard : J.card = 2*m) (htri : ∀ x ∈ J, 2 ≤ triangleCount G x)
    (hdist : Set.InjOn (triangleCount G) (↑J))
    (hAB : A ∪ B = J) (hdis : Disjoint A B) (ha : A.card=m) (hb : B.card=m)
    (hBy : ∀ z ∈ B, d G Aᶜ z ≤ 1) (hXdef : X = A.filter (fun z => 2 ≤ d G Bᶜ z))
    (hKdef : K = B.filter (fun z => d G univ z=3 ∧ d G Bᶜ z=2))
    (hcov : X ⊆ K.biUnion (fun z => Bᶜ.filter (G.Adj z)))
    (hmin : 2 ≤ X.card) (hK : K.card = 1) : False := by
  classical
  obtain ⟨b,hbK⟩ := Finset.card_eq_one.mp hK
  have hbmem : b ∈ K := hbK ▸ Finset.mem_singleton_self _
  rw [hKdef] at hbmem
  obtain ⟨hbB,hcubic,houtb⟩ := Finset.mem_filter.mp hbmem
  rw [hbK,Finset.singleton_biUnion] at hcov
  have hXe : X = Bᶜ.filter (G.Adj b) := Finset.eq_of_subset_of_card_le hcov (by
    change d G Bᶜ b ≤ X.card; omega)
  have hxc := Finset.card_le_card hcov
  change X.card ≤ d G Bᶜ b at hxc
  have hX : X.card = 2 := by omega
  have hXA : X ⊆ A := hXdef ▸ Finset.filter_subset _ _
  have hAJ : A ⊆ J := hAB ▸ Finset.subset_union_left
  have hBJ : B ⊆ J := hAB ▸ Finset.subset_union_right
  have hm2 : 2 ≤ m := by have := Finset.card_le_card hXA; omega
  have hABc : A ⊆ Bᶜ := fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis hz)
  have hBAc : B ⊆ Aᶜ := fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_right.mp hdis hz)
  have hlow : ∀ z ∈ A, z ∉ X → d G Bᶜ z ≤ 1 := by
    intro z hz hn
    rw [hXdef] at hn
    have : ¬ 2 ≤ d G Bᶜ z := fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩); omega
  have hlowA : ∀ z ∈ A, z ∉ X → d G A z ≤ 1 := fun z hz hh => (d_mono G hABc z).trans (hlow z hz hh)
  have forest := edges_few_special G A X (by omega) hlowA
  have hApos := Finset.card_pos.mp (show 0 < A.card by omega)
  have ea := forest A (fun _ h => h) hApos
  have hnonadj : ∀ z ∈ A, z ∉ X → ¬ G.Adj z b := by
    intro z hz hn he
    apply hn; rw [hXe]
    exact Finset.mem_filter.mpr ⟨hABc hz,he.symm⟩
  let T := B.erase b
  have hTcard : T.card = B.card-1 := Finset.card_erase_of_mem hbB
  have hTB : T ⊆ B := Finset.erase_subset _ _
  have et := edges_few_special G T ∅ (by simp) (fun z hz _ => (d_mono G (hTB.trans hBAc) z).trans (hBy z (hTB hz))) T (fun _ h => h) (Finset.card_pos.mp (by omega))
  have bord : ∀ z ∈ A, z ∉ X → triangleCount G z ≤ 2*m-3 := by
    intro z hz hn
    have h := hnonadj z hz hn
    have he : d G Tᶜ z = d G Bᶜ z := by
      unfold d
      congr 1; ext v
      simp [T]
      grind
    have h₀ := triangle_atmost_one_outside G T z (he ▸ hlow z hz hn)
    omega
  have hex : ∃ z ∈ J \ X, 2*m-1 ≤ triangleCount G z := by
    by_contra! hh
    have hi : (J \ X).image (triangleCount G) ⊆ Finset.Icc 2 (2*m-2) := by
      intro n hn
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
      have := hh z hz
      exact Finset.mem_Icc.mpr ⟨htri z (Finset.mem_sdiff.mp hz).1,by omega⟩
    have hh := Finset.card_le_card hi
    rw [Nat.card_Icc,Finset.card_image_of_injOn (by intro x hx y hy he; exact hdist (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 he)] at hh
    have := Finset.card_sdiff_add_card_eq_card (hXA.trans hAJ)
    omega
  obtain ⟨c,hc,hτ⟩ := hex
  obtain ⟨hcJ,hcX⟩ := Finset.mem_sdiff.mp hc
  have hcB : c ∈ B := by
    rw [←hAB] at hcJ
    rcases Finset.mem_union.mp hcJ with hc|hc
    · have := bord c hc hcX; omega
    · exact hc
  have hct := triangle_atmost_one_outside G A c (hBy c hcB)
  have hsat : triangleCount G c = (edges G A).card + A.card := by omega
  have hedge : (edges G A).card = m-1 := by omega
  obtain ⟨q,hqa,hcq,hNc,hcovers⟩ := saturated G A c hApos (hBy c hcB) hsat.ge
  have hcA := hBAc hcB
  by_cases hqB : q ∈ B
  · have hnq : univ.filter (G.Adj q) = insert c A := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · intro had
        by_cases hz : z ∈ A
        · exact Or.inr hz
        · exact Or.inl (Finset.card_le_one.mp (hBy q hqB) z (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hz,had⟩) c (Finset.mem_filter.mpr ⟨hcA,hcq.symm⟩))
      · rintro (rfl|hz)
        · exact hcq.symm
        · exact (hcovers z hz).2
    have he : d G A c = A.card := by
      unfold d; rw [Finset.filter_true_of_mem (fun z hz => (hcovers z hz).1)]
    have hτq := triangle_eq_edges G q
    rw [hnq,edges_insert_eq G A c (Finset.mem_compl.mp hcA),he] at hτq
    exact hcq.ne (hdist (hBJ hcB) (hBJ hqB) (hsat.trans hτq.symm))
  · have hbdeg := d_split G B b
    have hh : (B.filter (G.Adj b)).Nonempty := Finset.card_pos.mp (show 0 < d G B b by omega)
    obtain ⟨p,hp⟩ := hh
    obtain ⟨hpB,hbp⟩ := Finset.mem_filter.mp hp
    have hnot : ∀ z ∈ B, ¬ G.Adj c z := by
      intro z hz had
      have eq := Finset.card_le_one.mp (hBy c hcB) z (Finset.mem_filter.mpr ⟨hBAc hz,had⟩) q (Finset.mem_filter.mpr ⟨hqa,hcq⟩)
      exact hqB (eq ▸ hz)
    have hbc : b ≠ c := by intro h; exact hnot p hpB (h ▸ hbp)
    have hpc : p ≠ c := by intro h; exact hnot b hbB (h ▸ hbp.symm)
    have hm3 : 3 ≤ m := by
      have hsub : ({b,p,c} : Finset V) ⊆ B := Finset.insert_subset hbB (Finset.insert_subset hpB (Finset.singleton_subset_iff.mpr hcB))
      have h := Finset.card_le_card hsub
      simp [hbp.ne,hbc,hpc] at h
      omega
    have hn : ¬ A ⊆ X := by intro h; have := Finset.card_le_card h; omega
    obtain ⟨z,hz,hzX⟩ := Finset.not_subset.mp hn
    have hzq := (hcovers z hz).2.symm
    have hzero : d G (A.erase z) z = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro v hv had
      have eq := Finset.card_le_one.mp (hlow z hz hzX) v (Finset.mem_filter.mpr ⟨hABc (Finset.mem_of_mem_erase hv),had⟩) q
        (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hqB,hzq⟩)
      exact Finset.mem_compl.mp hqa (eq ▸ Finset.mem_of_mem_erase hv)
    have hsize := Finset.card_erase_of_mem hz
    have hf := forest (A.erase z) (Finset.erase_subset _ _) (Finset.card_pos.mp (by omega))
    have hh := edges_insert_le G (A.erase z) z
    rw [Finset.insert_erase hz,hzero] at hh
    omega

#print axioms partII_single_impossible
end Audit017.Pair
