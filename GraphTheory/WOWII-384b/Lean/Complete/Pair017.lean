import Audit017
namespace Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def edges (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  (G.cliqueFinset 2).filter (· ⊆ S)

theorem edges_mono (G : SimpleGraph V) {S T : Finset V} (hst : S ⊆ T) :
    edges G S ⊆ edges G T := by
  intro e he
  obtain ⟨h, hs⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h,hs.trans hst⟩

omit [Fintype V] in
theorem apex_injection (x : V) (C : Finset (Finset V))
    (hx : ∀ s ∈ C, x ∈ s) : Set.InjOn (fun s : Finset V => s.erase x) (↑C) := by
  intro a ha b hb eq
  have h := congrArg (insert x) eq
  simpa [Finset.insert_erase (hx a ha),Finset.insert_erase (hx b hb)] using h

theorem triangle_le_edges (G : SimpleGraph V) (x : V) :
    triangleCount G x ≤ (edges G (univ.filter (G.Adj x))).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun s : Finset V => s.erase x) _ (apex_injection x _ (by simp))
  intro s hs
  obtain ⟨hcl,hxs⟩ := Finset.mem_filter.mp hs
  have h := SimpleGraph.mem_cliqueFinset_iff.mp hcl
  apply Finset.mem_filter.mpr
  constructor
  · apply SimpleGraph.mem_cliqueFinset_iff.mpr
    refine ⟨fun _ hi _ hj hne => h.isClique (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) hne,?_⟩
    simp [Finset.card_erase_of_mem hxs,h.card_eq]
  · intro y hy
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.isClique hxs hy hne.symm⟩

theorem edges_le_choose (G : SimpleGraph V) (S : Finset V) :
    (edges G S).card ≤ S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card
  intro e he
  obtain ⟨h,hs⟩ := Finset.mem_filter.mp he
  exact Finset.mem_powersetCard.mpr ⟨hs,(SimpleGraph.mem_cliqueFinset_iff.mp h).card_eq⟩

theorem cubic_triangles_le (G : SimpleGraph V) (x : V) (h : d G univ x = 3) :
    triangleCount G x ≤ 3 := by
  have hx := (triangle_le_edges G x).trans (edges_le_choose G _)
  change triangleCount G x ≤ (d G univ x).choose 2 at hx
  simpa [h] using hx

/-- If an extra vertex cannot be inserted into an omissible set, one
of the old vertices is tight, adjacent to the proposed insertion. -/
theorem blocking_witness (G : SimpleGraph V) (B : Finset V) {x : V} (hx : x ∉ B)
    (hB : Removable G B) (hown : 2 ≤ d G Bᶜ x) (hfail : ¬ Removable G (insert x B)) :
    ∃ y ∈ B, G.Adj x y ∧ d G Bᶜ y = 2 := by
  classical
  have hc : Bᶜ = insert x (insert x B)ᶜ := by ext w; simp; grind
  have hnot : x ∉ (insert x B)ᶜ := by simp
  by_contra! hn
  apply hfail
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|hy
  · rw [hc,d_insert G hnot] at hown; simpa using hown
  · have hb := hB y hy
    have he := d_insert G hnot y
    rw [← hc] at he
    by_cases ha : G.Adj x y
    · have := hn y hy ha
      simp only [ha,ite_true] at he
      omega
    · simp only [ha,ite_false, Nat.add_zero] at he; omega


theorem edges_insert_le (G : SimpleGraph V) (S : Finset V) (z : V) :
    (edges G (insert z S)).card ≤ (edges G S).card + d G S z := by
  classical
  let E := edges G (insert z S)
  let H := E.filter (z ∈ ·)
  have hn : (E.filter (fun e => z ∉ e)) ⊆ edges G S := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_filter.mp he
    obtain ⟨hcl,hsub⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hcl, fun y hy => (Finset.mem_insert.mp (hsub hy)).resolve_left (by intro eq; exact hn (eq ▸ hy))⟩
  let N := S.filter (G.Adj z)
  have h₁ : H.card ≤ (N.image (fun w : V => ({w} : Finset V))).card := by
    apply Finset.card_le_card_of_injOn (fun s : Finset V => s.erase z) _ (apex_injection z H (by simp [H]))
    intro e he
    obtain ⟨he,hz⟩ := Finset.mem_filter.mp he
    obtain ⟨hcl,hsub⟩ := Finset.mem_filter.mp he
    have h := SimpleGraph.mem_cliqueFinset_iff.mp hcl
    have h1 : (e.erase z).card = 1 := by simp [Finset.card_erase_of_mem hz,h.card_eq]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hm : w ∈ e.erase z := by rw [hw]; simp
    obtain ⟨hne, hwe⟩ := Finset.mem_erase.mp hm
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp (hsub hwe)).resolve_left hne, h.isClique hz hwe hne.symm⟩,hw.symm⟩
  have h₂ : H.card ≤ d G S z := h₁.trans Finset.card_image_le
  have h₃ := Finset.card_le_card hn
  have h₄ := Finset.card_filter_add_card_filter_not (s:=E) (z ∈ ·)
  change H.card + _ = (edges G (insert z S)).card at h₄
  omega

theorem edges_few_special (G : SimpleGraph V) (A X : Finset V) (hx : X.card ≤ 2)
    (hlow : ∀ z ∈ A, z ∉ X → d G A z ≤ 1) :
    ∀ S ⊆ A, S.Nonempty → (edges G S).card < S.card := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hsub hpos
    by_cases hsmall : S.card ≤ 2
    · have h := edges_le_choose G S
      have hpos' := Finset.card_pos.mpr hpos
      have hh : S.card = 1 ∨ S.card = 2 := by omega
      rcases hh with hh|hh <;> simp [hh] at h ⊢ <;> omega
    · have hnot : ¬ S ⊆ X := fun h => hsmall ((Finset.card_le_card h).trans hx)
      obtain ⟨z,hz,hzX⟩ := Finset.not_subset.mp hnot
      have hcard := Finset.card_erase_of_mem hz
      have h₁ := ih (S.erase z) (Finset.erase_ssubset hz) ((Finset.erase_subset _ _).trans hsub) (Finset.card_pos.mp (by omega))
      have h₂ := edges_insert_le G (S.erase z) z
      rw [Finset.insert_erase hz] at h₂
      have h₃ := (d_mono G ((Finset.erase_subset z S).trans hsub) z).trans (hlow z (hsub hz) hzX)
      omega

theorem triangle_atmost_one_outside (G : SimpleGraph V) (S : Finset V) (x : V)
    (h : d G Sᶜ x ≤ 1) : triangleCount G x ≤ (edges G S).card + S.card := by
  classical
  let N := univ.filter (G.Adj x)
  let O := Sᶜ.filter (G.Adj x)
  have he := triangle_le_edges G x
  change triangleCount G x ≤ (edges G N).card at he
  by_cases hp : O.Nonempty
  · obtain ⟨z,hz⟩ := hp
    have hsub : N ⊆ insert z S := by
      intro y hy
      by_cases hys : y ∈ S
      · exact Finset.mem_insert_of_mem hys
      · apply Finset.mem_insert.mpr; left
        exact Finset.card_le_one.mp h y (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hys,(Finset.mem_filter.mp hy).2⟩) z hz
    have h₁ := (he.trans (Finset.card_le_card (edges_mono G hsub))).trans (edges_insert_le G S z)
    exact h₁.trans (Nat.add_le_add_left (Finset.card_filter_le ..) _)
  · have hsub : N ⊆ S := by
      intro y hy
      by_contra hys
      exact hp ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hys,(Finset.mem_filter.mp hy).2⟩⟩
    exact le_trans (he.trans (Finset.card_le_card (edges_mono G hsub))) (by omega)

#print axioms triangle_atmost_one_outside
#print axioms edges_few_special

/-- The even residual set J in manuscript III admits more than half of its
members as a removable set once its triangle counts are distinct and ≥3.
No fixed centers, degree-2 hypothesis or connectivity is needed for this
stronger residual-set lemma. -/
theorem partIII_majority (G : SimpleGraph V) (J : Finset V) (m : ℕ)
    (hm : 0 < m) (hcard : J.card = 2 * m)
    (hdeg : ∀ x ∈ J, 3 ≤ d G univ x)
    (htri : ∀ x ∈ J, 3 ≤ triangleCount G x)
    (hdist : Set.InjOn (triangleCount G) (↑J)) :
    ∃ S ⊆ J, Removable G S ∧ m < S.card := by
  classical
  by_contra! hcap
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
  have hX : X.card ≤ 2 := by
    by_cases he : X.Nonempty
    · obtain ⟨v,hv⟩ := he
      obtain ⟨c,hc,_,hdeg₁,hout₁⟩ := hwit v hv
      have hsub : X ⊆ Bᶜ.filter (G.Adj c) := by
        intro x hx
        obtain ⟨y,hy,had,hdeg₂,_⟩ := hwit x hx
        have c₁ := cubic_triangles_le G c hdeg₁
        have c₂ := cubic_triangles_le G y hdeg₂
        have := htri c (hBJ hc); have := htri y (hBJ hy)
        have eq : y = c := hdist (hBJ hy) (hBJ hc) (by omega)
        subst y
        exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis (hXA hx)),had.symm⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq hout₁)
    · simp_all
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
  by_cases hm1 : m = 1
  · obtain ⟨b,hh⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have hx : b ∈ J \ X := Finset.mem_sdiff.mpr ⟨hBJ hh,fun h => Finset.disjoint_left.mp hdis (hXA h) hh⟩
    have := hbound b hx; have := htri b (hBJ hh); omega
  · have hi : (J \ X).image (triangleCount G) ⊆ Finset.Icc 3 (2*m-1) := by
      intro k hk
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Icc.mpr ⟨htri x (Finset.mem_sdiff.mp hx).1,hbound x hx⟩
    have hh := Finset.card_le_card hi
    rw [Nat.card_Icc,Finset.card_image_of_injOn (by intro x hx y hy he; exact hdist (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 he)] at hh
    have := Finset.card_sdiff_add_card_eq_card (hXA.trans hAJ)
    omega

#print axioms partIII_majority

/-- Combine independently chosen omission sets, without losing witnesses,
when no edge joins their vertices. -/
theorem separated_union (G : SimpleGraph V) {S E : Finset V}
    (hs : Removable G S) (he : Removable G E)
    (hsep : ∀ x ∈ S, ∀ y ∈ E, ¬ G.Adj x y) : Removable G (S ∪ E) := by
  classical
  intro x hx
  apply Finset.mem_union.mp hx |>.elim
  · intro hxs
    apply (hs x hxs).trans; apply Finset.card_le_card
    intro y hy
    obtain ⟨ho,ha⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_compl.mpr (fun h =>
      (Finset.mem_union.mp h).elim (Finset.mem_compl.mp ho) (fun h' => hsep x hxs y h' ha)),ha⟩
  · intro hxe
    apply (he x hxe).trans; apply Finset.card_le_card
    intro y hy
    obtain ⟨ho,ha⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_compl.mpr (fun h =>
      (Finset.mem_union.mp h).elim (fun h' => hsep y h' x hxe ha.symm) (Finset.mem_compl.mp ho)),ha⟩

/-- Complete component bound for the residual structural case of III (m>0).
The two independent ears E are disjoint from J and have no edges into J.
The bound on ambient order just allows the three support vertices between them. -/
theorem partIII_two_ears (G : SimpleGraph V) (J E : Finset V) (m : ℕ)
    (hm : 0 < m) (hcard : J.card = 2*m) (hn : Fintype.card V ≤ 2*m+5)
    (hdeg : ∀ x ∈ J, 3 ≤ d G univ x)
    (htri : ∀ x ∈ J, 3 ≤ triangleCount G x)
    (hdist : Set.InjOn (triangleCount G) (↑J))
    (hE : E.card = 2) (hEdeg : ∀ x ∈ E, 2 ≤ d G univ x)
    (hEi : ∀ x ∈ E, ∀ y ∈ E, ¬ G.Adj x y)
    (hsep : ∀ x ∈ J, ∀ y ∈ E, ¬ G.Adj x y) (hdis : Disjoint J E) :
    t G + 1 ≤ 2 * M G := by
  classical
  obtain ⟨S,hSJ,hs,hS⟩ := partIII_majority G J m hm hcard hdeg htri hdist
  have he : Removable G E := by
    intro x hx
    have hzero : d G E x = 0 := by simp [d,Finset.filter_eq_empty_iff.mpr (hEi x hx)]
    have := d_split G E x; have := hEdeg x hx; omega
  have hrem := separated_union G hs he (fun x hx y hy => hsep x (hSJ hx) y hy)
  have hM := (rem_iff_le_M G (S∪E).card).2 ⟨S∪E,hrem,le_rfl⟩
  rw [Finset.card_union_of_disjoint (hdis.mono_left hSJ), hE] at hM
  have ht : t G ≤ Fintype.card V := (Finset.card_image_le.trans (Finset.card_le_univ _))
  omega

#print axioms partIII_two_ears
theorem triangle_eq_edges (G : SimpleGraph V) (x : V) :
    triangleCount G x = (edges G (univ.filter (G.Adj x))).card := by
  classical
  apply le_antisymm (triangle_le_edges G x)
  let E := edges G (univ.filter (G.Adj x))
  have hx : ∀ e ∈ E, x ∉ e := by
    intro e he hx
    have hw := (Finset.mem_filter.mp he).2 hx
    exact G.irrefl (Finset.mem_filter.mp hw).2
  apply Finset.card_le_card_of_injOn (insert x) _ ?_
  · intro e he
    obtain ⟨hcl,hs⟩ := Finset.mem_filter.mp he
    have h3 := (SimpleGraph.mem_cliqueFinset_iff.mp hcl).insert (fun z hz => (Finset.mem_filter.mp (hs hz)).2)
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr h3,Finset.mem_insert_self ..⟩
  · intro e he f hf eq
    have h := congrArg (fun s : Finset V => s.erase x) eq
    simpa [Finset.erase_insert (hx e he),Finset.erase_insert (hx f hf)] using h

/-- Number of triangles through a vertex with a fan as its neighborhood.
Rim leaves are independent and each is joined to the fan center. -/
theorem triangle_fan (G : SimpleGraph V) (x a : V) (Q : Finset V)
    (hN : univ.filter (G.Adj x) = insert a Q)
    (ha : a ∉ Q) (ht : ∀ z ∈ Q, G.Adj a z)
    (hi : ∀ p ∈ Q, ∀ q ∈ Q, ¬ G.Adj p q) : triangleCount G x = Q.card := by
  classical
  rw [triangle_eq_edges,hN]
  have eq : edges G (insert a Q) = Q.image (fun z => ({a,z} : Finset V)) := by
    ext e
    constructor
    · intro he
      obtain ⟨hcl,hsub⟩ := Finset.mem_filter.mp he
      have hc := SimpleGraph.mem_cliqueFinset_iff.mp hcl
      obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp hc.card_eq
      have hpa : p ∈ insert a Q := hsub (by simp)
      have hqa : q ∈ insert a Q := hsub (by simp)
      have heg : G.Adj p q := hc.isClique (by simp) (by simp) hpq
      rcases Finset.mem_insert.mp hpa with rfl|hp
      · exact Finset.mem_image.mpr ⟨q,(Finset.mem_insert.mp hqa).resolve_left hpq.symm,rfl⟩
      · rcases Finset.mem_insert.mp hqa with rfl|hq
        · exact Finset.mem_image.mpr ⟨p,hp,Finset.pair_comm ..⟩
        · exact False.elim (hi p hp q hq heg)
    · intro he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      have hne : a ≠ p := (ht p hp).ne
      have hcl : G.IsNClique 2 {a,p} := ⟨by simpa [hne] using (ht p hp),by simp [hne]⟩
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr hcl, by simp [hp]⟩
  rw [eq,Finset.card_image_of_injOn]
  intro p hp q hq eq
  have ham : a ≠ p := (ht p hp).ne
  have han : a ≠ q := (ht q hq).ne
  have he := congrArg (fun s : Finset V => s.erase a) eq
  simpa [Finset.erase_insert,ham,han] using he

#print axioms triangle_fan
/-- The order-five case (III, m=0): a triangle abc with ears u on ab,
v on ac, and no other vertices. Counts are 1,1,2,2,3; the middle four
already force at most three distinct values, without counting the center. -/
theorem partIII_five (G : SimpleGraph V) (a b c u v : V)
    (cover : ∀ z : V, z=a ∨ z=b ∨ z=c ∨ z=u ∨ z=v)
    (distinct : [a,b,c,u,v].Pairwise (· ≠ ·))
    (h₁ : G.Adj a b) (h₂ : G.Adj a c) (h₃ : G.Adj b c)
    (hu : ∀ z, G.Adj u z ↔ z=a ∨ z=b)
    (hv : ∀ z, G.Adj v z ↔ z=a ∨ z=c) : t G + 1 ≤ 2*M G := by
  classical
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq,List.Pairwise.nil,and_true] at distinct
  have hNU : univ.filter (G.Adj u) = insert a {b} := by ext z; simp [hu]
  have hNV : univ.filter (G.Adj v) = insert a {c} := by ext z; simp [hv]
  have hbu := ((hu b).2 (Or.inr rfl)).symm
  have hcv := ((hv c).2 (Or.inr rfl)).symm
  have hcu : ¬ G.Adj c u := by intro h; have := (hu c).1 h.symm; grind
  have hbv : ¬ G.Adj b v := by intro h; have := (hv b).1 h.symm; grind
  have hNB : univ.filter (G.Adj b) = insert a {c,u} := by
    ext z; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    rcases cover z with rfl|rfl|rfl|rfl|rfl <;> grind [SimpleGraph.irrefl,SimpleGraph.adj_comm]
  have hNC : univ.filter (G.Adj c) = insert a {b,v} := by
    ext z; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    rcases cover z with rfl|rfl|rfl|rfl|rfl <;> grind [SimpleGraph.irrefl,SimpleGraph.adj_comm]
  have tauU : triangleCount G u = 1 := by
    simpa using triangle_fan G u a {b} hNU (by simp [h₁.ne]) (by simpa) (by simp)
  have tauV : triangleCount G v = 1 := by
    simpa using triangle_fan G v a {c} hNV (by simp [h₂.ne]) (by simpa) (by simp)
  have tauB : triangleCount G b = 2 := by
    have h := triangle_fan G b a {c,u} hNB (by simp; grind) (by simp; grind [SimpleGraph.adj_comm]) (by simp; grind [SimpleGraph.adj_comm])
    have hne : c ≠ u := by grind
    simpa [hne] using h
  have tauC : triangleCount G c = 2 := by
    have h := triangle_fan G c a {b,v} hNC (by simp; grind) (by simp; grind [SimpleGraph.adj_comm]) (by simp; grind [SimpleGraph.adj_comm])
    have hne : b ≠ v := by grind
    simpa [hne] using h
  have small : univ.image (triangleCount G) ⊆ {triangleCount G a,1,2} := by
    intro n hn
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hn
    rcases cover z with rfl|rfl|rfl|rfl|rfl <;> simp_all
  have ht := Finset.card_le_card small
  have ht' := Finset.card_insert_le (triangleCount G a) ({1,2} : Finset ℕ)
  change t G ≤ _ at ht
  simp at ht'
  let E : Finset V := {u,v}
  have hrem : Removable G E := by
    intro z hz
    have h : z=u ∨ z=v := by simpa [E] using hz
    rcases h with rfl|rfl
    · have he : Eᶜ.filter (G.Adj z) = {a,b} := by ext w; simp [E,hu]; grind
      change 2 ≤ (Eᶜ.filter (G.Adj z)).card
      simp [he,h₁.ne]
    · have he : Eᶜ.filter (G.Adj z) = {a,c} := by ext w; simp [E,hv]; grind
      change 2 ≤ (Eᶜ.filter (G.Adj z)).card
      simp [he,h₂.ne]
  have hne : u ≠ v := by grind
  have hM := (rem_iff_le_M G E.card).2 ⟨E,hrem,le_rfl⟩
  simp [E,hne] at hM
  omega

#print axioms partIII_five
end Audit017.Pair
