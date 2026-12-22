import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Independent partial formalization for WOW 384b. No theorem of the full manuscript is imported. -/
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree into the indicated set. -/
noncomputable def d (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

def Removable (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, 2 ≤ d G Sᶜ x

def TwoDominates (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ x ∉ D, 2 ≤ d G D x

theorem compl_iff (G : SimpleGraph V) (D : Finset V) :
    Removable G Dᶜ ↔ TwoDominates G D := by
  simp [Removable, TwoDominates]

noncomputable def γ (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, TwoDominates G D ∧ D.card = k}

noncomputable def candidates (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.filter (Removable G)

theorem cand_ne (G : SimpleGraph V) : (candidates G).Nonempty := by
  exact ⟨∅, by simp [candidates, Removable]⟩

noncomputable def M (G : SimpleGraph V) : ℕ :=
  ((candidates G).image Finset.card).max' ((cand_ne G).image _)

theorem rem_iff_le_M (G : SimpleGraph V) (k : ℕ) :
    k ≤ M G ↔ ∃ S : Finset V, Removable G S ∧ k ≤ S.card := by
  constructor
  · intro hk
    have hm := Finset.max'_mem _ ((cand_ne G).image Finset.card)
    obtain ⟨S, hs, he⟩ := Finset.mem_image.mp hm
    exact ⟨S, by simpa [candidates] using hs, he.symm ▸ hk⟩
  · rintro ⟨S, hs, hk⟩
    exact hk.trans (Finset.le_max' _ _ (Finset.mem_image_of_mem Finset.card (by simpa [candidates] using hs)))

theorem gamma_plus_M (G : SimpleGraph V) : γ G + M G = Fintype.card V := by
  have hx : ∃ k, k ∈ {k | ∃ D : Finset V, TwoDominates G D ∧ D.card = k} := by
    exact ⟨_, univ, by simp [TwoDominates], rfl⟩
  obtain ⟨D, hd, de⟩ := Nat.sInf_mem hx
  change D.card = γ G at de
  have big : Dᶜ.card ≤ M G := (rem_iff_le_M G _).2 ⟨Dᶜ, (compl_iff G D).2 hd, le_rfl⟩
  obtain ⟨S, hs, se⟩ := (rem_iff_le_M G (M G)).1 le_rfl
  have hmin : γ G ≤ Sᶜ.card := Nat.sInf_le (show ∃ D : Finset V, TwoDominates G D ∧ D.card = Sᶜ.card from ⟨Sᶜ, (compl_iff G _).1 (by simpa using hs), rfl⟩)
  have := card_le_univ D
  have := card_le_univ S
  rw [Finset.card_compl] at hmin big
  omega

noncomputable def triangleCount (G : SimpleGraph V) (v : V) : ℕ :=
  ((G.cliqueFinset 3).filter (v ∈ ·)).card

noncomputable def t (G : SimpleGraph V) : ℕ := (univ.image (triangleCount G)).card

/-- Natural integer formulation of the displayed bound: ceil(t/2) = (t+1)/2. -/
theorem bound_iff (G : SimpleGraph V) :
    γ G + (t G + 1) / 2 ≤ Fintype.card V ↔ t G ≤ 2 * M G := by
  have := gamma_plus_M G
  omega

/-- Delete every edge that does not lie in a triangle. -/
def triCore (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
  symm := by constructor; intro x y h; exact ⟨h.1.symm, h.2.imp fun _ h' => h'.symm⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

omit [Fintype V] [DecidableEq V] in
theorem core_le (G : SimpleGraph V) : triCore G ≤ G := fun _ _ h => h.1

theorem core_triangles (G : SimpleGraph V) : (triCore G).cliqueFinset 3 = G.cliqueFinset 3 := by
  ext s
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.mem_cliqueFinset_iff]
  refine ⟨SimpleGraph.IsNClique.mono (core_le G), ?_⟩
  intro h
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := SimpleGraph.is3Clique_iff.mp h
  exact SimpleGraph.is3Clique_triple_iff.mpr
    ⟨⟨hab,c,hac,hbc⟩, ⟨hac,b,hab,hbc.symm⟩, ⟨hbc,a,hab.symm,hac.symm⟩⟩

theorem core_counts (G : SimpleGraph V) : t (triCore G) = t G := by
  have he : triangleCount (triCore G) = triangleCount G := by
    funext x
    simp [triangleCount, core_triangles]
  unfold t
  rw [he]

theorem removable_mono {G H : SimpleGraph V} (h : G ≤ H) {S : Finset V}
    (hs : Removable G S) : Removable H S := by
  intro x hx
  apply (hs x hx).trans
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hm,h ha⟩

theorem core_M_le (G : SimpleGraph V) : M (triCore G) ≤ M G := by
  obtain ⟨S,hs,hle⟩ := (rem_iff_le_M (triCore G) _).1 le_rfl
  exact (rem_iff_le_M G _).2 ⟨S,removable_mono (core_le G) hs,hle⟩

/-- Twice the number of edges induced by S, counting each orientation. -/
noncomputable def twiceEdges (G : SimpleGraph V) (S : Finset V) : ℕ := ∑ x ∈ S, d G S x

omit [Fintype V] in
theorem d_insert (G : SimpleGraph V) {S : Finset V} {x : V} (hx : x ∉ S) (y : V) :
    d G (insert x S) y = d G S y + (if G.Adj x y then 1 else 0) := by
  classical
  by_cases h : G.Adj y x
  · simp [d, Finset.filter_insert, h, h.symm, Finset.card_insert_of_notMem, hx]
  · have h' : ¬ G.Adj x y := fun h' => h h'.symm
    simp [d, Finset.filter_insert, h, h']

omit [Fintype V] in
theorem twiceEdges_insert (G : SimpleGraph V) {S : Finset V} {x : V} (hx : x ∉ S) :
    twiceEdges G (insert x S) = twiceEdges G S + 2 * d G S x := by
  classical
  simp only [twiceEdges, Finset.sum_insert hx, d_insert G hx, SimpleGraph.irrefl,
    ite_false, add_zero, Finset.sum_add_distrib, Finset.sum_boole]
  unfold d
  simp only [Nat.cast_id, Nat.two_mul]
  ac_rfl

/-- The half-integral potential of manuscript I and II, scaled by two. -/
noncomputable def φ (G : SimpleGraph V) (B : Finset V) : ℤ := (twiceEdges G B : ℤ) - 3 * B.card

omit [Fintype V] in
theorem phi_step (G : SimpleGraph V) {B : Finset V} {x : V} (hx : x ∉ B) :
    φ G (insert x B) = φ G B + 2 * (d G B x : ℤ) - 3 := by
  simp only [φ, twiceEdges_insert G hx, Finset.card_insert_of_notMem hx]
  omega

omit [Fintype V] in
/-- With P fixed in and Q the allowed set, an optimizing B exists and the
single-vertex moves give the degree bounds for every nonfixed vertex. -/
theorem partition (G : SimpleGraph V) (P Q : Finset V) (hPQ : P ⊆ Q) :
    ∃ B : Finset V, P ⊆ B ∧ B ⊆ Q ∧
      (∀ x ∈ Q, x ∉ B → 2 ≤ d G B x) ∧
      (∀ x ∈ B, x ∉ P → d G B x ≤ 1) := by
  classical
  let Bs := Q.powerset.filter (fun B => P ⊆ B)
  have hp : P ∈ Bs := by simp [Bs, hPQ]
  obtain ⟨B,hB,hm⟩ := Bs.exists_min_image (φ G) ⟨P,hp⟩
  have hB' : B ⊆ Q ∧ P ⊆ B := by simpa [Bs] using hB
  refine ⟨B,hB'.2,hB'.1,?_,?_⟩
  · intro x hx hnot
    have hins : insert x B ∈ Bs := by
      have hi : insert x B ⊆ Q := Finset.insert_subset hx hB'.1
      have hj := hB'.2.trans (Finset.subset_insert x B)
      simp [Bs,hi,hj]
    have hi := hm _ hins
    rw [phi_step G hnot] at hi
    omega
  · intro x hx hnot
    have her : B.erase x ∈ Bs := by
      have h₁ := (Finset.erase_subset x B).trans hB'.1
      have h₂ : P ⊆ B.erase x := fun y hy => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hy), hB'.2 hy⟩
      simp [Bs, h₁, h₂]
    have hd := hm _ her
    have hs := phi_step G (Finset.notMem_erase x B)
    rw [Finset.insert_erase hx] at hs
    have he := d_insert G (Finset.notMem_erase x B) x
    rw [Finset.insert_erase hx] at he
    simp at he
    omega

#print axioms Audit017.bound_iff
#print axioms Audit017.core_counts
#print axioms Audit017.core_M_le
#print axioms Audit017.partition

/-- Lexicographic extremizer of part IV.1: maximize cardinality among
minimizers of twice (the internal edges minus the cardinality). -/
noncomputable def ψ (G : SimpleGraph V) (B : Finset V) : ℤ := (twiceEdges G B : ℤ) - 2 * B.card

omit [Fintype V] in
theorem psi_step (G : SimpleGraph V) {B : Finset V} {x : V} (hx : x ∉ B) :
    ψ G (insert x B) = ψ G B + 2 * (d G B x : ℤ) - 2 := by
  simp only [ψ, twiceEdges_insert G hx, Finset.card_insert_of_notMem hx]
  omega

omit [Fintype V] in
theorem lex_partition (G : SimpleGraph V) (P Q : Finset V) (hPQ : P ⊆ Q) :
    ∃ B : Finset V, P ⊆ B ∧ B ⊆ Q ∧
      (∀ Z, P ⊆ Z → Z ⊆ Q → ψ G B ≤ ψ G Z) ∧
      (∀ Z, P ⊆ Z → Z ⊆ Q → ψ G Z = ψ G B → Z.card ≤ B.card) ∧
      (∀ x ∈ Q, x ∉ B → 2 ≤ d G B x) ∧
      (∀ x ∈ B, x ∉ P → d G B x ≤ 1) := by
  classical
  let Bs := Q.powerset.filter (fun B => P ⊆ B)
  have hi : ∀ {Z}, Z ∈ Bs ↔ Z ⊆ Q ∧ P ⊆ Z := by intro Z; simp [Bs]
  have hp : P ∈ Bs := hi.mpr ⟨hPQ, Finset.Subset.rfl⟩
  obtain ⟨B₀,h₀,hm⟩ := Bs.exists_min_image (ψ G) ⟨P,hp⟩
  let Cs := Bs.filter (fun Z => ψ G Z = ψ G B₀)
  have h₀' : B₀ ∈ Cs := by simp [Cs,h₀]
  obtain ⟨B,hB,hmax⟩ := Cs.exists_max_image Finset.card ⟨B₀,h₀'⟩
  obtain ⟨hB₁,e⟩ := Finset.mem_filter.mp hB
  obtain ⟨hq,hp'⟩ := hi.mp hB₁
  have hmin : ∀ Z, P ⊆ Z → Z ⊆ Q → ψ G B ≤ ψ G Z := fun Z p q =>
    e.trans_le (hm Z (hi.mpr ⟨q,p⟩))
  have hmax' : ∀ Z, P ⊆ Z → Z ⊆ Q → ψ G Z = ψ G B → Z.card ≤ B.card := fun Z p q he =>
    hmax Z (Finset.mem_filter.mpr ⟨hi.mpr ⟨q,p⟩, he.trans e⟩)
  refine ⟨B,hp',hq,hmin,hmax',?_,?_⟩
  · intro x hx hnot
    have q := Finset.insert_subset hx hq
    have p := hp'.trans (Finset.subset_insert x B)
    have le := hmin _ p q
    have neq : ψ G (insert x B) ≠ ψ G B := by
      intro eq
      have := hmax' _ p q eq
      rw [Finset.card_insert_of_notMem hnot] at this
      omega
    rw [psi_step G hnot] at le neq
    omega
  · intro x hx hnot
    have q := (Finset.erase_subset x B).trans hq
    have p : P ⊆ B.erase x := fun y hy => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hy), hp' hy⟩
    have hd := hmin _ p q
    have hs := psi_step G (Finset.notMem_erase x B)
    rw [Finset.insert_erase hx] at hs
    have he := d_insert G (Finset.notMem_erase x B) x
    rw [Finset.insert_erase hx] at he
    simp at he
    omega

#print axioms Audit017.lex_partition


omit [Fintype V] [DecidableEq V] in
theorem d_mono (G : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T) (x : V) :
    d G S x ≤ d G T x := by
  apply Finset.card_le_card
  intro y hy
  rcases Finset.mem_filter.mp hy with ⟨hs, ha⟩
  exact Finset.mem_filter.mpr ⟨hST hs, ha⟩

theorem d_split (G : SimpleGraph V) (S : Finset V) (x : V) :
    d G S x + d G Sᶜ x = d G univ x := by
  classical
  let U := univ.filter (G.Adj x)
  have h1 : U.filter (· ∈ S) = S.filter (G.Adj x) := by ext y; simp [U, and_comm]
  have h2 : U.filter (fun y => y ∉ S) = Sᶜ.filter (G.Adj x) := by ext y; simp [U, and_comm]
  have h := Finset.card_filter_add_card_filter_not (s := U) (· ∈ S)
  rw [h1,h2] at h
  exact h

/-- For ANY selected set of vertices of total degree at least 3, both parts
of some partition are removable in G. This proves the lower bound on 2M
in manuscript I, without assuming connectivity or support on triangles. -/
theorem high_partition (G : SimpleGraph V) (Q : Finset V)
    (hd : ∀ x ∈ Q, 3 ≤ d G univ x) :
    ∃ B ⊆ Q, Removable G B ∧ Removable G (Q \ B) := by
  have hempty : (∅ : Finset V) ⊆ Q := Finset.empty_subset _
  obtain ⟨B,_,hq,ha,hb⟩ := partition G ∅ Q hempty
  refine ⟨B,hq,?_,?_⟩
  · intro x hx
    have hlow := hb x hx (Finset.notMem_empty _)
    have hhigh := hd x (hq hx)
    have hsum := d_split G B x
    omega
  · intro x hx
    obtain ⟨hQ,hB⟩ := Finset.mem_sdiff.mp hx
    have hsub : B ⊆ (Q \ B)ᶜ := by
      intro y hy
      exact Finset.mem_compl.mpr (fun h => (Finset.mem_sdiff.mp h).2 hy)
    exact (ha x hQ hB).trans (d_mono G hsub x)

theorem twice_M_high (G : SimpleGraph V) (Q : Finset V)
    (hd : ∀ x ∈ Q, 3 ≤ d G univ x) : Q.card ≤ 2 * M G := by
  obtain ⟨B,hb,hr,ha⟩ := high_partition G Q hd
  have h₁ := (rem_iff_le_M G _).2 ⟨B,hr,le_rfl⟩
  have h₂ := (rem_iff_le_M G _).2 ⟨Q \ B,ha,le_rfl⟩
  have h₃ := Finset.card_sdiff_add_card_eq_card hb
  omega

/-- The actual conjectured bound in the minimum-degree-three case. -/
theorem minDegThree_bound (G : SimpleGraph V) (hd : ∀ x, 3 ≤ d G univ x) :
    γ G + (t G + 1) / 2 ≤ Fintype.card V := by
  apply (bound_iff G).2
  exact Finset.card_image_le.trans (twice_M_high G univ fun x _ => hd x)

#print axioms Audit017.high_partition
#print axioms Audit017.twice_M_high
#print axioms Audit017.minDegThree_bound

end Audit017
