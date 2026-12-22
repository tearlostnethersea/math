import Pair017
import Audit017Root
namespace Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Refine the one-outside-neighbor bound by the number of neighbors
the outside witness itself has in the specified side. -/
theorem triangle_bound_by_witness (G : SimpleGraph V) (S : Finset V) (x : V) (L : ℕ)
    (h : d G Sᶜ x ≤ 1) (hw : ∀ z ∉ S, G.Adj x z → d G S z ≤ L) :
    triangleCount G x ≤ (edges G S).card + L := by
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
      · exact mem_insert_of_mem hys
      · apply mem_insert.mpr; left
        exact card_le_one.mp h y (mem_filter.mpr ⟨mem_compl.mpr hys,(mem_filter.mp hy).2⟩) z hz
    have hb := (he.trans (card_le_card (edges_mono G hsub))).trans (edges_insert_le G S z)
    exact hb.trans (Nat.add_le_add_left (hw z (mem_compl.mp (mem_filter.mp hz).1) (mem_filter.mp hz).2) _)
  · have hsub : N ⊆ S := by
      intro y hy
      by_contra hys
      exact hp ⟨y,mem_filter.mpr ⟨mem_compl.mpr hys,(mem_filter.mp hy).2⟩⟩
    exact (he.trans (card_le_card (edges_mono G hsub))).trans (Nat.le_add_right _ _)

/-- Arithmetic conclusion of Part II, lines 95–98. The graph lemmas must
supply the upper estimates; the exchange facts are not asserted here. -/
theorem partII_two_count_contradiction (G : SimpleGraph V) (J A B X : Finset V)
    (m : ℕ) (hm : 4 ≤ m) (hcard : J.card = 2*m) (hcover : J ⊆ A ∪ B)
    (htri : ∀ x ∈ J, 2 ≤ triangleCount G x)
    (hinj : Set.InjOn (triangleCount G) J)
    (hs : X.card ≤ 3) (he : (edges G A).card ≤ m)
    (he4 : m = 4 → (edges G A).card ≤ m-1)
    (hB : ∀ y ∈ B, triangleCount G y ≤ max ((edges G A).card + 2) (2*m-5))
    (hA : ∀ x ∈ A \ X, triangleCount G x ≤ 2*m-2)
    (hA3 : X.card = 3 → ∀ x ∈ A \ X, triangleCount G x ≤ 2*m-4) : False := by
  classical
  obtain ⟨x,hx,hval⟩ := large_count_after_exceptions (triangleCount G) J X hinj htri (by omega)
  obtain ⟨hj,hnx⟩ := mem_sdiff.mp hx
  rcases mem_union.mp (hcover hj) with ha | hb
  · by_cases hX : X.card = 3
    · have := hA3 hX x (mem_sdiff.mpr ⟨ha,hnx⟩)
      omega
    · have := hA x (mem_sdiff.mpr ⟨ha,hnx⟩)
      omega
  · have hbnd := hB x hb
    simp only [le_max_iff] at hbnd
    rcases hbnd with hbnd | hbnd
    · by_cases e : m = 4
      · have he' := he4 e
        omega
      · omega
    · omega

theorem triangle_bound_of_missing (G : SimpleGraph V) (B : Finset V) (x b p : V)
    (hb : b ∈ B) (hp : p ∈ B) (hbp : G.Adj b p) (hxb : ¬ G.Adj x b)
    (hout : d G Bᶜ x ≤ 1) :
    triangleCount G x + 2 ≤ (edges G B).card + B.card := by
  classical
  let S := B.erase b
  have hsB : S ⊆ B := erase_subset _ _
  have hsplit : Sᶜ.filter (G.Adj x) ⊆ Bᶜ.filter (G.Adj x) := by
    intro v hv
    obtain ⟨hvc,hxv⟩ := mem_filter.mp hv
    apply mem_filter.mpr
    refine ⟨mem_compl.mpr ?_,hxv⟩
    intro hvB
    apply (mem_compl.mp hvc)
    exact mem_erase.mpr ⟨fun eq => hxb (eq ▸ hxv), hvB⟩
  have hS : d G Sᶜ x ≤ 1 := (card_le_card hsplit).trans hout
  have ht := triangle_atmost_one_outside G S x hS
  have hed : edges G S ⊂ edges G B := by
    rw [ssubset_iff_subset_ne]
    refine ⟨edges_mono G hsB, ?_⟩
    intro e
    have hin : ({b,p} : Finset V) ∈ edges G B := by
      have hcl : G.IsNClique 2 {b,p} := ⟨by simpa [hbp.ne] using hbp,by simp [hbp.ne]⟩
      exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr hcl, by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        exact hz.elim (fun e => e.symm ▸ hb) (fun e => e.symm ▸ hp)⟩
    rw [← e] at hin
    have hbS := (mem_filter.mp hin).2 (show b ∈ ({b,p} : Finset V) by simp)
    exact notMem_erase b B hbS
  have hE := card_lt_card hed
  have hC : S.card = B.card-1 := card_erase_of_mem hb
  have hbpos := card_pos.mpr ⟨b,hb⟩
  omega

/-- Carries the edge-free complement of W into the actual triangle count
upper estimate used in the final comparison for B. -/
theorem partII_b_upper (G : SimpleGraph V) (A W X U : Finset V) (m : ℕ)
    (hm : 4 ≤ m) (hA : A.card = m) (hW : W ⊆ A) (hWc : W.card = 2)
    (hU : U.card ≤ 2) (hX : X ⊆ U ∪ W)
    (hlow : ∀ z ∈ A, z ∉ X → d G A z ≤ 1)
    (y : V) (hout : d G Aᶜ y ≤ 1)
    (hc : triangleCount G y ≤ 3 ∨
      (∀ z ∉ A, G.Adj y z → d G A z ≤ 2) ∨
      (∀ z ∈ W, ¬ G.Adj y z)) :
    triangleCount G y ≤ max ((edges G A).card + 2) (2*m-5) := by
  classical
  rw [le_max_iff]
  rcases hc with hthree | hptr | havoid
  · exact Or.inr (by omega)
  · exact Or.inl (triangle_bound_by_witness G A y 2 hout hptr)
  · right
    let S := A \ W
    have hSc := card_sdiff_add_card_eq_card hW
    change S.card + W.card = A.card at hSc
    have hsub : (X \ W) ⊆ U := by
      intro x hx
      exact (mem_union.mp (hX (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
    have hxc := (card_le_card hsub).trans hU
    have hSA : S ⊆ A := sdiff_subset
    have hlow' : ∀ z ∈ S, z ∉ X \ W → d G S z ≤ 1 := by
      intro z hz hn
      apply (d_mono G hSA z).trans
      apply hlow z (hSA hz)
      exact fun h => hn (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hz).2⟩)
    have hE := edges_few_special G S (X \ W) hxc hlow' S (by rfl)
      (card_pos.mp (by omega))
    have hsplit : Sᶜ.filter (G.Adj y) ⊆ Aᶜ.filter (G.Adj y) := by
      intro v hv
      obtain ⟨hvc,hyv⟩ := mem_filter.mp hv
      apply mem_filter.mpr
      refine ⟨mem_compl.mpr ?_,hyv⟩
      intro hvA
      apply (mem_compl.mp hvc)
      exact mem_sdiff.mpr ⟨hvA,fun hvW => havoid v hvW hyv⟩
    have ht := triangle_atmost_one_outside G S y ((card_le_card hsplit).trans hout)
    omega

theorem matching_edges_twice_le (G : SimpleGraph V) (B : Finset V)
    (hdeg : ∀ x ∈ B, d G B x ≤ 1) :
    2 * (edges G B).card ≤ B.card := by
  classical
  let Es := edges G B
  have hd : (↑Es : Set (Finset V)).PairwiseDisjoint id := by
    intro e he f hf hne
    apply disjoint_left.mpr
    intro x hex hfx
    obtain ⟨hee,hes⟩ := mem_filter.mp he
    obtain ⟨hff,hfs⟩ := mem_filter.mp hf
    have hec := SimpleGraph.mem_cliqueFinset_iff.mp hee
    have hfc := SimpleGraph.mem_cliqueFinset_iff.mp hff
    have hlocal (S : Finset V) (hxS : x ∈ S) (hs : S ⊆ B) (hc : G.IsNClique 2 S) :
        S.erase x = B.filter (G.Adj x) := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨hne,hy⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨hs hy,hc.isClique hxS hy hne.symm⟩
      · rw [card_erase_of_mem hxS,hc.card_eq]
        exact hdeg x (hs hxS)
    change x ∈ e at hex
    change x ∈ f at hfx
    have heq := (hlocal e hex hes hec).trans (hlocal f hfx hfs hfc).symm
    exact hne (by rw [← insert_erase hex,← insert_erase hfx,heq])
  have hs : Es.biUnion id ⊆ B := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp he).2 hx
  have hb := card_le_card hs
  rw [card_biUnion hd] at hb
  have hc : ∀ e ∈ Es, (id e).card = 2 := fun e he =>
    (SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp he).1).card_eq
  rw [Finset.sum_congr rfl hc] at hb
  simpa [Es, Nat.mul_comm] using hb

/-- Part II ordinary-vertex estimates, with the matching obtained from
the actual local 1-degree cap and the missing blocker supplied by the exchange. -/
theorem partII_a_upper (G : SimpleGraph V) (B : Finset V) (m : ℕ)
    (hm : 4 ≤ m) (hmB : B.card = m) (hdeg : ∀ x ∈ B, d G B x ≤ 1)
    (x : V) (hout : d G Bᶜ x ≤ 1) :
    triangleCount G x ≤ 2*m-2 ∧
      (∀ b ∈ B, ∀ p ∈ B, G.Adj b p → ¬ G.Adj x b → triangleCount G x ≤ 2*m-4) := by
  have hs := matching_edges_twice_le G B hdeg
  have ht := triangle_atmost_one_outside G B x hout
  exact ⟨by omega,fun b hb p hp hbp hxb => by
    have h := triangle_bound_of_missing G B x b p hb hp hbp hxb hout
    omega⟩

#print axioms triangle_bound_by_witness
#print axioms partII_two_count_contradiction
#print axioms triangle_bound_of_missing
#print axioms partII_b_upper
#print axioms matching_edges_twice_le
#print axioms partII_a_upper
end Audit017.Pair
