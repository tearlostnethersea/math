import Pair017
namespace Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edges_eq_powersetCard_of_max (G : SimpleGraph V) (S : Finset V)
    (h : S.card.choose 2 ≤ (edges G S).card) : edges G S = S.powersetCard 2 := by
  classical
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨hcl,hsub⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨hsub,(SimpleGraph.mem_cliqueFinset_iff.mp hcl).card_eq⟩
  · rw [card_powersetCard]
    exact h

theorem isClique_of_edges_card_max (G : SimpleGraph V) (S : Finset V)
    (h : S.card.choose 2 ≤ (edges G S).card) : G.IsClique S := by
  classical
  intro x hx y hy hne
  have hm : ({x,y} : Finset V) ∈ S.powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨?_, by simp [hne]⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    exact hz.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
  rw [← edges_eq_powersetCard_of_max G S h] at hm
  have hcl := SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp hm).1
  exact hcl.isClique (by simp) (by simp) hne

theorem cubic_three_neighbor_clique (G : SimpleGraph V) (x : V)
    (hd : d G univ x = 3) (ht : triangleCount G x = 3) :
    G.IsClique (univ.filter (G.Adj x)) := by
  apply isClique_of_edges_card_max
  rw [← triangle_eq_edges, ht]
  change (d G univ x).choose 2 ≤ 3
  simp [hd]

/-- Two adjacent cubic vertices cannot have triangle counts three and
two, respectively. The count-three vertex lies in an actual K4, all
of whose neighbors exhaust the other cubic vertex's neighbor set. -/
theorem adjacent_cubic_same_three (G : SimpleGraph V) (x y : V)
    (hxy : G.Adj x y) (hx : d G univ x = 3) (hy : d G univ y = 3)
    (ht : triangleCount G x = 3) : triangleCount G y = 3 := by
  classical
  let Nx := univ.filter (G.Adj x)
  let Ny := univ.filter (G.Adj y)
  have yc : y ∈ Nx := mem_filter.mpr ⟨mem_univ _,hxy⟩
  have nx : x ∉ Nx := by simp [Nx]
  have hcl : G.IsClique Nx := cubic_three_neighbor_clique G x hx ht
  let S := insert x (Nx.erase y)
  have hS : S ⊆ Ny := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hz with rfl | h
    · exact hxy.symm
    · exact hcl yc (mem_erase.mp h).2 (mem_erase.mp h).1.symm
  have hf : S.card = 3 := by
    have nn : x ∉ Nx.erase y := fun h => nx (mem_of_mem_erase h)
    have ee := card_erase_of_mem yc
    change Nx.card = 3 at hx
    rw [show S = insert x (Nx.erase y) from rfl,card_insert_of_notMem nn,ee,hx]
  have e : S = Ny := eq_of_subset_of_card_le hS (by change Ny.card = 3 at hy; omega)
  have hclS : G.IsClique S := by
    have q : G.IsClique (insert x (↑(Nx.erase y) : Set V)) := by
      apply SimpleGraph.IsClique.insert
      · exact hcl.subset (erase_subset _ _)
      · intro z hz _
        exact (mem_filter.mp (mem_of_mem_erase hz)).2
    simpa [S] using q
  have hc : S.powersetCard 2 ⊆ edges G S := by
    intro a ha
    obtain ⟨as,ac⟩ := mem_powersetCard.mp ha
    exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hclS.subset as,ac⟩,as⟩
  have hh := card_le_card hc
  rw [card_powersetCard,hf,e,← triangle_eq_edges] at hh
  have hu := cubic_triangles_le G y hy
  exact le_antisymm hu (by simpa using hh)
#print axioms adjacent_cubic_same_three
end Audit017.Pair
