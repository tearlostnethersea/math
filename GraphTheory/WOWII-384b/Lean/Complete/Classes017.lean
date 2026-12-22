import Weak017
import Audit017Root
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weak local bound is unconditional under the hypotheses produced
by the triangle-core decomposition. -/
theorem weak_local_supported (H : SimpleGraph V) (hc : H.Connected)
    (he : EdgeTriangle H) (hp : ∃ x, 0 < triangleCount H x) : t H ≤ 2 * M H := by
  classical
  obtain ⟨v,hv⟩ := hp
  obtain ⟨s,hs⟩ := Finset.card_pos.mp hv
  have hc3 := (SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp hs).1).card_eq
  have hV := card_le_univ s
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hn (x : V) : 0 < d H univ x := by
    obtain ⟨y,hy⟩ := hc.preconnected.exists_adj_of_nontrivial x
    exact Finset.card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have hsupp : ∀ x y, H.Adj x y → ∃ z, H.Adj x z ∧ H.Adj y z := fun _ _ hadj => he hadj
  by_cases hl : ∃ w, d H univ w = 2
  · obtain ⟨w,hw⟩ := hl
    have h₁ := supported_ear_twice_M H hsupp w hw
    have h₂ := supported_counts_le_high_add_one H hsupp hn
    omega
  · apply (bound_iff H).1
    apply minDegThree_bound
    intro x
    have h₂ := supported_degree_ge_two H hsupp hn x
    have h₃ := not_exists.mp hl x
    omega

theorem core_weak_always (G : SimpleGraph V) : WeakComponentBound (triCore G) :=
  fun q => weak_local_supported q.toSimpleGraph q.connected_toSimpleGraph (core_component_edgeTriangle G q)

/-- Unconditional for every graph, even disconnected: if t is even or
all vertices lie on triangles, then the original bound holds. -/
theorem original_even_or_all_positive (G : SimpleGraph V)
    (h : Even (t G) ∨ ∀ x, 0 < triangleCount G x) :
    γ G + (t G + 1)/2 ≤ Fintype.card V :=
  original_of_core_weak G (core_weak_always G) h

/-- All finite graphs are at most one distinct triangle count beyond the bound. -/
theorem all_graphs_one_off (G : SimpleGraph V) : t G ≤ 2 * M G + 1 := by
  have h := one_off_of_weak_components (triCore G) (core_weak_always G)
  rw [core_counts] at h
  have := core_M_le G
  omega

#print axioms original_even_or_all_positive
#print axioms all_graphs_one_off
end Audit017
