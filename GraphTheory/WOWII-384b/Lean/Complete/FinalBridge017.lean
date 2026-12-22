import Global017
import RemainingBranches017
import PartIIComplete017
namespace Audit017
open Finset
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The original question now reduces solely to the tight unique-ear
case. This does not assert that the remaining hypothesis has been proved. -/
theorem original_from_unique_ear (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 < Fintype.card V)
    (single : ∀ {W : Type u} [Fintype W] [DecidableEq W], ∀ H : SimpleGraph W,
      H.Connected → EdgeTriangle H → ∀ w, (∀ y, d H univ y = 2 ↔ y=w) →
      let R := univ.filter (fun x => 3 ≤ d H univ x)
      2*M H = R.card+1 → t H = R.card+1 → Set.InjOn (triangleCount H) R → False) :
    γ G + (t G + 1)/2 ≤ Fintype.card V := by
  apply full_of_strong_local G hc hn
  intro W _ _ H hconn he hpos
  obtain ⟨v,hv⟩ := hpos
  obtain ⟨s,hs⟩ := card_pos.mp hv
  have hs3 := (SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp hs).1).card_eq
  have hsW := card_le_univ s
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hNI (x : W) : 0 < d H univ x := by
    obtain ⟨y,hy⟩ := hconn.preconnected.exists_adj_of_nontrivial x
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  apply component_from_unique_and_double_blocker H (fun _ _ h => he h) hNI ⟨v⟩ (single H hconn he)
  intro J F m _ _ _ hm hCard hDeg hTri hInj cap _
  obtain ⟨S,hS,hR,hC⟩ := Pair.partII_majority H J m hm hCard hDeg hTri hInj
  exact (not_lt_of_ge (cap S hS hR)) hC

#print axioms original_from_unique_ear
end Audit017
