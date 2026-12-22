import UniqueCounts017
import Cubic017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under the true count-injectivity hypothesis, the third tie-breaker can have at
most two blockers. At size two their counts are exactly 2 and 3, and they are
not adjacent. -/
theorem blockers_classified (G : SimpleGraph V) {P Q B : Finset V}
    (o : Optimal G P Q B) (inj : Set.InjOn (triangleCount G) (↑Q))
    (low : ∀ y ∈ Q, 2 ≤ triangleCount G y) :
    (blockers G P B).card ≤ 2 ∧ ((blockers G P B).card = 2 →
      ∃ u ∈ blockers G P B, ∃ v ∈ blockers G P B, u ≠ v ∧
       triangleCount G u = 2 ∧ triangleCount G v = 3 ∧ ¬ G.Adj u v) := by
  classical
  let J := blockers G P B
  have jq : J ⊆ Q := fun _ h => o.domain (mem_blockers.mp h).1
  have incl : J.image (triangleCount G) ⊆ ({2,3} : Finset ℕ) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    have lo := low x (jq hx)
    have up := Pair.cubic_triangles_le G x (mem_blockers.mp hx).2.2.1
    simp only [mem_insert,mem_singleton]
    omega
  have card := Finset.card_image_of_injOn (f:=triangleCount G) (inj.mono (by exact jq))
  have two : ({2,3} : Finset ℕ).card = 2 := by decide
  have upper := card_le_card incl
  refine ⟨by change J.card ≤ 2; omega, ?_⟩
  change J.card = 2 → _
  intro jc
  have ij := eq_of_subset_of_card_le incl (by omega)
  obtain ⟨u,uj,ut⟩ := mem_image.mp (show 2 ∈ J.image (triangleCount G) by simp [ij])
  obtain ⟨v,vj,vt⟩ := mem_image.mp (show 3 ∈ J.image (triangleCount G) by simp [ij])
  have une : u ≠ v := by rintro rfl; omega
  refine ⟨u,uj,v,vj,une,ut,vt,?_⟩
  intro adj
  have h := Pair.adjacent_cubic_same_three G v u adj.symm (mem_blockers.mp vj).2.2.1
    (mem_blockers.mp uj).2.2.1 vt
  omega

#print axioms blockers_classified
end Audit017.Unique
