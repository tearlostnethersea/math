import DisjointComplete017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Eliminates the entire j=2 residual directly; no assumed local labels,
neighbor classification, or unproved alternatives are imported. -/
theorem two_blocker_residual_impossible (G : SimpleGraph V) {B : Finset V} {w l r : V} {h : ℕ}
    (lr : l≠r) (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (deg : ∀ k, k ≠ w → 3 ≤ d G univ k)
    (D : PositiveBlockerResidual G w l r h B) (R : (univ.erase w : Finset V).card=2*h+1)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ k ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G k)
    (two : (blockers G {l,r} B).card=2) : False := by
  classical
  obtain ⟨b,p,f,q,U,W,T⟩ := extract_ear_double_data G lr wl wr wo supp deg D R inj lo two
  by_cases ov : (U∩W).Nonempty
  · exact intersecting_two_blockers_impossible G T wo lr inj lo R ov
  · have dis : Disjoint U W := disjoint_left.mpr (fun u hu hw => ov ⟨u,mem_inter.mpr ⟨hu,hw⟩⟩)
    exact ear_disjoint_impossible G T lr inj lo wl wr wo supp R dis
#print axioms two_blocker_residual_impossible
end Audit017.Unique
