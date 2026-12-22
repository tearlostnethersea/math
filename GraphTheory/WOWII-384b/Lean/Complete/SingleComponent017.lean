import SmallUnique017
import OnlyUnique017
import Overlap017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem active_component_no_iso (H : SimpleGraph V) (q : H.ConnectedComponent)
    (hq : q ∈ activeComponents H) : ∀ y : q, 0 < d q.toSimpleGraph univ y := by
  classical
  obtain ⟨v,hv⟩ := (mem_active_iff H q).1 hq
  obtain ⟨s,hs⟩ := card_pos.mp hv
  have cc := (SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp hs).1).card_eq
  have cu := card_le_univ s
  have : Nontrivial q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro y
  obtain ⟨z,yz⟩ := q.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial y
  exact card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,yz⟩⟩

/-- Every active component of a putative counterexample has one ear,
has count one amongst its counts, and has order at least eight. -/
theorem bad_active_component_unique_large (G : SimpleGraph V)
    (bad : ¬ (γ G + (t G + 1)/2 ≤ Fintype.card V))
    (q : (triCore G).ConnectedComponent) (hq : q ∈ activeComponents (triCore G)) :
    let H := q.toSimpleGraph
    (∃! w : q, d H univ w = 2) ∧ 1 ∈ componentCounts (triCore G) q ∧
    8 ≤ Fintype.card q := by
  classical
  let H := q.toSimpleGraph
  have non : Nonempty q := ⟨((mem_active_iff _ q).1 hq).choose⟩
  have supp : ∀ x y, H.Adj x y → ∃ z, H.Adj x z ∧ H.Adj y z :=
    fun _ _ h => core_component_edgeTriangle G q h
  have noIso := active_component_no_iso (triCore G) q hq
  have tight := (counterexample_shape G bad).2.2.1 q hq
  change t H = 2*M H at tight
  have eq : (univ.filter (fun x => d H univ x = 2)).card = 1 := by
    by_contra ne
    have := strong_component_nonunique_ears H supp noIso non ne
    omega
  obtain ⟨w,ew⟩ := card_eq_one.mp eq
  have unique (y : q) : d H univ y = 2 ↔ y=w := by
    have hy : y ∈ univ.filter (fun x => d H univ x = 2) ↔ y ∈ ({w}:Finset q) := by rw [ew]
    simpa using hy
  have dw := (unique w).2 rfl
  have tc := triangleCount_le_one_of_degree_le_two H w dw.le
  have pos := positive_triangleCount_of_supported_edge H supp w (noIso w)
  have one : triangleCount H w = 1 := by omega
  have cnt : 1 ∈ componentCounts (triCore G) q := mem_image.mpr ⟨w.val,
    mem_filter.mpr ⟨mem_univ _,w.property⟩,(component_triangleCount (triCore G) q w).symm.trans one⟩
  have order := unique_ear_high_order_seven H supp noIso w unique (by omega)
  have inc : univ.filter (fun x => 3 ≤ d H univ x) ⊆ univ.erase w := by
    intro y hy
    exact mem_erase.mpr ⟨fun e => by have := (mem_filter.mp hy).2; subst y; omega,mem_univ _⟩
  have h := card_le_card inc
  rw [card_erase_of_mem (mem_univ w),card_univ] at h
  exact ⟨⟨w,dw,fun z hz => (unique z).1 hz⟩,cnt,by omega⟩

/-- A connected counterexample would have exactly one active triangle-core
component, of order at least eight, and additionally a zero-count vertex
outside it. This is a necessary condition, not an existence claim. -/
theorem counterexample_single_component_nine (G : SimpleGraph V)
    (hg : G.Connected) (hn : 2 < Fintype.card V)
    (bad : ¬ (γ G + (t G + 1)/2 ≤ Fintype.card V)) :
    ∃ q : (triCore G).ConnectedComponent,
      activeComponents (triCore G) = {q} ∧ (∃! w : q, d q.toSimpleGraph univ w = 2) ∧
      8 ≤ Fintype.card q ∧ Fintype.card q < Fintype.card V ∧ 9 ≤ Fintype.card V := by
  classical
  obtain ⟨_,hz,_,sep⟩ := counterexample_shape G bad
  obtain ⟨z,tz⟩ := hz
  have ex : (activeComponents (triCore G)).Nonempty := by
    by_contra empty
    apply bad
    apply full_of_componentTarget G hg hn
    apply componentTarget_of_strong
    intro q hp
    exact (empty ⟨q,(mem_active_iff _ _).2 hp⟩).elim
  obtain ⟨q,hq⟩ := ex
  obtain ⟨uq,one,ord⟩ := bad_active_component_unique_large G bad q hq
  have eq : activeComponents (triCore G) = {q} := by
    ext p
    constructor
    · intro hp
      apply mem_singleton.mpr
      by_contra diff
      have op := (bad_active_component_unique_large G bad p hp).2.1
      exact disjoint_left.mp (sep p hp q hq diff) op one
    · intro hp
      exact (mem_singleton.mp hp) ▸ hq
  have nz : z ∉ q := by
    intro h
    let y : q := ⟨z,h⟩
    have pos := positive_triangleCount_of_supported_edge q.toSimpleGraph
      (fun _ _ e => core_component_edgeTriangle G q e) y (active_component_no_iso _ q hq y)
    rw [component_triangleCount] at pos
    change 0 < triangleCount (triCore G) z at pos
    simpa [triangleCount,core_triangles,show ((G.cliqueFinset 3).filter (z ∈ ·)).card = 0 from tz] using pos
  have card := Fintype.card_subtype_lt (p := fun z : V => z ∈ q) nz
  exact ⟨q,eq,uq,ord,card,by omega⟩

/-- Finite order ≤8, proved uniformly, without enumerating any graphs. -/
theorem original_order_le_eight (G : SimpleGraph V) (hg : G.Connected)
    (hn : 2 < Fintype.card V) (small : Fintype.card V ≤ 8) :
    γ G + (t G + 1)/2 ≤ Fintype.card V := by
  by_contra bad
  obtain ⟨_,_,_,_,_,nine⟩ := counterexample_single_component_nine G hg hn bad
  omega
#print axioms counterexample_single_component_nine
#print axioms original_order_le_eight
end Audit017
