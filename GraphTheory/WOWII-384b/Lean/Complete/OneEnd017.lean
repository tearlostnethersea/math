import EarSaturation017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Splitting off the edges incident to a vertex in the prescribed side. -/
theorem erase_edge_split (G : SimpleGraph V) {A : Finset V} {x : V} (hx : x∈A) :
    (edges G (A.erase x)).card + d G A x = (edges G A).card := by
  classical
  have hi := edges_insert_eq G (A.erase x) x (notMem_erase x A)
  have hd := d_insert G (S := A.erase x) (notMem_erase x A) x
  rw [insert_erase hx] at hi hd
  simp at hd
  omega

/-- The edges among the A-neighbors and all incident edges at x are
disjoint subsets of the edges in A. -/
theorem neighborhood_edge_budget (G : SimpleGraph V) {A : Finset V} {x : V} (hx : x∈A) :
    (edges G (A.filter (G.Adj x))).card + d G A x ≤ (edges G A).card := by
  classical
  have hs : A.filter (G.Adj x) ⊆ A.erase x := by
    intro v hv
    exact mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
  have hm := card_le_card (edges_mono G hs)
  have he := erase_edge_split G hx
  omega

/-- Nonedge endpoint, two external neighbors: f contributes no edges into
the internal neighborhood; p contributes at most its cardinality. -/
theorem nonedge_endpoint_two (G : SimpleGraph V) {A : Finset V} {x f p : V}
    (hx : x ∈ A) (hf : f ∉ A) (hp : p ∉ A) (hfp : f ≠ p)
    (hN : ∀ y, G.Adj x y → y ∈ A ∨ y=f ∨ y=p)
    (hnf : ∀ y∈A, G.Adj x y → ¬G.Adj f y) :
    triangleCount G x ≤ (edges G A).card + 1 := by
  classical
  let I := A.filter (G.Adj x)
  have hiA : I ⊆ A := filter_subset ..
  have hm : univ.filter (G.Adj x) ⊆ insert f (insert p I) := by
    intro y hy
    have ha := (mem_filter.mp hy).2
    rcases hN y ha with h|rfl|rfl
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨h,ha⟩))
    · simp
    · simp
  have he := (triangle_le_edges G x).trans (card_le_card (edges_mono G hm))
  have hpc : d G I p ≤ d G A x := card_le_card (filter_subset .. : I.filter (G.Adj p) ⊆ I)
  have hfc : d G I f = 0 := by
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hi := mem_filter.mp (mem_filter.mp hy).1
    exact hnf y hi.1 hi.2 (mem_filter.mp hy).2
  have hpI : p∉I := fun h => hp (hiA h)
  have hfI : f∉insert p I := by simp [hfp,show f ∉ I from fun h => hf (hiA h)]
  rw [edges_insert_eq G _ _ hfI,edges_insert_eq G _ _ hpI,d_insert G hpI,hfc] at he
  have hb := neighborhood_edge_budget G hx
  change (edges G I).card + _ ≤ _ at hb
  split at he <;> omega

/-- A third external neighbor c contributes at most k common internal
neighbors and one edge to p: the blocker f and the swappable c are nonadjacent. -/
theorem nonedge_endpoint_three (G : SimpleGraph V) {A : Finset V} {x f p c : V} {k : ℕ}
    (hx : x∈A) (hf : f∉A) (hp : p∉A) (hc : c∉A)
    (hfp : f≠p) (hcp : c≠p) (hfc : f≠c) (nfc : ¬G.Adj c f)
    (hN : ∀ y, G.Adj x y → y∈A ∨ y=f ∨ y=p ∨ y=c)
    (hnf : ∀ y∈A, G.Adj x y → ¬G.Adj f y)
    (hnc : d G (A.filter (G.Adj x)) c ≤ k) :
    triangleCount G x ≤ (edges G A).card + 2 + k := by
  classical
  let I := A.filter (G.Adj x)
  have hiA : I ⊆ A := filter_subset ..
  have hm : univ.filter (G.Adj x) ⊆ insert f (insert c (insert p I)) := by
    intro y hy
    have ha := (mem_filter.mp hy).2
    rcases hN y ha with h|rfl|rfl|rfl
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨h,ha⟩)))
    · simp
    · simp
    · simp
  have he := (triangle_le_edges G x).trans (card_le_card (edges_mono G hm))
  have hpc : d G I p ≤ d G A x := card_le_card (filter_subset .. : I.filter (G.Adj p) ⊆ I)
  have hfc0 : d G I f = 0 := by
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hi := mem_filter.mp (mem_filter.mp hy).1
    exact hnf y hi.1 hi.2 (mem_filter.mp hy).2
  have hpI : p∉I := fun h => hp (hiA h)
  have hcI : c∉insert p I := by simp [hcp,show c ∉ I from fun h => hc (hiA h)]
  have hfI : f∉insert c (insert p I) := by simp [hfc,hfp,show f∉I from fun h => hf (hiA h)]
  rw [edges_insert_eq G _ _ hfI,edges_insert_eq G _ _ hcI,edges_insert_eq G _ _ hpI,
    d_insert G hcI,d_insert G hpI,d_insert G hpI,hfc0] at he
  simp [nfc] at he
  have hb := neighborhood_edge_budget G hx
  change (edges G I).card + _ ≤ _ at hb
  change d G I c ≤ k at hnc
  split at he <;> split at he <;> omega

/-- Every swappable vertex missing z, a special internal vertex, loses all
edges at z plus its missing slot in A. -/
theorem swappable_omitting_cap (G : SimpleGraph V) {A : Finset V} {c z : V}
    (hz : z∈A) (hcz : ¬G.Adj c z) (hout : d G Aᶜ c ≤ 1) :
    triangleCount G c + d G A z + 1 ≤ (edges G A).card + A.card := by
  classical
  have inc : (A.erase z)ᶜ.filter (G.Adj c) ⊆ Aᶜ.filter (G.Adj c) := by
    intro y hy
    obtain ⟨hc,had⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_compl.mpr (fun h => mem_compl.mp hc (mem_erase.mpr
      ⟨fun e => hcz (e ▸ had),h⟩)),had⟩
  have hb := triangle_atmost_one_outside G (A.erase z) c ((card_le_card inc).trans hout)
  have he := erase_edge_split G hz
  have hc := card_erase_add_one hz
  omega

/-- A regular endpoint x in U cannot attain e(B)+|B|: the putative unique
exterior neighbor would be adjacent to f too, joining the two endpoints of U. -/
theorem ordinary_endpoint_strict (G : SimpleGraph V) {B : Finset V} {x f : V}
    (hf : f∈B) (hout : d G Bᶜ x ≤ 1)
    (hnf : ∀ y∈Bᶜ, G.Adj x y → ¬G.Adj f y) :
    triangleCount G x < (edges G B).card + B.card := by
  classical
  by_contra! hc
  obtain ⟨y,hy,hxy,_,hsee⟩ := saturated G B x ⟨f,hf⟩ hout hc
  exact hnf y hy hxy (hsee f hf).2.symm

#print axioms nonedge_endpoint_two
#print axioms nonedge_endpoint_three
#print axioms swappable_omitting_cap
#print axioms ordinary_endpoint_strict
end Audit017.Unique
