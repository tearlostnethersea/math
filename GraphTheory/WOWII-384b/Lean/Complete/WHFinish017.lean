import WHFourPath017
import EarMateTwo017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An actual 4-neighbor filter follows by saturation, even when the four
witnesses were found by separate swaps. -/
theorem neighbor_four_eq (G : SimpleGraph V) (p a b c d' : V)
    (hb : G.Adj p a) (hc : G.Adj p b) (hd : G.Adj p c) (he : G.Adj p d')
    (ds : [a,b,c,d'].Pairwise (· ≠ ·)) (cap : d G univ p ≤ 4) :
    univ.filter (G.Adj p) = {a,b,c,d'} := by
  classical
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    exacts [mem_filter.mpr ⟨mem_univ _,hb⟩,mem_filter.mpr ⟨mem_univ _,hc⟩,
      mem_filter.mpr ⟨mem_univ _,hd⟩,mem_filter.mpr ⟨mem_univ _,he⟩]
  · simp at ds
    have hh : ({a,b,c,d'} : Finset V).card = 4 := by simp [*]
    rw [hh]
    exact cap

theorem count_of_neighbors_in (G : SimpleGraph V) (c : V) (S : Finset V)
    (h : ∀ x, G.Adj c x → x ∈ S) : triangleCount G c ≤ (edges G S).card :=
  (triangle_le_edges G c).trans (card_le_card (edges_mono G (fun x hx => h x (mem_filter.mp hx).2)))

theorem cap_four_path_fan (G : SimpleGraph V) {x z u f : V}
    (xz : G.Adj x z) (uz : G.Adj u z)
    (xu : ¬ G.Adj x u) (fu : ¬ G.Adj f u)
    (fx : f ≠ x) (fz : f ≠ z) (fU : f ≠ u) :
    (edges G ({f,x,z,u}:Finset V)).card ≤ 4 := by
  classical
  have df : d G ({x,z,u}:Finset V) f ≤ 2 := by
    change #(({x,z,u}:Finset V).filter (G.Adj f)) ≤ 2
    have hs : ({x,z,u}:Finset V).filter (G.Adj f) ⊆ {x,z} := by
      intro v hv
      obtain ⟨hm,he⟩ := mem_filter.mp hv
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · simp
      · simp
      · exact False.elim (fu he)
    have hh := card_le_card hs
    exact hh.trans (by simp [xz.ne])
  have dX : d G ({z,u}:Finset V) x ≤ 1 := by
    have hs : ({z,u}:Finset V).filter (G.Adj x) ⊆ {z} := by
      intro v hv
      obtain ⟨hm,he⟩ := mem_filter.mp hv
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl
      · simp
      · exact False.elim (xu he)
    exact (card_le_card hs).trans (by simp)
  have hz : (edges G ({z,u}:Finset V)).card ≤ 1 := by
    have hh := edges_le_choose G ({z,u}:Finset V)
    simpa [uz.ne.symm] using hh
  have eX := edges_insert_le G ({z,u}:Finset V) x
  have eF := edges_insert_le G ({x,z,u}:Finset V) f
  omega

theorem cap_four_center_fan (G : SimpleGraph V) {p t b u : V}
    (bt : ¬ G.Adj b t) (up : ¬ G.Adj u p) :
    (edges G ({u,b,p,t}:Finset V)).card ≤ 4 := by
  classical
  have bD : d G ({p,t}:Finset V) b ≤ 1 := by
    have hs : ({p,t}:Finset V).filter (G.Adj b) ⊆ {p} := by
      intro v hv
      obtain ⟨hm,he⟩ := mem_filter.mp hv
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl
      · simp
      · exact False.elim (bt he)
    exact (card_le_card hs).trans (by simp)
  have uD : d G ({b,p,t}:Finset V) u ≤ 2 := by
    have sub : ({b,p,t}:Finset V).filter (G.Adj u) ⊆ {b,t} := by
      intro v hv
      obtain ⟨hm,he⟩ := mem_filter.mp hv
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl
      · simp
      · exact False.elim (up he)
      · simp
    exact (card_le_card sub).trans (card_insert_le _ _)
  have hc : ({p,t}:Finset V).card ≤ 2 := card_insert_le _ _
  have hb : (edges G ({p,t}:Finset V)).card ≤ 1 :=
    (edges_le_choose G _).trans (by exact (Nat.choose_le_choose 2 hc))
  have h1 := edges_insert_le G ({p,t}:Finset V) b
  have h2 := edges_insert_le G ({b,p,t}:Finset V) u
  omega

#print axioms cap_four_path_fan
#print axioms cap_four_center_fan
end Audit017.Unique
