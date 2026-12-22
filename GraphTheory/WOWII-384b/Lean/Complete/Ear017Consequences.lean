import Audit017Placement
import Cubic017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a triangle-supported graph a cubic vertex next to a degree-two
vertex has exactly two incident triangles. A third would complete a K4,
forcing the ear itself to have degree at least three. -/
theorem cubic_next_to_ear_counts_two (G : SimpleGraph V)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (x w : V) (xw : G.Adj x w) (dx : d G univ x = 3) (dw : d G univ w = 2) :
    triangleCount G x = 2 := by
  classical
  have lo := high_triangleCount_ge_two G supp x dx.ge
  have up := Pair.cubic_triangles_le G x dx
  by_contra neq
  have three : triangleCount G x = 3 := by omega
  let N := univ.filter (G.Adj x)
  have cl : G.IsClique N := Pair.cubic_three_neighbor_clique G x dx three
  have wN : w ∈ N := mem_filter.mpr ⟨mem_univ _,xw⟩
  have sub : insert x (N.erase w) ⊆ univ.filter (G.Adj w) := by
    intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hy with rfl|hh
    · exact xw.symm
    · exact cl wN (mem_of_mem_erase hh) (mem_erase.mp hh).1.symm
  have xN : x ∉ N.erase w := by simp [N]
  have hc := card_le_card sub
  rw [card_insert_of_notMem xN,card_erase_of_mem wN] at hc
  change N.card = 3 at dx
  change N.card - 1 + 1 ≤ d G univ w at hc
  omega

/-- Tight state with adjacent ears: they and their single common high
neighbor form a pendant triangle, and there is no other degree-two vertex. -/
theorem adjacent_ears_pendant_triangle (G : SimpleGraph V)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (R : Finset V) (hi : ∀ x ∈ R, 3 ≤ d G univ x)
    (tight : 2 * M G ≤ R.card + 1)
    (w v : V) (dw : d G univ w = 2) (dv : d G univ v = 2) (wv : G.Adj w v) :
    univ.filter (fun x => d G univ x = 2) = {w,v} ∧
    ∃ a ∈ R, univ.filter (G.Adj w) = {v,a} ∧ univ.filter (G.Adj v) = {w,a} := by
  classical
  have nr (x : V) (dx : d G univ x = 2) : x ∉ R := by intro h; have := hi x h; omega
  have eL : ({w,v} : Finset V) = univ.filter (fun x => d G univ x = 2) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      obtain rfl | rfl := hy <;> simp [dw,dv]
    · simpa [wv.ne] using tight_at_most_two_ears G supp R hi tight
  obtain ⟨a,wa,va⟩ := supp w v wv
  have N_eq (x y a : V) (dx : d G univ x = 2) (xy : G.Adj x y) (xa : G.Adj x a) (ya : y ≠ a) :
      univ.filter (G.Adj x) = {y,a} := by
    symm
    apply eq_of_subset_of_card_le
    · intro b hb
      simp only [mem_insert, mem_singleton] at hb
      obtain rfl|rfl := hb <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
    · change d G univ x ≤ _
      simp [dx,ya]
  have nw := N_eq w v a dw wv wa va.ne
  have nv := N_eq v w a dv wv.symm va wa.ne
  have hh := tight_independent_neighborhood_bound G {w} R
    (disjoint_singleton_left.mpr (nr w dw)) (by simp) (by simpa using dw.ge) hi tight
  have neT : (touched G {w} R).Nonempty := card_pos.mp (by rw [card_singleton] at hh; omega)
  obtain ⟨y,hy⟩ := neT
  obtain ⟨yr,wy⟩ : y ∈ R ∧ G.Adj w y := by simpa [touched] using hy
  have yn : y ∈ univ.filter (G.Adj w) := mem_filter.mpr ⟨mem_univ _,wy⟩
  rw [nw] at yn
  have ey : y = a := (mem_insert.mp yn).elim (fun e => False.elim (nr v dv (e ▸ yr))) mem_singleton.mp
  exact ⟨eL.symm,a,ey ▸ yr,nw,nv⟩

#print axioms cubic_next_to_ear_counts_two
#print axioms adjacent_ears_pendant_triangle
end Audit017
