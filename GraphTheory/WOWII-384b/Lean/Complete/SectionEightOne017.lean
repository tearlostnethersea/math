import DoubleEndCompare017
import OneBlockSeven017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {B : Finset V} {w a b f p c x y : V} {h : ℕ}

/-- From an actual one-blocker residual and the named leaf data, nonadjacent
blocker endpoints cannot be touched by any swappable vertex. There are no
auxiliary count bounds or other unproved premises. Thus the entire IV.8.1
alternative is eliminated before passing control to IV.8.2. -/
theorem one_block_section_eight_one (H : OneBlockData G B w a b f p c x y h)
    (hh : 4≤h) (hr : (univ.erase w : Finset V).card=2*h+1)
    (na : ¬G.Adj x y) : ¬G.Adj c x ∧ ¬G.Adj c y := by
  classical
  let A := Bᶜ.erase w
  have eq : A.filter (G.Adj f) = {x,y} := by
    ext v; constructor
    · intro m
      rcases H.facts.2.2 v (mem_filter.mp m).2 with e|e|e
      · exact False.elim (mem_compl.mp (mem_erase.mp (mem_filter.mp m).1).2 (e ▸ H.pB))
      · simp [e]
      · simp [e]
    · intro m
      rcases (show v=x ∨ v=y by simpa using m) with rfl|rfl
      · exact mem_filter.mpr ⟨H.xA,H.fx⟩
      · exact mem_filter.mpr ⟨H.yA,H.fy⟩
  have few := one_block_outside_special_le_one G H.res H.block H.deg H.ab H.wa H.wb H.only H.supp H.inj H.tri
  change ((special G B w) \ A.filter (G.Adj f)).card≤1 at few
  rw [eq] at few
  have low : ∀ v∈A, v∉special G B w → d G A v≤1 := by
    intro v va n; by_contra! b; exact n (mem_filter.mpr ⟨va,b⟩)
  have en := (one_block_sparse_specials G (H.sizes hr).2.1 (by omega) (filter_subset ..) low H.ne few).2.2 na
  change (edges G A).card<h at en
  have he : (edges G A).card≤h-1 := by omega
  by_cases cx : G.Adj c x
  · by_cases cy : G.Adj c y
    · exact False.elim (one_block_double_end_impossible H hh hr he na cx cy)
    · exact False.elim (one_block_single_end_impossible H hh hr he na cx cy)
  · refine ⟨cx,fun cy => ?_⟩
    exact one_block_single_end_impossible H.flip hh hr he (fun e => na e.symm) cy cx

#print axioms one_block_section_eight_one
end Audit017.Unique
