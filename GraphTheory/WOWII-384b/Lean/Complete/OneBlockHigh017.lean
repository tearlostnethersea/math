import OneBlockSeven017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- After a size h+1 contribution has been discarded, the largest remaining
triangle count occurs at an ordinary A vertex or the free mate p. Swappables
are the only input to bound here; IV.7–8.1 supply their bound. -/
theorem one_block_high_class (G : SimpleGraph V) {B : Finset V} {w a b f p : V} {h : ℕ}
    (R : PositiveBlockerResidual G w a b h B) (block : blockers G {a,b} B = {f})
    (ab : a ≠ b) (wa : G.Adj w a) (wb : G.Adj w b)
    (only : ∀ u, G.Adj w u → u=a ∨ u=b)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (hR : (univ.erase w : Finset V).card=2*h+1) (hh : 4≤h)
    (eh : (edges G (Bᶜ.erase w)).card≤h)
    (cut : ∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 → triangleCount G c < 2*h-2) :
    ∃ z, 2*h+(tight G {a,b} B).card ≤ triangleCount G z+(special G B w).card ∧
      ((z∈Bᶜ.erase w ∧ z∉special G B w) ∨ (z=p ∧ p∈B \ {a,b})) := by
  classical
  let P : Finset V := {a,b}
  let T := tight G P B
  let X := special G B w
  let E := X ∪ (P \ T)
  let A := Bᶜ.erase w
  have lP : T ⊆ P := filter_subset _ _
  have ps : P.card=2 := card_pair ab
  have ts := card_sdiff_add_card_eq_card lP
  have lsmall : T.card≤2 := (card_le_card lP).trans_eq ps
  have cover : X.card ≤ 2+T.card := by simpa [block,X,T,P] using R.cover
  have ecap : E.card≤ X.card+(P \ T).card := card_union_le _ _
  have enough : E.card < (univ.erase w : Finset V).card := by omega
  obtain ⟨z,zm,hi⟩ := large_count_after_exceptions (triangleCount G) (univ.erase w) E inj tri enough
  obtain ⟨zr,ze⟩ := mem_sdiff.mp zm
  have xn : z∉X := fun m => ze (mem_union_left _ m)
  have ptn : z∉P\T := fun m => ze (mem_union_right _ m)
  have high : 2*h + T.card ≤ triangleCount G z+X.card := by omega
  have hmin : 2*h-2 ≤ triangleCount G z := by omega
  refine ⟨z,high,?_⟩
  by_cases za : z∈A
  · exact Or.inl ⟨za,xn⟩
  have zb : z∈B := by
    by_contra n
    exact za (mem_erase.mpr ⟨(mem_erase.mp zr).1,mem_compl.mpr n⟩)
  have bal := R.maxCompl.trans R.maxB.symm
  have rcard := card_erase_add_one (mem_univ w)
  rw [card_univ] at rcard
  have bcard := card_compl_add_card B
  have bsize : B.card=h+1 := by omega
  have aw := R.opt.pins (show a∈({a,b}:Finset V) by simp)
  have bw := R.opt.pins (show b∈({a,b}:Finset V) by simp)
  have wB : w∉B := fun m => notMem_erase w _ (R.opt.domain m)
  have low : ∀ v∈B, v≠a → v≠b → d G B v≤1 := fun v vb va vb' =>
    (optimal_free_bounds R.opt).2 v vb (by simp [va,vb'])
  have zp : z∉P := by
    intro zp
    have zt : z∈T := by by_contra n; exact ptn (mem_sdiff.mpr ⟨zp,n⟩)
    have dzt := (mem_filter.mp zt).2
    have bound : triangleCount G z≤B.card := by
      rcases mem_insert.mp zp with rfl|m
      · exact tight_center_count G aw bw wB wa only low dzt
      · obtain rfl := mem_singleton.mp m
        exact tight_center_count G bw aw wB wb (fun u wu => (only u wu).symm)
          (fun v vb nb na => low v vb na nb) dzt
    omega
  by_cases pm : z=p
  · exact Or.inr ⟨pm,pm ▸ mem_sdiff.mpr ⟨zb,zp⟩⟩
  have jf : f∈blockers G {a,b} B := by simp [block]
  have zf : z≠f := by
    rintro rfl
    have lim := cubic_triangles_le G z (mem_blockers.mp jf).2.2.1
    omega
  have degree := (optimal_free_bounds R.opt).2 z zb zp
  by_cases exact1 : d G B z=1
  · have l := cut z zb zp zf pm exact1
    omega
  have d0 : d G B z=0 := by omega
  have noB : ∀ y∈B, ¬ G.Adj z y := by
    intro v vm zv
    have hi' : 0 < d G B z := card_pos.mpr ⟨v,mem_filter.mpr ⟨vm,zv⟩⟩
    omega
  have nw : ¬G.Adj z w := by
    intro adj
    rcases only z adj.symm with e|e <;> exact zp (by simp [P,e])
  have ss : univ.filter (G.Adj z) ⊆ A := by
    intro y ym
    have zy := (mem_filter.mp ym).2
    exact mem_erase.mpr ⟨fun eq => nw (eq ▸ zy),mem_compl.mpr (fun yb => noB y yb zy)⟩
  have lim := (triangle_le_edges G z).trans (card_le_card (edges_mono G ss))
  change triangleCount G z ≤ (edges G (Bᶜ.erase w)).card at lim
  omega

#print axioms one_block_high_class
end Audit017.Unique
