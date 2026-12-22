import OneBlockExceptionCounts017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {B : Finset V} {w a b f p c x y : V} {h : ℕ}

/-- A special exterior point outside the two blocker endpoints must be the
unique non-ear neighbor of a tight center; the number of such points is at
most the number of tight centers, even before the two-leaf exchange. -/
theorem one_block_special_outside (H : OneBlockData G B w a b f p c x y h) :
    ((special G B w) \ {x,y}).card ≤ (tight G {a,b} B).card := by
  classical
  let A := Bᶜ.erase w
  let L := tight G {a,b} B
  let F := fun t : V => A.filter (G.Adj t)
  have hw : w ∉ B := fun hb => notMem_erase w _ (H.res.opt.domain hb)
  have sub : (special G B w \ {x,y}) ⊆ L.biUnion F := by
    intro z zm
    obtain ⟨sp,nU⟩ := mem_sdiff.mp zm
    obtain ⟨zA,dz⟩ := mem_filter.mp sp
    have zb := mem_compl.mp (mem_erase.mp zA).2
    have dza := dz.trans (d_mono G (erase_subset w Bᶜ) z)
    obtain ⟨t,tz,blk|⟨tp,dt⟩⟩ := special_cover G H.res.remB H.res.maxB zb dza
      (optimal_free_bounds H.res.opt).2 (fun u ub _ => H.deg u (mem_erase.mp (H.res.opt.domain ub)).1)
    · rw [H.block] at blk
      obtain rfl := mem_singleton.mp blk
      rcases H.facts.2.2 z tz with eq|eq|eq
      · exact False.elim (zb (eq ▸ H.pB))
      · exact False.elim (nU (by simp [eq]))
      · exact False.elim (nU (by simp [eq]))
    · exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨tp,dt⟩,mem_filter.mpr ⟨zA,tz⟩⟩
  have each : ∀ t∈L, (F t).card ≤ 1 := by
    intro t tm
    obtain ⟨tp,dt⟩ := mem_filter.mp tm
    have wt : G.Adj w t := by rcases mem_insert.mp tp with rfl|m; exact H.wa; obtain rfl := mem_singleton.mp m; exact H.wb
    have de := d_insert G (notMem_erase w Bᶜ) t
    rw [insert_erase (mem_compl.mpr hw)] at de
    simp [wt] at de
    change d G (Bᶜ.erase w) t ≤ 1
    omega
  calc
    _ ≤ (L.biUnion F).card := card_le_card sub
    _ ≤ ∑ t ∈ L, (F t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ L, 1 := sum_le_sum each
    _ = _ := by simp [L]

theorem OneBlockData.sizes (H : OneBlockData G B w a b f p c x y h)
    (hR : (univ.erase w : Finset V).card=2*h+1) :
    B.card=h+1 ∧ (Bᶜ.erase w).card=h ∧ ((Bᶜ.erase w) \ {x,y}).card+2=h := by
  have bal := H.res.maxCompl.trans H.res.maxB.symm
  have rc := card_erase_add_one (mem_univ w)
  rw [card_univ] at rc
  have bc := card_compl_add_card B
  have wB : w ∉ B := fun hb => notMem_erase w _ (H.res.opt.domain hb)
  have ac := card_erase_add_one (mem_compl.mpr wB)
  have sU : ({x,y}:Finset V) ⊆ Bᶜ.erase w := insert_subset H.xA (singleton_subset_iff.mpr H.yA)
  have cc := card_sdiff_add_card_eq_card sU
  rw [card_pair H.ne] at cc
  omega

/-- Avoiding both endpoints leaves a forest of at most h-2 potential exterior
neighbors. The single B mate thus contributes at most h-2 additional edges. -/
theorem one_block_avoid_U_cap (H : OneBlockData G B w a b f p c x y h)
    (hh : 4≤h) (hR : (univ.erase w : Finset V).card=2*h+1)
    (nx : ¬G.Adj c x) (ny : ¬G.Adj c y) : triangleCount G c ≤ 2*h-5 := by
  classical
  let A := Bᶜ.erase w
  let S := A \ {x,y}
  let X := (special G B w) \ {x,y}
  have sc : S.card+2=h := (H.sizes hR).2.2
  have wnc : ¬ G.Adj c w := by
    intro cw
    rcases H.only c cw.symm with e|e <;> exact H.cP (by simp [e])
  have X2 : X.card ≤ 2 := by
    have cap := one_block_special_outside H
    have tcap : (tight G {a,b} B).card ≤ ({a,b}:Finset V).card := card_le_card (filter_subset _ _)
    rw [card_pair H.ab] at tcap
    exact cap.trans tcap
  have low : ∀ z∈S, z∉X → d G S z ≤ 1 := by
    intro z zm zn
    obtain ⟨za,zu⟩ := mem_sdiff.mp zm
    have nz : z∉special G B w := fun e => zn (mem_sdiff.mpr ⟨e,zu⟩)
    have dsmall : ¬ 2 ≤ d G A z := fun e => nz (mem_filter.mpr ⟨za,e⟩)
    exact (d_mono G (sdiff_subset : S ⊆ A) z).trans (by omega)
  have sforest := edges_few_special G S X X2 low S Subset.rfl (card_pos.mp (by omega))
  have cb : Sᶜ.filter (G.Adj c) ⊆ B.filter (G.Adj c) := by
    intro z zm
    obtain ⟨zs,cz⟩ := mem_filter.mp zm
    apply mem_filter.mpr
    refine ⟨?_,cz⟩
    by_contra zn
    have za : z ∈ A := mem_erase.mpr ⟨fun e => wnc (e ▸ cz),mem_compl.mpr zn⟩
    apply (mem_compl.mp zs)
    refine mem_sdiff.mpr ⟨za,?_⟩
    intro hm
    rcases mem_insert.mp hm with e|e
    · exact nx (e ▸ cz)
    · exact ny (mem_singleton.mp e ▸ cz)
  have bound := triangle_atmost_one_outside G S c ((card_le_card cb).trans H.dc.le)
  omega

#print axioms one_block_special_outside
#print axioms one_block_avoid_U_cap
end Audit017.Unique
