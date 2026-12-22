import OneBlockNames017
import OutsideOne017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All structural and numerical assertions of IV.7 extracted simultaneously,
including when the set of swappable vertices is empty. The same x,y are used
by every point exchange. -/
theorem one_block_section_seven (G : SimpleGraph V) {B : Finset V} {w a b : V} {h : ℕ}
    (R : PositiveBlockerResidual G w a b h B) (jc : (blockers G {a,b} B).card=1)
    (ab : a ≠ b) (wa : G.Adj w a) (wb : G.Adj w b)
    (only : ∀ u, G.Adj w u → u=a ∨ u=b)
    (supp : ∀ u v, G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (deg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (hR : (univ.erase w : Finset V).card=2*h+1) (hh : 4≤h) :
    ∃ f p x y, blockers G {a,b} B={f} ∧
      B.filter (G.Adj f)={p} ∧ (Bᶜ.erase w).filter (G.Adj f)={x,y} ∧ x ≠ y ∧
      (special G B w).card≤3 ∧ ((special G B w) \ {x,y}).card≤1 ∧
      (edges G (Bᶜ.erase w)).card ≤ h ∧ (¬G.Adj x y → (edges G (Bᶜ.erase w)).card<h) ∧
      ∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
        OneBlockData G B w a b f p c x y h ∧
        ((¬G.Adj c x ∧ ¬G.Adj c y) → triangleCount G c≤2*h-5) ∧
        (OneExceptional G B w a b f c → triangleCount G c≤(edges G (Bᶜ.erase w)).card+1) ∧
        (G.Adj x y → (G.Adj c x ∨ G.Adj c y) → OneExceptional G B w a b f c) ∧
        (¬G.Adj x y → G.Adj c x → triangleCount G f=2 ∧ G.Adj x p ∧ G.Adj y p ∧
          ∀ v∈B,G.Adj y v → v=f ∨ v=p ∨ (v=c ∧ G.Adj c y)) := by
  classical
  obtain ⟨f,p,x,y,block,nB,nA,xy,data⟩ := one_block_named G R jc ab wa wb only supp deg inj tri
  have few := one_block_outside_special_le_one G R block deg ab wa wb only supp inj tri
  rw [nA] at few
  have low : ∀ z∈Bᶜ.erase w, z ∉ special G B w → d G (Bᶜ.erase w) z ≤ 1 := by
    intro z za zn
    by_contra! dl
    exact zn (mem_filter.mpr ⟨za,dl⟩)
  have bal := R.maxCompl.trans R.maxB.symm
  have rc := card_erase_add_one (mem_univ w)
  rw [card_univ] at rc
  have bc := card_compl_add_card B
  have wB : w ∉ B := fun hb => notMem_erase w _ (R.opt.domain hb)
  have ac := card_erase_add_one (mem_compl.mpr wB)
  have sz : (Bᶜ.erase w).card=h := by omega
  obtain ⟨s3,eh,en⟩ := one_block_sparse_specials G sz (by omega) (filter_subset _ _) low xy few
  refine ⟨f,p,x,y,block,nB,nA,xy,s3,few,eh,en,?_⟩
  intro c cb cP cf cp dc
  have H := data c cb cP cf cp dc
  exact ⟨H,fun ⟨ncx,ncy⟩ => one_block_avoid_U_cap H hh hR ncx ncy,
    fun e => (one_block_exception_counts H e).1,one_block_edge_avoid H,one_block_nonedge_end H⟩

#print axioms one_block_section_seven
end Audit017.Unique
