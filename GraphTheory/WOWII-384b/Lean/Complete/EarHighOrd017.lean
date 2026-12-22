import EarBudget017
import FourCComplete017
import WHFourPath017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The budget and both sizes of the C-bound force an actual high ordinary
vertex and supply the missing-center condition required by the path lemma. -/
theorem ear_high_ordinary_witness (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W) (lr : l≠r)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ k ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G k)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (R : (univ.erase w : Finset V).card=2*h+1) (dis : Disjoint U W) :
    ∃ x ∈ Bᶜ.erase w, x ∉ special G B w ∧ 2*h-2 ≤ triangleCount G x ∧ h=4 ∧
      (U ⊆ special G B w → ∃ t ∈ ({l,r}:Finset V), ¬ G.Adj x t) := by
  classical
  let P : Finset V := {l,r}
  let X := special G B w
  let E := (P∪X).filter (fun a => 2*h-2 ≤ triangleCount G a)
  have e4 : E.card ≤ 4 := ear_disjoint_budget G D inj lo wl wr wo supp dis
  have h4 := D.h4
  obtain ⟨x,xr,large⟩ := large_count_after_exceptions (triangleCount G) (univ.erase w) E inj lo (by omega)
  obtain ⟨xR,xn⟩ := mem_sdiff.mp xr
  have xbig : 2*h-2 ≤ triangleCount G x := by omega
  have xnp : x ∉ P := fun xp => xn (mem_filter.mpr ⟨mem_union_left _ xp,xbig⟩)
  have xnx : x ∉ X := fun xx => xn (mem_filter.mpr ⟨mem_union_right _ xx,xbig⟩)
  have xb : x ∉ B := by
    intro xb
    by_cases eq : h=4
    · subst h
      have small := four_disjoint_free_le_five G D lr inj lo wl wr wo supp dis x xb xnp
      omega
    · have small := ear_disjoint_large_C G D inj lo wl wr wo supp dis (by omega) x xb xnp
      omega
  have xa := mem_erase.mpr ⟨(mem_erase.mp xR).1,mem_compl.mpr xb⟩
  obtain ⟨hEq,_⟩ := disjoint_high_ordinary_edges G D wo dis xa xnx xbig
  obtain ⟨xW,_⟩ := disjoint_high_ordinary_W G D wo dis xa xnx xbig
  refine ⟨x,xa,xnx,xbig,hEq,?_⟩
  subst h
  intro Uf
  have nS := four_no_swappable G D wo inj lo
  obtain ⟨t,_,S⟩ := actual_fullU_no_touch G D inj lo wl wr wo supp dis Uf (fun c cs => False.elim
    ((nS c cs.1 cs.2.1 cs.2.2.1) cs.2.2.2))
  refine ⟨t,S.pin,?_⟩
  intro xt
  have n : x ∈ Bᶜ.filter (G.Adj t) := mem_filter.mpr ⟨(mem_erase.mp xa).2,xt.symm⟩
  rw [S.exterior] at n
  exact (disjoint_right.mp dis xW) ((mem_insert.mp n).resolve_left (mem_erase.mp xa).1)

#print axioms ear_high_ordinary_witness
end Audit017.Unique
