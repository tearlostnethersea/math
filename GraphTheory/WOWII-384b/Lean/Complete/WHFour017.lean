import WOrdinary017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If the high ordinary bound is attained, all B-edges are either the
central edge or the two blocker/mate edges, even for equal mates. -/
theorem disjoint_high_ordinary_edges (G : SimpleGraph V) {B U W : Finset V}
    {w l r b p f q x : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (only : ∀ z, G.Adj w z → z=l ∨ z=r)
    (hdis : Disjoint U W) (hxa : x ∈ Bᶜ.erase w)
    (hn : x ∉ special G B w) (ht : 2*h-2 ≤ triangleCount G x) :
    h = 4 ∧ edges G B ⊆ ({({l,r}:Finset V), {b,p}, {f,q}} : Finset (Finset V)) := by
  classical
  let P : Finset V := {l,r}
  have bJ : b ∈ blockers G P B := D.jEq.symm ▸ (by simp)
  have fJ : f ∈ blockers G P B := D.jEq.symm ▸ (by simp)
  have bSpec := mem_blockers.mp bJ
  have fSpec := mem_blockers.mp fJ
  obtain ⟨xW,eB,z,hzW,hxz,hNx,hSee⟩ := disjoint_high_ordinary_W G D only hdis hxa hn ht
  have single (c d : V) (hc : c ∈ B) (hcP : c ∉ P) (hd : d ∈ B)
      (hcd : G.Adj c d) : ({c,d} : Finset V) = {b,p} ∨ ({c,d} : Finset V) = {f,q} := by
    have hcD := (optimal_free_bounds D.res.opt).2 c hc hcP
    have memD : d ∈ B.filter (G.Adj c) := mem_filter.mpr ⟨hd,hcd⟩
    have hOne : Audit017.d G B c = 1 := by
      have ht' : 0 < Audit017.d G B c := card_pos.mpr ⟨d,memD⟩
      omega
    have hshape := D.shape c hc hcP
    by_cases hbc : c = b
    · subst c
      have ep := card_le_one.mp hcD d memD p (mem_filter.mpr ⟨D.pB,D.bp⟩)
      exact Or.inl (by rw [ep])
    by_cases hfc : c = f
    · subst c
      have eq := card_le_one.mp hcD d memD q (mem_filter.mpr ⟨D.qB,D.fq⟩)
      exact Or.inr (by rw [eq])
    by_cases hpc : c = p
    · subst c
      have eb := card_le_one.mp hcD d memD b (mem_filter.mpr ⟨bSpec.1,D.bp.symm⟩)
      exact Or.inl (by rw [eb]; ext u; simp [or_comm])
    by_cases hqc : c = q
    · subst c
      have ef := card_le_one.mp hcD d memD f (mem_filter.mpr ⟨fSpec.1,D.fq.symm⟩)
      exact Or.inr (by rw [ef]; ext u; simp [or_comm])
    have xSee : G.Adj x c := (hSee c (mem_erase.mpr ⟨hbc,hc⟩)).1
    have c4 : c ∉ ({b,p,f,q}:Finset V) := by simp [hbc,hfc,hpc,hqc]
    exact False.elim ((both_swappable_avoidances G hshape hc c4 (by simpa using hOne) D.u2 D.bCount).1 x xW xSee.symm)
  have subset : edges G B ⊆ ({({l,r}:Finset V), {b,p}, {f,q}} : Finset (Finset V)) := by
    intro E hE
    obtain ⟨hcl,hsub⟩ := mem_filter.mp hE
    have hcl' := SimpleGraph.mem_cliqueFinset_iff.mp hcl
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hcl'.card_eq
    have xAt : x ∈ ({x,y}:Finset V) := by simp
    have yAt : y ∈ ({x,y}:Finset V) := by simp
    have xy := hcl'.isClique xAt yAt hxy
    by_cases hxP : x ∈ P
    · by_cases hyP : y ∈ P
      · have e : ({x,y}:Finset V) = P := by
          apply eq_of_subset_of_card_le
          · intro j hj
            simp only [mem_insert,mem_singleton] at hj
            exact hj.elim (fun e => e.symm ▸ hxP) (fun e => e.symm ▸ hyP)
          · have hPc : P.card ≤ 2 := by unfold P; exact card_insert_le _ _
            simpa [hxy] using hPc
        rw [e]
        simp [P]
      · have z := single y x (hsub yAt) hyP (hsub xAt) xy.symm
        have e : ({x,y}:Finset V) = {y,x} := by ext k; simp [or_comm]
        rw [e]
        rcases z with e'|e' <;> simp [e']
    · have z := single x y (hsub xAt) hxP (hsub yAt) xy
      rcases z with e|e <;> simp [e]
  have sc := card_le_card subset
  have hc : ({({l,r}:Finset V), {b,p}, {f,q}} : Finset (Finset V)).card ≤ 3 := by
    have h₁ := card_insert_le ({l,r}:Finset V) ({({b,p}:Finset V), {f,q}} : Finset (Finset V))
    have h₂ := card_insert_le ({b,p}:Finset V) ({({f,q}:Finset V)} : Finset (Finset V))
    rw [card_singleton] at h₂
    omega
  exact ⟨by have := D.h4; omega,subset⟩

#print axioms disjoint_high_ordinary_edges
end Audit017.Unique
