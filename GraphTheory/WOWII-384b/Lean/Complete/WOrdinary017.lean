import EarDoubleData017
import EarSaturation017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ear_no_adj_to_w (G : SimpleGraph V) {B : Finset V} {w l r x : V}
    (opt : Optimal G {l,r} (univ.erase w) B)
    (only : ∀ z, G.Adj w z → z=l ∨ z=r) (hxa : x ∈ Bᶜ.erase w) :
    ¬ G.Adj w x := by
  intro e
  have hn := mem_compl.mp (mem_of_mem_erase hxa)
  exact hn (opt.pins (by rcases only x e with rfl | rfl <;> simp))

theorem ordinary_ear_by_compl (G : SimpleGraph V) {B : Finset V} {w l r x : V}
    (opt : Optimal G {l,r} (univ.erase w) B)
    (only : ∀ z, G.Adj w z → z=l ∨ z=r)
    (hxa : x ∈ Bᶜ.erase w) (hn : x ∉ special G B w) :
    d G Bᶜ x ≤ 1 := by
  classical
  have hw : w ∈ Bᶜ := mem_compl.mpr (fun h => (mem_erase.mp (opt.domain h)).1 rfl)
  have hd := d_insert G (notMem_erase _ _) x (S := Bᶜ.erase w) (x := w)
  rw [insert_erase hw] at hd
  have hxw := ear_no_adj_to_w G opt only hxa
  have h : d G (Bᶜ.erase w) x < 2 := by
    by_contra! hh
    exact hn (mem_filter.mpr ⟨hxa,hh⟩)
  simp [hxw] at hd
  omega

/-- The only high ordinary vertex of IV.5.2 is in W; its partner is the
other W-vertex and both see every B vertex except the count-two blocker. -/
theorem disjoint_high_ordinary_W (G : SimpleGraph V) {B U W : Finset V}
    {w l r b p f q x : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (only : ∀ z, G.Adj w z → z=l ∨ z=r)
    (hdis : Disjoint U W) (hxa : x ∈ Bᶜ.erase w)
    (hn : x ∉ special G B w) (ht : 2*h-2 ≤ triangleCount G x) :
    x ∈ W ∧ (edges G B).card = h-1 ∧
      ∃ z ∈ W, G.Adj x z ∧
        univ.filter (G.Adj x) = insert z (B.erase b) ∧
        (∀ y ∈ B.erase b, G.Adj x y ∧ G.Adj z y) := by
  classical
  have hs := D.shape b (mem_blockers.mp (D.jEq.symm ▸ (by simp : b ∈ ({b,f} : Finset V)))).1
    (mem_blockers.mp (D.jEq.symm ▸ (by simp : b ∈ ({b,f} : Finset V)))).2.1
  obtain ⟨bp,bf,bq,pf,fq⟩ := hs.diff
  have eB := D.res.positiveDefect
  have he : (edges G B).card ≤ h-1 := by omega
  have ho := ordinary_ear_by_compl G D.res.opt only hxa hn
  have hxBc := mem_of_mem_erase hxa
  have hw := (mem_erase.mp hxa).1
  have noEar (z : V) (h : G.Adj x z) : z ≠ w :=
    fun e => ear_no_adj_to_w G D.res.opt only hxa ((e ▸ h).symm)
  have hbiff (z : V) (hz : z ∈ Bᶜ) : G.Adj z b ↔ z ∈ U := by
    rw [D.uDef, mem_filter]
    exact ⟨fun h => ⟨hz,h.symm⟩,fun h => h.2.symm⟩
  have hfiff (z : V) (hz : z ∈ Bᶜ) : G.Adj z f ↔ z ∈ W := by
    rw [D.wDef, mem_filter]
    exact ⟨fun h => ⟨hz,h.symm⟩,fun h => h.2.symm⟩
  by_cases hW : x ∈ W
  · have hbno : ¬ G.Adj x b := fun hx => disjoint_left.mp hdis ((hbiff x hxBc).1 hx) hW
    obtain ⟨hEdge,z,hz,hxz,heq,hSee⟩ :=
      ordinary_missing_saturation G B x b p h (by have := D.h4; omega) D.cardB he
        hs.bB D.pB D.bp hbno ho ht
    have fS : f ∈ B.erase b := mem_erase.mpr ⟨bf.symm,hs.fB⟩
    exact ⟨hW,hEdge,z,(hfiff z hz).1 (hSee f fS).2,hxz,heq,hSee⟩
  by_cases hU : x ∈ U
  · have hnf : ¬ G.Adj x f := fun hx => hW ((hfiff x hxBc).1 hx)
    obtain ⟨_,z,hz,hxz,_,hSee⟩ :=
      ordinary_missing_saturation G B x f q h (by have := D.h4; omega) D.cardB he
        hs.fB D.qB D.fq hnf ho ht
    have bS : b ∈ B.erase f := mem_erase.mpr ⟨bf,hs.bB⟩
    have pS : p ∈ B.erase f := mem_erase.mpr ⟨pf,D.pB⟩
    have px : p ≠ x := fun e => (mem_compl.mp hxBc) (e ▸ D.pB)
    have pz : p ≠ z := fun e => (mem_compl.mp hz) (e ▸ D.pB)
    have bad := two_tri_blocker_edge_missing G D.bp ((hbiff x hxBc).2 hU).symm
      (hSee b bS).2.symm hxz px pz D.bCount
    exact False.elim (bad.elim (fun h => h (hSee p pS).1) (fun h => h (hSee p pS).2))
  · have h1 : ¬ G.Adj x b := fun h => hU ((hbiff x hxBc).1 h)
    have h2 : ¬ G.Adj x f := fun h => hW ((hfiff x hxBc).1 h)
    have hu2 := ordinary_missing_two_bound G B x b p f q h D.cardB he
      hs.bB D.pB hs.fB D.qB D.bp D.fq bq bf bf.symm h1 h2 ho
    have hlo := D.h4
    have hcb := D.cardB
    omega

/-- If both vertices on the W-edge were ordinary at saturation, swapping
them would preserve all adjacencies and repeat a triangle count. -/
theorem disjoint_high_W_mate_special (G : SimpleGraph V) {B U W : Finset V}
    {w l r b p f q x : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (only : ∀ z, G.Adj w z → z=l ∨ z=r)
    (hdis : Disjoint U W) (hxa : x ∈ Bᶜ.erase w)
    (hn : x ∉ special G B w) (ht : 2*h-2 ≤ triangleCount G x)
    (hinj : Set.InjOn (triangleCount G) (univ.erase w : Finset V)) :
    ∃ z ∈ W, G.Adj x z ∧ z ∈ special G B w ∧
      ∀ y ∈ B.erase b, G.Adj x y ∧ G.Adj z y := by
  classical
  obtain ⟨hxW,_,z,hzW,hxz,heq,hSee⟩ := disjoint_high_ordinary_W G D only hdis hxa hn ht
  refine ⟨z,hzW,hxz,?_,hSee⟩
  by_contra hnz
  have hza := D.wA hzW
  have hzout := ordinary_ear_by_compl G D.res.opt only hza hnz
  have hxBc := mem_of_mem_erase hxa
  have hzBc := mem_of_mem_erase hza
  have hzmiss : ¬ G.Adj z b := by
    intro e
    have hzU : z ∈ U := D.uDef.symm ▸ mem_filter.mpr ⟨hzBc,e.symm⟩
    exact disjoint_left.mp hdis hzU hzW
  have hez : univ.filter (G.Adj z) = insert x (B.erase b) := by
    ext y
    constructor
    · intro hy
      have hzy := (mem_filter.mp hy).2
      by_cases hyB : y ∈ B
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hzmiss (e ▸ hzy), hyB⟩)
      · have yes := card_le_one.mp hzout y (mem_filter.mpr ⟨mem_compl.mpr hyB,hzy⟩)
          x (mem_filter.mpr ⟨hxBc,hxz.symm⟩)
        simp [yes]
    · intro hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_insert.mp hy).elim
        (fun e => e.symm ▸ hxz.symm) (fun h => (hSee _ h).2)⟩
  have hTwin : triangleCount G x = triangleCount G z :=
    triangleCount_eq_of_twins G x z (by
      intro y hyx hyz
      have h1 : G.Adj x y ↔ y ∈ insert z (B.erase b) := by
        rw [← heq]; simp
      have h2 : G.Adj z y ↔ y ∈ insert x (B.erase b) := by
        rw [← hez]; simp
      rw [h1,h2]
      simp [hyx,hyz])
  have e := hinj (mem_erase.mpr ⟨(mem_erase.mp hxa).1,mem_univ _⟩)
    (mem_erase.mpr ⟨(mem_erase.mp hza).1,mem_univ _⟩) hTwin
  exact hxz.ne e

#print axioms disjoint_high_ordinary_W
#print axioms disjoint_high_W_mate_special
end Audit017.Unique
