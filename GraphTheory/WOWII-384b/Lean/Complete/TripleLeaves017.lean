import FewEligible017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With exactly three eligible points, h≥4 and the endpoint blocker occupying 2,
the ordinary points realize all values 3,…,h−1. All leaves are therefore on one
center, and the endpoint blocker is the *only* blocker. -/
theorem three_eligible_saturation (G : SimpleGraph V) {B : Finset V} {w a b c : V} {h : ℕ}
    (hab : a ≠ b) (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (o : Optimal G {a,b} (univ.erase w) B) (sat : (Pair.edges G B).card + 1 = B.card)
    (bal : Bᶜ.card = B.card) (hh : 4 ≤ h) (hR : (univ.erase w : Finset V).card = 2*h+1)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (cj : c ∈ blockers G {a,b} B) (ct : triangleCount G c = 2)
    (three : ((Bᶜ.erase w).filter (fun x => 2 ≤ d G (moveBase B w a b)ᶜ x)).card = 3) :
    (∀ z ∈ blockers G {a,b} B, z = c) ∧
    ∃ p ∈ ({a,b} : Finset V), ∀ u ∈ (B \ {a,b}), G.Adj p u := by
  classical
  let P : Finset V := {a,b}
  let A := Bᶜ.erase w
  let C := B \ P
  let Y := A.filter (fun x => 2 ≤ d G (moveBase B w a b)ᶜ x)
  let O := A \ Y
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have pc : P.card = 2 := card_pair hab
  have cb : C.card + P.card = B.card := card_sdiff_add_card_eq_card o.pins
  have bc := card_compl_add_card B
  have rc := card_erase_add_one (mem_univ w)
  rw [card_univ] at rc
  have ac := card_erase_add_one (mem_compl.mpr hw)
  have aN : A.card = h := by change (Bᶜ.erase w).card = h; omega
  have cN : C.card = h-1 := by omega
  have ys : Y ⊆ A := filter_subset _ _
  have oc : O.card + Y.card = A.card := card_sdiff_add_card_eq_card ys
  change Y.card = 3 at three
  have cb := (mem_blockers.mp cj).1
  have cq := o.domain cb
  have oR : O ⊆ univ.erase w := fun _ hx => mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hx).1).1,mem_univ _⟩
  have wit : ∀ u ∈ O, ∃ p ∈ P, G.Adj u p ∧ (∀ z, G.Adj u z → z = p ∨ z ∈ C) ∧
      triangleCount G u ≤ d G C p := by
    intro u hu
    obtain ⟨ua,un⟩ := mem_sdiff.mp hu
    exact ordinary_zero_defect G hab o sat hwonly ua (by
      by_contra! hn
      exact un (mem_filter.mpr ⟨ua,hn⟩))
  have sub : O.image (triangleCount G) ⊆ Icc 3 (h-1) := by
    intro k hk
    obtain ⟨u,uo,rfl⟩ := mem_image.mp hk
    have lo := tri u (oR uo)
    have un : triangleCount G u ≠ 2 := by
      intro eq
      have uc := inj (oR uo) cq (eq.trans ct.symm)
      exact (mem_compl.mp (mem_erase.mp (mem_sdiff.mp uo).1).2) (uc ▸ cb)
    obtain ⟨p,_,_,_,hi⟩ := wit u uo
    have up : d G C p ≤ C.card := card_filter_le _ _
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have eq : O.image (triangleCount G) = Icc 3 (h-1) := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn (inj.mono oR),Nat.card_Icc]
    omega
  obtain ⟨v,vo,vt⟩ := mem_image.mp
    (show 3 ∈ O.image (triangleCount G) by rw [eq]; exact mem_Icc.mpr ⟨le_rfl,by omega⟩)
  obtain ⟨u,uo,ut⟩ := mem_image.mp (show h-1 ∈ O.image (triangleCount G) by
    rw [eq]; exact mem_Icc.mpr ⟨by omega,le_rfl⟩)
  constructor
  · intro z zj
    have zb := (mem_blockers.mp zj).1
    have zR := o.domain zb
    have up := Pair.cubic_triangles_le G z (mem_blockers.mp zj).2.2.1
    have lo := tri z zR
    have not3 : triangleCount G z ≠ 3 := by
      intro zt
      have ve := inj (oR vo) zR (vt.trans zt.symm)
      exact (mem_compl.mp (mem_erase.mp (mem_sdiff.mp vo).1).2) (ve ▸ zb)
    exact inj zR cq (by omega)
  · obtain ⟨p,pp,_,_,hi⟩ := wit u uo
    have eqc : C.filter (G.Adj p) = C := eq_of_subset_of_card_le (filter_subset _ _)
      (by change C.card ≤ d G C p; omega)
    exact ⟨p,pp,fun x hx => (mem_filter.mp (eqc.symm ▸ (show x ∈ C from hx))).2⟩

#print axioms three_eligible_saturation
end Audit017.Unique
