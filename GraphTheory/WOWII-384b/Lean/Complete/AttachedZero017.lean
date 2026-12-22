import RelativePacking017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Keep only two new attachment edges on top of the triangle core. -/
def twoAttachment (H : SimpleGraph V) (v a b : V) (va : v ≠ a) (vb : v ≠ b) : SimpleGraph V where
  Adj x y := H.Adj x y ∨ (x=v ∧ (y=a ∨ y=b)) ∨ (y=v ∧ (x=a ∨ x=b))
  symm := ⟨by intro x y h; rcases h with h|h|h; exact Or.inl h.symm; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩
  loopless := ⟨by intro x h; rcases h with h|h|h
                  · exact H.loopless.irrefl x h
                  · rcases h with ⟨rfl,hh⟩; exact hh.elim va vb
                  · rcases h with ⟨rfl,hh⟩; exact hh.elim va vb⟩

/-- This is the original bound for the whole graph, not only a local
conditional estimate: one isolated triangle-core vertex touching two high
vertices suffices in the presence of a core ear. No restriction on other
zero-count vertices or on the original graph's remaining edges. -/
theorem original_two_high_attachment (G : SimpleGraph V) (w v a b : V)
    (dw : d (triCore G) univ w = 2) (ne : a ≠ b)
    (iso : ∀ y, ¬ (triCore G).Adj v y)
    (va : G.Adj v a) (vb : G.Adj v b)
    (da : 3 ≤ d (triCore G) univ a) (db : 3 ≤ d (triCore G) univ b) :
    γ G + (t G+1)/2 ≤ Fintype.card V := by
  classical
  let H := triCore G
  let P := twoAttachment H v a b va.ne vb.ne
  let R := univ.filter (fun x => 3 ≤ d H univ x)
  have hP : H ≤ P := by intro x y e; exact Or.inl e
  have pg : P ≤ G := by
    intro x y e
    rcases e with e|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
    · exact core_le G e
    · exact va
    · exact vb
    · exact va.symm
    · exact vb.symm
  have ve : univ.filter (H.Adj v) = ∅ := by ext y; simp [H,iso]
  have d0 : d H univ v = 0 := by change (univ.filter (H.Adj v)).card = 0; simp [ve]
  change d H univ w = 2 at dw
  have wv : w ≠ v := by intro e; subst w; omega
  have wa : w ≠ a := by intro e; subst w; change 3 ≤ d H univ a at da; omega
  have wb : w ≠ b := by intro e; subst w; change 3 ≤ d H univ b at db; omega
  have wfix : univ.filter (P.Adj w) = univ.filter (H.Adj w) := by
    ext y; simp [P,twoAttachment,wv,wa,wb]
  have dwp : d P univ w = 2 := by change (univ.filter (P.Adj w)).card = 2; rwa [wfix]
  have vfix : univ.filter (P.Adj v) = {a,b} := by
    ext y
    simp [P,twoAttachment,H,iso,va.ne,vb.ne]
  have dvp : d P univ v = 2 := by change (univ.filter (P.Adj v)).card = 2; simp [vfix,ne]
  have vR : v ∉ R := by simp [R,d0]
  have nv : ¬ P.Adj w v := by
    rintro (e | ⟨e,_⟩ | ⟨_,e⟩)
    · exact iso w e.symm
    · exact wv e
    · exact e.elim wa wb
  have hS : ∀ x ∈ R, ∀ y ∈ R, P.Adj x y → ∃ z, P.Adj x z ∧ P.Adj y z := by
    intro x hx y hy xy
    have hxy : H.Adj x y := by
      rcases xy with e|⟨e,_⟩|⟨e,_⟩
      · exact e
      · exact (vR (e ▸ hx)).elim
      · exact (vR (e ▸ hy)).elim
    obtain ⟨e,z,xz,yz⟩ := hxy
    exact ⟨z,hP (show H.Adj x z from ⟨xz,y,e,yz.symm⟩),hP (show H.Adj y z from ⟨yz,x,e.symm,xz.symm⟩)⟩
  have hi (x : V) (hx : x ∈ R) : 3 ≤ d P univ x := by
    apply (mem_filter.mp hx).2.trans
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,hP (mem_filter.mp hy).2⟩
  have noab : ¬ P.Adj a b := fun e => iso a ⟨va,b,vb,pg e⟩
  have bound := zero_attachment_two_high P R hS hi w v dwp dvp wv nv a b
    (mem_filter.mpr ⟨mem_univ _,da⟩) (mem_filter.mpr ⟨mem_univ _,db⟩)
    (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩)) (Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩)) ne noab
  have mh : M P ≤ M G := by
    obtain ⟨Q,hq,sz⟩ := (rem_iff_le_M P _).1 (le_refl _)
    exact (rem_iff_le_M G _).2 ⟨Q,removable_mono pg hq,sz⟩
  have lim : t H ≤ R.card + 2 := distinct_counts_le_high_add_two H
  have eq := core_counts G
  change t H = t G at eq
  apply (bound_iff G).2
  omega
#print axioms original_two_high_attachment
end Audit017
