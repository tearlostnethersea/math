import Eligible017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exactly three eligible vertices induce a three-vertex path:
there is exactly one unordered nonedge, and its blocker has exactly two triangles. -/
theorem zero_defect_three_path (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (hab : a ≠ b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (hdeg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (o : Optimal G {a,b} (univ.erase w) B) (sat : (Pair.edges G B).card + 1 = B.card)
    (bm : B.card = M G) (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u) :
    let Y := (Bᶜ.erase w).filter (fun x => 2 ≤ d G (moveBase B w a b)ᶜ x)
    Y.card = 3 → ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ ¬ G.Adj x y ∧
      (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ¬ G.Adj u v → ({x,y} : Finset V) = {u,v}) ∧
      ∃ c ∈ blockers G {a,b} B, triangleCount G c = 2 ∧ (Bᶜ.erase w).filter (G.Adj c) = {x,y} := by
  classical
  let E := moveBase B w a b
  let A := Bᶜ.erase w
  let Y := A.filter (fun x => 2 ≤ d G Eᶜ x)
  let J := blockers G {a,b} B
  let N := fun c : V => A.filter (G.Adj c)
  have jcap : J.card ≤ 2 := (blockers_classified G o inj tri).1
  have hA : ∀ {x}, x ∈ Y → x ∈ A := fun h => (mem_filter.mp h).1
  have hE : ∀ {x}, x ∈ Y → 2 ≤ d G Eᶜ x := fun h => (mem_filter.mp h).2
  have bx : ∀ {x y}, x ∈ Y → y ∈ Y → x ≠ y →
      (¬ G.Adj x y ∨ (3 ≤ d G Eᶜ x ∧ 3 ≤ d G Eᶜ y)) →
      ∃ c ∈ J, N c = {x,y} ∧ (¬ G.Adj x y → triangleCount G c ≠ 3) := by
    intro x y xy yy ne good
    obtain ⟨c,cj,_,_,ep,np⟩ := zero_defect_pair_obstructor G hab hwa hwb hwonly hdeg o sat bm
      (hA xy) (hA yy) ne (hE xy) (hE yy) good
    exact ⟨c,cj,ep,np⟩
  have w2 : ∀ {x y}, x ∈ Y → y ∈ Y → x ≠ y → ¬ G.Adj x y →
      ∃ c ∈ J, N c = {x,y} ∧ triangleCount G c = 2 := by
    intro x y xy yy ne na
    obtain ⟨c,cj,ep,np⟩ := bx xy yy ne (Or.inl na)
    have cq := o.domain (mem_blockers.mp cj).1
    have lo := tri c cq
    have hi := Pair.cubic_triangles_le G c (mem_blockers.mp cj).2.2.1
    have hn := np na
    exact ⟨c,cj,ep,by omega⟩
  change Y.card = 3 → _
  intro h3
  by_cases gap : ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ ¬ G.Adj x y
  · obtain ⟨x,xY,y,yY,ne,no⟩ := gap
    obtain ⟨c,cj,cp,ct⟩ := w2 xY yY ne no
    refine ⟨x,xY,y,yY,ne,no,?_,c,cj,ct,cp⟩
    intro u uY v vY un uv
    obtain ⟨d,dj,dp,dt⟩ := w2 uY vY un uv
    have eq := inj (o.domain (mem_blockers.mp cj).1) (o.domain (mem_blockers.mp dj).1) (ct.trans dt.symm)
    exact cp.symm.trans ((congrArg N eq).trans dp)
  exfalso
  have Yhigh : ∀ u ∈ Y, 2 ≤ d G Y u := by
    intro u hu
    have sub : Y.erase u ⊆ Y.filter (G.Adj u) := by
      intro z hz
      obtain ⟨zu,zy⟩ := mem_erase.mp hz
      refine mem_filter.mpr ⟨zy,?_⟩
      by_contra adj
      exact gap ⟨u,hu,z,zy,Ne.symm zu,adj⟩
    have e := card_erase_add_one hu
    have c := card_le_card sub
    change (Y.erase u).card ≤ d G Y u at c
    omega
  have ha : a ∈ B := o.pins (by simp)
  have hb : b ∈ B := o.pins (by simp)
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have sub : Y ⊆ Eᶜ := by
    intro u hu
    obtain ⟨uw,uc⟩ := mem_erase.mp (hA hu)
    exact mem_compl.mpr (fun h => (mem_insert.mp h).elim uw (fun h => (mem_compl.mp uc) (mem_sdiff.mp h).1))
  have ample : ∀ u ∈ Y, 3 ≤ d G Eᶜ u := by
    intro u hu
    obtain ⟨uw,ub⟩ := mem_erase.mp (hA hu)
    have seen := (zero_defect_structure G hab o sat).2 u (by simp [uw]) (mem_compl.mp ub)
    have add : ∀ p ∈ ({a,b} : Finset V), G.Adj u p → 3 ≤ d G Eᶜ u := by
      intro p hp adj
      have pb := o.pins hp
      have pn : p ∉ Y := fun h => (mem_compl.mp (mem_erase.mp (hA h)).2) pb
      have pe : p ∈ Eᶜ := mem_compl.mpr (fun h => (mem_insert.mp h).elim
        (fun e => hw (e ▸ pb)) (fun h => (mem_sdiff.mp h).2 hp))
      have low := Yhigh u hu
      have step := d_insert G pn u
      simp only [adj.symm,ite_true] at step
      have big := d_mono G (insert_subset pe sub) u
      omega
    exact seen.elim (add a (by simp)) (add b (by simp))
  have cov : Y.powersetCard 2 ⊆ J.image N := by
    intro e he
    obtain ⟨es,ec⟩ := mem_powersetCard.mp he
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp ec
    have xY := es (show x ∈ ({x,y} : Finset V) by simp)
    have yY := es (show y ∈ ({x,y} : Finset V) by simp)
    obtain ⟨c,cj,cp,_⟩ := bx xY yY ne (Or.inr ⟨ample x xY,ample y yY⟩)
    exact mem_image.mpr ⟨c,cj,cp⟩
  have lim := (card_le_card cov).trans (Finset.card_image_le.trans jcap)
  rw [card_powersetCard] at lim
  rw [h3] at lim
  exact (by decide : ¬ Nat.choose 3 2 ≤ 2) lim

#print axioms zero_defect_three_path
end Audit017.Unique
