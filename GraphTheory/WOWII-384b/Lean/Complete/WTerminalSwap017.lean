import WHFour017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The six-vertex removable set in IV.5.2 (lines 214–217) after the
neighbors have been structurally forced. -/
theorem terminal_six_swap (G : SimpleGraph V) {B U W : Finset V}
    {w l r b p f q x z y u : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (h4 : h=4) (lr : l ≠ r) (hwl : G.Adj w l) (hwr : G.Adj w r)
    (Aeq : (Bᶜ.erase w) = {x,z,y,u}) (hxz : G.Adj x z)
    (hxW : x ∈ W) (hzW : z ∈ W) (hyU : y ∈ U) (huU : u ∈ U)
    (qC : q ∉ ({l,r} : Finset V))
    (zSee : ∀ v ∈ B.erase b, G.Adj z v)
    (hyq : G.Adj y q) (huz : G.Adj u z) : False := by
  classical
  let A := Bᶜ.erase w
  have wo : w ∉ B := fun h => (mem_erase.mp (D.res.opt.domain h)).1 rfl
  have bJ : b ∈ blockers G {l,r} B := D.jEq.symm ▸ (by simp)
  have fJ : f ∈ blockers G {l,r} B := D.jEq.symm ▸ (by simp)
  have bP := (mem_blockers.mp bJ).2.1
  have fP := (mem_blockers.mp fJ).2.1
  have bB := (mem_blockers.mp bJ).1
  have fB := (mem_blockers.mp fJ).1
  have lB : l ∈ B := D.res.opt.pins (by simp)
  have rB : r ∈ B := D.res.opt.pins (by simp)
  have diff := (D.shape b bB bP).diff
  obtain ⟨bp,bf,bq,pf,fq⟩ := diff
  have xl : x ≠ z := hxz.ne
  have zA : z ∈ A := D.wA hzW
  have xA : x ∈ A := D.wA hxW
  have yA : y ∈ A := D.uA hyU
  have uA : u ∈ A := D.uA huU
  have allA : ∀ t ∈ A, t ∉ B := fun t ht => mem_compl.mp (mem_of_mem_erase ht)
  let T := insert l (insert r (insert f (A.erase z)))
  have hrf : r ∉ insert f (A.erase z) := by
    simp only [mem_insert,not_or]
    exact ⟨fun e => fP (by simp [← e]), fun e => allA r (mem_of_mem_erase e) rB⟩
  have hlf : l ∉ insert r (insert f (A.erase z)) := by
    simp only [mem_insert,not_or]
    exact ⟨lr, fun e => fP (by simp [← e]), fun e => allA l (mem_of_mem_erase e) lB⟩
  have hfA : f ∉ A.erase z := fun e => allA f (mem_of_mem_erase e) fB
  have hT : T.card = h+2 := by
    dsimp [T]
    rw [card_insert_of_notMem hlf,card_insert_of_notMem hrf,card_insert_of_notMem hfA,
      card_erase_of_mem zA, D.cardA]
    have := D.h4
    omega
  have outW : w ∈ Tᶜ := by
    have wn : w ∉ A := notMem_erase _ _
    have wl : w ≠ l := hwl.ne
    have wr : w ≠ r := hwr.ne
    have wf : w ≠ f := fun e => wo (e ▸ fB)
    simp [T,wn,wl,wr,wf]
  have outZ : z ∈ Tᶜ := by
    have zB := allA z zA
    have zl : z ≠ l := fun e => zB (e.symm ▸ lB)
    have zr : z ≠ r := fun e => zB (e.symm ▸ rB)
    have zf : z ≠ f := fun e => zB (e.symm ▸ fB)
    simp [T,zl,zr,zf]
  have outB : b ∈ Tᶜ := by
    have h₁ : b ≠ l := fun e => bP (by simp [e])
    have h₂ : b ≠ r := fun e => bP (by simp [e])
    have bn : b ∉ A := fun a => allA b a bB
    simp [T,h₁,h₂,bf,bn]
  have outQ : q ∈ Tᶜ := by
    have h₁ : q ≠ l := fun e => qC (by simp [e])
    have h₂ : q ≠ r := fun e => qC (by simp [e])
    have qn : q ∉ A := fun a => allA q a D.qB
    simp [T,h₁,h₂,fq.symm,qn]
  have wz : w ≠ z := (mem_erase.mp zA).1.symm
  have zq : z ≠ q := fun e => allA z zA (e.symm ▸ D.qB)
  have bz : b ≠ z := fun e => allA z zA (e ▸ bB)
  have rL : G.Adj z l := zSee l (mem_erase.mpr ⟨fun e => bP (by simp [e]),lB⟩)
  have rR : G.Adj z r := zSee r (mem_erase.mpr ⟨fun e => bP (by simp [e]),rB⟩)
  have zF : G.Adj f z := (mem_filter.mp (D.wDef ▸ hzW)).2
  have hyb : G.Adj y b := ((mem_filter.mp (D.uDef ▸ hyU)).2).symm
  have hub : G.Adj u b := ((mem_filter.mp (D.uDef ▸ huU)).2).symm
  have hxq : G.Adj x q := (D.shape b bB bP).wq x hxW
  have hr : Removable G T := by
    intro t ht
    rcases mem_insert.mp ht with et|ht
    · subst t
      exact witness2 G _ l w z outW outZ wz hwl.symm rL.symm
    rcases mem_insert.mp ht with et|ht
    · subst t
      exact witness2 G _ r w z outW outZ wz hwr.symm rR.symm
    rcases mem_insert.mp ht with et|ht
    · subst t
      exact witness2 G _ f z q outZ outQ zq zF D.fq
    obtain ⟨tn,ta⟩ := mem_erase.mp ht
    change t ∈ Bᶜ.erase w at ta
    rw [Aeq] at ta
    simp only [mem_insert,mem_singleton] at ta
    rcases ta with et|et|et|et
    · subst t
      exact witness2 G _ x z q outZ outQ zq hxz hxq
    · exact False.elim (tn et)
    · subst t
      exact witness2 G _ y b q outB outQ bq hyb hyq
    · subst t
      exact witness2 G _ u b z outB outZ bz hub huz
  have hM : T.card ≤ M G := (rem_iff_le_M G _).2 ⟨_,hr,le_rfl⟩
  have hm := D.res.maxB
  have hb := D.cardB
  omega

#print axioms terminal_six_swap
end Audit017.Unique
