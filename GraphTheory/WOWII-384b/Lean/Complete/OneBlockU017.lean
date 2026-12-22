import OneBlockCases017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Explicit data for the two endpoints of the single blocker. The data are
ordinary neighborhood/membership assertions; no exchange conclusion is a field. -/
structure OneBlockData (G : SimpleGraph V) (B : Finset V) (w a b f p c x y : V) (h : ℕ) : Prop where
  res : PositiveBlockerResidual G w a b h B
  block : blockers G {a,b} B = {f}
  deg : ∀ u, u ≠ w → 3 ≤ d G univ u
  ab : a ≠ b
  wa : G.Adj w a
  wb : G.Adj w b
  only : ∀ u, G.Adj w u → u=a ∨ u=b
  supp : ∀ u v, G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z
  inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V))
  tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u
  cB : c ∈ B
  cP : c ∉ ({a,b}:Finset V)
  cf : c ≠ f
  cp : c ≠ p
  dc : d G B c=1
  pB : p ∈ B
  fp : G.Adj f p
  xA : x ∈ Bᶜ.erase w
  yA : y ∈ Bᶜ.erase w
  fx : G.Adj f x
  fy : G.Adj f y
  ne : x ≠ y

variable {G : SimpleGraph V} {B : Finset V} {w a b f p c x y : V} {h : ℕ}

theorem OneBlockData.flip (H : OneBlockData G B w a b f p c x y h) :
    OneBlockData G B w a b f p c y x h :=
  {H with xA := H.yA, yA := H.xA, fx := H.fy, fy := H.fx, ne := H.ne.symm}

theorem OneBlockData.facts (H : OneBlockData G B w a b f p c x y h) :
    f ∈ B ∧ d G univ f=3 ∧ ∀ z, G.Adj f z → z=p ∨ z=x ∨ z=y := by
  classical
  have jf : f ∈ blockers G {a,b} B := by simp [H.block]
  obtain ⟨fB,_,dg,_⟩ := mem_blockers.mp jf
  have xn := mem_compl.mp (mem_erase.mp H.xA).2
  have yn := mem_compl.mp (mem_erase.mp H.yA).2
  have px : p ≠ x := fun eq => xn (eq ▸ H.pB)
  have py : p ≠ y := fun eq => yn (eq ▸ H.pB)
  have N : ({p,x,y}:Finset V) ⊆ univ.filter (G.Adj f) :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,H.fp⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,H.fx⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,H.fy⟩)))
  have eq := eq_of_subset_of_card_le N (by change d G univ f ≤ _; simp [dg,px,py,H.ne])
  refine ⟨fB,dg,fun z fz => ?_⟩
  have m : z ∈ ({p,x,y}:Finset V) := eq ▸ mem_filter.mpr ⟨mem_univ _,fz⟩
  simpa using m

theorem OneBlockData.fail_other (H : OneBlockData G B w a b f p c x y h)
    (cx : G.Adj c x) (nexc : ¬ OneExceptional G B w a b f c) :
    d G (swapTwo Bᶜ x f c)ᶜ y < 2 := by
  obtain ⟨z,za,fz,zx,zd⟩ := (one_block_swap_final G H.res H.block H.deg H.ab H.wa H.wb H.only
    H.supp H.inj H.tri H.cB H.cP H.cf H.cp H.dc H.pB H.fp H.xA H.fx cx).resolve_right nexc
  rcases H.facts.2.2 z fz with zp|zx'|zy
  · exact False.elim (mem_compl.mp (mem_erase.mp za).2 (zp ▸ H.pB))
  · exact False.elim (zx zx')
  · exact zy ▸ zd

/-- When U is a nonedge, f cannot have three triangles. Both endpoints see p
and any other B-neighbor of the opposite endpoint is the very leaf c. -/
theorem one_block_nonedge_end (H : OneBlockData G B w a b f p c x y h)
    (na : ¬ G.Adj x y) (cx : G.Adj c x) :
    triangleCount G f=2 ∧ G.Adj x p ∧ G.Adj y p ∧
    ∀ v∈B, G.Adj y v → v=f ∨ v=p ∨ (v=c ∧ G.Adj c y) := by
  classical
  have info := H.facts
  have n3 : triangleCount G f ≠ 3 := fun e => na (cubic_three_neighbor_clique G f info.2.1 e
    (mem_filter.mpr ⟨mem_univ _,H.fx⟩) (mem_filter.mpr ⟨mem_univ _,H.fy⟩) H.ne)
  have flo := H.tri f (H.res.opt.domain info.1)
  have fhi := cubic_triangles_le G f info.2.1
  have nexc : ¬ OneExceptional G B w a b f c := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,e⟩
    exact n3 e
  have dlow := H.fail_other cx nexc
  obtain ⟨u,fu,yu⟩ := H.supp f y H.fy
  have yp : G.Adj y p := by
    rcases info.2.2 u fu with e|e|e
    · exact e ▸ yu
    · exact False.elim (na (e ▸ yu.symm))
    · exact False.elim (yu.ne e.symm)
  obtain ⟨v,fv,xv⟩ := H.supp f x H.fx
  have xp : G.Adj x p := by
    rcases info.2.2 v fv with e|e|e
    · exact e ▸ xv
    · exact False.elim (xv.ne e.symm)
    · exact False.elim (na (e ▸ xv))
  refine ⟨by omega,xp,yp,?_⟩
  have keep : ∀ {v}, v∈B → v ≠ f → v ≠ c → v ∈ (swapTwo Bᶜ x f c)ᶜ := by
    intro v vb vf vc
    simp [swapTwo,vb,vf,vc]
  intro v vb yv
  by_cases vf : v=f
  · exact Or.inl vf
  by_cases vp : v=p
  · exact Or.inr (Or.inl vp)
  by_cases vc : v=c
  · exact Or.inr (Or.inr ⟨vc,vc ▸ yv.symm⟩)
  have := witness2 G _ y v p (keep vb vf vc) (keep H.pB H.fp.ne.symm H.cp.symm) vp yv yp
  omega

/-- For an adjacent U, any swappable c seeing either endpoint must be the
exceptional unique leaf. This includes either possible cubic triangle count. -/
theorem one_block_edge_avoid (H : OneBlockData G B w a b f p c x y h)
    (xy : G.Adj x y) : (G.Adj c x ∨ G.Adj c y) → OneExceptional G B w a b f c := by
  classical
  intro hit
  by_contra bad
  have pick : G.Adj x p ∨ G.Adj y p := by
    obtain ⟨u,fu,pu⟩ := H.supp f p H.fp
    rcases H.facts.2.2 u fu with e|e|e
    · exact False.elim (pu.ne e.symm)
    · exact Or.inl (e ▸ pu.symm)
    · exact Or.inr (e ▸ pu.symm)
  have half : ∀ {i j}, (F:OneBlockData G B w a b f p c i j h) → G.Adj i j → G.Adj j p →
      ¬G.Adj c i ∧ ¬ G.Adj c j := by
    intro i j F ij jp
    have iA := (mem_erase.mp F.xA).2
    have jA := (mem_erase.mp F.yA).2
    have fB := F.facts.1
    have ib := mem_compl.mp iA
    have pi : p ≠ i := fun eq => ib (eq ▸ F.pB)
    have if' : i ≠ f := fun eq => ib (eq ▸ fB)
    have ic : i ≠ c := fun eq => ib (eq ▸ F.cB)
    have nci : ¬ G.Adj c i := by
      intro ci
      have dl := F.fail_other ci bad
      have po : p ∈ (swapTwo Bᶜ i f c)ᶜ := by simp [swapTwo,F.fp.ne.symm,F.cp.symm,F.pB]
      have io : i ∈ (swapTwo Bᶜ i f c)ᶜ := by simp [swapTwo,if',ic]
      have up := witness2 G _ j p i po io pi jp ij.symm
      omega
    refine ⟨nci,?_⟩
    intro cj
    have dl := F.flip.fail_other cj bad
    have rem := F.res.remCompl i iA
    have eq := swapTwo_d G jA (by simpa using fB) (by simpa using F.cB) F.cf.symm i
    simp only [F.fx,nci,ij.symm,ite_true,ite_false,add_zero] at eq
    omega
  rcases pick with xp|yp
  · obtain ⟨ncy,ncx⟩ := half H.flip xy.symm xp
    exact hit.elim ncx ncy
  · obtain ⟨ncx,ncy⟩ := half H xy yp
    exact hit.elim ncx ncy

#print axioms one_block_nonedge_end
#print axioms one_block_edge_avoid
end Audit017.Unique
