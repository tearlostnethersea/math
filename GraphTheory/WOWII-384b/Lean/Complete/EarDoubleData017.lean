import EarOverlap017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

structure EarDoubleData (G : SimpleGraph V) (B : Finset V) (w l r : V) (h : ℕ)
    (b p f q : V) (U W : Finset V) : Prop where
  res : PositiveBlockerResidual G w l r h B
  h4 : 4 ≤ h
  cardB : B.card=h+1
  cardA : (Bᶜ.erase w).card=h
  jEq : blockers G {l,r} B = {b,f}
  bCount : triangleCount G b = 2
  fCount : triangleCount G f = 3
  uDef : U = Bᶜ.filter (G.Adj b)
  wDef : W = Bᶜ.filter (G.Adj f)
  u2 : U.card=2
  w2 : W.card=2
  uA : U ⊆ Bᶜ.erase w
  wA : W ⊆ Bᶜ.erase w
  pB : p ∈ B
  qB : q ∈ B
  bp : G.Adj b p
  fq : G.Adj f q
  shape : ∀ c ∈ B, c ∉ ({l,r}:Finset V) → EarSwapShape G Bᶜ B U W b p f q c
  xCover : special G B w ⊆ U ∪ W
  noTight : tight G {l,r} B = ∅
  cBound : ∀ c ∈ B, c ∉ ({l,r}:Finset V) → triangleCount G c ≤
    max ((edges G (Bᶜ.erase w)).card + 2) (2*h-5)

/-- Explicitly extract every field of the shared IV.5 graph data. -/
theorem extract_ear_double_data (G : SimpleGraph V) {B : Finset V} {w l r : V} {h : ℕ}
    (lr : l ≠ r) (hwl : G.Adj w l) (hwr : G.Adj w r) (hwonly : ∀ u, G.Adj w u → u=l ∨ u=r)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (R : PositiveBlockerResidual G w l r h B)
    (hR : (univ.erase w : Finset V).card = 2*h+1)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (two : (blockers G {l,r} B).card = 2) : ∃ b p f q U W, EarDoubleData G B w l r h b p f q U W := by
  classical
  let P : Finset V := {l,r}
  let A := Bᶜ.erase w
  let X := special G B w
  have o := R.opt
  have lB : l ∈ B := o.pins (by simp)
  have rB : r ∈ B := o.pins (by simp)
  have hw : w ∉ B := fun e => notMem_erase _ _ (o.domain e)
  have bal := R.maxB.trans R.maxCompl.symm
  have rc := card_erase_add_one (mem_univ w)
  rw [card_univ] at rc
  have bc := card_compl_add_card B
  have cardB : B.card=h+1 := by omega
  have ac := card_erase_add_one (mem_compl.mpr hw)
  have cardA : A.card=h := by change (Bᶜ.erase w).card=h; omega
  have notight := two_blockers_no_tight G hwl hwr hwonly supp hdeg o R.remB R.remCompl R.maxB
    R.maxCompl inj lo two
  obtain ⟨b,f,p,q,U,W,je,bt,ft,uD,wD,u2,w2,pB,qB,bp,fq,sh,avoid⟩ :=
    two_blockers_shape G hwl hwr hwonly o R.remB R.remCompl R.maxB R.maxCompl inj lo two
  have bj : b ∈ blockers G {l,r} B := by simp [je]
  have fj : f ∈ blockers G {l,r} B := by simp [je]
  have bB := (mem_blockers.mp bj).1
  have fB := (mem_blockers.mp fj).1
  have bl := (mem_blockers.mp bj).2.1
  have fl := (mem_blockers.mp fj).2.1
  have H := sh b bB bl
  have AB : ∀ {z}, z ∈ A → z ∉ B := fun e => mem_compl.mp (mem_erase.mp e).2
  have ear : ∀ z ∉ P, ¬ G.Adj w z := by
    intro z zp adj; rcases hwonly z adj with rfl|rfl <;> simp [P] at zp
  have inA : ∀ z ∈ B, z ∉ P → Bᶜ.filter (G.Adj z) ⊆ A := by
    intro z zb zp x hx
    obtain ⟨xb,zx⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun e => ear z zp (e ▸ zx.symm),xb⟩
  have uA : U ⊆ A := uD ▸ inA b bB bl
  have wA : W ⊆ A := wD ▸ inA f fB fl
  have xs : X ⊆ U ∪ W := by
    intro z zx
    obtain ⟨za,zd⟩ := mem_filter.mp zx
    obtain ⟨k,kz,kj|⟨kp,kt⟩⟩ := special_cover G R.remB R.maxB (AB za)
      (zd.trans (d_mono G (erase_subset w Bᶜ) z)) (optimal_free_bounds o).2
      (fun y yb _ => hdeg y (fun e => hw (e ▸ yb)))
    · rw [je] at kj
      rcases mem_insert.mp kj with rfl|kj
      · exact mem_union_left _ ((H.nb z (mem_erase.mp za).2).1 kz)
      · rcases mem_singleton.mp kj with rfl
        exact mem_union_right _ ((H.nf z (mem_erase.mp za).2).1 kz)
    · have mem : k ∈ tight G {l,r} B := mem_filter.mpr ⟨kp,kt⟩
      rw [notight] at mem; simp at mem
  obtain ⟨k,wk,lk⟩ := supp w l hwl
  have edgeLR : G.Adj l r := by rcases hwonly k wk with rfl|rfl; exact False.elim (lk.ne rfl); assumption
  have em : ∀ {i j : V}, i ∈ B → j ∈ B → G.Adj i j → ({i,j} : Finset V) ∈ edges G B := by
    intro i j ib jb ij
    exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨by simpa using (SimpleGraph.isClique_pair.mpr (fun _ => ij)),card_pair ij.ne⟩,
      insert_subset ib (singleton_subset_iff.mpr jb)⟩
  have incl : ({{l,r},{b,p},{f,q}} : Finset (Finset V)) ⊆ edges G B := insert_subset
    (em lB rB edgeLR) (insert_subset (em bB pB bp) (singleton_subset_iff.mpr (em fB qB fq)))
  have E := card_le_card incl
  have n1 : ({l,r} : Finset V) ≠ {b,p} := fun e => bl (by rw [e]; simp)
  have n2 : ({l,r} : Finset V) ≠ {f,q} := fun e => fl (by rw [e]; simp)
  have n3 : ({b,p} : Finset V) ≠ {f,q} := by
    intro e
    have mb : b ∈ ({f,q} : Finset V) := by rw [←e]; simp
    have dd := H.diff
    simp only [mem_insert,mem_singleton] at mb
    tauto
  rw [card_triple_eq_three_iff.mpr ⟨n1,n2,n3⟩] at E
  have dpos := R.positiveDefect
  have h4 : 4 ≤ h := by omega
  refine ⟨b,p,f,q,U,W,R,h4,cardB,cardA,je,bt,ft,uD,wD,u2,w2,uA,wA,pB,qB,bp,fq,sh,xs,notight,?_⟩
  intro c cb cp
  have low := (optimal_free_bounds o).2 c cb cp
  have Ac : Aᶜ = insert w B := by ext z; simp [A]
  have wc := ear c cp
  have de : d G Aᶜ c = d G B c := by rw [Ac,d_insert G hw]; simp [wc]
  apply partII_b_upper G A W X U h h4 cardA wA w2 u2.le xs (by
    intro z za zX
    by_contra! zn; exact zX (mem_filter.mpr ⟨za,zn⟩)) c (de ▸ low)
  by_cases c1 : c = b
  · subst c; exact Or.inl (by omega)
  by_cases c2 : c = f
  · subst c; exact Or.inl ft.le
  right
  have ptn : ∀ {y z}, y ∈ B → G.Adj c y → G.Adj c z → z ∈ B → z=y := by
    intro y z yb cy cz zb
    exact card_le_one.mp low z (mem_filter.mpr ⟨zb,cz⟩) y (mem_filter.mpr ⟨yb,cy⟩)
  have help : ∀ {k}, k ∈ B → G.Adj c k → (Bᶜ.filter (G.Adj k)).card ≤ 2 →
    ∀ z ∉ A, G.Adj c z → d G A z ≤ 2 := by
    intro k kb ck deg z zn cz
    have wz : z ≠ w := fun e => wc (e ▸ cz.symm)
    have zb : z ∈ B := by by_contra no; exact zn (mem_erase.mpr ⟨wz,mem_compl.mpr no⟩)
    have eq := ptn kb ck cz zb
    subst z
    exact (d_mono G (erase_subset w Bᶜ) k).trans deg
  by_cases c3 : c=p
  · left; subst c; exact help bB bp.symm (by rw [←uD]; exact u2.le)
  by_cases c4 : c=q
  · left; subst c; exact help fB fq.symm (by rw [←wD]; exact w2.le)
  by_cases one : d G B c = 1
  · right; exact avoid c cb cp (by simp [c1,c2,c3,c4]) one
  left
  intro z zn cz
  have wz : z ≠ w := fun e => wc (e ▸ cz.symm)
  have zb : z ∈ B := by by_contra no; exact zn (mem_erase.mpr ⟨wz,mem_compl.mpr no⟩)
  have pos : 0 < d G B c := card_pos.mpr ⟨z,mem_filter.mpr ⟨zb,cz⟩⟩
  omega

#print axioms extract_ear_double_data
end Audit017.Unique
