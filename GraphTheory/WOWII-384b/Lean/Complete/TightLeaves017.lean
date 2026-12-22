import TightFour017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A hypothetical tight center's leaves all see the same A-vertex and are
all swappable, including in the case where the two blockers' B-mates coincide. -/
theorem tight_leaves_swappable (G : SimpleGraph V) {B U W : Finset V} {l r w t v b p f q : V}
    (hwl : G.Adj w l) (hwr : G.Adj w r) (hwonly : ∀ u, G.Adj w u → u=l ∨ u=r)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (o : Optimal G {l,r} (univ.erase w) B) (tp : t ∈ ({l,r}:Finset V))
    (hf : blockers G {l,r} B = {b,f}) (bf : b ≠ f) (bt : triangleCount G b=2)
    (U2 : U.card=2) (W2 : W.card=2)
    (shape : ∀ c ∈ B, c ∉ ({l,r}:Finset V) → EarSwapShape G Bᶜ B U W b p f q c)
    (vA : v ∈ Bᶜ.erase w) (uniq : ∀ z ∈ Bᶜ.erase w, G.Adj t z → z=v)
    (two : 2 ≤ ((B \ {l,r}).filter (G.Adj t)).card) :
    ∀ c ∈ ((B \ {l,r}).filter (G.Adj t)),
      G.Adj c v ∧ d G B c=1 ∧ c ∉ ({b,p,f,q} : Finset V) := by
  classical
  let P : Finset V := {l,r}
  let L := (B \ P).filter (G.Adj t)
  have bj : b ∈ blockers G P B := by change b ∈ blockers G {l,r} B; simp [hf]
  have fj : f ∈ blockers G P B := by change f ∈ blockers G {l,r} B; simp [hf]
  have bB := (mem_blockers.mp bj).1
  have fB := (mem_blockers.mp fj).1
  have bpN := (mem_blockers.mp bj).2.1
  have fpN := (mem_blockers.mp fj).2.1
  have H := shape b bB bpN
  have tB := o.pins tp
  have tnb : t ≠ b := fun e => bpN (e ▸ tp)
  have tnf : t ≠ f := fun e => fpN (e ▸ tp)
  have bLow := (optimal_free_bounds o).2 b bB bpN
  have cinfo : ∀ c ∈ L, c ∈ B ∧ c ∉ P ∧ G.Adj t c ∧ d G B c = 1 ∧
      (∀ y ∈ B, G.Adj c y → y=t) ∧ G.Adj c v := by
    intro c hc
    obtain ⟨cf,tc⟩ := mem_filter.mp hc
    obtain ⟨cb,cp⟩ := mem_sdiff.mp cf
    have low := (optimal_free_bounds o).2 c cb cp
    have pos : 0 < d G B c := card_pos.mpr ⟨t,mem_filter.mpr ⟨tB,tc.symm⟩⟩
    have only : ∀ y ∈ B, G.Adj c y → y=t := fun y yb cy =>
      card_le_one.mp low y (mem_filter.mpr ⟨yb,cy⟩) t (mem_filter.mpr ⟨tB,tc.symm⟩)
    obtain ⟨z,tz,cz⟩ := supp t c tc
    have zb : z ∉ B := fun h => tz.ne (only z h cz).symm
    have zw : z ≠ w := by
      intro eq
      have wc := eq ▸ cz.symm
      rcases hwonly c wc with rfl|rfl <;> simp [P] at cp
    exact ⟨cb,cp,tc,by omega,only,uniq z (mem_erase.mpr ⟨zw,mem_compl.mpr zb⟩) tz ▸ cz⟩
  have Uout : ∀ z ∈ U, z ∈ Bᶜ.erase w := by
    intro z zu
    have za := H.UA zu
    have bz := (H.nb z za).2 zu
    have zw : z ≠ w := by
      intro e
      have wb := e ▸ bz.symm
      rcases hwonly b wb with rfl|rfl <;> simp [P] at bpN
    exact mem_erase.mpr ⟨zw,za⟩
  have Wout : ∀ z ∈ W, z ∈ Bᶜ.erase w := by
    intro z zw
    have za := H.WA zw
    have fz := (H.nf z za).2 zw
    have nw : z ≠ w := by
      intro e
      have hf := e ▸ fz.symm
      rcases hwonly f hf with rfl|rfl <;> simp [P] at fpN
    exact mem_erase.mpr ⟨nw,za⟩
  have hnp : ∀ c ∈ L, c ≠ p ∧ c ≠ q ∧ c ≠ f := by
    intro c hc
    obtain ⟨_,_,tc,_,mate,_⟩ := cinfo c hc
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact tnb (mate b bB H.bp.symm).symm
    · rintro rfl
      exact tnf (mate f fB H.fq.symm).symm
    · rintro rfl
      have qt := mate q H.qB H.fq
      obtain ⟨x,y,xy,we⟩ := card_eq_two.mp W2
      have xW : x ∈ W := by simp [we]
      have yW : y ∈ W := by simp [we]
      have tx := H.wq x xW
      have ty := H.wq y yW
      rw [qt] at tx ty
      exact xy ((uniq x (Wout x xW) tx.symm).trans (uniq y (Wout y yW) ty.symm).symm)
  have nb : b ∉ L := by
    intro bl
    obtain ⟨_,_,tb,_,mate,bv⟩ := cinfo b bl
    have pt := mate p H.pB H.bp
    have vU := (H.nb v (mem_erase.mp vA).2).1 bv
    have extra : ¬ U ⊆ {v} := by intro h; have e := card_le_card h; simp [U2] at e
    obtain ⟨z,zU,zn⟩ := not_subset.mp extra
    have zv : z ≠ v := by simpa using zn
    have zp : ¬ G.Adj z p := fun h => zv (uniq z (Uout z zU) (pt ▸ h.symm))
    have vz := (H.uRescue z zU zp v vU (Ne.symm zv)).1
    have other : ¬ L ⊆ {b} := by
      intro h; have e := card_le_card h
      change 2 ≤ L.card at two; simp at e; omega
    obtain ⟨c,cl,cn⟩ := not_subset.mp other
    have cbn : c ≠ b := by simpa using cn
    obtain ⟨cb,cp,_,one,_,cv⟩ := cinfo c cl
    obtain ⟨cnp,cnq,cnf⟩ := hnp c cl
    have outside : c ∉ ({b,p,f,q} : Finset V) := by simp [cbn,cnp,cnq,cnf]
    have h := both_swappable_avoidances G (shape c cb cp) cb outside (by simpa using one) U2 bt
    exact h.2 ⟨v,vU,z,zU,vz⟩ v vU cv
  intro c cl
  obtain ⟨_,_,_,one,_,cv⟩ := cinfo c cl
  obtain ⟨cnp,cnq,cnf⟩ := hnp c cl
  have cbn : c ≠ b := fun e => nb (e ▸ cl)
  exact ⟨cv,one,by simp [cbn,cnp,cnf,cnq]⟩

#print axioms tight_leaves_swappable
end Audit017.Unique
