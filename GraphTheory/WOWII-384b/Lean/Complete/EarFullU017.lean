import EarFullW017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The obstruction to moving both U vertices, without assuming U is an
edge. In addition to a center, an actual non-mate leaf can block only by
meeting both endpoints with exactly three old outside neighbors. -/
theorem ear_fullU_obstruction (G : SimpleGraph V) {A B U W P : Finset V} {b p f q c : V}
    (H : EarSwapShape G A B U W b p f q c)
    (pinHigh : ∀ y ∈ P, 3 ≤ d G Bᶜ y)
    (outLow : ∀ y ∈ B, y ∉ P → d G B y ≤ 1)
    (hdeg : ∀ y ∈ B, y ≠ b → y ≠ f → 4 ≤ d G univ y)
    (U2 : U.card=2) (W2 : W.card=2) (hdis : Disjoint U W)
    (hno : ∀ v ∈ B, ∀ x ∈ A, ∀ y ∈ A, x≠y → ¬ Removable G (swapTwo B v x y))
    (hAll : ∀ v ∈ U, 2 ≤ d G Bᶜ v) :
    ∃ t ∈ B, t ∉ ({b,p,f,q} : Finset V) ∧ ¬ G.Adj b t ∧
      d G Bᶜ t = 3 ∧ (∀ v ∈ U, G.Adj t v) ∧ (t ∈ P ∨ d G B t = 1) := by
  classical
  obtain ⟨x,y,xy,hU⟩ := card_eq_two.mp U2
  obtain ⟨v,w,vw,hW⟩ := card_eq_two.mp W2
  have xu : x ∈ U := by simp [hU]
  have yu : y ∈ U := by simp [hU]
  have vW : v ∈ W := by simp [hW]
  have wW : w ∈ W := by simp [hW]
  have xa := H.UA xu; have ya := H.UA yu
  have va := H.WA vW; have wa := H.WA wW
  have dis := disjoint_left.mp H.dis
  have xb : x ∉ B := dis xa
  have yb : y ∉ B := dis ya
  have hbx := (H.nb x xa).2 xu
  have hby := (H.nb y ya).2 yu
  have bad := hno b H.bB x xa y ya xy
  simp only [Removable,not_forall,not_le] at bad
  obtain ⟨z,zs,zd⟩ := bad
  let T := (swapTwo B b x y)ᶜ
  change d G T z < 2 at zd
  have ds := swapTwo_d G H.bB xb yb xy z
  change d G T z + _ + _ = d G Bᶜ z + _ at ds
  have ze : z ∈ B.erase b := by
    rcases mem_insert.mp zs with e|h
    · subst z; have hi := hAll x xu; simp [hbx] at ds; split at ds <;> omega
    rcases mem_insert.mp h with e|h
    · subst z; have hi := hAll y yu; simp [hby] at ds; split at ds <;> omega
    exact h
  obtain ⟨znb,zb⟩ := mem_erase.mp ze
  have ext : ∀ a ∈ W, a ∈ T := by
    intro a ha
    have nU := disjoint_right.mp hdis ha
    have na : a ∉ B := dis (H.WA ha)
    have ax : a ≠ x := fun e => nU (e ▸ xu)
    have ay : a ≠ y := fun e => nU (e ▸ yu)
    simp [T,swapTwo,na,ax,ay]
  have znf : z ≠ f := by
    rintro rfl
    have hi := witness2 G T z v w (ext v vW) (ext w wW) vw ((H.nf v va).2 vW) ((H.nf w wa).2 wW)
    omega
  have znq : z ≠ q := by
    rintro rfl
    have hi := witness2 G T z v w (ext v vW) (ext w wW) vw (H.wq v vW).symm (H.wq w wW).symm
    omega
  have h4 := hdeg z zb znb znf
  have sd := d_split G B z
  have out3 : 3 ≤ d G Bᶜ z := by
    by_cases zp : z ∈ P
    · exact pinHigh z zp
    have le := outLow z zb zp
    omega
  have hh : d G Bᶜ z=3 ∧ G.Adj x z ∧ G.Adj y z ∧ ¬G.Adj b z := by
    by_cases xz : G.Adj x z <;> by_cases yz : G.Adj y z <;> by_cases bz : G.Adj b z <;> simp [xz,yz,bz] at ds ⊢ <;> omega
  obtain ⟨zo,xz,yz,bz⟩ := hh
  have znp : z ≠ p := fun e => bz (e ▸ H.bp)
  refine ⟨z,zb,by simp [znb,znp,znf,znq],bz,zo,?_,?_⟩
  · intro k hk
    rw [hU] at hk
    rcases mem_insert.mp hk with rfl|hk
    · exact xz.symm
    · rcases mem_singleton.mp hk with rfl; exact yz.symm
  · by_cases zp : z ∈ P
    · exact Or.inl zp
    · have le := outLow z zb zp; exact Or.inr (by omega)
#print axioms ear_fullU_obstruction
end Audit017.Unique
