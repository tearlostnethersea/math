import EarShape017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- IV.7. If z is outside the blocker's two endpoints and is tight on the B-side
while meeting a swappable c, it must meet a tight center. -/
theorem one_block_tight_observer (G : SimpleGraph V) {B : Finset V} {w a b f c z : V} {h : ℕ}
    (res : PositiveBlockerResidual G w a b h B)
    (block : blockers G {a,b} B = {f}) (deg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (cB : c ∈ B) (cP : c ∉ ({a,b}:Finset V)) (cf : c ≠ f)
    (cfna : ¬ G.Adj c f) (dc : d G B c=1)
    (zA : z ∈ Bᶜ.erase w) (fz : ¬ G.Adj f z) (cz : G.Adj c z) (dz : d G B z=2) :
    2 ≤ d G Bᶜ z ∧ ∃ t ∈ ({a,b}:Finset V), G.Adj t z ∧ d G Bᶜ t=2 := by
  classical
  have cw : c ≠ w := (mem_erase.mp (res.opt.domain cB)).1
  have old := deg c cw
  have ng : d G univ c ≠ 3 := by
    intro three
    have j : c ∈ blockers G {a,b} B := mem_blockers.mpr ⟨cB,cP,three,by omega⟩
    rw [block] at j
    exact cf (mem_singleton.mp j)
  have blk : ∀ y ∈ blockers G {a,b} B, ¬ G.Adj c y := by simpa [block] using cfna
  have zw := (mem_erase.mp zA).1
  have zn := mem_compl.mp (mem_erase.mp zA).2
  have zq : z ∈ univ.erase w := by simp [zw]
  have zg := deg z zw
  have znot3 : d G univ z ≠ 3 := fun e =>
    (exchange144 res.opt cB cP (by omega) dc blk zq zn e dz) cz
  have sp : 2 ≤ d G Bᶜ z := by have := d_split G B z; omega
  obtain ⟨t,tz,bt|⟨tp,dt⟩⟩ := special_cover G res.remB res.maxB zn sp
    (optimal_free_bounds res.opt).2 (fun u hu _ => deg u (mem_erase.mp (res.opt.domain hu)).1)
  · rw [block] at bt
    exact False.elim (fz (mem_singleton.mp bt ▸ tz))
  · exact ⟨sp,t,tp,tz,dt⟩

/-- The genuine B-complement swap yields either the other endpoint failing,
or an exterior vertex with exactly two B-neighbors meeting a tight center. -/
theorem one_block_swap_obstruction (G : SimpleGraph V) {B : Finset V} {w a b f p c x : V} {h : ℕ}
    (res : PositiveBlockerResidual G w a b h B)
    (block : blockers G {a,b} B = {f}) (deg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (hwonly : ∀ u, G.Adj w u → u=a ∨ u=b)
    (cB : c ∈ B) (cP : c ∉ ({a,b}:Finset V)) (cf : c ≠ f) (cp : c ≠ p)
    (dc : d G B c=1) (pB : p ∈ B) (fp : G.Adj f p)
    (xA : x ∈ Bᶜ.erase w) (fx : G.Adj f x) (cx : G.Adj c x) :
    (∃ z ∈ Bᶜ.erase w, G.Adj f z ∧ z ≠ x ∧ d G (swapTwo Bᶜ x f c)ᶜ z < 2) ∨
    (∃ z ∈ Bᶜ.erase w, ¬G.Adj f z ∧ G.Adj c z ∧ ¬ G.Adj x z ∧
      d G B z=2 ∧ 2 ≤ d G Bᶜ z ∧ ∃ t ∈ ({a,b}:Finset V), G.Adj t z ∧ d G Bᶜ t=2) := by
  classical
  have jf : f ∈ blockers G {a,b} B := by simp [block]
  obtain ⟨fB,fP,_,_⟩ := mem_blockers.mp jf
  have low := (optimal_free_bounds res.opt).2 f fB fP
  have cfna : ¬ G.Adj c f := fun e => cp (card_le_one.mp low c (mem_filter.mpr ⟨cB,e.symm⟩)
    p (mem_filter.mpr ⟨pB,fp⟩))
  have xA' := (mem_erase.mp xA).2
  have xn := mem_compl.mp xA'
  have fn : f ∉ Bᶜ := by simpa using fB
  have cn : c ∉ Bᶜ := by simpa using cB
  have inc := swapTwo_card xA' fn cn cf.symm
  let S := swapTwo Bᶜ x f c
  have fail : ¬ Removable G S := by
    intro rem
    have up := (rem_iff_le_M G S.card).2 ⟨S,rem,le_rfl⟩
    change (swapTwo Bᶜ x f c).card ≤ M G at up
    rw [inc,res.maxCompl] at up
    omega
  simp only [Removable,not_forall,not_le] at fail
  obtain ⟨z,zm,zd⟩ := fail
  have keep : ∀ {y}, y∈B → y ≠ f → y ≠ c → y ∈ Sᶜ := by
    intro y yb yf yc
    simp [S,swapTwo,yb,yf,yc]
  have xnf : x ≠ f := fun e => xn (e ▸ fB)
  have xnc : x ≠ c := fun e => xn (e ▸ cB)
  have xout : x ∈ Sᶜ := by simp [S,swapTwo,xnf,xnc]
  obtain ⟨r,rm⟩ := card_pos.mp (show 0 < d G B c by omega)
  obtain ⟨rb,cr⟩ := mem_filter.mp rm
  have rx : r ≠ x := fun eq => xn (eq ▸ rb)
  have px : p ≠ x := fun eq => xn (eq ▸ pB)
  have ze : z ∈ Bᶜ.erase x := by
    rcases mem_insert.mp zm with rfl|zm
    · have := witness2 G _ _ p x (keep pB fp.ne.symm cp.symm) xout px fp fx
      omega
    · rcases mem_insert.mp zm with rfl|zs
      · have := witness2 G _ _ r x (keep rb (fun eq => cfna (eq ▸ cr)) cr.ne.symm) xout rx cr cx
        omega
      · exact zs
  obtain ⟨zx,zA⟩ := mem_erase.mp ze
  have wnc : ¬ G.Adj c w := by intro cw; rcases hwonly c cw.symm with rfl|rfl <;> simp at cP
  have wnf : ¬ G.Adj f w := by intro fw; rcases hwonly f fw.symm with rfl|rfl <;> simp at fP
  by_cases fz : G.Adj f z
  · exact Or.inl ⟨z,mem_erase.mpr ⟨fun eq => wnf (eq ▸ fz),zA⟩,fz,zx,zd⟩
  obtain ⟨dz,cz,nxz⟩ := swapTwo_one_loss G xA' fn cn cf.symm res.remCompl zA fz zd
  have dz' : d G B z=2 := by simpa using dz
  have ze' : z ∈ Bᶜ.erase w := mem_erase.mpr ⟨fun eq => wnc (eq ▸ cz),zA⟩
  obtain ⟨sp,t,tp,tz,dt⟩ := one_block_tight_observer G res block deg cB cP cf cfna dc ze' fz cz dz'
  exact Or.inr ⟨z,ze',fz,cz,nxz,dz',sp,t,tp,tz,dt⟩

#print axioms one_block_tight_observer
#print axioms one_block_swap_obstruction
end Audit017.Unique
