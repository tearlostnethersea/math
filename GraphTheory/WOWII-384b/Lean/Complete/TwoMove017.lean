import ZeroDefect017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Removing two candidate vertices x,y from the witness side decreases degree at
z by precisely the sum of their two adjacency indicators. -/
theorem two_insert_external_degree (G : SimpleGraph V) {E : Finset V} {x y : V}
    (hx : x ∉ E) (hy : y ∉ E) (ne : x ≠ y) (z : V) :
    d G Eᶜ z = d G (insert x (insert y E))ᶜ z +
      (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
  classical
  have x' : x ∈ (insert y E)ᶜ := by simp [ne,hx]
  have ey := d_insert G (notMem_erase y Eᶜ) z
  rw [insert_erase (mem_compl.mpr hy)] at ey
  have ex := d_insert G (notMem_erase x (insert y E)ᶜ) z
  rw [insert_erase x',compl_insert] at ex
  rw [compl_insert,compl_insert,ey,ex]

/-- If the two new points and the protected ear retain two witnesses, failure of
a size-improving two-point addition exhibits an actual cubic-type common neighbor.
No assertion of optimality of E is required, only its cardinal deficit from M. -/
theorem pair_obstructor (G : SimpleGraph V) {E : Finset V} {x y w : V}
    (hx : x ∉ E) (hy : y ∉ E) (ne : x ≠ y)
    (size : M G < E.card + 2)
    (old : ∀ z ∈ E, z ≠ w → 3 ≤ d G Eᶜ z)
    (sw : 2 ≤ d G (insert x (insert y E))ᶜ w)
    (sx : 2 ≤ d G (insert x (insert y E))ᶜ x)
    (sy : 2 ≤ d G (insert x (insert y E))ᶜ y) :
    ∃ c ∈ E, c ≠ w ∧ G.Adj x c ∧ G.Adj y c ∧ d G Eᶜ c = 3 := by
  classical
  let D := insert x (insert y E)
  have nf : ¬ Removable G D := by
    intro rem
    have up := (rem_iff_le_M G D.card).2 ⟨D,rem,le_rfl⟩
    have xn : x ∉ insert y E := by simp [ne,hx]
    simp [D,card_insert_of_notMem xn,card_insert_of_notMem hy] at up
    omega
  unfold Removable at nf
  push Not at nf
  obtain ⟨c,hc,dc⟩ := nf
  have cnx : c ≠ x := by rintro rfl; change d G (insert c (insert y E))ᶜ c < 2 at dc; omega
  have cny : c ≠ y := by rintro rfl; change d G (insert x (insert c E))ᶜ c < 2 at dc; omega
  have cw : c ≠ w := by rintro rfl; change d G (insert x (insert y E))ᶜ c < 2 at dc; omega
  have ce : c ∈ E := by simpa [D,cnx,cny] using hc
  have high := old c ce cw
  have eq := two_insert_external_degree G hx hy ne c
  change d G (insert x (insert y E))ᶜ c < 2 at dc
  by_cases xc : G.Adj x c
  · by_cases yc : G.Adj y c
    · simp only [xc,yc,ite_true] at eq
      exact ⟨c,ce,cw,xc,yc,by omega⟩
    · simp only [xc,yc,ite_true,ite_false,add_zero] at eq; omega
  · by_cases yc : G.Adj y c <;> simp only [xc,yc,ite_false,ite_true,add_zero] at eq <;> omega

/-- Eligibility condition for the two proposed additions. A nonedge loses no
neighbor at either endpoint; adjacent endpoints can each afford one loss. -/
theorem eligible_pair {G : SimpleGraph V} {E : Finset V} {x y : V}
    (hx : x ∉ E) (hy : y ∉ E) (ne : x ≠ y)
    (xx : 2 ≤ d G Eᶜ x) (yy : 2 ≤ d G Eᶜ y)
    (good : ¬ G.Adj x y ∨ (3 ≤ d G Eᶜ x ∧ 3 ≤ d G Eᶜ y)) :
    2 ≤ d G (insert x (insert y E))ᶜ x ∧ 2 ≤ d G (insert x (insert y E))ᶜ y := by
  classical
  have e1 := two_insert_external_degree G hx hy ne x
  have e2 := two_insert_external_degree G hx hy ne y
  by_cases adj : G.Adj x y
  · have gr := good.resolve_left (not_not.mpr adj)
    simp only [SimpleGraph.irrefl,adj,adj.symm,ite_true,ite_false,add_zero] at e1 e2
    omega
  · have nad : ¬ G.Adj y x := fun e => adj e.symm
    simp only [SimpleGraph.irrefl,adj,nad,ite_false,add_zero] at e1 e2
    omega

#print axioms pair_obstructor
#print axioms eligible_pair

/-- The zero-defect candidate's base omits the free leaves and the ear. -/
def moveBase (B : Finset V) (w a b : V) : Finset V :=
  insert w (B \ {a,b})

/-- For every eligible pair in the true zero-defect configuration, the failed size
improvement is witnessed by one actual blocker whose two A-neighbors are precisely
the pair. In particular a nonedge is witnessed by a vertex not taking value 3. -/
theorem zero_defect_pair_obstructor (G : SimpleGraph V) {B : Finset V} {w a b x y : V}
    (hab : a ≠ b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (hdeg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (o : Optimal G {a,b} (univ.erase w) B) (sat : (Pair.edges G B).card + 1 = B.card)
    (bm : B.card = M G) (hx : x ∈ Bᶜ.erase w) (hy : y ∈ Bᶜ.erase w) (ne : x ≠ y)
    (xx : 2 ≤ d G (moveBase B w a b)ᶜ x) (yy : 2 ≤ d G (moveBase B w a b)ᶜ y)
    (good : ¬ G.Adj x y ∨ (3 ≤ d G (moveBase B w a b)ᶜ x ∧ 3 ≤ d G (moveBase B w a b)ᶜ y)) :
    ∃ c ∈ blockers G {a,b} B, G.Adj x c ∧ G.Adj y c ∧
      ((Bᶜ.erase w).filter (G.Adj c)) = {x,y} ∧
      (¬ G.Adj x y → triangleCount G c ≠ 3) := by
  classical
  let P : Finset V := {a,b}
  let C := B \ P
  let E := moveBase B w a b
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have cs : C ⊆ B := sdiff_subset
  have ha : a ∈ B := o.pins (by simp)
  have hb : b ∈ B := o.pins (by simp)
  have xw := (mem_erase.mp hx).1
  have yw := (mem_erase.mp hy).1
  have xb := mem_compl.mp (mem_erase.mp hx).2
  have yb := mem_compl.mp (mem_erase.mp hy).2
  have xe : x ∉ E := fun he => (mem_insert.mp he).elim xw (fun h => xb (cs h))
  have ye : y ∉ E := fun he => (mem_insert.mp he).elim yw (fun h => yb (cs h))
  have str := (zero_defect_structure G hab o sat).1
  have est : M G < E.card + 2 := by
    have wc : w ∉ C := fun h => hw (cs h)
    have ec : E.card = C.card + 1 := card_insert_of_notMem wc
    have cb : C.card + P.card = B.card := card_sdiff_add_card_eq_card o.pins
    have pc : P.card = 2 := card_pair hab
    omega
  have noedge : ∀ c ∈ C, d G E c = 0 := by
    intro c hc
    obtain ⟨cb,cp⟩ := mem_sdiff.mp hc
    have h1 := (str c cb cp).2
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨ze,cz⟩ := mem_filter.mp hz
    rcases mem_insert.mp ze with rfl|zc
    · rcases hwonly c cz.symm with rfl|rfl <;> simp [P] at cp
    · exact (mem_sdiff.mp zc).2 (h1 z (cs zc) cz)
  have ext : ∀ c ∈ C, d G Eᶜ c = d G univ c := by
    intro c hc
    have ds := d_split G E c
    rwa [noedge c hc,zero_add] at ds
  have old : ∀ c ∈ E, c ≠ w → 3 ≤ d G Eᶜ c := by
    intro c ce cw
    rw [ext c ((mem_insert.mp ce).resolve_left cw)]
    exact hdeg c cw
  have centers : ∀ u ∈ P, u ∈ (insert x (insert y E))ᶜ := by
    intro u up
    have ub : u ∈ B := o.pins up
    have ue : u ∉ E := fun he =>
      (mem_insert.mp he).elim (fun eq => hw (eq ▸ ub)) (fun h => (mem_sdiff.mp h).2 up)
    have ux : u ≠ x := fun eq => xb (eq ▸ ub)
    have uy : u ≠ y := fun eq => yb (eq ▸ ub)
    simp [ux,uy,ue]
  have sw : 2 ≤ d G (insert x (insert y E))ᶜ w := one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨centers a (by simp [P]),hwa⟩,
      b,mem_filter.mpr ⟨centers b (by simp [P]),hwb⟩,hab⟩
  obtain ⟨sx,sy⟩ := eligible_pair xe ye ne xx yy good
  obtain ⟨c,ce,cw,xc,yc,dc⟩ := pair_obstructor G xe ye ne est old sw sx sy
  have hc := (mem_insert.mp ce).resolve_left cw
  obtain ⟨cb,cp⟩ := mem_sdiff.mp hc
  have db := (str c cb cp).1
  have dg : d G univ c = 3 := (ext c hc).symm.trans dc
  have blk : c ∈ blockers G {a,b} B := mem_blockers.mpr ⟨cb,cp,dg,by omega⟩
  have sub : ({x,y} : Finset V) ⊆ (Bᶜ.erase w).filter (G.Adj c) :=
    insert_subset (mem_filter.mpr ⟨hx,xc.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,yc.symm⟩))
  have dc2 := d_split G B c
  have cap := d_mono G (erase_subset w Bᶜ) c
  have eq : ({x,y} : Finset V) = (Bᶜ.erase w).filter (G.Adj c) :=
    eq_of_subset_of_card_le sub (by rw [card_pair ne]; change d G (Bᶜ.erase w) c ≤ 2; omega)
  refine ⟨c,blk,xc,yc,eq.symm,?_⟩
  intro na ct
  exact na (Pair.cubic_three_neighbor_clique G c dg ct
    (mem_filter.mpr ⟨mem_univ _,xc.symm⟩) (mem_filter.mpr ⟨mem_univ _,yc.symm⟩) ne)

#print axioms zero_defect_pair_obstructor
end Audit017.Unique
