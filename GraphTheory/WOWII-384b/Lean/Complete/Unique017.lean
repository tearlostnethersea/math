import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Audit017

/-! Part IV of WOW 384b. All notions refer to the graph and its actual degrees. -/
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Free vertices in B of total degree three with an internal neighbor. -/
noncomputable def blockers (G : SimpleGraph V) (P B : Finset V) : Finset V :=
  (B \ P).filter (fun x => d G univ x = 3 ∧ 0 < d G B x)

theorem mem_blockers {G : SimpleGraph V} {P B : Finset V} {x : V} :
    x ∈ blockers G P B ↔ x ∈ B ∧ x ∉ P ∧ d G univ x = 3 ∧ 0 < d G B x := by
  classical
  simp [blockers,and_assoc]

/-- Among admissible B, first minimize psi, then maximize the cardinality, then blockers.
The final clause compares only ties on both previous objectives. -/
structure Optimal (G : SimpleGraph V) (P Q B : Finset V) : Prop where
  pins : P ⊆ B
  domain : B ⊆ Q
  min : ∀ Z, P ⊆ Z → Z ⊆ Q → ψ G B ≤ ψ G Z
  size : ∀ Z, P ⊆ Z → Z ⊆ Q → ψ G Z = ψ G B → Z.card ≤ B.card
  third : ∀ Z, P ⊆ Z → Z ⊆ Q → ψ G Z = ψ G B → Z.card = B.card →
    (blockers G P Z).card ≤ (blockers G P B).card

theorem optimal_exists (G : SimpleGraph V) (P Q : Finset V) (hpq : P ⊆ Q) :
    ∃ B, Optimal G P Q B := by
  classical
  obtain ⟨B,p,q,m,s,_,_⟩ := lex_partition G P Q hpq
  let T := Q.powerset.filter fun Z => P ⊆ Z ∧ ψ G Z = ψ G B ∧ Z.card = B.card
  have hT : ∀ {Z}, Z ∈ T ↔ Z ⊆ Q ∧ P ⊆ Z ∧ ψ G Z = ψ G B ∧ Z.card = B.card := by
    intro Z; simp [T]
  obtain ⟨D,hd,hm⟩ := T.exists_max_image (fun Z => (blockers G P Z).card)
    ⟨B,hT.mpr ⟨q,p,rfl,rfl⟩⟩
  obtain ⟨qd,pd,ed,cd⟩ := hT.mp hd
  exact ⟨D, pd, qd, fun Z pz qz => ed.trans_le (m Z pz qz),
    fun Z pz qz eq => (s Z pz qz (eq.trans ed)).trans_eq cd.symm,
    fun Z pz qz eq cz => hm _ (hT.mpr ⟨qz,pz,eq.trans ed,cz.trans cd⟩)⟩

omit [Fintype V] in
/-- Adding a vertex after erasing an adjacent vertex preserves the first two objectives
when the erased vertex had one B-neighbor and the inserted vertex two. -/
theorem swap_tie {G : SimpleGraph V} {B : Finset V} {y z : V}
    (hy : y ∈ B) (hz : z ∉ B) (hyz : G.Adj y z)
    (dy : d G B y = 1) (dz : d G B z = 2) :
    ψ G (insert z (B.erase y)) = ψ G B ∧
    (insert z (B.erase y)).card = B.card ∧ d G (insert z (B.erase y)) z = 1 := by
  classical
  have hz' : z ∉ B.erase y := fun h => hz (mem_of_mem_erase h)
  have iy := d_insert G (notMem_erase y B) y
  have iz := d_insert G (notMem_erase y B) z
  rw [insert_erase hy] at iy iz
  simp [SimpleGraph.irrefl] at iy
  simp [hyz] at iz
  have t1 := psi_step G (notMem_erase y B)
  rw [insert_erase hy] at t1
  have t2 := psi_step G hz'
  have t3 := d_insert G hz' z
  simp [SimpleGraph.irrefl] at t3
  have c := Finset.card_erase_add_one hy
  rw [Finset.card_insert_of_notMem hz']
  refine ⟨?_,by omega,by omega⟩
  omega

/-- Manuscript line 144. Such a y cannot meet a free external cubic z with two B-neighbors:
if they met, all old blockers survive and z becomes a new blocker. -/
theorem exchange144 {G : SimpleGraph V} {P Q B : Finset V} (o : Optimal G P Q B)
    {y z : V} (hy : y ∈ B) (hyp : y ∉ P) (hy4 : 4 ≤ d G univ y)
    (hy1 : d G B y = 1) (hyblk : ∀ x ∈ blockers G P B, ¬ G.Adj y x)
    (hzq : z ∈ Q) (hz : z ∉ B) (hz3 : d G univ z = 3) (hz2 : d G B z = 2) :
    ¬ G.Adj y z := by
  classical
  intro hyz
  let Z := insert z (B.erase y)
  obtain ⟨hψ,hsize,dz⟩ := swap_tie hy hz hyz hy1 hz2
  have p : P ⊆ Z := by
    intro v hv
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hyp (h ▸ hv),o.pins hv⟩)
  have q : Z ⊆ Q := insert_subset hzq ((erase_subset y B).trans o.domain)
  have hznew : z ∈ blockers G P Z := mem_blockers.mpr
    ⟨mem_insert_self _ _,fun hzP => hz (o.pins hzP),hz3,by change 0 < d G (insert z (B.erase y)) z; omega⟩
  have hold : blockers G P B ⊆ blockers G P Z := by
    intro x hx
    obtain ⟨hxb,hxp,hx3,hxd⟩ := mem_blockers.mp hx
    have hxy : x ≠ y := by rintro rfl; omega
    have hei := d_insert G (notMem_erase y B) x
    rw [insert_erase hy] at hei
    simp [hyblk x hx] at hei
    exact mem_blockers.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hxy,hxb⟩),hxp,hx3,
      hxd.trans_le (hei.le.trans (d_mono G (subset_insert _ _) x))⟩
  have hzold : z ∉ blockers G P B := fun h => hz (mem_blockers.mp h).1
  have hs := card_le_card (insert_subset hznew hold)
  rw [card_insert_of_notMem hzold] at hs
  have := o.third Z p q hψ hsize
  omega

#print axioms optimal_exists
#print axioms exchange144


omit [Fintype V] [DecidableEq V] in
/-- All degree-2 edges in this lemma are used directly, not inferred from an extremal axiom. -/
private theorem two_of_witnesses (G : SimpleGraph V) {S : Finset V} {x y z : V}
    (hy : y ∈ S) (hz : z ∈ S) (hxy : G.Adj x y) (hxz : G.Adj x z) (hne : y ≠ z) :
    2 ≤ d G S x := by
  classical
  exact Finset.one_lt_card.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩,z,mem_filter.mpr ⟨hz,hxz⟩,hne⟩

/-- A pinned center has two outside neighbors: if w were its only such neighbor, triangle
support would give any additional internal neighbor internal B-degree at least two. -/
theorem center_out {G : SimpleGraph V} {B : Finset V} {w a b : V}
    (hwa : G.Adj w a) (hw : w ∉ B) (_hab : a ≠ b) (ha : a ∈ B) (hb : b ∈ B)
    (hwonly : ∀ x, G.Adj w x → x = a ∨ x = b)
    (hsupp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hd : 3 ≤ d G univ a)
    (hlow : ∀ x ∈ B, x ≠ a → x ≠ b → d G B x ≤ 1) :
    2 ≤ d G Bᶜ a := by
  classical
  by_contra! hnot
  have hwo : w ∈ Bᶜ := mem_compl.mpr hw
  have hout : ∀ {x}, G.Adj a x → x ∉ B → x = w := by
    intro x hax hx
    by_contra h
    have := two_of_witnesses G (mem_compl.mpr hx) hwo hax hwa.symm h
    omega
  have hsub : (univ.filter (G.Adj a)) ⊆ ({w,b} : Finset V) := by
    intro x hx
    have hax := (mem_filter.mp hx).2
    by_cases hxb : x = b
    · simp [hxb]
    by_cases hxB : x ∈ B
    · have hxa : x ≠ a := fun e => hax.ne e.symm
      obtain ⟨z,haz,hxz⟩ := hsupp a x hax
      have hzB : z ∈ B := by
        by_contra h
        have eq := hout haz h
        apply (hwonly x (eq ▸ hxz.symm)).elim hxa hxb
      have hne : a ≠ z := fun e => haz.ne e
      have := two_of_witnesses G ha hzB hax.symm hxz hne
      have := hlow x hxB hxa hxb
      omega
    · simp [hout hax hxB]
  have hbne : w ≠ b := fun e => hw (e ▸ hb)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hbne] at hcard
  change 3 ≤ (univ.filter (G.Adj a)).card at hd
  omega

/-- Actual bound for a graph covered by triangles with exactly one low-degree vertex,
which has precisely the two specified neighbors. Explicitly both the selected set
and its entire complement are removable. This is the starting partition of IV.1,
and yields the conjectured (not the stronger component-plus-one) bound. -/
theorem unique_ear_partition (G : SimpleGraph V) {w a b : V} (hab : a ≠ b)
    (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ x, G.Adj w x → x = a ∨ x = b)
    (hsupp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ x, x ≠ w → 3 ≤ d G univ x) :
    ∃ B : Finset V, a ∈ B ∧ b ∈ B ∧ w ∉ B ∧ Removable G B ∧ Removable G Bᶜ := by
  classical
  let P : Finset V := {a,b}
  let Q : Finset V := univ.erase w
  have hpq : P ⊆ Q := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp [Q,hwa.ne.symm]
    · rcases mem_singleton.mp hx with rfl
      simp [Q,hwb.ne.symm]
  obtain ⟨B,p,q,_,_,hα,hβ⟩ := lex_partition G P Q hpq
  have ha := p (show a ∈ P by simp [P])
  have hb := p (show b ∈ P by simp [P])
  have hw : w ∉ B := fun h => (notMem_erase _ _) (q h)
  have hlow : ∀ x ∈ B, x ≠ a → x ≠ b → d G B x ≤ 1 := by
    intro x hx xa xb
    exact hβ x hx (by simp [P,xa,xb])
  refine ⟨B,ha,hb,hw,?_,?_⟩
  · intro x hx
    by_cases xa : x = a
    · subst x
      exact center_out hwa hw hab ha hb hwonly hsupp (hdeg a hwa.ne.symm) hlow
    by_cases xb : x = b
    · subst x
      exact center_out hwb hw hab.symm hb ha (fun z hz => (hwonly z hz).symm)
        hsupp (hdeg b hwb.ne.symm) (fun z hz hzb hza => hlow z hz hza hzb)
    have h1 := hlow x hx xa xb
    have h3 := hdeg x (fun e => hw (e ▸ hx))
    have he := d_split G B x
    omega
  · intro x hx
    rw [compl_compl]
    by_cases eq : x = w
    · subst x; exact two_of_witnesses G ha hb hwa hwb hab
    exact hα x (by simp [Q,eq]) (mem_compl.mp hx)

theorem unique_ear_bound (G : SimpleGraph V) {w a b : V} (hab : a ≠ b)
    (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ x, G.Adj w x → x = a ∨ x = b)
    (hsupp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ x, x ≠ w → 3 ≤ d G univ x) :
    γ G + (t G + 1) / 2 ≤ Fintype.card V := by
  classical
  obtain ⟨B,_,_,_,hb,hc⟩ := unique_ear_partition G hab hwa hwb hwonly hsupp hdeg
  have b := (rem_iff_le_M G B.card).2 ⟨B,hb,le_rfl⟩
  have c := (rem_iff_le_M G Bᶜ.card).2 ⟨_,hc,le_rfl⟩
  have e : Bᶜ.card + B.card = Fintype.card V := Finset.card_compl_add_card B
  apply (bound_iff G).2
  have h : t G ≤ Fintype.card V := Finset.card_image_le
  omega

#print axioms center_out
#print axioms unique_ear_bound


/-- An exact obstruction certificate for adding x to a maximum removable set B.
The obstructing vertex has exactly two external neighbors, one of them x. -/
theorem critical_neighbor (G : SimpleGraph V) {B : Finset V} {x : V}
    (hrem : Removable G B) (hb : B.card = M G) (hx : x ∉ B)
    (hx2 : 2 ≤ d G Bᶜ x) :
    ∃ y ∈ B, G.Adj y x ∧ d G Bᶜ y = 2 := by
  classical
  by_contra! h
  have h' : Removable G (insert x B) := by
    intro y hy
    rw [compl_insert]
    have e := d_insert G (notMem_erase x Bᶜ) y
    rw [insert_erase (mem_compl.mpr hx)] at e
    rcases mem_insert.mp hy with rfl | hy
    · simp [SimpleGraph.irrefl] at e; omega
    · have h2 := hrem y hy
      by_cases hxy : G.Adj x y
      · have hne := h y hy hxy.symm
        simp [hxy] at e; omega
      · simp [hxy] at e; omega
  have upper := (rem_iff_le_M G _).mpr ⟨insert x B,h',le_rfl⟩
  rw [card_insert_of_notMem hx,hb] at upper
  omega

/-- Under extremality, special points may meet only blockers or pinned tight centers
as the reason they cannot be adjoined. The precise exterior degree of a tight pinned
point is 2; the unique ear is one of those two neighbors. -/
theorem special_cover (G : SimpleGraph V) {P B : Finset V} {x : V}
    (r : Removable G B) (hb : B.card = M G) (hx : x ∉ B)
    (hx2 : 2 ≤ d G Bᶜ x)
    (hfree : ∀ y ∈ B, y ∉ P → d G B y ≤ 1)
    (hhigh : ∀ y ∈ B, y ∉ P → 3 ≤ d G univ y) :
    ∃ y, G.Adj y x ∧ (y ∈ blockers G P B ∨ (y ∈ P ∧ d G Bᶜ y = 2)) := by
  obtain ⟨y,hy,hxy,he⟩ := critical_neighbor G r hb hx hx2
  by_cases hp : y ∈ P
  · exact ⟨y,hxy,Or.inr ⟨hp,he⟩⟩
  have d1 := hfree y hy hp
  have d3 := hhigh y hy hp
  have eq := d_split G B y
  exact ⟨y,hxy,Or.inl (mem_blockers.mpr ⟨hy,hp,by omega,by omega⟩)⟩

/-- The special set and the tight centers, stated on the actual partition, excluding the ear. -/
noncomputable def special (G : SimpleGraph V) (B : Finset V) (w : V) :=
  (Bᶜ.erase w).filter fun x => 2 ≤ d G (Bᶜ.erase w) x
noncomputable def tight (G : SimpleGraph V) (P B : Finset V) :=
  P.filter fun y => d G Bᶜ y = 2

/-- Part IV, inequality (line 148): |X| ≤ 2 j + l. Each blocker has two exterior
neighbors, each tight center has just one other than w. -/
theorem special_card_le (G : SimpleGraph V) {P B : Finset V} {w : V}
    (r : Removable G B) (hb : B.card = M G) (hw : w ∉ B)
    (hpw : ∀ y ∈ P, G.Adj w y)
    (hfree : ∀ y ∈ B, y ∉ P → d G B y ≤ 1)
    (hhigh : ∀ y ∈ B, y ∉ P → 3 ≤ d G univ y) :
    (special G B w).card ≤ 2 * (blockers G P B).card + (tight G P B).card := by
  classical
  let f := fun y : V => (Bᶜ.erase w).filter (G.Adj y)
  let J := blockers G P B
  let L := tight G P B
  have sub : special G B w ⊆ J.biUnion f ∪ L.biUnion f := by
    intro x hx
    obtain ⟨hxA,hx2⟩ := mem_filter.mp hx
    have hx' : x ∉ B := mem_compl.mp (mem_erase.mp hxA).2
    have hd := hx2.trans (d_mono G (erase_subset w Bᶜ) x)
    obtain ⟨y,hy,hy'⟩ := special_cover G r hb hx' hd hfree hhigh
    have hxy : x ∈ f y := mem_filter.mpr ⟨hxA,hy⟩
    rcases hy' with h | ⟨hyP,h2⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨y,h,hxy⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hyP,h2⟩,hxy⟩)
  have jbd : (J.biUnion f).card ≤ J.card * 2 := calc
    _ ≤ ∑ y ∈ J, (f y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ J, 2 := Finset.sum_le_sum (by
      intro y hy
      obtain ⟨hyB,hp,d3,d1⟩ := mem_blockers.mp hy
      have he := d_split G B y
      have hm := d_mono G (erase_subset w Bᶜ) y
      change d G (Bᶜ.erase w) y ≤ 2
      omega)
    _ = _ := by simp
  have lbd : (L.biUnion f).card ≤ L.card := calc
    _ ≤ ∑ y ∈ L, (f y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ L, 1 := Finset.sum_le_sum (by
      intro y hy
      obtain ⟨hyP,he⟩ := mem_filter.mp hy
      have de := d_insert G (notMem_erase w Bᶜ) y
      rw [insert_erase (mem_compl.mpr hw)] at de
      simp [hpw y hyP] at de
      change d G (Bᶜ.erase w) y ≤ 1
      omega)
    _ = _ := by simp
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by
    change _ ≤ 2 * J.card + L.card
    omega))

#print axioms special_card_le

/-- Single moves still apply after imposing the third tie-breaker. -/
theorem optimal_free_bounds {G : SimpleGraph V} {P Q B : Finset V} (o : Optimal G P Q B) :
    (∀ x ∈ Q, x ∉ B → 2 ≤ d G B x) ∧ (∀ x ∈ B, x ∉ P → d G B x ≤ 1) := by
  classical
  obtain ⟨hp',hq,hmin,hmax',_⟩ := o
  constructor
  · intro x hx hnot
    have q := Finset.insert_subset hx hq
    have p := hp'.trans (Finset.subset_insert x B)
    have le := hmin _ p q
    have neq : ψ G (insert x B) ≠ ψ G B := by
      intro eq
      have := hmax' _ p q eq
      rw [Finset.card_insert_of_notMem hnot] at this
      omega
    rw [psi_step G hnot] at le neq
    omega
  · intro x hx hnot
    have q := (Finset.erase_subset x B).trans hq
    have p : P ⊆ B.erase x := fun y hy => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hy), hp' hy⟩
    have hd := hmin _ p q
    have hs := psi_step G (Finset.notMem_erase x B)
    rw [Finset.insert_erase hx] at hs
    have he := d_insert G (Finset.notMem_erase x B) x
    rw [Finset.insert_erase hx] at he
    simp at he
    omega


theorem unique_ear_optimal_partition (G : SimpleGraph V) {w a b : V} (hab : a ≠ b)
    (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ x, G.Adj w x → x = a ∨ x = b)
    (hsupp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ x, x ≠ w → 3 ≤ d G univ x) :
    ∃ B : Finset V, Optimal G {a,b} (univ.erase w) B ∧ Removable G B ∧ Removable G Bᶜ := by
  classical
  let P : Finset V := {a,b}
  let Q : Finset V := univ.erase w
  have hpq : P ⊆ Q := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp [Q,hwa.ne.symm]
    · rcases mem_singleton.mp hx with rfl
      simp [Q,hwb.ne.symm]
  obtain ⟨B,o⟩ := optimal_exists G P Q hpq
  have p := o.pins
  have q := o.domain
  obtain ⟨hα,hβ⟩ := optimal_free_bounds o
  have ha := p (show a ∈ P by simp [P])
  have hb := p (show b ∈ P by simp [P])
  have hw : w ∉ B := fun h => (notMem_erase _ _) (q h)
  have hlow : ∀ x ∈ B, x ≠ a → x ≠ b → d G B x ≤ 1 := by
    intro x hx xa xb
    exact hβ x hx (by simp [P,xa,xb])
  refine ⟨B,o,?_,?_⟩
  · intro x hx
    by_cases xa : x = a
    · subst x
      exact center_out hwa hw hab ha hb hwonly hsupp (hdeg a hwa.ne.symm) hlow
    by_cases xb : x = b
    · subst x
      exact center_out hwb hw hab.symm hb ha (fun z hz => (hwonly z hz).symm)
        hsupp (hdeg b hwb.ne.symm) (fun z hz hzb hza => hlow z hz hza hzb)
    have h1 := hlow x hx xa xb
    have h3 := hdeg x (fun e => hw (e ▸ hx))
    have he := d_split G B x
    omega
  · intro x hx
    rw [compl_compl]
    by_cases eq : x = w
    · subst x; exact two_of_witnesses G ha hb hwa hwb hab
    exact hα x (by simp [Q,eq]) (mem_compl.mp hx)


/-- A concrete strict-bound criterion. No size hypothesis on B: if the neighborhood
cover fails for this two-sided removable partition, there is a removable set larger
than half the graph. -/
theorem slack_of_excess_special (G : SimpleGraph V) {P B : Finset V} {w : V}
    (r : Removable G B) (r' : Removable G Bᶜ) (hw : w ∉ B)
    (hpw : ∀ y ∈ P, G.Adj w y)
    (hfree : ∀ y ∈ B, y ∉ P → d G B y ≤ 1)
    (hhigh : ∀ y ∈ B, y ∉ P → 3 ≤ d G univ y)
    (excess : 2 * (blockers G P B).card + (tight G P B).card < (special G B w).card) :
    Fintype.card V + 1 ≤ 2 * M G := by
  have b := (rem_iff_le_M G B.card).2 ⟨B,r,le_rfl⟩
  have c := (rem_iff_le_M G Bᶜ.card).2 ⟨_,r',le_rfl⟩
  have e := Finset.card_compl_add_card B
  by_contra! hn
  have hBm : B.card = M G := by omega
  exact Nat.not_lt_of_ge (special_card_le G r hBm hw hpw hfree hhigh) excess

/-- Dichotomy for the actual extremizer of the unique-ear graph, not an assumed
abstract partition: either there is strict slack, or the extremizer is balanced,
and every special vertex is bounded by the actual blockers and tight centers. -/
theorem unique_ear_extremal_or_slack (G : SimpleGraph V) {w a b : V} (hab : a ≠ b)
    (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ x, G.Adj w x → x = a ∨ x = b)
    (hsupp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ x, x ≠ w → 3 ≤ d G univ x) :
    Fintype.card V + 1 ≤ 2 * M G ∨
    ∃ B : Finset V, Optimal G {a,b} (univ.erase w) B ∧ Removable G B ∧ Removable G Bᶜ ∧
      B.card = M G ∧ Bᶜ.card = M G ∧
      (special G B w).card ≤ 2 * (blockers G {a,b} B).card + (tight G {a,b} B).card := by
  classical
  by_cases hn : Fintype.card V + 1 ≤ 2 * M G
  · exact Or.inl hn
  right
  obtain ⟨B,o,r,r'⟩ := unique_ear_optimal_partition G hab hwa hwb hwonly hsupp hdeg
  have bl := (rem_iff_le_M G B.card).2 ⟨B,r,le_rfl⟩
  have cl := (rem_iff_le_M G Bᶜ.card).2 ⟨_,r',le_rfl⟩
  have e := Finset.card_compl_add_card B
  have bm : B.card = M G := by omega
  have cm : Bᶜ.card = M G := by omega
  have hw : w ∉ B := fun h => (notMem_erase _ _) (o.domain h)
  have hpw : ∀ y ∈ ({a,b} : Finset V), G.Adj w y := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption
  exact ⟨B,o,r,r',bm,cm,special_card_le G r bm hw hpw (optimal_free_bounds o).2
    (fun y hy _ => hdeg y (fun e => hw (e ▸ hy)))⟩

#print axioms unique_ear_extremal_or_slack
#print axioms slack_of_excess_special

omit [Fintype V] in
/-- If at most two vertices have two internal neighbors, leaf peeling bounds all
induced edges. This numerical form needs no imported forest theorem. -/
theorem twiceEdges_le_of_few_high (G : SimpleGraph V) (S : Finset V)
    (hf : (S.filter (fun x => 2 ≤ d G S x)).card ≤ 2) :
    twiceEdges G S ≤ 2 * (S.card - 1) := by
  classical
  induction S using Finset.strongInductionOn with | _ S ih =>
  by_cases hne : S.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp [twiceEdges]
  have leaf : ∃ x ∈ S, d G S x ≤ 1 := by
    by_contra! h
    have eq : S.filter (fun x => 2 ≤ d G S x) = S :=
      filter_eq_self.mpr (fun x hx => h x hx)
    rw [eq] at hf
    obtain ⟨x,hx⟩ := hne
    have sub : S.filter (G.Adj x) ⊆ S.erase x := by
      intro z hz
      exact mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm,(mem_filter.mp hz).1⟩
    have le := card_le_card sub
    have gt := h x hx
    change 1 < (S.filter (G.Adj x)).card at gt
    have ec := card_erase_add_one hx
    omega
  obtain ⟨x,hx,h1⟩ := leaf
  have sub : (S.erase x).filter (fun y => 2 ≤ d G (S.erase x) y) ⊆
      S.filter (fun y => 2 ≤ d G S y) := by
    intro y hy
    obtain ⟨hy,hd⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_of_mem_erase hy,hd.trans (d_mono G (erase_subset _ _) _)⟩
  have prev := ih (S.erase x) (erase_ssubset hx) ((card_le_card sub).trans hf)
  have step := twiceEdges_insert G (notMem_erase x S)
  rw [insert_erase hx] at step
  have dex := d_mono G (erase_subset x S) x
  have ec := card_erase_add_one hx
  by_cases he : S.erase x = ∅
  · rw [he] at step
    have te : twiceEdges G ∅ = 0 := by simp [twiceEdges]
    have de : d G ∅ x = 0 := by simp [d]
    rw [te,de] at step
    omega
  · have ep := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    omega

/-- In the j=0 branch the graph on A has at most |A|-1 edges, in twice-edge
normalization. Derived from the actual partition and extremal obstruction. -/
theorem jzero_edges_A {G : SimpleGraph V} {B : Finset V} {w a b : V}
    (o : Optimal G {a,b} (univ.erase w) B)
    (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hdeg : ∀ x, x ≠ w → 3 ≤ d G univ x)
    (r : Removable G B) (bmax : B.card = M G) (hj : blockers G {a,b} B = ∅) :
    twiceEdges G (Bᶜ.erase w) ≤ 2 * ((Bᶜ.erase w).card - 1) := by
  classical
  have hw : w ∉ B := fun h => (notMem_erase _ _) (o.domain h)
  have hpw : ∀ y ∈ ({a,b} : Finset V), G.Adj w y := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption
  have hX := special_card_le G r bmax hw hpw (optimal_free_bounds o).2
    (fun y hy _ => hdeg y (fun e => hw (e ▸ hy)))
  rw [hj] at hX
  have lbd : (tight G {a,b} B).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans (card_le_two)
  apply twiceEdges_le_of_few_high
  change (special G B w).card ≤ 2
  simpa using hX.trans (by simpa using lbd)

#print axioms jzero_edges_A
end Audit017.Unique
