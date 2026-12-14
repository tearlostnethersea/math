module
public import Wall.Slots
@[expose] public section
namespace Wall.C242
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {r : V} [Fintype V] [DecidableRel G.Adj]
namespace Spine
variable (P : Spine G r) {D : Finset V}

-- At most one initial component may take none. All others use a remaining slot.
def ClaimSlot (C : Comp G) (t : Option (Slot D)) : Prop :=
  match t with
  | none => ∃ i, P.First C i ∧ i < 4
  | some w => (w.2 = false ∧ P.Off C w.1) ∨ ∃ i, P.First C i ∧ P.Bonus i w

lemma off_basic (T : G.IsTree) {C : Comp G} {i : ℕ} {t : Slot D}
    (e : t.2 = false) (o : P.Off C t.1) (a : P.Basic i t) : False := by
  rcases a.2 with ⟨b,_⟩|⟨_,h⟩
  · simp_all
  · exact o.1 (P.parentOn T h ⟨_,a.1,rfl⟩)

lemma off_bonus (T : G.IsTree) {C : Comp G} {i : ℕ} {t : Slot D}
    (e : t.2 = false) (o : P.Off C t.1) (a : P.Bonus i t) : False := by
  rcases a with b|⟨_,_,_,b⟩
  · exact P.off_basic T e o b
  · exact Bool.false_ne_true (e.symm.trans b.2.1)

lemma claim_unique (T : G.IsTree) {A B : Comp G} {t : Option (Slot D)}
    (a : P.ClaimSlot A t) (b : P.ClaimSlot B t) : A = B := by
  cases t with
  | none =>
    obtain ⟨i,hi,li⟩ := a
    obtain ⟨j,hj,lj⟩ := b
    exact P.separated hi hj (by omega) (by omega)
  | some w =>
    rcases a with ⟨e,o⟩ | ⟨i,hi,bi⟩ <;> rcases b with ⟨f,u⟩ | ⟨j,hj,bj⟩
    · exact P.off_unique T o u
    · exact (P.off_bonus T e o bj).elim
    · exact (P.off_bonus T f u bi).elim
    · rcases bi with x|⟨k,hk,lk,x⟩ <;> rcases bj with y|⟨l,hl,ll,y⟩
      · have := P.basic_unique x y
        exact P.separated hi hj (by omega) (by omega)
      · exact (P.extra_free T y x).elim
      · exact (P.extra_free T x y).elim
      · have := P.extra_unique T x y
        exact P.separated hi hj (by omega) (by omega)

lemma claim_exists (T : G.IsTree) (td : Total G D) (f : Fin (P.d+1) → Slot D)
    (hf : ∀ j : Fin (P.d+1), P.Basic j (f j)) (C : Comp G) :
    ∃ t, P.ClaimSlot C t ∧ ∀ j, some (f j) ≠ t := by
  by_cases h : ∃ i, P.Mark C i
  · obtain ⟨i,hi⟩ := P.first_of_mark h
    by_cases lt : i < 4
    · exact ⟨none,⟨i,hi,lt⟩,by simp⟩
    obtain ⟨w,b,free⟩ := P.bonus_exists T td hi (by omega) f hf
    exact ⟨some w, .inr ⟨i,hi,b⟩, fun j e => free j (Option.some.inj e)⟩
  · obtain ⟨w,hw,o⟩ := P.off_exists T td h
    let t : Slot D := (⟨w,hw⟩,false)
    refine ⟨some t,.inl ⟨rfl,o⟩,?_⟩
    intro j e
    exact P.off_basic T (t := t) rfl o ((Option.some.inj e) ▸ hf j : P.Basic j t)

theorem count (T : G.IsTree) (td : Total G D) :
    P.d + Nat.card (Comp G) ≤ 2 * D.card := by
  choose f hf using P.basic_exists T td
  choose g hg unused using P.claim_exists T td f hf
  let alloc : Fin (P.d+1) ⊕ Comp G → Option (Slot D) :=
    Sum.elim (fun i => some (f i)) g
  have inj : Function.Injective alloc := by
    rintro (i|a) (j|b) e
    · have eq : f i = f j := Option.some.inj e
      have h := hf i
      rw [eq] at h
      exact congrArg Sum.inl (Fin.ext (P.basic_unique h (hf j)))
    · exact (unused b i e).elim
    · exact (unused a j e.symm).elim
    · change g a = g b at e
      have ha := hg a
      rw [e] at ha
      exact congrArg Sum.inr (P.claim_unique T ha (hg b))
  have h := Nat.card_le_card_of_injective alloc inj
  rw [Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card (α := Option (Slot D))] at h
  simp only [Slot, Fintype.card_option, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_bool] at h
  omega

end Spine

-- Strong diameter version. D need not be a minimum total dominating set.
theorem diameter (T : G.IsTree) {D : Finset V} (td : Total G D) :
    G.diam + Nat.card (Comp G) ≤ 2 * D.card := by
  let _ := T.connected.nonempty
  obtain ⟨r,v,h⟩ := exists_dist_eq_diam (G := G)
  obtain ⟨P,he⟩ := spine T r v
  rw [← h,← he]
  exact P.count T td

-- The original inequality with denominators cleared; all counts are natural numbers.
theorem original (T : G.IsTree) {D : Finset V} (td : Total G D) :
    (∑ v : V, (G.eccent v).toNat) + Fintype.card V * Nat.card (Comp G) ≤
      Fintype.card V * (2 * D.card) := by
  let _ := T.connected.nonempty
  have h : ∀ v : V, (G.eccent v).toNat ≤ G.diam := by
    intro v
    obtain ⟨w,e⟩ := exists_edist_eq_eccent_of_finite (G := G) v
    rw [← e, ← (T.connected v w).coe_dist_eq_edist, ENat.toNat_natCast]
    exact dist_le_diam (connected_iff_ediam_ne_top.mp T.connected)
  have sum : (∑ v : V, (G.eccent v).toNat) ≤ Fintype.card V * G.diam := by
    simpa using (Finset.sum_le_sum (s := univ) (fun v _ => h v))
  have bound := Nat.mul_le_mul_left (Fintype.card V) (diameter T td)
  rw [Nat.mul_add] at bound
  exact (Nat.add_le_add_right sum _).trans bound

#print axioms diameter
#print axioms original
end Wall.C242
