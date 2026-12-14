module
public import Wall.Marks
@[expose] public section

namespace Wall.C242.Spine
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {r : V} (P : Spine G r)
variable {D : Finset V}
abbrev Slot (D : Finset V) := D × Bool

-- true pays for a parent, false for a child on the spine.
def Basic (i : ℕ) (t : Slot D) :=
  i ≤ P.d ∧ ((t.2 = true ∧ Down G r (P.p i) t.1) ∨
            (t.2 = false ∧ Down G r t.1 (P.p i)))

def Extra (j : ℕ) (t : Slot D) :=
  j ≤ P.d ∧ t.2 = true ∧ ∃ u, ¬P.On u ∧ Down G r (P.p j) u ∧ Down G r u t.1

lemma basic_exists (T : G.IsTree) (td : Total G D) (i : Fin (P.d+1)) :
    ∃ t : Slot D, P.Basic i t := by
  obtain ⟨w,hw,a⟩ := td (P.p i)
  rcases splitEdge T r a with b|b
  · exact ⟨(⟨w,hw⟩, true),Nat.le_of_lt_succ i.isLt,.inl ⟨rfl,b⟩⟩
  · exact ⟨(⟨w,hw⟩, false),Nat.le_of_lt_succ i.isLt,.inr ⟨rfl,b⟩⟩

lemma basic_unique {i j : ℕ} {t : Slot D} (a : P.Basic i t) (b : P.Basic j t) : i = j := by
  have hi := P.dep a.1
  have hj := P.dep b.1
  rcases a.2 with ⟨u,_,ha⟩|⟨u,_,ha⟩ <;> rcases b.2 with ⟨v,_,hb⟩|⟨v,_,hb⟩ <;>
    first | omega | simp_all

lemma extra_unique (T : G.IsTree) {i j : ℕ} {t : Slot D}
    (a : P.Extra i t) (b : P.Extra j t) : i = j := by
  obtain ⟨hi,_,u,_,e,f⟩ := a
  obtain ⟨hj,_,v,_,g,h⟩ := b
  have := upUnique T f h
  subst v
  exact (P.dep hi).symm.trans ((congrArg (G.dist r) (upUnique T e g)).trans (P.dep hj))

lemma extra_free (T : G.IsTree) {i j : ℕ} {t : Slot D}
    (a : P.Extra i t) (b : P.Basic j t) : False := by
  obtain ⟨_,e,u,no,_,f⟩ := a
  rcases b.2 with ⟨_,g⟩|⟨v,_⟩
  · exact no ⟨_,b.1,upUnique T g f⟩
  · simp_all

variable [Fintype V] [DecidableRel G.Adj]
lemma wing (T : G.IsTree) (td : Total G D) {j : ℕ} (lo : 0 < j) (hi : j < P.d)
    (ns : ¬Two G (P.p j)) (absent : P.p j ∉ D) : ∃ t : Slot D, P.Extra j t := by
  have prev := P.step (show j-1 < P.d by omega)
  rw [show j-1+1=j by omega] at prev
  have next := P.step hi
  have ne : P.p (j-1) ≠ P.p (j+1) := by
    intro eq
    have a := P.dep (show j-1 ≤ P.d by omega)
    rw [eq, P.dep hi] at a
    omega
  obtain ⟨u,a,b,c⟩ := third ns prev.1.symm next.1 ne
  have child := (splitEdge T r a).resolve_right (fun h => b (upUnique T h prev))
  have out : ¬P.On u := by
    rintro ⟨k,hk,eq⟩
    have dep := P.dep hk
    rw [eq,child.2,P.dep hi.le] at dep
    subst k
    exact c eq.symm
  obtain ⟨v,hv,av⟩ := td u
  have lower := (splitEdge T r av).resolve_right (fun h => absent ((upUnique T h child) ▸ hv))
  exact ⟨(⟨v,hv⟩,true),hi.le,rfl,u,out,child,lower⟩

def Bonus (i : ℕ) (t : Slot D) :=
  P.Basic (i-2) t ∨ ∃ j, j < i ∧ i ≤ j+3 ∧ P.Extra j t

lemma bonus_exists (T : G.IsTree) (td : Total G D) {C : Comp G} {i : ℕ} (fi : P.First C i)
    (hi : 4 ≤ i) (f : Fin (P.d+1) → Slot D) (hf : ∀ j : Fin (P.d+1), P.Basic j (f j)) :
    ∃ t : Slot D, P.Bonus i t ∧ ∀ j, f j ≠ t := by
  have lim := fi.1.1
  have fallback : ∀ j, j < i → i ≤ j+3 → P.p j ∉ D →
      ∃ t : Slot D, P.Bonus i t ∧ ∀ j, f j ≠ t := by
    intro j hj hb h
    obtain ⟨t,ht⟩ := P.wing T td (by omega) (by omega) (fi.2 j hj hb) h
    refine ⟨t,.inr ⟨j,hj,hb,ht⟩,?_⟩
    rintro k rfl
    exact P.extra_free T ht (hf k)
  by_cases left : P.p (i-3) ∈ D
  · by_cases right : P.p (i-1) ∈ D
    · let l : Slot D := (⟨_,left⟩,false)
      let u : Slot D := (⟨_,right⟩,true)
      have al := P.step (show i-3 < P.d by omega)
      have au := P.step (show i-2 < P.d by omega)
      rw [show i-3+1=i-2 by omega] at al
      rw [show i-2+1=i-1 by omega] at au
      have hl : P.Basic (i-2) l := ⟨by omega,.inr ⟨rfl, al⟩⟩
      have hu : P.Basic (i-2) u := ⟨by omega,.inl ⟨rfl, au⟩⟩
      by_cases free : ∀ j, f j ≠ l
      · exact ⟨l,.inl hl,free⟩
      push Not at free
      obtain ⟨j,hj⟩ := free
      refine ⟨u,.inl hu,?_⟩
      intro k hk
      have e : j = k := Fin.ext ((P.basic_unique (hf j) (hj.symm ▸ hl : P.Basic (i-2) (f j))).trans
        (P.basic_unique (hf k) (hk.symm ▸ hu : P.Basic (i-2) (f k))).symm)
      subst k
      exact Bool.false_ne_true (congrArg Prod.snd (hj.symm.trans hk))
    · exact fallback (i-1) (by omega) (by omega) right
  · exact fallback (i-3) (by omega) (by omega) left

end Wall.C242.Spine
