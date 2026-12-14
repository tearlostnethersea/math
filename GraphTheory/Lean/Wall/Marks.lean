module
public import Wall.Spine
@[expose] public section
namespace Wall.C242.Spine
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {r : V} (P : Spine G r)
variable [Fintype V] [DecidableRel G.Adj]

def Mark (C : Comp G) (i : ℕ) := i ≤ P.d ∧
  ∃ h : Two G (P.p i), lab _ (two_mem h) = C

def First (C : Comp G) (i : ℕ) := P.Mark C i ∧
  ∀ j, j < i → i ≤ j + 3 → ¬Two G (P.p j)

lemma close {i j : ℕ} (hi : i ≤ P.d) (hj : j < i) (hb : i ≤ j+3)
    (a : Two G (P.p j)) (b : Two G (P.p i)) :
    lab _ (two_mem a) = lab _ (two_mem b) := by
  have e := (P.step (show j < P.d by omega)).1
  have m := nbr_mem a e
  by_cases h : i = j+1
  · subst i; exact same e
  have f := (P.step (show j+1 < P.d by omega)).1
  by_cases h' : i = j+2
  · subst i; exact (same (hy := m) e).trans (same f)
  have g := (P.step (show j+2 < P.d by omega)).1
  have hi' : i = j+3 := by omega
  subst i
  have n := nbr_mem b g.symm
  exact (same (hy := m) e).trans ((same (hy := n) f).trans (same g))

lemma first_of_mark {C : Comp G} (h : ∃ i, P.Mark C i) : ∃ i, P.First C i := by
  have hm := Nat.find_spec h
  refine ⟨_,hm,?_⟩
  intro j hj hb ha
  obtain ⟨hi, b, e⟩ := hm
  have he := P.close hi hj hb ha b
  exact (Nat.not_le_of_lt hj) (Nat.find_min' h ⟨by omega,ha,he.trans e⟩)

lemma separated {A B : Comp G} {i j : ℕ} (a : P.First A i) (b : P.First B j)
    (h : i ≤ j+3) (k : j ≤ i+3) : A = B := by
  obtain ⟨ha,ea⟩ := a.1.2
  obtain ⟨hb,eb⟩ := b.1.2
  rcases lt_trichotomy i j with l | l | l
  · exact (b.2 i l k ha).elim
  · subst j; exact ea.symm.trans eb
  · exact (a.2 j l h hb).elim

-- A degree-two vertex off the spine claims itself or a grandchild.
def Off (C : Comp G) (w : V) : Prop :=
  ¬P.On w ∧ ∃ s, ∃ hs : Two G s, lab _ (two_mem hs) = C ∧
    (s = w ∨ ∃ t, Down G r s t ∧ Down G r t w)

lemma off_exists (T : G.IsTree) {D : Finset V} (td : Total G D) {C : Comp G}
    (h : ¬∃ i, P.Mark C i) : ∃ w ∈ D, P.Off C w := by
  obtain ⟨s,hs,e⟩ := rep C
  have out : ¬P.On s := by
    rintro ⟨i,hi,e'⟩
    subst s
    exact h ⟨i,hi,hs,e⟩
  obtain ⟨a,b,ne,ha,hb⟩ := two_adj hs
  have child : ∃ t, Down G r s t := by
    rcases splitEdge T r ha with u|u
    · exact ⟨_,u⟩
    rcases splitEdge T r hb with v|v
    · exact ⟨_,v⟩
    exact (ne (upUnique T u v)).elim
  obtain ⟨t,ht⟩ := child
  obtain ⟨w,hw,ha'⟩ := td t
  rcases splitEdge T r ha' with u|u
  · exact ⟨w,hw,P.offDown T u (P.offDown T ht out),s,hs,e,.inr ⟨_,ht,u⟩⟩
  · have eq := upUnique T ht u
    subst w
    exact ⟨s,hw,out,s,hs,e,.inl rfl⟩

lemma off_unique (T : G.IsTree) {A B : Comp G} {w : V}
    (a : P.Off A w) (b : P.Off B w) : A = B := by
  obtain ⟨_,s,hs,rfl,hsw⟩ := a
  obtain ⟨_,t,ht,rfl,htw⟩ := b
  rcases hsw with rfl | ⟨u,hu,wu⟩ <;> rcases htw with e | ⟨v,hv,wv⟩
  · subst t; rfl
  · exact ((same (hy := nbr_mem ht hv.1) hv.1).trans (same wv.1)).symm
  · subst t; exact (same (hy := nbr_mem hs hu.1) hu.1).trans (same wu.1)
  · have := upUnique T wu wv
    subst v
    have := upUnique T hu hv
    subst t; rfl

end Wall.C242.Spine
