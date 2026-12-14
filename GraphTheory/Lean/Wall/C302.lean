module
public import Wall.Common
@[expose] public section

namespace Wall.C302
open SimpleGraph Finset
open scoped Classical

-- An independent set in the open neighborhood in the complement.
def LocalSet {V : Type} (G : SimpleGraph V) (v : V) (S : Finset V) : Prop :=
  (∀ w ∈ S, w ≠ v ∧ ¬G.Adj v w) ∧
  (∀ w ∈ S, ∀ u ∈ S, w ≠ u → G.Adj w u)

-- v attains the global maximum of the local independence numbers.
def Peak {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ S, LocalSet G v S ∧ ∀ u T, LocalSet G u T → T.card ≤ S.card

noncomputable def frequency {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ.filter (Peak G)).card

noncomputable def evens {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (univ.filter fun w => G.dist v w % 2 = 0).card

-- Requiring the bound for every root is equivalent to using the minimum.
def Claim : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  G.Connected → 2 < Fintype.card V → ∀ v, ∃ D, Total G D ∧ D.card ≤ evens G v + frequency G

abbrev V := Fin 22
-- a = 0, b = 1..4, c = 5..8, x = 9, u = 10..13, y = 14..17, z = 18..21.
def link (i j : ℕ) : Bool :=
  (i < j && j ≤ 8) ||
  ((i == 0 || i == 9) && 10 ≤ j && j ≤ 13) ||
  (10 ≤ i && i ≤ 17 && j == i+4) ||
  (1 ≤ i && i ≤ 8 && j == i+13)

def edge (i j : V) : Bool := link i.val j.val || link j.val i.val

def G : SimpleGraph V where
  Adj u v := edge u v = true
  symm := ⟨fun u v h => by simpa only [edge, Bool.or_comm] using h⟩
  loopless := ⟨by change ∀ v : V, ¬edge v v = true; decide⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (edge u v = true))

def level (v : V) : ℕ :=
  if v = 9 then 0 else if 10 ≤ v.val ∧ v.val ≤ 13 then 1
  else if v = 0 ∨ (14 ≤ v.val ∧ v.val ≤ 17) then 2 else 3

def predV (v : V) : V :=
  if v = 0 then 10 else if v.val ≤ 8 then 0 else if v.val ≤ 13 then 9 else v-4

set_option maxHeartbeats 2000000

theorem steps : ∀ v : V, v ≠ 9 → G.Adj (predV v) v ∧ level (predV v)+1 = level v := by
  decide +kernel

theorem hasWalk (v : V) : ∃ p : G.Walk 9 v, p.length = level v := by
  by_cases h : v = 9
  · subst v; exact ⟨.nil, rfl⟩
  have e := steps v h
  obtain ⟨w, hw⟩ := hasWalk (predV v)
  exact ⟨w.concat e.1, by rw [Walk.length_concat, hw, e.2]⟩
termination_by level v
decreasing_by omega

theorem conn : G.Connected := by
  constructor
  intro u v
  exact (show G.Reachable 9 u from ⟨(hasWalk u).choose⟩).symm.trans ⟨(hasWalk v).choose⟩

theorem lipschitz : ∀ i j : V, G.Adj i j → level j ≤ level i + 1 := by decide +kernel

theorem low {u v : V} (p : G.Walk u v) : level v ≤ level u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := lipschitz _ _ h
    rw [Walk.length_cons]
    omega

theorem distances (v : V) : G.dist 9 v = level v := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist 9 v
  obtain ⟨q,hq⟩ := hasWalk v
  have := low p
  have h : level 9 = 0 := rfl
  have ha := G.dist_le q
  omega

theorem even_count : evens G 9 = 6 := by
  unfold evens
  simp_rw [distances]
  decide +kernel

def core : Finset V := {0,1,2,3,4,5,6,7,8}

theorem core_local : LocalSet G 9 core := by
  unfold LocalSet
  decide +kernel

theorem small : ∀ u : V, u ∉ core →
    (univ.filter fun w => u = w ∨ G.Adj u w).card < core.card := by decide +kernel

theorem unique : ∀ v : V, (∀ w ∈ core, w ≠ v ∧ ¬G.Adj v w) → v = 9 := by decide +kernel

theorem freq : frequency G ≤ 1 := by
  have hp : ∀ v, Peak G v → v = 9 := by
    rintro v ⟨S,hs,hm⟩
    have h := hm 9 core core_local
    have sub : S ⊆ core := by
      intro u hu
      by_contra hn
      have upper := small u hn
      have inc : S ⊆ univ.filter (fun w => u = w ∨ G.Adj u w) := by
        intro w hw
        exact mem_filter.mpr ⟨mem_univ _, or_iff_not_imp_left.mpr (hs.2 u hu w hw)⟩
      exact (not_lt_of_ge (h.trans (card_le_card inc))) upper
    have eq := eq_of_subset_of_card_le sub h
    subst S
    exact unique v hs.1
  unfold frequency
  apply card_le_one.mpr
  intro a ha b hb
  exact (hp a (mem_filter.mp ha).2).trans (hp b (mem_filter.mp hb).2).symm

def marker (i : Fin 8) : V := ⟨14+i.val, by omega⟩

theorem disjointN : ∀ i j : Fin 8, ∀ v, G.Adj (marker i) v → G.Adj (marker j) v → i = j := by
  decide +kernel

theorem lower {D : Finset V} (h : Total G D) : 8 ≤ D.card := by
  choose f hf ha using fun i => h (marker i)
  let g : Fin 8 → D := fun i => ⟨f i, hf i⟩
  have hi : Function.Injective g := by
    intro i j he
    have e : f i = f j := congrArg Subtype.val he
    exact disjointN i j (f j) (e ▸ ha i) (ha j)
  simpa using Fintype.card_le_of_injective g hi

theorem refutation : ¬Claim := by
  intro H
  obtain ⟨D,hd,hu⟩ := H V G conn (by decide) 9
  have := lower hd
  have := freq
  rw [even_count] at hu
  omega
#print axioms refutation
end Wall.C302
