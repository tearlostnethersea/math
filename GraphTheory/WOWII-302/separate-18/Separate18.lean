import Wall.Results

/- Separate 18-vertex example, with a leaf at a.
   The structural lemmas below adapt the proof in Wall.C302 and Wall.Results.
   Only the general definitions and lemmas are used from those modules. -/
namespace Separate18
open Wall SimpleGraph Finset
open Wall.C302 (evens LocalSet Peak frequency localAlpha multiplicity maximum_peak)
open scoped Classical
abbrev V := Fin 18
-- a = 0, b = 1..3, c = 4..6, x = 7, u = 8..10, y = 11..13, z = 14..16, leaf = 17.
def link (i j : ℕ) : Bool :=
  (i < j && j ≤ 6) ||
  ((i == 0 || i == 7) && 8 ≤ j && j ≤ 10) ||
  (8 ≤ i && i ≤ 13 && j == i+3) ||
  (1 ≤ i && i ≤ 6 && j == i+10) ||
  (i == 0 && j == 17)

def edge (i j : V) : Bool := link i.val j.val || link j.val i.val

def G : SimpleGraph V where
  Adj u v := edge u v = true
  symm := ⟨fun u v h => by simpa only [edge, Bool.or_comm] using h⟩
  loopless := ⟨by change ∀ v : V, ¬edge v v = true; decide⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (edge u v = true))

def level (v : V) : ℕ :=
  if v = 7 then 0 else if 8 ≤ v.val ∧ v.val ≤ 10 then 1
  else if v = 0 ∨ (11 ≤ v.val ∧ v.val ≤ 13) then 2 else 3

def predV (v : V) : V :=
  if v = 0 then 8 else if v.val ≤ 6 ∨ v = 17 then 0 else if v.val ≤ 10 then 7 else v-3

set_option maxHeartbeats 2000000

theorem steps : ∀ v : V, v ≠ 7 → G.Adj (predV v) v ∧ level (predV v)+1 = level v := by
  decide +kernel

theorem hasWalk (v : V) : ∃ p : G.Walk 7 v, p.length = level v := by
  by_cases h : v = 7
  · subst v; exact ⟨.nil, rfl⟩
  have e := steps v h
  obtain ⟨w, hw⟩ := hasWalk (predV v)
  exact ⟨w.concat e.1, by rw [Walk.length_concat, hw, e.2]⟩
termination_by level v
decreasing_by omega

theorem conn : G.Connected := by
  constructor
  intro u v
  exact (show G.Reachable 7 u from ⟨(hasWalk u).choose⟩).symm.trans ⟨(hasWalk v).choose⟩

theorem lipschitz : ∀ i j : V, G.Adj i j → level j ≤ level i + 1 := by decide +kernel

theorem low {u v : V} (p : G.Walk u v) : level v ≤ level u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := lipschitz _ _ h
    rw [Walk.length_cons]
    omega

theorem distances (v : V) : G.dist 7 v = level v := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist 7 v
  obtain ⟨q,hq⟩ := hasWalk v
  have := low p
  have h : level 7 = 0 := rfl
  have ha := G.dist_le q
  omega

theorem even_count : evens G 7 = 5 := by
  unfold evens
  simp_rw [distances]
  decide +kernel

def core : Finset V := {0,1,2,3,4,5,6}

theorem core_local : LocalSet G 7 core := by
  unfold LocalSet
  decide +kernel

theorem small : ∀ u : V, u ∉ core →
    (univ.filter fun w => u = w ∨ G.Adj u w).card < core.card := by decide +kernel

theorem unique : ∀ v : V, (∀ w ∈ core, w ≠ v ∧ ¬G.Adj v w) → v = 7 := by decide +kernel

theorem freq : frequency G ≤ 1 := by
  have hp : ∀ v, Peak G v → v = 7 := by
    rintro v ⟨S,hs,hm⟩
    have h := hm 7 core core_local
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

def marker (i : Fin 7) : V := ⟨11+i.val, by omega⟩

theorem disjointN : ∀ i j : Fin 7, ∀ v, G.Adj (marker i) v → G.Adj (marker j) v → i = j := by
  decide +kernel

theorem lower {D : Finset V} (h : Total G D) : 7 ≤ D.card := by
  choose f hf ha using fun i => h (marker i)
  let g : Fin 7 → D := fun i => ⟨f i, hf i⟩
  have hi : Function.Injective g := by
    intro i j he
    have e : f i = f j := congrArg Subtype.val he
    exact disjointN i j (f j) (e ▸ ha i) (ha j)
  simpa using Fintype.card_le_of_injective g hi

lemma mult_one : multiplicity G = 1 := by
  have sub : (univ.filter fun v => localAlpha G v = univ.sup (localAlpha G)) ⊆
      univ.filter (Peak G) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,maximum_peak G v (mem_filter.mp hv).2⟩
  obtain ⟨v,hv,e⟩ := exists_mem_eq_sup univ univ_nonempty (localAlpha G)
  exact le_antisymm ((card_le_card sub).trans freq)
    (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e.symm⟩⟩)

lemma exact_total : gammaT G = 7 := by
  obtain ⟨D,td,e⟩ := attained conn
  have lo := lower td
  let B : Finset V := {11,12,13,8,2,3,0}
  have tb : Total G B := by unfold Total B; decide +kernel
  have hb : B.card = 7 := by decide
  exact le_antisymm (Nat.sInf_le (s := {k | ∃ d, Total G d ∧ d.card = k}) ⟨B,tb,hb⟩)
    (e ▸ lo)

-- Distance zero and the vertices at distance two already give five for every root.
def nearby (v : V) : Finset V :=
  univ.filter fun w => w = v ∨ (¬G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w)

set_option maxHeartbeats 5000000 in
lemma nearby_lower : ∀ v, 5 ≤ (nearby v).card := by decide +kernel

lemma exact_even : univ.inf' univ_nonempty (evens G) = 5 := by
  apply le_antisymm
  · exact (inf'_le (evens G) (mem_univ 7)).trans even_count.le
  apply Finset.le_inf'
  intro v _
  refine (nearby_lower v).trans (card_le_card ?_)
  intro w hw
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp hw).2 with e | ⟨na,u,hu,hw'⟩
  · subst w; simp
  · have le := conn.dist_triangle (u := v) (v := u) (w := w)
    rw [dist_eq_one_iff_adj.mpr hu, dist_eq_one_iff_adj.mpr hw'] at le
    have ne : G.dist v w ≠ 1 := fun e => na (dist_eq_one_iff_adj.mp e)
    omega

theorem maximumSeven : univ.sup (localAlpha G) = 7 := by
  have h7 : core.card = 7 := by decide
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    unfold localAlpha
    apply Finset.sup_le
    intro S hS
    have h := (mem_filter.mp hS).2
    by_cases hs : S ⊆ core
    · exact (card_le_card hs).trans h7.le
    obtain ⟨u,hu,hout⟩ := Finset.not_subset.mp hs
    have inc : S ⊆ univ.filter (fun w => u = w ∨ G.Adj u w) := by
      intro w hw
      exact mem_filter.mpr ⟨mem_univ _, or_iff_not_imp_left.mpr (h.2 u hu w hw)⟩
    exact (card_le_card inc).trans ((small u hout).le.trans h7.le)
  · have hm : core ∈ univ.powerset.filter (LocalSet G 7) :=
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),core_local⟩
    exact h7.ge.trans ((le_sup (f := card) hm).trans
      (le_sup (f := localAlpha G) (mem_univ 7)))

theorem edgeCount : G.edgeFinset.card = 40 := by
  have h : ∑ v, G.degree v = 80 := by
    simp only [degree, neighborFinset_eq_filter]
    decide +kernel
  rw [G.sum_degrees_eq_twice_card_edges] at h
  omega

theorem witness : G.Connected ∧ Fintype.card V = 18 ∧ G.edgeFinset.card = 40 ∧ gammaT G = 7 ∧
    univ.inf' univ_nonempty (evens G) = 5 ∧ univ.sup (localAlpha G) = 7 ∧
    multiplicity G = 1 :=
  ⟨conn, by decide, edgeCount, exact_total, exact_even, maximumSeven, mult_one⟩


theorem failure : univ.inf' univ_nonempty (evens G) + multiplicity G < gammaT G := by
  rw [exact_even, mult_one, exact_total]
  decide

#check witness
#check failure
#print axioms witness
#print axioms failure
end Separate18
