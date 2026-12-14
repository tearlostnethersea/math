module
public import Wall.Common
@[expose] public section
namespace Wall.C242
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {r x y z : V}

def Down (G : SimpleGraph V) (r x y : V) := G.Adj x y ∧ G.dist r y = G.dist r x + 1

lemma depth (w : G.Walk r x) (h : w.length = G.dist r x) {i : ℕ} (hi : i ≤ w.length) :
    G.dist r (w.getVert i) = i := by
  rw [← length_eq_dist_of_subwalk h (w.isSubwalk_take i), Walk.take_length, inf_eq_left.mpr hi]

lemma extend (T : G.IsTree) (p : G.Walk r x) (hp : p.IsPath) (hl : p.length = G.dist r x)
    (a : G.Adj x y) (hy : y ∉ p.support) : Down G r x y := by
  obtain ⟨q,hq,he⟩ := T.connected.exists_path_of_dist r y
  have e : p.concat a = q := congrArg Subtype.val
    ((T.isAcyclic.subsingleton_path r y).elim ⟨_,hp.concat hy a⟩ ⟨_,hq⟩)
  exact ⟨a, by rw [← he, ← e, Walk.length_concat, hl]⟩

lemma splitEdge (T : G.IsTree) (r : V) (a : G.Adj x y) :
    Down G r x y ∨ Down G r y x := by
  obtain ⟨p,hp,hl⟩ := T.connected.exists_path_of_dist r x
  by_cases h : y ∈ p.support
  · have hy := T.isAcyclic.eq_penultimate_of_adj_end hp a h
    have hpos : 0 < p.length := by
      by_contra! hn
      have he : r = x := T.connected.dist_eq_zero_iff.mp (by omega)
      have h0 : p.length - 1 = 0 := by omega
      unfold Walk.penultimate at hy
      rw [h0, Walk.getVert_zero] at hy
      exact a.ne (he.symm.trans hy.symm)
    refine .inr ⟨a.symm, ?_⟩
    rw [hy, Walk.penultimate, depth p hl (Nat.sub_le _ _)]
    omega
  · exact .inl (extend T p hp hl a h)

lemma upUnique (T : G.IsTree) (a : Down G r x z) (b : Down G r y z) : x = y := by
  obtain ⟨p,hp,hl⟩ := T.connected.exists_path_of_dist r z
  suffices h : ∀ u, Down G r u z → u = p.penultimate from (h _ a).trans (h _ b).symm
  intro u hu
  apply T.isAcyclic.eq_penultimate_of_adj_end hp hu.1.symm
  by_contra hn
  have e := (extend T p hp hl hu.1.symm hn).2
  have := hu.2
  omega

structure Spine (G : SimpleGraph V) (r : V) where
  p : ℕ → V
  d : ℕ
  dep : ∀ {i}, i ≤ d → G.dist r (p i) = i
  step : ∀ {i}, i < d → Down G r (p i) (p (i+1))

theorem spine (T : G.IsTree) (r x : V) : ∃ P : Spine G r, P.d = G.dist r x := by
  obtain ⟨p,hl⟩ := T.connected.exists_walk_length_eq_dist r x
  refine ⟨⟨p.getVert, p.length, fun hi => depth p hl hi, ?_⟩,hl⟩
  intro i hi
  exact ⟨p.adj_getVert_succ hi, by rw [depth p hl hi.le, depth p hl hi]⟩

namespace Spine
variable (P : Spine G r)
def On (v : V) : Prop := ∃ i, i ≤ P.d ∧ P.p i = v

lemma parentOn (T : G.IsTree) (a : Down G r x y) (hy : P.On y) : P.On x := by
  obtain ⟨i,hi,eq⟩ := hy
  subst y
  have := P.dep hi
  have := a.2
  have h : i-1 < P.d := by omega
  have b := P.step h
  rw [show i-1+1=i by omega] at b
  exact ⟨_,h.le,upUnique T b a⟩

lemma offDown (T : G.IsTree) (a : Down G r x y) (hx : ¬P.On x) : ¬P.On y :=
  fun h => hx (P.parentOn T a h)

end Spine

-- Vertices of degree two and the induced subgraph on their closed neighborhood.
variable [Fintype V] [DecidableRel G.Adj]
def Two (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) := G.degree v = 2
def zone (G : SimpleGraph V) [DecidableRel G.Adj] : Set V :=
  {v | Two G v ∨ ∃ u, Two G u ∧ G.Adj u v}
abbrev Comp (G : SimpleGraph V) [DecidableRel G.Adj] := (G.induce (zone G)).ConnectedComponent
def lab (v : V) (h : v ∈ zone G) : Comp G :=
  (G.induce (zone G)).connectedComponentMk ⟨v,h⟩

lemma same {hx : x ∈ zone G} {hy : y ∈ zone G} (a : G.Adj x y) :
    lab x hx = lab y hy :=
  ConnectedComponent.sound (induce_adj.mpr a).reachable

lemma two_mem (h : Two G x) : x ∈ zone G := Or.inl h
lemma nbr_mem (h : Two G x) (a : G.Adj x y) : y ∈ zone G := Or.inr ⟨x,h,a⟩

lemma rep (C : Comp G) : ∃ s, ∃ hs : Two G s, lab s (two_mem hs) = C := by
  induction C using ConnectedComponent.ind with
  | h v =>
    rcases v with ⟨v,hv⟩
    rcases (show Two G v ∨ ∃ u, Two G u ∧ G.Adj u v from hv) with h | ⟨u,h,a⟩
    · exact ⟨v,h,rfl⟩
    · exact ⟨u,h,same a⟩

lemma two_adj (h : Two G x) : ∃ y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  obtain ⟨y,z,ne,e⟩ := card_eq_two.mp ((G.card_neighborFinset_eq_degree x).trans h)
  exact ⟨y,z,ne,by rw [← mem_neighborFinset,e]; simp,by rw [← mem_neighborFinset,e]; simp⟩

lemma third (h : ¬Two G x) (a : G.Adj x y) (b : G.Adj x z) (n : y ≠ z) :
    ∃ u, G.Adj x u ∧ u ≠ y ∧ u ≠ z := by
  by_contra! bad
  apply h
  rw [Two, ← card_neighborFinset_eq_degree, card_eq_two]
  refine ⟨y,z,n,?_⟩
  ext u
  simp only [mem_neighborFinset, mem_insert, mem_singleton]
  exact ⟨fun ha => or_iff_not_imp_left.mpr (bad u ha), by rintro (rfl|rfl) <;> assumption⟩

end Wall.C242
