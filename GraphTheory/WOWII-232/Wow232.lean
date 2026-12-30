import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card

/-! Written on the Wall II, 232. A three-terminal radius estimate for a
total dominating set. All distances are taken in the original graph. -/
open SimpleGraph Finset
namespace Wow232
variable {V : Type*} {G : SimpleGraph V} {S : Finset V}

noncomputable def span3 (G : SimpleGraph V) (a b c : V) : ℕ :=
  min (G.dist a b) (min (G.dist a c) (G.dist b c))

def tripod (G : SimpleGraph V) (S : Finset V) (a b c : V) : Prop :=
  ∃ z ∈ S, G.dist z a + G.dist z b + G.dist z c < S.card ∧
    ∀ w ∈ S, G.dist z w + span3 G a b c < S.card

def good (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, G.dist a b < S.card) ∧
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, tripod G S a b c

lemma triRotate {a b c : V} (h : tripod G S a b c) : tripod G S b c a := by
  obtain ⟨z,hz,hs,hw⟩ := h
  refine ⟨z,hz,by omega,?_⟩
  intro w h'
  specialize hw w h'
  unfold span3 at *
  rw [dist_comm (u:=b) (v:=a), dist_comm (u:=c) (v:=a)]
  omega

lemma plusOne (hg : G.Connected) {u v : V} (h : G.Adj u v) (z : V) :
    G.dist z v ≤ G.dist z u + 1 := by
  have hh := hg.dist_triangle (u:=z) (v:=u) (w:=v)
  rwa [dist_eq_one_iff_adj.mpr h] at hh

lemma single (G : SimpleGraph V) (a : V) : good G {a} := by
  constructor
  · simp
  · intro x hx y hy z hz
    simp only [mem_singleton] at hx hy hz
    subst x; subst y; subst z
    exact ⟨a, by simp, by simp, by simp [span3]⟩

variable [DecidableEq V]

lemma attach (hg : G.Connected) (hs : good G S) {u v : V}
    (hu : u ∈ S) (h : G.Adj u v) : good G (insert v S) := by
  by_cases hv : v ∈ S
  · rwa [insert_eq_of_mem hv]
  have size := card_insert_of_notMem hv
  have diam : ∀ a ∈ insert v S, ∀ b ∈ insert v S,
      G.dist a b < (insert v S).card := by
    intro a ha b hb
    rw [size]
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with hb | hb
    · subst b; simp
    · rw [dist_comm]
      have := plusOne hg h b
      have := hs.1 b hb u hu
      omega
    · subst b
      have := plusOne hg h a
      have := hs.1 a ha u hu
      omega
    · exact Nat.lt_succ_of_lt (hs.1 a ha b hb)
  have old (a b c : V) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
      tripod G (insert v S) a b c := by
    obtain ⟨z,hz,sz,ws⟩ := hs.2 a ha b hb c hc
    refine ⟨z,mem_insert_of_mem hz,by omega,?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · have := plusOne hg h z
      specialize ws u hu
      omega
    · specialize ws w hw
      omega
  have new (b c : V) (hb : b ∈ S) (hc : c ∈ S) :
      tripod G (insert v S) v b c := by
    obtain ⟨z,hz,sz,ws⟩ := hs.2 u hu b hb c hc
    have zv := plusOne hg h z
    refine ⟨z,mem_insert_of_mem hz,by omega,?_⟩
    intro w hw
    rcases mem_insert.mp hw with he | hw
    · subst w
      have bc := hg.dist_triangle (u:=b) (v:=z) (w:=c)
      rw [dist_comm (u:=b) (v:=z)] at bc
      unfold span3
      omega
    · specialize ws w hw
      have vb := plusOne hg h b
      have vc := plusOne hg h c
      rw [dist_comm (u:=b) (v:=v), dist_comm (u:=b) (v:=u)] at vb
      rw [dist_comm (u:=c) (v:=v), dist_comm (u:=c) (v:=u)] at vc
      unfold span3 at ws ⊢
      omega
  have repeatV (w : V) (hw : w ∈ insert v S) : tripod G (insert v S) v v w := by
    have mv : v ∈ insert v S := mem_insert_self _ _
    refine ⟨v,mv,?_,?_⟩
    · simpa using diam v mv w hw
    · intro a ha
      simpa [span3] using diam v mv a ha
  refine ⟨diam,?_⟩
  intro a ha b hb c hc
  rcases mem_insert.mp ha with ea | a0
  · subst a
    rcases mem_insert.mp hb with eb | b0
    · subst b; exact repeatV c hc
    rcases mem_insert.mp hc with ec | c0
    · subst c; exact triRotate (repeatV b hb)
    exact new b c b0 c0
  rcases mem_insert.mp hb with eb | b0
  · subst b
    rcases mem_insert.mp hc with ec | c0
    · subst c; exact triRotate (triRotate (repeatV a ha))
    exact triRotate (triRotate (new c a c0 a0))
  rcases mem_insert.mp hc with ec | c0
  · subst c; exact triRotate (new a b a0 b0)
  exact old a b c a0 b0 c0

omit [DecidableEq V] in
lemma crossing (hg : G.Connected) (P : V → Prop) {a b : V} (ha : P a) (hb : ¬ P b) :
    ∃ u v, G.Adj u v ∧ P u ∧ ¬ P v := by
  obtain ⟨p⟩ := hg a b
  clear hg
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons x y z e p ih =>
    by_cases hy : P y
    · exact ih hy hb
    · exact ⟨x,y,e,ha,hy⟩

def total (G : SimpleGraph V) (D : Finset V) : Prop := ∀ v, ∃ w ∈ D, G.Adj v w

/-- Grow a connected set, charging at most two vertices per marked dominator,
with a saving of two from the first adjacent pair. -/
theorem enlarge (hg : G.Connected) {D : Finset V} (ht : total G D) :
    ∃ S : Finset V, D ⊆ S ∧ S.card + 2 ≤ 2 * D.card ∧ good G S := by
  let ok (T : Finset V) : Prop := T.Nonempty ∧ T ⊆ D ∧
    ∃ S : Finset V, T ⊆ S ∧ S.card + 2 ≤ 2*T.card ∧ good G S
  have start : ∃ n : ℕ, ∃ T : Finset V, D.card - T.card = n ∧ ok T := by
    obtain ⟨a⟩ := hg.nonempty
    obtain ⟨x,hx,_⟩ := ht a
    obtain ⟨y,hy,xy⟩ := ht x
    have sub : ({y,x} : Finset V) ⊆ D := insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hx⟩
    exact ⟨_,{y,x},rfl,⟨y,by simp⟩,sub,{y,x},Subset.rfl,by simp [xy.ne.symm],
      attach hg (single G x) (mem_singleton_self x) xy⟩
  classical
  obtain ⟨T,eqn,hne,td,S,ts,bd,hs⟩ := Nat.find_spec start
  have maximal (T' : Finset V) (ht' : ok T') (big : T.card < T'.card) : False := by
    have ll := card_le_card ht'.2.1
    have hh := Nat.find_min' start (m := D.card - T'.card) ⟨T',rfl,ht'⟩
    omega
  by_cases dt : D ⊆ T
  · have teq := Subset.antisymm td dt
    exact ⟨S,dt.trans ts,teq ▸ bd,hs⟩
  exfalso
  have sep (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ D) (e : G.Adj x y) : y ∈ T := by
    by_contra h
    apply maximal (insert y T)
    · refine ⟨⟨y,by simp⟩,insert_subset_iff.mpr ⟨hy,td⟩,insert y S,
        insert_subset_insert y ts,?_,attach hg hs (ts hx) e⟩
      rw [card_insert_of_notMem h]
      have := card_insert_le y S
      omega
    · rw [card_insert_of_notMem h]; omega
  obtain ⟨t,ht'⟩ := hne
  obtain ⟨a,_,ta⟩ := ht t
  obtain ⟨b,hb,bt⟩ := Finset.not_subset.mp dt
  obtain ⟨u,v,uv,⟨x,hx,xu⟩,nv⟩ := crossing hg (fun w => ∃ i ∈ T, G.Adj i w)
    (a:=a) (b:=b) ⟨t,ht',ta⟩ (by
      rintro ⟨i,hi,ib⟩
      exact bt (sep i hi b hb ib))
  obtain ⟨y,hy,vy⟩ := ht v
  have yt : y ∉ T := fun h => nv ⟨y,h,vy.symm⟩
  obtain ⟨z,hz,yz⟩ := ht y
  have zt : z ∉ T := fun h => yt (sep z h y hy yz.symm)
  have zt' : z ∉ insert y T := by simp [yz.ne.symm,zt]
  have g1 := attach hg hs (ts hx) xu
  have g2 := attach hg g1 (mem_insert_self u S) uv
  have g3 := attach hg g2 (mem_insert_self v _) vy
  have g4 := attach hg g3 (mem_insert_self y _) yz
  apply maximal (insert z (insert y T))
  · refine ⟨⟨z,by simp⟩,insert_subset_iff.mpr ⟨hz,insert_subset_iff.mpr ⟨hy,td⟩⟩,
      insert z (insert y (insert v (insert u S))),?_,?_,g4⟩
    · apply insert_subset_insert
      apply insert_subset_insert
      exact ts.trans ((subset_insert _ _).trans (subset_insert _ _))
    · rw [card_insert_of_notMem zt',card_insert_of_notMem yt]
      have l1 := card_insert_le u S
      have l2 := card_insert_le v (insert u S)
      have l3 := card_insert_le y (insert v (insert u S))
      have l4 := card_insert_le z (insert y (insert v (insert u S)))
      omega
  · rw [card_insert_of_notMem zt',card_insert_of_notMem yt]; omega

/-- Every triple of original vertices gives a radius bound. -/
theorem threePoints (hg : G.Connected) {D : Finset V} (ht : total G D)
    (a b c : V) : ∃ z, ∀ w, G.dist z w + span3 G a b c ≤ 2 * D.card := by
  obtain ⟨S,sub,bd,hs⟩ := enlarge hg ht
  obtain ⟨i,hi,ai⟩ := ht a
  obtain ⟨j,hj,bj⟩ := ht b
  obtain ⟨k,hk,ck⟩ := ht c
  obtain ⟨z,_,_,h⟩ := hs.2 i (sub hi) j (sub hj) k (sub hk)
  have lift {x y u v : V} (xu : G.Adj x u) (yv : G.Adj y v) :
      G.dist x y ≤ G.dist u v + 2 := by
    have h1 := plusOne hg yv.symm x
    have h2 := plusOne hg xu.symm v
    rw [dist_comm (u:=v) (v:=x),dist_comm (u:=v) (v:=u)] at h2
    omega
  refine ⟨z,?_⟩
  intro w
  obtain ⟨t,ht',wt⟩ := ht w
  specialize h t (sub ht')
  have h1 := lift ai bj
  have h2 := lift ai ck
  have h3 := lift bj ck
  have h4 := plusOne hg wt.symm z
  unfold span3 at h ⊢
  omega

def peripheral (G : SimpleGraph V) (a : V) : Prop :=
  ∃ b, ∀ u v, G.dist u v ≤ G.dist a b

/-- r is any lower bound on the eccentricity of every vertex.
e is any distance attained as a lower bound from one vertex to the periphery.
This includes r = radius, e = ecc(B), and e = 0 for B = V. -/
theorem wow232 [Fintype V] (hg : G.Connected) {D : Finset V} (ht : total G D)
    {r e : ℕ} (rad : ∀ z, ∃ w, r ≤ G.dist z w)
    (ecc : ∃ x, ∀ b, peripheral G b → e ≤ G.dist x b) :
    r + e ≤ 2 * D.card := by
  obtain ⟨x,hx⟩ := ecc
  obtain ⟨⟨a,b⟩,_,hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (V × V)) (fun t => G.dist t.1 t.2)
    ⟨(x,x),mem_univ _⟩
  have hm : ∀ u v, G.dist u v ≤ G.dist a b := fun u v => hmax (u,v) (mem_univ _)
  have ea := hx a ⟨b,hm⟩
  have eb := hx b ⟨a,by rw [dist_comm (u:=b) (v:=a)]; exact hm⟩
  have ed := le_trans ea (hm x a)
  obtain ⟨z,hz⟩ := threePoints hg ht x a b
  obtain ⟨w,hw⟩ := rad z
  specialize hz w
  unfold span3 at hz
  omega

#print axioms attach
#print axioms enlarge
#print axioms threePoints
#print axioms wow232
end Wow232
