import EarTouch017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If two of the three outside neighbors miss all internal neighbors,
their only possible contribution is one edge each to the third. -/
theorem double_narrow_spike (G : SimpleGraph V) {A : Finset V} {x b p c : V}
    (xa : x ∈ A) (bc : ¬ G.Adj b c)
    (outside : ∀ k ∉ A, G.Adj x k → k ∈ ({b,c,p}:Finset V))
    (no : ∀ k ∈ A, G.Adj x k → ¬ G.Adj b k ∧ ¬ G.Adj c k) :
    triangleCount G x ≤ (edges G A).card+2 := by
  classical
  let I := A.filter (G.Adj x)
  have sub : univ.filter (G.Adj x) ⊆ insert b (insert c (insert p I)) := by
    intro k km; have xk := (mem_filter.mp km).2
    by_cases ka : k ∈ A
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨ka,xk⟩)))
    have kk := outside k ka xk
    rcases mem_insert.mp kk with rfl|kk; simp
    rcases mem_insert.mp kk with rfl|kk; simp
    rcases mem_singleton.mp kk with rfl; simp
  have d1 : d G (insert c (insert p I)) b ≤ 1 := by
    apply card_le_one.mpr
    have only : ∀ u ∈ (insert c (insert p I)).filter (G.Adj b), u=p := by
      intro u hu; obtain ⟨um,bu⟩ := mem_filter.mp hu
      rcases mem_insert.mp um with rfl|um; exact False.elim (bc bu)
      rcases mem_insert.mp um with rfl|um; rfl
      exact False.elim ((no u (mem_filter.mp um).1 (mem_filter.mp um).2).1 bu)
    intro u um v vm; exact (only u um).trans (only v vm).symm
  have d2 : d G (insert p I) c ≤ 1 := by
    apply card_le_one.mpr
    have only : ∀ u ∈ (insert p I).filter (G.Adj c), u=p := by
      intro u hu; obtain ⟨um,cu⟩ := mem_filter.mp hu
      rcases mem_insert.mp um with rfl|um; rfl
      exact False.elim ((no u (mem_filter.mp um).1 (mem_filter.mp um).2).2 cu)
    intro u um v vm; exact (only u um).trans (only v vm).symm
  have ix : x ∉ I := by simp [I]
  have ex := edges_insert_exact G ix
  have di : d G I x = I.card := by
    change (I.filter (G.Adj x)).card=I.card
    rw [filter_eq_self.mpr (fun _ h => (mem_filter.mp h).2)]
  have le := card_le_card (edges_mono G (insert_subset xa (filter_subset (G.Adj x) A)))
  have dp : d G I p ≤ I.card := card_filter_le _ _
  change (edges G (insert x I)).card ≤ (edges G A).card at le
  have a := edges_insert_le G I p
  have bnd := edges_insert_le G (insert p I) c
  have tl := ((triangle_le_edges G x).trans (card_le_card (edges_mono G sub))).trans (edges_insert_le G _ b)
  omega

/-- The three actual A-neighbors span at most one edge: the pair is independent
and the third is ordinary. Hence a leaf with these neighbors has τ≤4. -/
theorem leaf_three_plus (G : SimpleGraph V) {A B : Finset V} {x y z c : V}
    (xy : x≠y) (xa : x∈A) (ya : y∈A) (noedge : ¬G.Adj x y)
    (ord : d G A z ≤ 1) (ext : Bᶜ.filter (G.Adj c)={z,x,y}) (one : d G B c=1) :
    triangleCount G c ≤ 4 := by
  classical
  let I := Bᶜ.filter (G.Adj c)
  have sub : Iᶜ.filter (G.Adj c) ⊆ B.filter (G.Adj c) := by
    intro k km; obtain ⟨kn,ck⟩ := mem_filter.mp km
    refine mem_filter.mpr ⟨?_,ck⟩
    by_contra kB; exact mem_compl.mp kn (mem_filter.mpr ⟨mem_compl.mpr kB,ck⟩)
  have one' := (card_le_card sub).trans one.le
  have t := triangle_atmost_one_outside G I c one'
  have i : I = {z,x,y} := ext
  have card3 : I.card ≤ 3 := by rw [i]; have e := card_insert_le z ({x,y}:Finset V); rw [card_pair xy] at e; exact e
  have zl := d_mono G (insert_subset xa (singleton_subset_iff.mpr ya)) z
  have edge := edges_insert_le G ({x,y}:Finset V) z
  have e1 := edges_insert_eq G ({y}:Finset V) x (by simpa using xy)
  have e0 : (edges G {y}).card=0 := by have a := edges_le_choose G ({y}:Finset V); simpa using a
  have p0 : (edges G {x,y}).card=0 := by rw [e1,e0]; simp [d,filter_singleton,noedge]
  have ecap : (edges G I).card ≤ 1 := by rw [i]; omega
  omega
#print axioms leaf_three_plus
end Audit017.Unique
