import UniqueResidual017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sharpen the tight center estimate: its triangle count is at most one plus the
B-degree of its unique A-neighbor. No triangle support is needed here. -/
theorem tight_center_witness_degree (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (ha : a ∈ B) (hb : b ∈ B) (hw : w ∉ B) (hwa : G.Adj w a)
    (hwonly : ∀ y, G.Adj w y → y = a ∨ y = b)
    (hlow : ∀ y ∈ B, y ≠ a → y ≠ b → d G B y ≤ 1)
    (ht : d G Bᶜ a = 2) {v : V} (vA : v ∈ Bᶜ.erase w) (av : G.Adj a v) : triangleCount G a ≤ d G B v + 1 := by
  classical
  let N := univ.filter (G.Adj a)
  let I := B.filter (G.Adj a)
  let O := (Bᶜ.erase w).filter (G.Adj a)
  have noedge : Pair.edges G I = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hc,sub⟩ := mem_filter.mp he
    have cl := SimpleGraph.mem_cliqueFinset_iff.mp hc
    obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp cl.card_eq
    have huv : G.Adj u v := cl.isClique (by simp) (by simp) hne
    have ui := sub (show u ∈ ({u,v} : Finset V) by simp)
    have vi := sub (show v ∈ ({u,v} : Finset V) by simp)
    obtain ⟨ub,ua⟩ := mem_filter.mp ui
    obtain ⟨vb,va⟩ := mem_filter.mp vi
    have nofree : ∀ {x y}, x ∈ B → G.Adj a x → x ≠ b → y ∈ B → G.Adj x y → a ≠ y → False := by
      intro x y xb ax xne yb xy ane
      have hi := hlow x xb ax.ne.symm xne
      have lo : 2 ≤ d G B x := Finset.one_lt_card.mpr
        ⟨a,mem_filter.mpr ⟨ha,ax.symm⟩,y,mem_filter.mpr ⟨yb,xy⟩,ane⟩
      omega
    by_cases une : u = b
    · exact nofree vb va (fun eq => huv.ne (une.trans eq.symm)) ub huv.symm ua.ne
    · exact nofree ub ua une vb huv va.ne
  have hi : I ⊆ B.erase a := by
    intro y hy
    exact mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm,(mem_filter.mp hy).1⟩
  have wi := d_insert G (notMem_erase w Bᶜ) a
  rw [insert_erase (mem_compl.mpr hw)] at wi
  simp [hwa] at wi
  have oe : O.card = 1 := by change d G (Bᶜ.erase w) a = 1; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp oe
  have zO : z ∈ O := by simp [hz]
  have zB : z ∉ B := mem_compl.mp (mem_erase.mp (mem_filter.mp zO).1).2
  have subN : N ⊆ insert w (insert z I) := by
    intro y hy
    by_cases yb : y ∈ B
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨yb,(mem_filter.mp hy).2⟩))
    by_cases yw : y = w
    · simp [yw]
    have yo : y ∈ O := mem_filter.mpr ⟨mem_erase.mpr ⟨yw,mem_compl.mpr yb⟩,(mem_filter.mp hy).2⟩
    rw [hz] at yo; simp [mem_singleton.mp yo]
  have dow : (insert z I).filter (G.Adj w) ⊆ {b} := by
    intro y hy
    obtain ⟨ym,hyadj⟩ := mem_filter.mp hy
    rcases hwonly y hyadj with rfl|rfl
    · rcases mem_insert.mp ym with rfl|yi
      · exact False.elim (zB ha)
      · exact False.elim ((mem_filter.mp yi).2.ne rfl)
    · simp
  have d1 : d G (insert z I) w ≤ 1 := by
    simpa [d] using card_le_card dow
  have vO : v ∈ O := mem_filter.mpr ⟨vA,av⟩
  rw [hz] at vO
  have zv := (mem_singleton.mp vO).symm
  subst z
  have d2 : d G I v ≤ d G B v := d_mono G (filter_subset _ _) v
  have tl := ((Pair.triangle_le_edges G a).trans (card_le_card (Pair.edges_mono G subN))).trans
    (Pair.edges_insert_le G (insert v I) w)
  have el := Pair.edges_insert_le G I v
  rw [noedge] at el
  simp at el
  omega


/-- When there are two blockers, all other non-ear vertices have at least four
triangles and hence at least four neighbors. -/
theorem two_blockers_other_high (G : SimpleGraph V) {P Q B : Finset V}
    (o : Optimal G P Q B) (inj : Set.InjOn (triangleCount G) (↑Q))
    (lo : ∀ z ∈ Q, 2 ≤ triangleCount G z)
    (two : (blockers G P B).card = 2) {x : V} (xq : x ∈ Q) (xj : x ∉ blockers G P B) :
    4 ≤ triangleCount G x ∧ 4 ≤ d G univ x := by
  classical
  obtain ⟨u,uj,v,vj,_,ut,vt,_⟩ := (blockers_classified G o inj lo).2 two
  have x2 : triangleCount G x ≠ 2 := by
    intro e
    exact xj ((inj xq (o.domain (mem_blockers.mp uj).1) (e.trans ut.symm)) ▸ uj)
  have x3 : triangleCount G x ≠ 3 := by
    intro e
    exact xj ((inj xq (o.domain (mem_blockers.mp vj).1) (e.trans vt.symm)) ▸ vj)
  have lt := lo x xq
  have t4 : 4 ≤ triangleCount G x := by omega
  refine ⟨t4,?_⟩
  by_contra! dn
  have hi := (Pair.triangle_le_edges G x).trans (Pair.edges_le_choose G _)
  change triangleCount G x ≤ (d G univ x).choose 2 at hi
  have de := Nat.choose_le_choose 2 (show d G univ x ≤ 3 by omega)
  change (d G univ x).choose 2 ≤ 3 at de
  omega

/-- The cover from IV.1 gets a useful refinement in IV.4: a vertex with exactly
two B-neighbors cannot meet *any* tight center, regardless of other adjacencies. -/
theorem two_blockers_avoid_tight (G : SimpleGraph V) {B : Finset V} {a b w z : V}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwonly : ∀ x, G.Adj w x → x = a ∨ x = b)
    (o : Optimal G {a,b} (univ.erase w) B)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (two : (blockers G {a,b} B).card = 2) (za : z ∈ Bᶜ.erase w) (zd : d G B z = 2) :
    ∀ t ∈ tight G {a,b} B, ¬ G.Adj t z := by
  classical
  have ha : a ∈ B := o.pins (by simp)
  have hb : b ∈ B := o.pins (by simp)
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have low : ∀ x ∈ B, x ≠ a → x ≠ b → d G B x ≤ 1 := fun x xb xa xnb =>
    (optimal_free_bounds o).2 x xb (by simp [xa,xnb])
  intro t ht tz
  obtain ⟨tp,th⟩ := mem_filter.mp ht
  have notj : t ∉ blockers G {a,b} B := fun h => (mem_blockers.mp h).2.1 tp
  have hi := (two_blockers_other_high G o inj lo two (o.domain (o.pins tp)) notj).1
  simp only [mem_insert,mem_singleton] at tp
  rcases tp with rfl|rfl
  · have e := tight_center_witness_degree G ha hb hw hwa hwonly low th za tz
    omega
  · have e := tight_center_witness_degree G hb ha hw hwb (fun x hx => (hwonly x hx).symm)
      (fun x hx xb xa => low x hx xa xb) th za tz
    omega

#print axioms two_blockers_avoid_tight
end Audit017.Unique
