import ThreePath017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With zero defect the free vertices induce no edge, not merely low degree. -/
theorem leaf_edges_empty (G : SimpleGraph V) {Q B : Finset V} {a b : V} (hab : a ≠ b)
    (o : Optimal G {a,b} Q B) (sat : (Pair.edges G B).card + 1 = B.card) :
    Pair.edges G ((B \ {a,b})) = ∅ := by
  classical
  have sep := (zero_defect_structure G hab o sat).1
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨cl,es⟩ := mem_filter.mp he
  have is := SimpleGraph.mem_cliqueFinset_iff.mp cl
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp is.card_eq
  have uc := es (show u ∈ ({u,v} : Finset V) by simp)
  have vc := es (show v ∈ ({u,v} : Finset V) by simp)
  exact (mem_sdiff.mp vc).2 ((sep u (mem_sdiff.mp uc).1 (mem_sdiff.mp uc).2).2 v
    (mem_sdiff.mp vc).1 (is.isClique (by simp) (by simp) ne))

/-- Every ineligible outside vertex sees precisely one center; all other neighbors
are leaves, and the triangle count is bounded by the leaves at that center. -/
theorem ordinary_zero_defect (G : SimpleGraph V) {B : Finset V} {a b w x : V}
    (hab : a ≠ b) (o : Optimal G {a,b} (univ.erase w) B)
    (sat : (Pair.edges G B).card + 1 = B.card) (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (hx : x ∈ Bᶜ.erase w) (low : d G (moveBase B w a b)ᶜ x ≤ 1) :
    ∃ p ∈ ({a,b} : Finset V), G.Adj x p ∧
      (∀ z, G.Adj x z → z = p ∨ z ∈ (B \ {a,b})) ∧ triangleCount G x ≤ d G ((B \ {a,b})) p := by
  classical
  let E := moveBase B w a b
  let C := (B \ {a,b})
  have ha : a ∈ B := o.pins (by simp)
  have hb : b ∈ B := o.pins (by simp)
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  obtain ⟨xw,xc⟩ := mem_erase.mp hx
  have xb := mem_compl.mp xc
  have ew : ¬ G.Adj x w := by
    intro adj
    rcases hwonly x adj.symm with rfl|rfl <;> contradiction
  have seen := (zero_defect_structure G hab o sat).2 x (by simp [xw]) xb
  have work : ∀ p ∈ ({a,b} : Finset V), G.Adj x p →
      ∃ p ∈ ({a,b} : Finset V), G.Adj x p ∧
        (∀ z, G.Adj x z → z = p ∨ z ∈ C) ∧ triangleCount G x ≤ d G C p := by
    intro p hp adj
    have pb := o.pins hp
    have po : p ∈ Eᶜ := mem_compl.mpr (fun h => (mem_insert.mp h).elim
      (fun e => hw (e ▸ pb)) (fun h => (mem_sdiff.mp h).2 hp))
    have cov : ∀ z, G.Adj x z → z = p ∨ z ∈ C := by
      intro z xz
      by_cases ze : z ∈ E
      · exact Or.inr ((mem_insert.mp ze).resolve_left (fun e => ew (e ▸ xz)))
      · exact Or.inl (card_le_one.mp low z (mem_filter.mpr ⟨mem_compl.mpr ze,xz⟩) p (mem_filter.mpr ⟨po,adj⟩))
    have inc : univ.filter (G.Adj x) ⊆ insert p C := fun z hz => mem_insert.mpr (cov z (mem_filter.mp hz).2)
    have est := ((Pair.triangle_le_edges G x).trans (card_le_card (Pair.edges_mono G inc))).trans
      (Pair.edges_insert_le G C p)
    have ec : Pair.edges G C = ∅ := leaf_edges_empty G hab o sat
    exact ⟨p,hp,adj,cov,by simpa [ec] using est⟩
  exact seen.elim (work a (by simp)) (work b (by simp))

#print axioms ordinary_zero_defect
end Audit017.Unique
