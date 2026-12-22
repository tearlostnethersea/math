import OneBlockU017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A neighborhood with one exterior mate t, with t having at most one A-neighbor,
contains at most e(A)+1 edges. -/
theorem one_mate_center_count (G : SimpleGraph V) {A : Finset V} {c t : V}
    (cover : ∀ y, G.Adj c y → y=t ∨ y∈A) (mt : d G A t ≤ 1) :
    triangleCount G c ≤ (edges G A).card+1 := by
  classical
  have sub : univ.filter (G.Adj c) ⊆ insert t A := by
    intro z hm
    exact mem_insert.mpr (cover z (mem_filter.mp hm).2)
  exact ((triangle_le_edges G c).trans (card_le_card (edges_mono G sub))).trans
    ((edges_insert_le G A t).trans (Nat.add_le_add_left mt _))

/-- For an observer z whose B neighbors are exactly t,c and whose tight center
t has only z as an A-neighbor, the edges among A-neighbors and edges from c to
them jointly cost at most e(A), not twice that amount. -/
theorem two_mate_observer_count (G : SimpleGraph V) {A : Finset V} {z t c : V}
    (zA : z∈A) (tOnly : ∀ u∈A, G.Adj t u → u=z)
    (cover : ∀ y, G.Adj z y → y=t ∨ y=c ∨ y∈A) :
    triangleCount G z ≤ (edges G A).card+1 := by
  classical
  let N := A.filter (G.Adj z)
  have sn : univ.filter (G.Adj z) ⊆ insert t (insert c N) := by
    intro y ym
    have zy := (mem_filter.mp ym).2
    rcases cover y zy with yt|yc|ya
    · simp [yt]
    · simp [yc]
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨ya,zy⟩))
  have tn : ∀ u∈N, ¬G.Adj t u := by
    intro u hm tu
    exact (mem_filter.mp hm).2.ne (tOnly u (mem_filter.mp hm).1 tu).symm
  have dc : d G N c ≤ N.card := card_filter_le _ _
  have dt : d G (insert c N) t ≤ 1 := by
    have ss : (insert c N).filter (G.Adj t) ⊆ {c} := by
      intro y ym
      obtain ⟨yi,ty⟩ := mem_filter.mp ym
      exact mem_singleton.mpr ((mem_insert.mp yi).resolve_right (fun yn => tn y yn ty))
    simpa [d] using card_le_card ss
  have zn : z ∉ N := fun hm => (mem_filter.mp hm).2.ne rfl
  have es := edges_insert_exact G zn
  have dN : d G N z=N.card := congrArg card (filter_true_of_mem (fun _ hy => (mem_filter.mp hy).2))
  have subA : insert z N ⊆ A := insert_subset zA (filter_subset _ _)
  have eA := card_le_card (edges_mono G subA)
  have upper := (triangle_le_edges G z).trans (card_le_card (edges_mono G sn))
  have e1 := edges_insert_le G (insert c N) t
  have e2 := edges_insert_le G N c
  omega

/-- Both the exceptional leaf and its special observer are individually bounded
in the true graph. -/
theorem one_block_exception_counts {G : SimpleGraph V} {B : Finset V} {w a b f p c x y : V} {h : ℕ}
    (H : OneBlockData G B w a b f p c x y h) (ex : OneExceptional G B w a b f c) :
    triangleCount G c ≤ (edges G (Bᶜ.erase w)).card+1 ∧
    ∃ z ∈ Bᶜ.erase w, G.Adj c z ∧ d G B z=2 ∧
       triangleCount G z ≤ (edges G (Bᶜ.erase w)).card+1 := by
  classical
  obtain ⟨t,tp,z,zA,dt,tc,tz,cz,dz,_,_,_⟩ := ex
  have tB := H.res.opt.pins tp
  have wtn : w∉B := fun bb => notMem_erase w _ (H.res.opt.domain bb)
  have wC := mem_compl.mpr wtn
  have wt : G.Adj w t := by rcases mem_insert.mp tp with rfl|m; exact H.wa; obtain rfl := mem_singleton.mp m; exact H.wb
  have zw := (mem_erase.mp zA).1
  have zB := mem_compl.mp (mem_erase.mp zA).2
  have ext := tight_two_exhaust G dt.le wC (mem_erase.mp zA).2 zw.symm wt.symm tz
  have sole : ∀ u∈Bᶜ.erase w, G.Adj t u → u=z := fun u um tu =>
    (ext u (mem_erase.mp um).2 tu).resolve_left (mem_erase.mp um).1
  have mt : d G (Bᶜ.erase w) t ≤ 1 := by
    have sub : (Bᶜ.erase w).filter (G.Adj t) ⊆ {z} := fun u mu =>
      mem_singleton.mpr (sole u (mem_filter.mp mu).1 (mem_filter.mp mu).2)
    simpa [d] using card_le_card sub
  have cOnly : ∀ v∈B, G.Adj c v → v=t := fun v vb cv =>
    card_le_one.mp H.dc.le v (mem_filter.mpr ⟨vb,cv⟩) t (mem_filter.mpr ⟨tB,tc.symm⟩)
  have forb : ∀ v, v ∉ ({a,b}:Finset V) → ¬ G.Adj v w := by
    intro v vp vw
    rcases H.only v vw.symm with rfl|rfl <;> simp at vp
  have zP : z ∉ ({a,b}:Finset V) := fun m => zB (H.res.opt.pins m)
  have zz := tight_two_exhaust G dz.le tB H.cB tc.ne tz.symm cz.symm
  constructor
  · apply one_mate_center_count G (t:=t) _ mt
    intro v cv
    by_cases vb : v∈B
    · exact Or.inl (cOnly v vb cv)
    · exact Or.inr (mem_erase.mpr ⟨fun eq => forb c H.cP (eq ▸ cv),mem_compl.mpr vb⟩)
  · refine ⟨z,zA,cz,dz,two_mate_observer_count G (t:=t) (c:=c) zA sole ?_⟩
    intro v zv
    by_cases vb : v∈B
    · exact (zz v vb zv).imp_right Or.inl
    · exact Or.inr (Or.inr (mem_erase.mpr ⟨fun eq => forb z zP (eq ▸ zv),mem_compl.mpr vb⟩))

#print axioms one_mate_center_count
#print axioms two_mate_observer_count
#print axioms one_block_exception_counts
end Audit017.Unique
