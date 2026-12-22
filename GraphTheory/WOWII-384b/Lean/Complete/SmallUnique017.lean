import Nonadjacent017
import PartII017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Removing the lone low vertex loses at most one incident triangle at a
different vertex: the ear has only one neighbor left after that vertex. -/
theorem triangle_bound_after_ear (G : SimpleGraph V) (w x : V)
    (dw : d G univ w = 2) :
    triangleCount G x ≤ (Pair.edges G ((univ.filter (G.Adj x)).erase w)).card + 1 := by
  classical
  let N := univ.filter (G.Adj x)
  let A := N.erase w
  have up := Pair.triangle_le_edges G x
  change triangleCount G x ≤ (Pair.edges G N).card at up
  by_cases h : w ∈ N
  · have h' : x ∈ univ.filter (G.Adj w) := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.symm⟩
    have inc : A.filter (G.Adj w) ⊆ (univ.filter (G.Adj w)).erase x := by
      intro y hy
      obtain ⟨ha,wy⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨(mem_filter.mp (mem_of_mem_erase ha)).2.ne',mem_filter.mpr ⟨mem_univ _,wy⟩⟩
    have ce := card_le_card inc
    rw [card_erase_of_mem h'] at ce
    change d G A w ≤ d G univ w - 1 at ce
    have ee := Pair.edges_insert_eq G A w (notMem_erase _ _)
    rw [show insert w A = N from insert_erase h] at ee
    change triangleCount G x ≤ (Pair.edges G A).card + 1
    omega
  · have eq := erase_eq_of_notMem h
    change triangleCount G x ≤ (Pair.edges G (N.erase w)).card + 1
    rw [eq]
    omega

/-- Among vertices adjacent to *every* other high vertex, triangle-count
injectivity allows at most two: they are interchangeable except for one
bit (whether they see the sole remaining vertex). -/
theorem universal_highs_le_two (G : SimpleGraph V) (R U : Finset V) (w : V)
    (cover : ∀ y, y ∈ R ∨ y=w) (ur : U ⊆ R)
    (hu : ∀ x ∈ U, ∀ y ∈ R, y ≠ x → G.Adj x y)
    (hinj : Set.InjOn (triangleCount G) R) : U.card ≤ 2 := by
  classical
  let f := fun x : V => decide (G.Adj x w)
  have inj : Set.InjOn f U := by
    intro x hx y hy eq
    apply hinj (ur hx) (ur hy)
    apply triangleCount_eq_of_twins
    intro z zx zy
    rcases cover z with zr|e
    · exact iff_of_true (hu x hx z zr zx) (hu y hy z zr zy)
    · subst z
      change decide (G.Adj x w) = decide (G.Adj y w) at eq
      simpa using eq
  have hc := card_le_univ (U.image f)
  rw [card_image_of_injOn inj] at hc
  simpa using hc

/-- Four neighbors spanning at least five edges have at most two endpoints
of missing edges. Together with their common vertex this forces at least
three universal vertices in the five-vertex core; the preceding injection
rules this out. -/
theorem five_core_density_impossible (G : SimpleGraph V) (R : Finset V) (w x : V)
    (rc : R.card = 5) (xr : x ∈ R) (cover : ∀ y, y ∈ R ∨ y=w)
    (univers : ∀ y ∈ R.erase x, G.Adj x y)
    (dense : 5 ≤ (Pair.edges G (R.erase x)).card)
    (inj : Set.InjOn (triangleCount G) R) : False := by
  classical
  let N := R.erase x
  have nc : N.card = 4 := by rw [show N = R.erase x from rfl, card_erase_of_mem xr,rc]
  let Missing := N.powersetCard 2 \ (Pair.edges G N)
  have sub : Pair.edges G N ⊆ N.powersetCard 2 := by
    intro e he
    obtain ⟨ec,es⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨es,(SimpleGraph.mem_cliqueFinset_iff.mp ec).card_eq⟩
  have ms := card_sdiff_add_card_eq_card sub
  rw [card_powersetCard,nc] at ms
  change Missing.card + (Pair.edges G N).card = 6 at ms
  change 5 ≤ (Pair.edges G N).card at dense
  have mc : Missing.card ≤ 1 := by omega
  let Bad := Missing.biUnion id
  have bc := card_biUnion_le (s := Missing) (t := id)
  have sum : ∑ e ∈ Missing, e.card = 2*Missing.card := by
    calc _ = ∑ _ ∈ Missing, 2 := sum_congr rfl (fun e he => (mem_powersetCard.mp (mem_sdiff.mp he).1).2)
         _ = _ := by simp [Nat.mul_comm]
  change Bad.card ≤ ∑ e ∈ Missing, e.card at bc
  rw [sum] at bc
  have br : Bad ⊆ R := by
    intro y hy
    obtain ⟨e,he,ye⟩ := mem_biUnion.mp hy
    exact mem_of_mem_erase ((mem_powersetCard.mp (mem_sdiff.mp he).1).1 ye)
  let U := R \ Bad
  have uc := card_sdiff_add_card_eq_card br
  change U.card + Bad.card = R.card at uc
  have adj (b : V) (hb : b ∈ U) (c : V) (hc : c ∈ R) (neq : c ≠ b) : G.Adj b c := by
    obtain ⟨rb,ok⟩ := mem_sdiff.mp hb
    by_cases bx : b=x
    · subst b
      exact univers c (mem_erase.mpr ⟨neq,hc⟩)
    by_cases cx : c=x
    · subst c
      exact (univers b (mem_erase.mpr ⟨bx,rb⟩)).symm
    have pair : ({b,c} : Finset V) ∈ N.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨?_,by simp [neq.symm]⟩
      intro y hy
      rcases mem_insert.mp hy with eq|hy
      · exact eq ▸ mem_erase.mpr ⟨bx,rb⟩
      · exact (mem_singleton.mp hy) ▸ mem_erase.mpr ⟨cx,hc⟩
    have edge : ({b,c} : Finset V) ∈ Pair.edges G N := by
      by_contra missing
      exact ok (mem_biUnion.mpr ⟨{b,c},mem_sdiff.mpr ⟨pair,missing⟩,by simp⟩)
    have cl := SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp edge).1
    exact cl.isClique (by simp) (by simp) neq.symm
  have bound := universal_highs_le_two G R U w cover sdiff_subset adj inj
  omega

/-- In the unique-ear tight state the odd high-vertex count is at least 7
(hence h≥3). The only bounded arithmetic concerns cardinalities; no graphs
are enumerated. -/
theorem unique_ear_high_order_seven (G : SimpleGraph V)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (noIso : ∀ x, 0 < d G univ x) (w : V)
    (unique : ∀ y, d G univ y = 2 ↔ y=w)
    (fail : 2*M G < t G + 1) :
    7 ≤ (univ.filter (fun x => 3 ≤ d G univ x)).card := by
  classical
  let R := univ.filter (fun x => 3 ≤ d G univ x)
  have dw := (unique w).2 rfl
  obtain ⟨_,_,odd,inj⟩ := supported_ear_tight_state G supp noIso w dw (by omega)
  change R.card % 2 = 1 at odd
  change Set.InjOn (triangleCount G) R at inj
  have cover (y : V) : y ∈ R ∨ y=w := by
    by_cases h : 3 ≤ d G univ y
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
    · have min := supported_degree_ge_two G supp noIso y
      exact Or.inr ((unique y).1 (by omega))
  have htri (y : V) (yr : y ∈ R) := high_triangleCount_ge_two G supp y (mem_filter.mp yr).2
  obtain ⟨x,hx,high⟩ := large_count_after_exceptions (triangleCount G) R ∅ inj htri (by rw [card_empty]; omega)
  have xr := (mem_sdiff.mp hx).1
  simp only [card_empty,Nat.sub_zero] at high
  let T := (univ.filter (G.Adj x)).erase w
  have sub : T ⊆ R.erase x := by
    intro y hy
    obtain ⟨nw,ny⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨(mem_filter.mp ny).2.ne',(cover y).elim id (fun e => (nw e).elim)⟩
  have tc := card_le_card sub
  rw [card_erase_of_mem xr] at tc
  have up := triangle_bound_after_ear G w x dw
  change triangleCount G x ≤ (Pair.edges G T).card + 1 at up
  have choose := Pair.edges_le_choose G T
  change 7 ≤ R.card
  by_contra! small
  by_cases tlo : T.card ≤ 3
  · have cut : T.card.choose 2 ≤ 3 := (Nat.choose_le_choose 2 tlo)
    have rle : R.card ≤ 3 := by omega
    have tlo' : T.card ≤ 2 := by omega
    have cut' : T.card.choose 2 ≤ 1 := (Nat.choose_le_choose 2 tlo')
    have rle' : R.card ≤ 1 := by omega
    have tem : T.card = 0 := by omega
    rw [tem] at choose
    change (Pair.edges G T).card ≤ 0 at choose
    omega
  · have rc : R.card = 5 := by omega
    have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem xr,rc]; omega)
    have univers (y : V) (hy : y ∈ R.erase x) : G.Adj x y :=
      (mem_filter.mp (mem_of_mem_erase (eq.symm ▸ hy : y ∈ T))).2
    apply five_core_density_impossible G R w x rc xr cover univers _ inj
    rw [← eq]
    omega

#print axioms unique_ear_high_order_seven
end Audit017
