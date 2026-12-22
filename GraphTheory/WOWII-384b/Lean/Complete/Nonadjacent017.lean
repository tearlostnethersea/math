import Ear017Consequences
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strong component bound in the entire nonadjacent-two-ear case. More
generally only the existence of two distinct nonadjacent ears is required.
No connectivity, extremal partition or local-form hypothesis is supplied. -/
theorem strong_local_two_nonadjacent_ears (G : SimpleGraph V)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (noIso : ∀ x, 0 < d G univ x) (w v : V)
    (dw : d G univ w = 2) (dv : d G univ v = 2)
    (wv : w ≠ v) (ne : ¬ G.Adj w v) :
    t G + 1 ≤ 2 * M G := by
  classical
  by_contra! fail
  let R := univ.filter (fun x => 3 ≤ d G univ x)
  let E := ({w,v} : Finset V)
  let S := R.filter (G.Adj w)
  let T := R.filter (G.Adj v)
  let K := S ∪ T
  let J := R \ K
  let m := J.card / 2
  have hi : ∀ x ∈ R, 3 ≤ d G univ x := fun _ h => (mem_filter.mp h).2
  obtain ⟨budget,_,odd,inj⟩ := supported_ear_tight_state G supp noIso w dw (by omega)
  change 2 * M G = R.card + 1 at budget
  change R.card % 2 = 1 at odd
  change Set.InjOn (triangleCount G) (↑R) at inj
  have er : Disjoint E R := by simp [E,R,disjoint_left,dw,dv]
  have ec : E.card = 2 := by simp [E,wv]
  have ed : ∀ x ∈ E, d G univ x = 2 := by simp [E,dw,dv]
  have ei : ∀ x ∈ E, ∀ y ∈ E, ¬ G.Adj x y := by simp [E,ne,show ¬ G.Adj v w from fun e => ne e.symm]
  have eL : E = univ.filter (fun x => d G univ x = 2) := by
    apply eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨mem_univ _,ed x hx⟩)
    rw [ec]
    exact tight_at_most_two_ears G supp R hi budget.le
  have cover (x : V) : x ∈ R ∨ x ∈ E := by
    by_cases h : 3 ≤ d G univ x
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
    · have d2 := supported_degree_ge_two G supp noIso x
      right
      rw [eL]
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have full : R ∪ E = univ := eq_univ_iff_forall.mpr (fun x => mem_union.mpr (cover x))
  have size : Fintype.card V = R.card + 2 := by
    have h := card_union_of_disjoint er.symm
    rwa [full,card_univ,ec] at h
  have kr : K ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
  have jR : J ⊆ R := sdiff_subset
  obtain ⟨kc,ntri,x,xk,u,ue,xu,unique,nx,dc⟩ :=
    tight_two_ear_forced_cubic G supp R hi budget.le w v dw dv wv ne
  change x ∈ K at xk
  change K.card = 3 at kc
  have xc : triangleCount G x = 2 := cubic_next_to_ear_counts_two G supp x u xu dc (ed u ue)
  have jtri : ∀ y ∈ J, 3 ≤ triangleCount G y := by
    intro y hy
    have hlo := high_triangleCount_ge_two G supp y (hi y (jR hy))
    have hdiff : triangleCount G y ≠ triangleCount G x := by
      intro hh
      have yx := inj (jR hy) (kr xk) hh
      exact (mem_sdiff.mp hy).2 (yx ▸ xk)
    omega
  have jc := card_sdiff_add_card_eq_card kr
  change J.card + K.card = R.card at jc
  have jm : J.card = 2*m := by dsimp [m]; omega
  have sep : ∀ x ∈ J, ∀ y ∈ E, ¬ G.Adj x y := by
    intro y hy b hb e
    have rr := jR hy
    have nk := (mem_sdiff.mp hy).2
    rcases mem_insert.mp hb with rfl | hb
    · exact nk (mem_union_left _ (mem_filter.mpr ⟨rr,e.symm⟩))
    · obtain rfl := mem_singleton.mp hb
      exact nk (mem_union_right _ (mem_filter.mpr ⟨rr,e.symm⟩))
  by_cases pos : 0 < m
  · have res := Pair.partIII_two_ears G J E m pos jm (by omega) (fun x hx => hi x (jR hx))
      jtri (inj.mono jR) ec (fun x hx => (ed x hx).ge) ei sep (er.symm.mono_left jR)
    omega
  · have rc : R.card = 3 := by omega
    have eqRK : K = R := eq_of_subset_of_card_le kr (by omega)
    let I := S ∩ T
    let D := R \ I
    have ic : I.card = 1 := (tight_nonadjacent_ear_pairs G supp R hi budget.le w v dw dv wv ne).2.2.1
    have ir : I ⊆ R := (inter_subset_left.trans (filter_subset _ _))
    have dd := card_sdiff_add_card_eq_card ir
    change D.card + I.card = R.card at dd
    have cub (b p q : V) (br : b ∈ R) (bp : G.Adj b p) (bq : ¬ G.Adj b q)
        (dp : d G univ p = 2) (ep : E = {p,q}) : triangleCount G b = 2 := by
      have sub : univ.filter (G.Adj b) ⊆ insert p (R.erase b) := by
        intro y hy
        have by' := (mem_filter.mp hy).2
        rcases cover y with hr|he
        · exact mem_insert_of_mem (mem_erase.mpr ⟨by'.ne',hr⟩)
        · rw [ep] at he
          rcases mem_insert.mp he with e|h
          · simp [e]
          · exact False.elim (bq ((mem_singleton.mp h) ▸ by'))
      have pr : p ∉ R.erase b := fun h => by have := hi p (mem_of_mem_erase h); omega
      have cb := card_le_card sub
      rw [card_insert_of_notMem pr,card_erase_of_mem br,rc] at cb
      change d G univ b ≤ 3 at cb
      exact cubic_next_to_ear_counts_two G supp b p bp (le_antisymm cb (hi b br)) dp
    have two (b : V) (hb : b ∈ D) : triangleCount G b = 2 := by
      obtain ⟨br,ni⟩ := mem_sdiff.mp hb
      have bk : b ∈ K := eqRK.symm ▸ br
      rcases mem_union.mp bk with bs|bt
      · have nv : ¬ G.Adj b v := fun e => ni (mem_inter.mpr ⟨bs,mem_filter.mpr ⟨br,e.symm⟩⟩)
        exact cub b w v br (mem_filter.mp bs).2.symm nv dw rfl
      · have nw : ¬ G.Adj b w := fun e => ni (mem_inter.mpr ⟨mem_filter.mpr ⟨br,e.symm⟩,bt⟩)
        exact cub b v w br (mem_filter.mp bt).2.symm nw dv (by simp [E,Finset.pair_comm])
    obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp (by omega : 1 < D.card)
    exact bc (inj (mem_sdiff.mp hb).1 (mem_sdiff.mp hc).1 ((two b hb).trans (two c hc).symm))

#print axioms strong_local_two_nonadjacent_ears
end Audit017
