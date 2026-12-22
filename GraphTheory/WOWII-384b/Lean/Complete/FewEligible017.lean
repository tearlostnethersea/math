import OrdLeaves017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices isolated within A can be left out of its induced edge count. -/
theorem edges_on_active_set (G : SimpleGraph V) {A Y : Finset V}
    (isolate : ∀ u ∈ A, u ∉ Y → ∀ v ∈ A, ¬ G.Adj u v) :
    Pair.edges G A ⊆ Pair.edges G Y := by
  classical
  intro e he
  obtain ⟨cl,es⟩ := mem_filter.mp he
  have h := SimpleGraph.mem_cliqueFinset_iff.mp cl
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp h.card_eq
  have ua := es (show u ∈ ({u,v} : Finset V) by simp)
  have va := es (show v ∈ ({u,v} : Finset V) by simp)
  have uv : G.Adj u v := h.isClique (by simp) (by simp) ne
  have uy : u ∈ Y := by by_contra hn; exact isolate u ua hn v va uv
  have vy : v ∈ Y := by by_contra hn; exact isolate v va hn u ua uv.symm
  exact mem_filter.mpr ⟨cl,insert_subset uy (singleton_subset_iff.mpr vy)⟩

/-- Zero defect and at most two eligible vertices cannot coexist in the tight
unique-ear branch for h≥3. Count injectivity forces a center to carry every leaf;
the uncovered center is then too small to supply the required largest value. -/
theorem zero_defect_few_eligible_impossible (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (hab : a ≠ b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (o : Optimal G {a,b} (univ.erase w) B) (sat : (Pair.edges G B).card + 1 = B.card)
    (balanced : Bᶜ.card = B.card) {h : ℕ} (hh : 3 ≤ h)
    (hR : (univ.erase w : Finset V).card = 2*h+1)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (few : ((Bᶜ.erase w).filter (fun x => 2 ≤ d G (moveBase B w a b)ᶜ x)).card ≤ 2) : False := by
  classical
  let P : Finset V := {a,b}
  let A := Bᶜ.erase w
  let C := (B \ P)
  let R := (univ.erase w : Finset V)
  let E := moveBase B w a b
  let Y := A.filter (fun x => 2 ≤ d G Eᶜ x)
  change Y.card ≤ 2 at few
  have ha : a ∈ B := o.pins (by simp)
  have hb : b ∈ B := o.pins (by simp)
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have pc : P.card = 2 := card_pair hab
  have cb : C.card + P.card = B.card := card_sdiff_add_card_eq_card o.pins
  have bc := card_compl_add_card B
  have rc := card_erase_add_one (mem_univ w)
  rw [card_univ] at rc
  have ac := card_erase_add_one (mem_compl.mpr hw)
  have As : A.card = h := by change (Bᶜ.erase w).card = h; omega
  have Cs : C.card = h-1 := by omega
  have aR : A ⊆ R := fun _ hu => mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_univ _⟩
  have aNot : ∀ {u}, u ∈ A → u ∉ B := fun ha => mem_compl.mp (mem_erase.mp ha).2
  have yA : Y ⊆ A := filter_subset _ _
  have oWitness : ∀ u ∈ A, u ∉ Y → ∃ p ∈ P, G.Adj u p ∧
      (∀ z, G.Adj u z → z = p ∨ z ∈ C) ∧ triangleCount G u ≤ d G C p := by
    intro u au un
    apply ordinary_zero_defect G hab o sat hwonly au
    by_contra! d
    exact un (mem_filter.mpr ⟨au,d⟩)
  have noA : ∀ u ∈ A, u ∉ Y → ∀ v ∈ A, ¬ G.Adj u v := by
    intro u ua un v va uv
    obtain ⟨p,pp,_,cov,_⟩ := oWitness u ua un
    rcases cov v uv with rfl | vc
    · exact aNot va (o.pins pp)
    · exact aNot va (mem_sdiff.mp vc).1
  have eA := (card_le_card (edges_on_active_set G noA)).trans (Pair.edges_le_choose G Y)
  have chooseY := Nat.choose_le_choose 2 few
  change Y.card.choose 2 ≤ 1 at chooseY
  have yc := eA.trans chooseY
  obtain ⟨x,xo,xt⟩ := large_count_after_exceptions (triangleCount G) A Y
    (inj.mono aR) (fun u hu => tri u (aR hu)) (by omega)
  obtain ⟨p,pp,_,_,td⟩ := oWitness x (mem_sdiff.mp xo).1 (mem_sdiff.mp xo).2
  have dcap : d G C p ≤ C.card := card_filter_le _ _
  have full : C.filter (G.Adj p) = C := eq_of_subset_of_card_le (filter_subset _ _)
    (by change C.card ≤ d G C p; omega)
  have all : ∀ c ∈ C, G.Adj p c := fun c hc => (mem_filter.mp (full.symm ▸ hc)).2
  obtain ⟨q,qp,pq,only⟩ : ∃ q ∈ P, p ≠ q ∧ ∀ t ∈ P, t = p ∨ t = q := by
    rcases mem_insert.mp pp with rfl|pp'
    · exact ⟨b,by simp [P],hab,fun t ht => by simpa [P] using ht⟩
    · rcases mem_singleton.mp pp' with rfl
      exact ⟨a,by simp [P],Ne.symm hab,fun t ht => Or.symm (by simpa [P] using ht)⟩
  have emptyQ : C.filter (G.Adj q) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨cc,qc⟩ := mem_filter.mp hc
    obtain ⟨cb,cp⟩ := mem_sdiff.mp cc
    have low := (optimal_free_bounds o).2 c cb cp
    have two : 2 ≤ d G B c := one_lt_card.mpr
      ⟨p,mem_filter.mpr ⟨o.pins pp,(all c cc).symm⟩,q,mem_filter.mpr ⟨o.pins qp,qc.symm⟩,pq⟩
    omega
  have dq : d G C q = 0 := by simp [d,emptyQ]
  have qs : univ.filter (G.Adj q) ⊆ insert w (insert p Y) := by
    intro u hu
    have qu := (mem_filter.mp hu).2
    by_cases uw : u = w
    · simp [uw]
    by_cases ub : u ∈ B
    · by_cases up : u ∈ P
      · rcases only u up with rfl|rfl
        · simp
        · exact False.elim (qu.ne rfl)
      · have i : u ∈ C.filter (G.Adj q) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ub,up⟩,qu⟩
        rw [emptyQ] at i; simp at i
    have ua : u ∈ A := mem_erase.mpr ⟨uw,mem_compl.mpr ub⟩
    by_cases uy : u ∈ Y
    · exact mem_insert_of_mem (mem_insert_of_mem uy)
    obtain ⟨t,tp,_,cov,dle⟩ := oWitness u ua uy
    rcases cov q qu.symm with rfl | qc
    · have lo := tri u (aR ua)
      omega
    · exact False.elim ((mem_sdiff.mp qc).2 qp)
  have Ncap : (insert p Y).card ≤ 3 := (card_insert_le ..).trans (by omega)
  have ecap := (Pair.edges_le_choose G (insert p Y)).trans (Nat.choose_le_choose 2 Ncap)
  change (Pair.edges G (insert p Y)).card ≤ 3 at ecap
  have ws : (insert p Y).filter (G.Adj w) ⊆ {p} := by
    intro u hu
    obtain ⟨uz,wu⟩ := mem_filter.mp hu
    rcases mem_insert.mp uz with rfl|uy
    · simp
    · have ub := aNot (yA uy)
      rcases hwonly u wu with rfl|rfl <;> contradiction
  have d1 : d G (insert p Y) w ≤ 1 := by simpa [d] using card_le_card ws
  have qc := ((Pair.triangle_le_edges G q).trans (card_le_card (Pair.edges_mono G qs))).trans
    (Pair.edges_insert_le G (insert p Y) w)
  have smallQ : triangleCount G q ≤ 4 := by omega
  have cCap : ∀ c ∈ C, triangleCount G c ≤ h+1 := by
    intro c hc
    obtain ⟨cb,cp⟩ := mem_sdiff.mp hc
    have low := (optimal_free_bounds o).2 c cb cp
    have wc : ¬ G.Adj w c := by
      intro wc; rcases hwonly c wc with rfl|rfl <;> simp [P] at cp
    have Ac : Aᶜ = insert w B := by ext u; simp [A]
    have lowout : d G Aᶜ c ≤ 1 := by rw [Ac,d_insert G hw]; simpa [wc] using low
    have cap := Pair.triangle_atmost_one_outside G A c lowout
    omega
  let T := insert p Y
  obtain ⟨v,vr,vt⟩ := large_count_after_exceptions (triangleCount G) R T inj tri
    (by change (insert p Y).card < (univ.erase w : Finset V).card; omega)
  obtain ⟨vR,vN⟩ := mem_sdiff.mp vr
  have vbig : 2*h-1 ≤ triangleCount G v := by change (univ.erase w : Finset V).card + 1 - (insert p Y).card ≤ _ at vt; omega
  by_cases vb : v ∈ B
  · by_cases vp : v ∈ P
    · rcases only v vp with rfl|rfl
      · exact vN (mem_insert_self _ _)
      · omega
    · have vb := cCap v (mem_sdiff.mpr ⟨vb,vp⟩); omega
  · have va : v ∈ A := mem_erase.mpr ⟨(mem_erase.mp vR).1,mem_compl.mpr vb⟩
    have vnY : v ∉ Y := fun vy => vN (mem_insert_of_mem vy)
    obtain ⟨k,kp,_,_,cap⟩ := oWitness v va vnY
    have up : d G C k ≤ C.card := card_filter_le _ _
    omega

#print axioms zero_defect_few_eligible_impossible
end Audit017.Unique
