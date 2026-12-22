import EarBoth017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- IV.5.2 outcome for a fully special U: either a center saturates (and W
isn't full), or an endpoint is small. If W is also full, the stronger
six-vertex edge estimate applies. -/
theorem ear_fullU_budget (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ k ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G k)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (dis : Disjoint U W) (full : U ⊆ special G B w) :
    ((¬ W ⊆ special G B w ∧ ∃ t ∈ ({l,r}:Finset V), triangleCount G t < 2*h-2) ∨
      (∃ x ∈ U, triangleCount G x < 2*h-2)) ∧
    (W ⊆ special G B w → 6 ≤ h ∧ (edges G (Bᶜ.erase w)).card ≤ h+1) := by
  classical
  let A := Bᶜ.erase w
  let X := special G B w
  let P : Finset V := {l,r}
  have h4 := D.h4
  by_cases no : ∀ c, SwLeaf G B P b p f q c → ∀ x ∈ U, ¬ G.Adj c x
  · obtain ⟨t,_,S⟩ := actual_fullU_no_touch G D inj lo wl wr wo supp dis full no
    have Wnot : ¬ W ⊆ X := by
      intro ff
      obtain ⟨s,_,T⟩ := actual_fullW G D inj lo wl wr wo supp dis ff
      have o := D.res.opt
      have ts := inj (o.domain (o.pins S.pin)) (o.domain (o.pins T.pin)) (S.count.trans T.count.symm)
      have ne := card_pos.mp (show 0<U.card by rw [D.u2]; decide)
      obtain ⟨a,au⟩ := ne
      have am : a ∈ Bᶜ.filter (G.Adj t) := mem_filter.mpr ⟨(mem_erase.mp (D.uA au)).2,S.both t S.pin a au⟩
      rw [ts,T.exterior] at am
      exact disjoint_left.mp dis au ((mem_insert.mp am).resolve_left (mem_erase.mp (D.uA au)).1)
    exact ⟨Or.inl ⟨Wnot,t,S.pin,by have e := S.count; omega⟩,fun ff => False.elim (Wnot ff)⟩
  · simp only [not_forall,Classical.not_not] at no
    obtain ⟨c,sc,x,xu,cx⟩ := no
    obtain ⟨v,y,vy,eU⟩ := card_eq_two.mp D.u2
    have other : ∃ y ∈ U, x≠y := by
      by_cases ex : x=v
      · exact ⟨y,by simp [eU],ex ▸ vy⟩
      · exact ⟨v,by simp [eU],ex⟩
    obtain ⟨y,yu,xy⟩ := other
    by_cases cy : G.Adj c y
    · obtain ⟨h5,_,nf,ec,a,au,ta⟩ := actual_fullU_two_ends G D inj lo wl wr wo supp dis full sc xu yu xy cx cy
      exact ⟨Or.inr ⟨a,au,by omega⟩,fun ff => False.elim (nf ff)⟩
    · obtain ⟨h6,ec,ty⟩ := actual_fullU_one_end G D inj lo wo dis full sc xu yu xy cx cy
      exact ⟨Or.inr ⟨y,yu,by omega⟩,fun _ => ⟨h6,ec⟩⟩

theorem at_most_three_edge_cap (G : SimpleGraph V) {A X : Finset V} (sub : X ⊆ A)
    (low : ∀ z ∈ A, z ∉ X → d G A z ≤ 1) (x3 : X.card ≤ 3) :
    (edges G A).card ≤ A.card := by
  have e := edge_bound_from_high_subset G A X sub low
  have c := edges_le_choose G X
  have t : X.card=0 ∨ X.card=1 ∨ X.card=2 ∨ X.card=3 := by omega
  rcases t with t|t|t|t <;> rw [t] at c <;>
    (first | change (edges G X).card ≤ 0 at c | change (edges G X).card ≤ 1 at c | change (edges G X).card ≤ 3 at c) <;> omega

/-- All free B vertices are below the threshold when h≥5. -/
theorem ear_disjoint_large_C (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ k ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G k)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (dis : Disjoint U W) (h5 : 5 ≤ h) :
    ∀ c ∈ B, c ∉ ({l,r}:Finset V) → triangleCount G c < 2*h-2 := by
  classical
  let X := special G B w
  let A := Bᶜ.erase w
  have xa : X ⊆ A := filter_subset _ _
  have q : X ⊆ U ∪ W := D.xCover
  intro c cb cp
  have bound := D.cBound c cb cp
  have ca := D.cardA
  by_cases x3 : X.card ≤ 3
  · have ea := at_most_three_edge_cap G xa (fun a aa notX => by by_contra! e; exact notX (mem_filter.mpr ⟨aa,e⟩)) x3
    change (edges G (Bᶜ.erase w)).card ≤ (Bᶜ.erase w).card at ea
    omega
  · have cap := card_union_le U W
    rw [D.u2,D.w2] at cap
    have eq : X=U∪W := eq_of_subset_of_card_le q (by omega)
    have Uf : U ⊆ X := eq ▸ subset_union_left
    have Wf : W ⊆ X := eq ▸ subset_union_right
    have ⟨h6,ec⟩ := (ear_fullU_budget G D inj lo wl wr wo supp dis Uf).2 Wf
    omega

/-- Counting high points among the pins and the special set. At most one of
the three groups (pins, U, W) can contribute both its points. -/
theorem ear_disjoint_budget (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ k ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G k)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (dis : Disjoint U W) :
    ((({l,r}:Finset V) ∪ special G B w).filter (fun z => 2*h-2 ≤ triangleCount G z)).card ≤ 4 := by
  classical
  let X := special G B w
  let P : Finset V := {l,r}
  let hi := fun z => 2*h-2 ≤ triangleCount G z
  let hP := P.filter hi
  let hU := U.filter (fun z => z ∈ X ∧ hi z)
  let hW := W.filter (fun z => z ∈ X ∧ hi z)
  let target := (P∪X).filter hi
  have cap : target ⊆ (hP∪hU)∪hW := by
    intro z zh
    obtain ⟨zm,hh⟩ := mem_filter.mp zh
    rcases mem_union.mp zm with zp|zx
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨zp,hh⟩))
    rcases mem_union.mp (D.xCover zx) with zu|zw
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨zu,zx,hh⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨zw,zx,hh⟩)
  have sum := card_le_card cap
  have sum1 := card_union_le (hP∪hU) hW
  have sum2 := card_union_le hP hU
  have pc : P.card ≤ 2 := card_le_two
  have ps : hP ⊆ P := filter_subset _ _
  have us : hU ⊆ U := filter_subset _ _
  have ws : hW ⊆ W := filter_subset _ _
  have p2 := (card_le_card ps).trans pc
  have u2 := (card_le_card us).trans D.u2.le
  have w2 := (card_le_card ws).trans D.w2.le
  have wc : hW.card=2 → W ⊆ X ∧ ¬ hP.card=2 := by
    intro we
    have eq : hW=W := eq_of_subset_of_card_le ws (by rw [we,D.w2])
    have full : W ⊆ X := fun z zm => (mem_filter.mp (show z∈hW from eq ▸ zm)).2.1
    obtain ⟨t,_,S⟩ := actual_fullW G D inj lo wl wr wo supp dis full
    refine ⟨full,?_⟩
    intro pe
    have pEq : hP=P := eq_of_subset_of_card_le ps (by omega)
    have ht : hi t := (mem_filter.mp (show t∈hP from pEq ▸ S.pin)).2
    change 2*h-2 ≤ triangleCount G t at ht
    have h4 := D.h4; have st := S.count; omega
  have uc : hU.card=2 → ¬ hP.card=2 ∧ ¬hW.card=2 := by
    intro ue
    have eq : hU=U := eq_of_subset_of_card_le us (by rw [ue,D.u2])
    have uf : ∀ z ∈ U, z∈X ∧ hi z := fun z zm => (mem_filter.mp (show z∈hU from eq ▸ zm)).2
    have full : U ⊆ X := fun z zm => (uf z zm).1
    rcases (ear_fullU_budget G D inj lo wl wr wo supp dis full).1 with ⟨nw,t,tp,tl⟩|⟨a,au,al⟩
    · refine ⟨?_,fun we => nw (wc we).1⟩
      intro pe
      have pEq : hP=P := eq_of_subset_of_card_le ps (by omega)
      have hi := (mem_filter.mp (show t∈hP from pEq ▸ tp)).2
      exact (Nat.not_le_of_gt tl) hi
    · exact False.elim ((Nat.not_le_of_gt al) (uf a au).2)
  change target.card ≤ 4
  by_cases uu : hU.card=2
  · obtain ⟨p,w⟩ := uc uu
    omega
  · by_cases ww : hW.card=2
    · have pp := (wc ww).2; omega
    · omega

#print axioms ear_disjoint_budget
#print axioms ear_disjoint_large_C
end Audit017.Unique
