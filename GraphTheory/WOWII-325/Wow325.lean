import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! UHD Written on the Wall II, 325. The edge neighbourhood includes both ends.
    We prove the assertion for any witness edge, without assuming connectedness. -/
open SimpleGraph Finset
namespace Wow325
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def total (D : Finset V) : Prop := ∀ v, ∃ w ∈ D, G.Adj v w

def minimalTotal (D : Finset V) : Prop :=
  total G D ∧ ∀ E ⊆ D, total G E → D ⊆ E

def wellTotal : Prop :=
  ∀ D, minimalTotal G D → ∀ E, total G E → D.card ≤ E.card

def zone : Set V := {v | G.degree v = 2 ∨ ∃ s, G.degree s = 2 ∧ G.Adj s v}

abbrev H := G.induce (zone G)
abbrev Comp := (H G).ConnectedComponent

def holds (c : Comp G) (v : V) : Prop :=
  ∃ hv : v ∈ zone G, (H G).connectedComponentMk ⟨v, hv⟩ = c

lemma glue {c d : Comp G} {v w : V} (a : holds G c v) (b : holds G d w)
    (h : v = w ∨ G.Adj v w) : c = d := by
  obtain ⟨hv, rfl⟩ := a
  obtain ⟨hw, rfl⟩ := b
  rcases h with rfl | adj
  · rfl
  · exact ConnectedComponent.connectedComponentMk_eq_of_adj (induce_adj.mpr adj)

lemma center (c : Comp G) :
    ∃ s, G.degree s = 2 ∧ holds G c s ∧ ∀ w, G.Adj s w → holds G c w := by
  have key (s : V) (hs : G.degree s = 2) (hc : holds G c s) :
      ∀ w, G.Adj s w → holds G c w := by
    obtain ⟨hz, he⟩ := hc
    intro w hw
    refine ⟨Or.inr ⟨s, hs, hw⟩, ?_⟩
    exact Eq.trans (ConnectedComponent.connectedComponentMk_eq_of_adj
      (induce_adj.mpr hw.symm)) he
  obtain ⟨⟨v,hv⟩, he⟩ := Quot.exists_rep c
  change (H G).connectedComponentMk ⟨v,hv⟩ = c at he
  have aux : holds G c v := ⟨hv, he⟩
  rcases hv with hv | ⟨s, hs, h⟩
  · exact ⟨v,hv,aux,key v hv aux⟩
  · have hc : holds G c s := ⟨Or.inl hs, Eq.trans
      (ConnectedComponent.connectedComponentMk_eq_of_adj (induce_adj.mpr h)) he⟩
    exact ⟨s,hs,hc,key s hs hc⟩

lemma twoNeighbors [DecidableEq V] {s a b : V} (hs : G.degree s = 2) (hne : a ≠ b)
    (ha : G.Adj s a) (hb : G.Adj s b) :
    G.neighborFinset s = {a,b} := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rw [mem_neighborFinset]
    rcases hu with rfl | rfl
    · exact ha
    · exact hb
  · simp [hs, hne]

/-- At most one component can avoid the exceptional set. All the other
components then contain at least two exceptional vertices. -/
theorem collapse (x y : V) (nxy : ¬ G.Adj x y) (U : Finset V)
    (outside : ∀ v, v ∉ U → v = x ∨ v = y ∨ (G.Adj x v ∧ G.Adj y v))
    (small : U.card < Nat.card (Comp G)) :
    U = ∅ ∧ ∃ s, G.degree s = 2 := by
  classical
  let _ := Fintype.ofFinite (Comp G)
  rw [Nat.card_eq_fintype_card] at small
  have impossible (f : Comp G → V) (mem : ∀ c, f c ∈ U)
      (inj : Function.Injective f) : False := by
    have bd := Fintype.card_le_of_injective (fun c => (⟨f c, mem c⟩ : U))
      (fun a b h => inj (congrArg Subtype.val h))
    simp only [Fintype.card_coe] at bd
    exact (Nat.not_le.mpr small) bd
  obtain ⟨c, clean⟩ : ∃ c : Comp G, ∀ v, holds G c v → v ∉ U := by
    by_contra! hh
    choose f hf hu using hh
    exact impossible f hu (fun i j he => glue G (hf i) (hf j) (.inl he))
  obtain ⟨s, hs, hcs, near⟩ := center G c
  refine ⟨?_, s, hs⟩
  have pair : (holds G c x ∨ holds G c y) ∧
      ∃ a, holds G c a ∧ G.Adj x a ∧ G.Adj y a := by
    have pick : ∃ a, G.Adj s a := by
      have hc : 0 < (G.neighborFinset s).card := by simp [hs]
      obtain ⟨a,ha⟩ := Finset.card_pos.mp hc
      exact ⟨a, (G.mem_neighborFinset s a).mp ha⟩
    obtain ⟨a, ha⟩ := pick
    have hca := near a ha
    have ok := outside a (clean a hca)
    rcases outside s (clean s hcs) with rfl | rfl | ⟨hx,hy⟩
    · exact ⟨.inl hcs, a, hca, ok.resolve_left ha.ne.symm |>.resolve_left
        (fun e => nxy (e ▸ ha))⟩
    · exact ⟨.inr hcs, a, hca, ok.resolve_left (fun e => nxy (e ▸ ha.symm))
        |>.resolve_left ha.ne.symm⟩
    · exact ⟨.inl (near x hx.symm), s, hcs, hx, hy⟩
  obtain ⟨ends, a, hca, hx, hy⟩ := pair
  have rest (d : Comp G) (hd : d ≠ c) (v : V) (hv : holds G d v) : v ∈ U := by
    by_contra h
    apply hd
    rcases outside v h with rfl | rfl | ⟨vx,vy⟩
    · exact glue G hv hca (.inr hx)
    · exact glue G hv hca (.inr hy)
    · rcases ends with h1 | h2
      · exact glue G hv h1 (.inr vx.symm)
      · exact glue G hv h2 (.inr vy.symm)
  by_contra hu
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hu
  have use (d : Comp G) :
      ∃ v ∈ U, (d = c → v = w) ∧ (d ≠ c → v ≠ w ∧ holds G d v) := by
    by_cases h : d = c
    · exact ⟨w,hw,fun _ => rfl,fun hn => False.elim (hn h)⟩
    obtain ⟨b, hb, hdb, nb⟩ := center G d
    by_cases e : b = w
    · have hc : 0 < (G.neighborFinset b).card := by simp [hb]
      obtain ⟨u,hu'⟩ := Finset.card_pos.mp hc
      have hbu := (G.mem_neighborFinset b u).mp hu'
      have hdu := nb u hbu
      exact ⟨u,rest d h u hdu,fun he => False.elim (h he),
        fun _ => ⟨e ▸ hbu.ne.symm,hdu⟩⟩
    · exact ⟨b,rest d h b hdb,fun he => False.elim (h he),fun _ => ⟨e,hdb⟩⟩
  choose f hf fc fd using use
  apply impossible f hf
  intro i j e
  by_cases hi : i = c
  · by_cases hj : j = c
    · exact hi.trans hj.symm
    · exact False.elim ((fd j hj).1 (e.symm.trans (fc i hi)))
  · by_cases hj : j = c
    · exact False.elim ((fd i hi).1 (e.trans (fc j hj)))
    · exact glue G (fd i hi).2 (fd j hj).2 (.inl e)

omit [Fintype V] [DecidableRel G.Adj] in
lemma totalLower {D : Finset V} (ht : total G D) (x : V) : 2 ≤ D.card := by
  classical
  obtain ⟨u,hu,_⟩ := ht x
  obtain ⟨v,hv,h⟩ := ht u
  have sub : ({u,v} : Finset V) ⊆ D :=
    insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩
  simpa [h.ne] using Finset.card_le_card sub

lemma totalUpper (x y : V) (ne : x ≠ y) (nxy : ¬ G.Adj x y)
    (join : ∀ v, v ≠ x → v ≠ y → G.Adj x v ∧ G.Adj y v)
    (hs : ∃ s, G.degree s = 2) {D : Finset V} (hd : minimalTotal G D) :
    D.card ≤ 2 := by
  classical
  have step (u v : V) (hu : u ∈ D) (hn : ¬ G.Adj u v)
      (link : ∀ z, z ≠ u → z ≠ v → G.Adj u z ∧ G.Adj v z) : D.card ≤ 2 := by
    obtain ⟨a,ha,hua⟩ := hd.1 u
    have hva := (link a hua.ne.symm (fun h => hn (h ▸ hua))).2
    have ht : total G {u,a} := by
      intro w
      by_cases hw : w = u
      · exact ⟨a,by simp,hw.symm ▸ hua⟩
      by_cases hw' : w = v
      · exact ⟨a,by simp,hw'.symm ▸ hva⟩
      exact ⟨u,by simp,(link w hw hw').1.symm⟩
    have sub := hd.2 {u,a} (insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr ha⟩) ht
    simpa [hua.ne] using Finset.card_le_card sub
  by_cases dx : x ∈ D
  · exact step x y dx nxy join
  by_cases dy : y ∈ D
  · exact step y x dy (fun h => nxy h.symm) (fun z hy hx => (join z hx hy).symm)
  obtain ⟨s,hs⟩ := hs
  suffices sub : D ⊆ G.neighborFinset s by simpa [hs] using Finset.card_le_card sub
  intro z hz
  rw [mem_neighborFinset]
  have hz' := join z (fun h => dx (h ▸ hz)) (fun h => dy (h ▸ hz))
  by_cases sx : s = x
  · exact sx.symm ▸ hz'.1
  by_cases sy : s = y
  · exact sy.symm ▸ hz'.2
  obtain ⟨a,ha,hsa⟩ := hd.1 s
  have pair := join s sx sy
  have h := (G.mem_neighborFinset s a).mpr hsa
  rw [twoNeighbors G hs ne pair.1.symm pair.2.symm, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · exact False.elim (dx ha)
  · exact False.elim (dy ha)

theorem wow325 [DecidableEq V] [DecidableRel Gᶜ.Adj] (x y : V) (edge : Gᶜ.Adj x y)
    (bound : (Gᶜ.neighborFinset x ∪ Gᶜ.neighborFinset y).card ≤
      1 + Nat.card (G.induce (zone G)).ConnectedComponent) :
    wellTotal G := by
  classical
  obtain ⟨ne,nxy⟩ := (G.compl_adj x y).mp edge
  let B := Gᶜ.neighborFinset x ∪ Gᶜ.neighborFinset y
  let U := (B.erase x).erase y
  have bx : x ∈ B := mem_union.mpr (.inr ((Gᶜ.mem_neighborFinset y x).mpr edge.symm))
  have by' : y ∈ B.erase x :=
    mem_erase.mpr ⟨ne.symm,mem_union.mpr (.inl ((Gᶜ.mem_neighborFinset x y).mpr edge))⟩
  have hcard : U.card < Nat.card (Comp G) := by
    have h1 := Finset.card_erase_add_one bx
    have h2 := Finset.card_erase_add_one by'
    change B.card ≤ 1 + Nat.card (Comp G) at bound
    unfold U
    omega
  have outside (v : V) (hv : v ∉ U) : v = x ∨ v = y ∨ (G.Adj x v ∧ G.Adj y v) := by
    by_cases vx : v = x
    · exact .inl vx
    by_cases vy : v = y
    · exact .inr (.inl vy)
    have hn : v ∉ B := fun h => hv (mem_erase.mpr ⟨vy,mem_erase.mpr ⟨vx,h⟩⟩)
    simp only [B, mem_union, mem_neighborFinset, compl_adj, not_or] at hn
    exact .inr (.inr ⟨Classical.byContradiction fun h => hn.1 ⟨Ne.symm vx,h⟩,
      Classical.byContradiction fun h => hn.2 ⟨Ne.symm vy,h⟩⟩)
  obtain ⟨empty,hs⟩ := collapse G x y nxy U outside hcard
  have joined (v : V) (vx : v ≠ x) (vy : v ≠ y) :=
    ((outside v (by simp [empty])).resolve_left vx).resolve_left vy
  intro D hd E he
  exact le_trans (totalUpper G x y ne nxy joined hs hd) (totalLower G he x)

#print axioms collapse
#print axioms wow325
end Wow325
