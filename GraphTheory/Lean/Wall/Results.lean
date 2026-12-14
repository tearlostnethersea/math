module
public import Wall.C242
public import Wall.C302
@[expose] public section
namespace Wall
open SimpleGraph Finset
open scoped Classical

noncomputable def gammaT {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D, Total G D ∧ D.card = k}

lemma attained {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (h : G.Connected) : ∃ D, Total G D ∧ D.card = gammaT G := by
  have td : Total G univ := by
    intro v
    obtain ⟨u,a⟩ := h.preconnected.exists_adj_of_nontrivial v
    exact ⟨u,mem_univ _,a⟩
  exact Nat.sInf_mem (s := {k | ∃ D, Total G D ∧ D.card = k}) ⟨_,_,td,rfl⟩

theorem result242 {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : G.IsTree) :
    G.diam + Nat.card (C242.Comp G) ≤ 2 * gammaT G ∧
    (∑ v : V, (G.eccent v).toNat) + Fintype.card V * Nat.card (C242.Comp G)
      ≤ Fintype.card V * (2 * gammaT G) := by
  obtain ⟨D,td,e⟩ := attained T.connected
  rw [← e]
  exact ⟨C242.diameter T td,C242.original T td⟩

namespace C302
noncomputable def localAlpha {W : Type} [Fintype W] (H : SimpleGraph W) (v : W) : ℕ :=
  (univ.powerset.filter (LocalSet H v)).sup card

lemma maximum_peak {W : Type} [Fintype W] (H : SimpleGraph W) (v : W)
    (h : localAlpha H v = univ.sup (localAlpha H)) : Peak H v := by
  let F := fun x => (univ : Finset W).powerset.filter (LocalSet H x)
  have ne : (F v).Nonempty := ⟨∅,by simp [F,LocalSet]⟩
  obtain ⟨S,hS,e⟩ := exists_mem_eq_sup _ ne card
  refine ⟨S,(mem_filter.mp hS).2,?_⟩
  intro u A hA
  have am : A ∈ F u := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hA⟩
  calc
    A.card ≤ localAlpha H u := le_sup (f := card) am
    _ ≤ univ.sup (localAlpha H) := le_sup (mem_univ _)
    _ = localAlpha H v := h.symm
    _ = S.card := e

noncomputable def multiplicity {W : Type} [Fintype W] (H : SimpleGraph W) :=
  (univ.filter fun v => localAlpha H v = univ.sup (localAlpha H)).card

lemma mult_one : multiplicity G = 1 := by
  have sub : (univ.filter fun v => localAlpha G v = univ.sup (localAlpha G)) ⊆
      univ.filter (Peak G) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,maximum_peak G v (mem_filter.mp hv).2⟩
  obtain ⟨v,hv,e⟩ := exists_mem_eq_sup univ univ_nonempty (localAlpha G)
  exact le_antisymm ((card_le_card sub).trans freq)
    (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e.symm⟩⟩)

lemma exact_total : gammaT G = 8 := by
  obtain ⟨D,td,e⟩ := attained conn
  have lo := lower td
  let B : Finset V := {14,15,16,17,10,2,3,4}
  have tb : Total G B := by unfold Total B; decide +kernel
  have hb : B.card = 8 := by decide
  exact le_antisymm (Nat.sInf_le (s := {k | ∃ d, Total G d ∧ d.card = k}) ⟨B,tb,hb⟩)
    (e ▸ lo)

-- Distance zero and the vertices at distance two already give six for every root.
def nearby (v : V) : Finset V :=
  univ.filter fun w => w = v ∨ (¬G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w)

set_option maxHeartbeats 5000000 in
lemma nearby_lower : ∀ v, 6 ≤ (nearby v).card := by decide +kernel

lemma exact_even : univ.inf' univ_nonempty (evens G) = 6 := by
  apply le_antisymm
  · exact (inf'_le (evens G) (mem_univ 9)).trans even_count.le
  apply Finset.le_inf'
  intro v _
  refine (nearby_lower v).trans (card_le_card ?_)
  intro w hw
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp hw).2 with e | ⟨na,u,hu,hw'⟩
  · subst w; simp
  · have le := conn.dist_triangle (u := v) (v := u) (w := w)
    rw [dist_eq_one_iff_adj.mpr hu, dist_eq_one_iff_adj.mpr hw'] at le
    have ne : G.dist v w ≠ 1 := fun e => na (dist_eq_one_iff_adj.mp e)
    omega

end C302
open C302

theorem result302 : ∃ H : SimpleGraph (Fin 22), H.Connected ∧ gammaT H = 8 ∧
    multiplicity H = 1 ∧ univ.inf' univ_nonempty (evens H) = 6 ∧
    univ.inf' univ_nonempty (evens H) + multiplicity H < gammaT H := by
  refine ⟨G,conn,exact_total,mult_one,exact_even,?_⟩
  have h := inf'_le (s := univ) (evens G) (mem_univ 9)
  rw [even_count] at h
  rw [mult_one,exact_total]
  omega

-- A universal replacement bound (distance zero included).
theorem repair302 {W : Type} [Fintype W] [Nontrivial W] (H : SimpleGraph W)
    (h : H.Connected) :
    gammaT H ≤ 2 * univ.inf' univ_nonempty (evens H) := by
  obtain ⟨v,_,hv⟩ := exists_mem_eq_inf' univ_nonempty (evens H)
  rw [hv]
  let E := univ.filter (fun w => H.dist v w % 2 = 0)
  choose f hf using h.preconnected.exists_adj_of_nontrivial
  have td : Total H (E ∪ E.image f) := by
    intro w
    by_cases par : H.dist v w % 2 = 0
    · have hw : w ∈ E := mem_filter.mpr ⟨mem_univ _,par⟩
      exact ⟨f w, mem_union_right _ (mem_image_of_mem f hw), hf w⟩
    · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist v w
      have lt : p.length - 1 < p.length := by omega
      have pa := p.adj_getVert_succ lt
      rw [show p.length-1+1 = p.length by omega, p.getVert_length] at pa
      have he := C242.depth p hp lt.le
      have hm : p.getVert (p.length-1) ∈ E := mem_filter.mpr ⟨mem_univ _,by omega⟩
      exact ⟨_,mem_union_left _ hm,pa.symm⟩
  have bd : gammaT H ≤ (E ∪ E.image f).card :=
    Nat.sInf_le (s := {k | ∃ d, Total H d ∧ d.card = k}) ⟨_,td,rfl⟩
  change gammaT H ≤ 2 * E.card
  have hu := card_union_le E (E.image f)
  have hi : (E.image f).card ≤ E.card := card_image_le
  omega

#print axioms repair302
#print axioms result242
#print axioms result302
end Wall
