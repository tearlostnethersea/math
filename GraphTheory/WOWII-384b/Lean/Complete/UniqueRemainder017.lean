import SmallUnique017
import UniqueStop017
import SmallPath017
import FinalBridge017
import TripleDone017
namespace Audit017
open Finset
open scoped Classical
open Audit017.Unique
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any failure in the single-ear component yields an actual positive-defect
extremizer with one or two blockers. All d=0 cases are excluded. -/
theorem unique_remainder_normal_form (G : SimpleGraph V)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (noIso : ∀ x, 0 < d G univ x) (w : V)
    (unique : ∀ y, d G univ y = 2 ↔ y = w)
    (fail : 2*M G < t G + 1) :
    ∃ (a b : V) (h : ℕ) (B : Finset V),
      a ≠ b ∧ G.Adj w a ∧ G.Adj w b ∧ (∀ x, G.Adj w x → x = a ∨ x = b) ∧
      (∀ x, x ≠ w → 3 ≤ d G univ x) ∧
      (univ.erase w).card = 2*h+1 ∧ 3 ≤ h ∧
      Set.InjOn (triangleCount G) (univ.erase w : Finset V) ∧
      (∀ x ∈ univ.erase w, 2 ≤ triangleCount G x) ∧
      PositiveBlockerResidual G w a b h B := by
  classical
  let R := univ.filter (fun x => 3 ≤ d G univ x)
  have hDw := (unique w).2 rfl
  have deg (x : V) (hx : x ≠ w) : 3 ≤ d G univ x := by
    have h := supported_degree_ge_two G supp noIso x
    have hn : d G univ x ≠ 2 := fun h' => hx ((unique x).1 h')
    omega
  have eR : R = univ.erase w := by
    ext x
    simp [R]
    constructor
    · intro hx h
      rw [h,hDw] at hx
      omega
    · exact deg x
  have hReach : 7 ≤ (univ.erase w).card := by
    rw [← eR]
    exact unique_ear_high_order_seven G supp noIso w unique fail
  obtain ⟨hM,ht,ho,hi⟩ := supported_ear_tight_state G supp noIso w hDw (by omega)
  change 2*M G = R.card+1 at hM
  change t G = R.card+1 at ht
  change Set.InjOn (triangleCount G) R at hi
  rw [eR] at hM ht hi
  have hsize := card_erase_add_one (mem_univ w)
  rw [card_univ] at hsize
  have plus : ¬ Fintype.card V + 1 ≤ 2*M G := by omega
  let h := M G - 1
  have hR : (univ.erase w).card = 2*h+1 := by dsimp [h]; omega
  have hh : 3 ≤ h := by omega
  have he : (univ.filter (G.Adj w)).card = 2 := hDw
  obtain ⟨a,b,hab,hs⟩ := card_eq_two.mp he
  have ha : a ∈ univ.filter (G.Adj w) := hs ▸ (by simp)
  have hb : b ∈ univ.filter (G.Adj w) := hs ▸ (by simp)
  have wa := (mem_filter.mp ha).2
  have wb := (mem_filter.mp hb).2
  have on (x : V) (h : G.Adj w x) : x=a ∨ x=b := by
    have hx : x ∈ univ.filter (G.Adj w) := mem_filter.mpr ⟨mem_univ _,h⟩
    simpa [hs] using hx
  have htu : ∀ x ∈ univ.erase w, 2 ≤ triangleCount G x :=
    fun x hx => high_triangleCount_ge_two G supp x (deg x (mem_erase.mp hx).1)
  rcases unique_ear_final_reduction G hab wa wb on supp deg hh hR hi htu with
    hbnd | ⟨B,hres⟩ | ⟨he,B,o,_,_,bm,bal,sat,three⟩
  · omega
  · exact ⟨a,b,h,B,hab,wa,wb,on,deg,hR,hh,hi,htu,hres⟩
  · exact False.elim (zero_defect_three_small_impossible G hab wa wb on supp deg o sat bm bal
      (by omega) hi htu three)

universe u
/-- The only remaining proof obligations are IV.4–8 for positive defect
and one or two blockers. The final statement follows from that explicit
hypothesis; this file does not claim its discharge. -/
theorem original_from_positive_blockers {W : Type u} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hc : G.Connected) (hn : 2 < Fintype.card W)
    (finish : ∀ {V : Type u} [Fintype V] [DecidableEq V], ∀ H : SimpleGraph V,
      H.Connected → EdgeTriangle H → ∀ w a b : V, ∀ (h : ℕ) (B : Finset V),
      (∀ y, d H univ y = 2 ↔ y=w) →
      a ≠ b → H.Adj w a → H.Adj w b → (∀ x, H.Adj w x → x=a ∨ x=b) →
      (∀ x, x ≠ w → 3 ≤ d H univ x) →
      (univ.erase w).card = 2*h+1 → 3 ≤ h →
      Set.InjOn (triangleCount H) (univ.erase w : Finset V) →
      (∀ x ∈ univ.erase w, 2 ≤ triangleCount H x) →
      PositiveBlockerResidual H w a b h B → False) :
    γ G + (t G + 1)/2 ≤ Fintype.card W := by
  apply original_from_unique_ear G hc hn
  intro V _ _ H hconn he w hunique R hm ht hi
  have hDw := (hunique w).2 rfl
  have hV : 2 ≤ Fintype.card V := by
    have h := card_filter_le (s := (univ : Finset V)) (p := H.Adj w)
    change d H univ w ≤ _ at h
    rw [card_univ,hDw] at h
    exact h
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hNI (x : V) : 0 < d H univ x := by
    obtain ⟨y,hy⟩ := hconn.preconnected.exists_adj_of_nontrivial x
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  obtain ⟨a,b,h,B,hab,wa,wb,on,deg,hr,hh,hi,htri,res⟩ := unique_remainder_normal_form H
    (fun _ _ h => he h) hNI w hunique (by omega)
  exact finish H hconn he w a b h B hunique hab wa wb on deg hr hh hi htri res

#print axioms original_from_positive_blockers
#print axioms unique_remainder_normal_form
end Audit017
