import Nonadjacent017
import EvenBudget017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Everything still needed for a nonempty supported component: the
single-ear case, or the two cubic blockers in an even core with at most
one external neighbor-site. There are no assumptions about the original
component decomposition in this interface. -/
theorem component_from_unique_and_double_blocker (G : SimpleGraph V)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (noIso : ∀ x, 0 < d G univ x) (nonempty : Nonempty V)
    (single : ∀ w : V, (∀ y, d G univ y = 2 ↔ y=w) →
      let R := univ.filter (fun x => 3 ≤ d G univ x)
      2*M G = R.card+1 → t G = R.card+1 → Set.InjOn (triangleCount G) R → False)
    (double : ∀ (J F : Finset V) (m : ℕ), F.card ≤ 1 → Disjoint J F →
      (∀ x ∈ J, ∀ y, G.Adj x y → y ∈ J ∪ F) → 0 < m → J.card = 2*m →
      (∀ x ∈ J, 3 ≤ d G univ x) → (∀ x ∈ J, 2 ≤ triangleCount G x) →
      Set.InjOn (triangleCount G) J → (∀ S ⊆ J, Removable G S → S.card ≤ m) →
      TwoCubicObstruction G J m → False) : t G + 1 ≤ 2 * M G := by
  classical
  by_contra! fail
  by_cases ear : ∃ w, d G univ w = 2
  · obtain ⟨w,dw⟩ := ear
    by_cases e2 : ∃ v, v ≠ w ∧ d G univ v = 2
    · obtain ⟨v,vw,dv⟩ := e2
      by_cases wv : G.Adj w v
      · obtain ⟨a,J,m,mp,_,an,jc,ext,hd,ht,inj,cap,ob⟩ :=
          tight_adjacent_ear_even_core G supp noIso w v dw dv wv fail
        exact double J {a} m (by simp) (disjoint_singleton_right.mpr an)
          (fun x hx y xy => by simpa [or_comm] using ext x hx y xy) mp jc hd ht inj cap ob
      · have h := strong_local_two_nonadjacent_ears G supp noIso w v dw dv vw.symm wv
        omega
    · obtain ⟨bu,tc,_,inj⟩ := supported_ear_tight_state G supp noIso w dw (by omega)
      apply single w _ bu tc inj
      intro y
      constructor
      · intro dy
        by_contra ne
        exact e2 ⟨y,ne,dy⟩
      · rintro rfl
        exact dw
  · have hd (x : V) : 3 ≤ d G univ x := by
      have dn := supported_degree_ge_two G supp noIso x
      have ne : d G univ x ≠ 2 := fun h => ear ⟨x,h⟩
      omega
    obtain ⟨m,mp,mc,_,inj,cap,ob⟩ := tight_no_ear_even_core G supp nonempty hd fail
    exact double univ ∅ m (by simp) (by simp) (by simp)
      mp (by simpa using mc) (fun x _ => hd x) (fun x _ => high_triangleCount_ge_two G supp x (hd x))
      inj.injOn (fun S _ h => cap S h) ob

#print axioms component_from_unique_and_double_blocker
end Audit017
