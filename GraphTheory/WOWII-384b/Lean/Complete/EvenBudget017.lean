import Ear017Consequences
import PartII017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Precise two-blocker obstruction after the zero- and single-blocker
branches are discharged. This is an obstruction, not a proof that it is absent. -/
def TwoCubicObstruction (G : SimpleGraph V) (J : Finset V) (m : ℕ) : Prop :=
  ∃ A B X K : Finset V, A ∪ B = J ∧ Disjoint A B ∧ A.card=m ∧ B.card=m ∧
    Removable G A ∧ Removable G B ∧ (∀ z ∈ B, d G Aᶜ z ≤ 1) ∧
    X = A.filter (fun z => 2 ≤ d G Bᶜ z) ∧
    K = B.filter (fun z => d G univ z = 3 ∧ d G Bᶜ z = 2) ∧
    X ⊆ K.biUnion (fun z => Bᶜ.filter (G.Adj z)) ∧
    2 ≤ X.card ∧ X.card ≤ 4 ∧ K.card = 2

theorem tight_even_has_two_cubic (G : SimpleGraph V) (J : Finset V) (m : ℕ)
    (hm : 0 < m) (hc : J.card = 2*m) (hd : ∀ x ∈ J, 3 ≤ d G univ x)
    (ht : ∀ x ∈ J, 2 ≤ triangleCount G x)
    (inj : Set.InjOn (triangleCount G) (↑J))
    (cap : ∀ S ⊆ J, Removable G S → S.card ≤ m) : TwoCubicObstruction G J m := by
  classical
  obtain ⟨A,B,X,K,hAB,dis,ca,cb,ra,rb,deg,xd,kd,cov,minx,maxx,kmin,kmax⟩ :=
    Pair.partII_obstruction G J m hm hc hd ht inj cap
  have k : K.card = 2 := by
    by_contra ne
    have one : K.card = 1 := by omega
    exact Pair.partII_single_impossible G J A B X K m hc ht inj hAB dis ca cb deg xd kd cov minx one
  exact ⟨A,B,X,K,hAB,dis,ca,cb,ra,rb,deg,xd,kd,cov,minx,by omega,k⟩

/-- Canonical reduction for adjacent ears; the J-core budget controls
every removable S⊆J, not only the selected optimum; and all its vertices
have no external neighbor other than the designated common center a. -/
theorem tight_adjacent_ear_even_core (G : SimpleGraph V)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (noIso : ∀ x, 0 < d G univ x) (w v : V)
    (dw : d G univ w = 2) (dv : d G univ v = 2) (wv : G.Adj w v)
    (failure : 2*M G < t G + 1) :
    ∃ a : V, ∃ J : Finset V, ∃ m : ℕ,
    0 < m ∧ J = (univ.filter (fun x => 3 ≤ d G univ x)).erase a ∧
    a ∉ J ∧ J.card = 2*m ∧
    (∀ x ∈ J, ∀ y, G.Adj x y → y ∈ J ∨ y = a) ∧
    (∀ x ∈ J, 3 ≤ d G univ x) ∧ (∀ x ∈ J, 2 ≤ triangleCount G x) ∧
    Set.InjOn (triangleCount G) J ∧ (∀ S ⊆ J, Removable G S → S.card ≤ m) ∧
    TwoCubicObstruction G J m := by
  classical
  let R := univ.filter (fun x => 3 ≤ d G univ x)
  have hi : ∀ x ∈ R, 3 ≤ d G univ x := fun _ h => (mem_filter.mp h).2
  obtain ⟨budget,_,odd,inj⟩ := supported_ear_tight_state G supp noIso w dw (by omega)
  change 2 * M G = R.card + 1 at budget
  change R.card % 2 = 1 at odd
  change Set.InjOn (triangleCount G) R at inj
  obtain ⟨el,a,ar,nw,nv⟩ := adjacent_ears_pendant_triangle G supp R hi budget.le w v dw dv wv
  let J := R.erase a
  let m := J.card / 2
  have jR : J ⊆ R := erase_subset _ _
  have cr := card_erase_of_mem ar
  change J.card = R.card - 1 at cr
  have rpos := card_pos.mpr ⟨a,ar⟩
  have jc : J.card = 2*m := by dsimp [m]; omega
  have wr : w ∉ R := by simp [R,dw]
  have vr : v ∉ R := by simp [R,dv]
  have cover (y : V) : y ∈ R ∨ y=w ∨ y=v := by
    by_cases h : 3 ≤ d G univ y
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
    · have dlo := supported_degree_ge_two G supp noIso y
      have yl : y ∈ univ.filter (fun z => d G univ z = 2) := mem_filter.mpr ⟨mem_univ _,by omega⟩
      rw [el] at yl
      simpa using Or.inr yl
  have ext (x : V) (hx : x ∈ J) (y : V) (xy : G.Adj x y) : y ∈ J ∨ y=a := by
    by_cases ya : y=a
    · exact Or.inr ya
    left
    apply mem_erase.mpr
    refine ⟨ya,?_⟩
    rcases cover y with yr | ey | ey
    · exact yr
    · subst y
      have h : x ∈ univ.filter (G.Adj w) := mem_filter.mpr ⟨mem_univ _,xy.symm⟩
      rw [nw] at h
      rcases mem_insert.mp h with e|ha
      · exact False.elim (vr (e ▸ jR hx))
      · exact False.elim ((mem_erase.mp hx).1 (mem_singleton.mp ha))
    · subst y
      have h : x ∈ univ.filter (G.Adj v) := mem_filter.mpr ⟨mem_univ _,xy.symm⟩
      rw [nv] at h
      rcases mem_insert.mp h with e|ha
      · exact False.elim (wr (e ▸ jR hx))
      · exact False.elim ((mem_erase.mp hx).1 (mem_singleton.mp ha))
  have mp : 0 < m := by
    by_contra! bad
    have jempty : J = ∅ := card_eq_zero.mp (by omega)
    have sub : univ.filter (G.Adj a) ⊆ ({w,v} : Finset V) := by
      intro y hy
      rcases cover y with yr|ey|ey
      · have ya := (mem_filter.mp hy).2.ne'
        have yj : y ∈ J := mem_erase.mpr ⟨ya,yr⟩
        simp [jempty] at yj
      · simp [ey]
      · simp [ey]
    have low := card_le_card sub
    change d G univ a ≤ _ at low
    have := hi a ar
    have cc := card_le_two (a := w) (b := v)
    omega
  have cap (S : Finset V) (sJ : S ⊆ J) (rs : Removable G S) : S.card ≤ m := by
    have r : Removable G {w} := ear_independent_removable G (by simp) (by simpa using dw.ge)
    have rem := removable_union_cross_free G S {w} rs r (by
      intro x hx y hy e
      have ey : y = w := mem_singleton.mp hy
      subst y
      rcases ext x (sJ hx) w e with h|h
      · exact wr (jR h)
      · exact wr (h ▸ ar))
    have hs := (rem_iff_le_M G _).2 ⟨_,rem,le_rfl⟩
    have sw : Disjoint S ({w} : Finset V) := disjoint_singleton_right.mpr (fun h => wr (jR (sJ h)))
    rw [card_union_of_disjoint sw,card_singleton] at hs
    omega
  have hd : ∀ x ∈ J, 3 ≤ d G univ x := fun x h => hi x (jR h)
  have ht : ∀ x ∈ J, 2 ≤ triangleCount G x := fun x h => high_triangleCount_ge_two G supp x (hd x h)
  exact ⟨a,J,m,mp,rfl,notMem_erase _ _,jc,ext,hd,ht,inj.mono jR,cap,
    tight_even_has_two_cubic G J m mp jc hd ht (inj.mono jR) cap⟩

#print axioms tight_adjacent_ear_even_core
/-- The no-ear case gives the very same two-blocker obstruction on the
entire vertex set, without introducing a dummy vertex. -/
theorem tight_no_ear_even_core (G : SimpleGraph V)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (nonempty : Nonempty V) (hd : ∀ x, 3 ≤ d G univ x)
    (failure : 2*M G < t G + 1) :
    ∃ m : ℕ, 0 < m ∧ Fintype.card V = 2*m ∧ M G = m ∧
      Function.Injective (triangleCount G) ∧
      (∀ S : Finset V, Removable G S → S.card ≤ m) ∧ TwoCubicObstruction G univ m := by
  classical
  let m := M G
  have lb := twice_M_high G univ (fun x _ => hd x)
  rw [card_univ] at lb
  have hi : t G ≤ Fintype.card V := card_image_le
  have mc : Fintype.card V = 2*m := by change Fintype.card V = 2*M G; omega
  have hc : t G = Fintype.card V := by omega
  have inj : Set.InjOn (triangleCount G) (↑(univ : Finset V)) :=
    injOn_of_card_image_eq (by simpa [t] using hc)
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr nonempty
  have mp : 0 < m := by omega
  have ht : ∀ x ∈ (univ : Finset V), 2 ≤ triangleCount G x := fun x _ => high_triangleCount_ge_two G supp x (hd x)
  have cap (S : Finset V) (rs : Removable G S) : S.card ≤ m := (rem_iff_le_M G _).2 ⟨_,rs,le_rfl⟩
  exact ⟨m,mp,mc,rfl,(fun x y h => inj (mem_univ _) (mem_univ _) h),cap,
    tight_even_has_two_cubic G univ m mp (by simpa using mc) (fun x _ => hd x) ht inj
    (fun S _ h => cap S h)⟩

#print axioms tight_no_ear_even_core
end Audit017
