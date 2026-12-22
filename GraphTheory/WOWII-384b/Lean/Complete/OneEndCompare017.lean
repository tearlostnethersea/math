import OneEnd017
import Cubic017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An endpoint adjacent to the cubic blocker f with only f,p outside A
must be special: if it too were cubic, the two distinct counts 2,3 would
force equality by the adjacent-cubic clique lemma. -/
theorem only_two_forces_special (G : SimpleGraph V) {A R : Finset V} {z f p : V}
    (hzf : G.Adj z f) (hg : 3 ≤ d G univ z) (hf : d G univ f = 3)
    (hN : ∀ y, G.Adj z y → y∈A ∨ y=f ∨ y=p)
    (hzR : z∈R) (hfR : f∈R)
    (hinj : Set.InjOn (triangleCount G) R) (ht : ∀v∈R,2≤triangleCount G v) :
    2 ≤ d G A z := by
  classical
  have sub : Aᶜ.filter (G.Adj z) ⊆ ({f,p}:Finset V) := by
    intro y hy
    have hi := mem_filter.mp hy
    rcases hN y hi.2 with ha|rfl|rfl
    · exact False.elim (mem_compl.mp hi.1 ha)
    · simp
    · simp
  have cap : d G Aᶜ z ≤ 2 := (card_le_card sub).trans (card_le_two)
  have hs := d_split G A z
  by_contra! small
  have cubic : d G univ z=3 := by omega
  have bz := cubic_triangles_le G z cubic
  have bf := cubic_triangles_le G f hf
  have vz := ht z hzR
  have vf := ht f hfR
  have ne : triangleCount G z ≠ triangleCount G f := fun e => hzf.ne (hinj hzR hfR e)
  by_cases case : triangleCount G z=3
  · exact ne (case.trans (adjacent_cubic_same_three G z f hzf cubic hf case).symm)
  · have htf : triangleCount G f=3 := by omega
    exact case (adjacent_cubic_same_three G f z hzf.symm hf cubic htf)

/-- IV.8.1 single-end case. The exchange/classification part of IV.7 supplies
the geometry hN and hClass (the latter separates the already bounded tight
centers, special leaf, isolated vertices and blocker mate from ordinary
swappables). This theorem proves the final counting contradiction, including
the sharpened threshold when the other endpoint is ordinary, rather than
assuming any global extremal vertex or triangle upper bound for A. -/
theorem one_end_count_contradiction (G : SimpleGraph V) {A B R X K L T : Finset V}
    {u z f p : V} {h : ℕ} (hh : 4≤h)
    (hR : R.card=2*h+1) (hA : A.card=h) (hB : B.card=h+1)
    (hAB : A⊆Bᶜ) (hK : K.card=2) (hL : L⊆K) (hT : T.card≤L.card)
    (hX : X⊆insert u (insert z T)) (hzX : z∈X) (hzA : z∈A)
    (hAedges : (edges G A).card≤h-1) (hBedges : (edges G B).card≤h-1)
    (hf : f∈B) (hp : p∈B) (hfp : G.Adj f p) (huz : ¬G.Adj u z)
    (hNf : ∀ y∈Bᶜ, G.Adj f y → y=u ∨ y=z)
    (hN : ∀ y, G.Adj z y → y∈A ∨ y=f ∨ y=p)
    (ho : ∀v∈A, v∉X → d G Bᶜ v≤1)
    (hClass : ∀v∈R, v∉K\L → v∉A →
      triangleCount G v ≤ h+1 ∨ (d G Aᶜ v≤1 ∧ v≠f ∧ v≠p))
    (hinj : Set.InjOn (triangleCount G) R) (hpos : ∀v∈R,2≤triangleCount G v) :
    False := by
  classical
  have fA : f∉A := fun a => mem_compl.mp (hAB a) hf
  have pA : p∉A := fun a => mem_compl.mp (hAB a) hp
  have hze := nonedge_endpoint_two G hzA fA pA hfp.ne hN (by
    intro y hy hyz hfy
    rcases hNf y (hAB hy) hfy with rfl|rfl
    · exact huz hyz.symm
    · exact hyz.ne rfl)
  let E := X.erase z ∪ (K\L)
  have e₁ := card_union_le (X.erase z) (K\L)
  change E.card ≤ _ at e₁
  have e₂ := card_erase_add_one hzX
  have e₃ := card_sdiff_add_card_eq_card hL
  have sx0 := card_le_card hX
  have si := card_insert_le u (insert z T)
  have sj := card_insert_le z T
  have sx : X.card ≤ 2+L.card := by omega
  have eSmall : E.card < R.card := by omega
  obtain ⟨v,hv,hvCount⟩ := large_count_after_exceptions (triangleCount G) R E hinj hpos eSmall
  obtain ⟨vr,ve⟩ := mem_sdiff.mp hv
  have vc : v∉K\L := fun g => ve (mem_union_right _ g)
  have vx : v∉X.erase z := fun g => ve (mem_union_left _ g)
  have bound : 2*h-1 ≤ triangleCount G v := by omega
  have vz : v≠z := by intro e; subst v; omega
  by_cases va : v∈A
  · have noX : v∉X := fun g => vx (mem_erase.mpr ⟨vz,g⟩)
    have reg := ho v va noX
    by_cases adj : G.Adj v f
    · rcases hNf v (hAB va) adj.symm with vu|vz'
      · subst v
        have hX' : X⊆insert z T := by
          intro y hy
          exact (mem_insert.mp (hX hy)).resolve_left (fun eq => noX (eq ▸ hy))
        have sx' := card_le_card hX'
        have high : 2*h ≤ triangleCount G u := by omega
        have strict := ordinary_endpoint_strict G hf reg (by
          intro y hy hxy hfy
          rcases hNf y hy hfy with rfl|rfl
          · exact hxy.ne rfl
          · exact huz hxy)
        omega
      · exact vz vz'
    · have hb := triangle_bound_of_missing G B v f p hf hp hfp adj reg
      omega
  · rcases hClass v vr vc va with small|⟨out,vf,vp⟩
    · omega
    · have nvz : ¬G.Adj v z := by
        intro e
        exact (hN v e.symm).elim va (fun g => g.elim vf vp)
      have cap := swappable_omitting_cap G hzA nvz out
      omega
#print axioms only_two_forces_special
#print axioms one_end_count_contradiction
end Audit017.Unique
