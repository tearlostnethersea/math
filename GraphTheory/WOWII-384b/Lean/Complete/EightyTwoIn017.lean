import EightyTwoOut017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restricted special cover when one blocker endpoint is ordinary. It is
not counted as an eligible endpoint. A tight center seeing this endpoint
also cannot cover any special point. -/
theorem iv82_inside_cover (G : SimpleGraph V) {B : Finset V} {w a b f x : V} {h : ℕ}
    (res : PositiveBlockerResidual G w a b h B) (block : blockers G {a,b} B = {f})
    (deg : ∀ y, y≠w → 3 ≤ d G univ y) (wp : ∀ y, G.Adj w y ↔ y ∈ ({a,b}:Finset V))
    (xA : x∈Bᶜ.erase w) (xf : G.Adj x f) (xord : x∉special G B w) :
    (special G B w).card ≤ 1+(tight G {a,b} B).card ∧
    ((∀ t∈tight G {a,b} B, G.Adj x t) → (special G B w).card ≤ 1) := by
  classical
  let A := Bᶜ.erase w
  let U := A.filter (G.Adj f)
  let X := special G B w
  let T := tight G {a,b} B
  let C := fun y : V => A.filter (G.Adj y)
  have wB : w∉B := fun hw => notMem_erase w univ (res.opt.domain hw)
  have low := (optimal_free_bounds res.opt).2
  have jf : f∈blockers G {a,b} B := by simp [block]
  obtain ⟨fB,fP,d3f,dfpos⟩ := mem_blockers.mp jf
  have wf : ¬G.Adj w f := fun e => fP ((wp f).1 e)
  have xm : x ∈ U := mem_filter.mpr ⟨xA,xf.symm⟩
  have us : U.card=2 := by
    have ee := d_split G B f
    have df := low f fB fP
    have eq := external_degree_noear wB wf
    change d G (Bᶜ.erase w) f = 2
    omega
  have ue : (U.erase x).card=1 := by rw [card_erase_of_mem xm,us]
  have cover {y : V} (hy : y ∈ X) : y∈U.erase x ∨ ∃ t∈T, y∈C t := by
    obtain ⟨yA,dy⟩ := mem_filter.mp hy
    obtain ⟨t,ty,tf|⟨tp,dt⟩⟩ := special_cover G res.remB res.maxB
      (mem_compl.mp (mem_erase.mp yA).2) (dy.trans (d_mono G (erase_subset w Bᶜ) y)) low
      (fun u ub _ => deg u (mem_erase.mp (res.opt.domain ub)).1)
    · rw [block] at tf
      exact Or.inl (mem_erase.mpr ⟨fun e => xord (e ▸ hy), mem_filter.mpr ⟨yA,mem_singleton.mp tf ▸ ty⟩⟩)
    · exact Or.inr ⟨t,mem_filter.mpr ⟨tp,dt⟩,mem_filter.mpr ⟨yA,ty⟩⟩
  have small (t : V) (ht : t ∈ T) : (C t).card=1 := by
    obtain ⟨tp,dt⟩ := mem_filter.mp ht
    have de := d_insert G (notMem_erase w Bᶜ) t
    rw [insert_erase (mem_compl.mpr wB)] at de
    simp [(wp t).2 tp] at de
    change d G (Bᶜ.erase w) t=1; omega
  constructor
  · have sub : X ⊆ (U.erase x) ∪ T.biUnion C := by
      intro y hy
      rcases cover hy with r|r
      · exact mem_union_left _ r
      · exact mem_union_right _ (mem_biUnion.mpr r)
    have bd : (T.biUnion C).card ≤ T.card := calc
      _ ≤ ∑ i∈T, (C i).card := card_biUnion_le
      _ = ∑ _ ∈ T, 1 := sum_congr rfl small
      _ = _ := by simp
    have hh := (card_le_card sub).trans (card_union_le ..)
    change X.card ≤ 1+T.card; omega
  · intro allT
    have sub : X ⊆ U.erase x := by
      intro y hy
      rcases cover hy with r|⟨t,tm,yt⟩
      · exact r
      · have xt : x∈C t := mem_filter.mpr ⟨xA,(allT t tm).symm⟩
        have eq := card_le_one.mp (small t tm).le y yt x xt
        exact False.elim (xord (eq ▸ hy))
    exact (card_le_card sub).trans ue.le

/-- When an internal ordinary point reaches the extremal threshold, the
only possible B consists of the two prescribed edges ab, fp and isolates.
Moreover h=4, and there is no tight center. -/
theorem iv82_ordinary_in_reduces_to_four (G : SimpleGraph V) {B : Finset V}
    {w a b f p x : V} {h : ℕ} (ab : G.Adj a b)
    (res : PositiveBlockerResidual G w a b h B) (block : blockers G {a,b} B = {f})
    (hB : B.card=h+1) (hh : 4 ≤ h) (deg : ∀ y, y≠w → 3 ≤ d G univ y)
    (wp : ∀ y, G.Adj w y ↔ y ∈ ({a,b}:Finset V))
    (pB : p∈B) (fp : G.Adj f p)
    (exc : ∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
      ∀ i∈Bᶜ.erase w, G.Adj f i → G.Adj c i → OneExceptional G B w a b f c)
    (xA : x ∈ Bᶜ.erase w) (xord : x∉special G B w) (xf : G.Adj x f)
    (need : 2*h+(tight G {a,b} B).card ≤ triangleCount G x+(special G B w).card) :
    h=4 ∧ (edges G B).card=2 ∧ (special G B w).card=1 ∧ tight G {a,b} B=∅ ∧
      (∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=0) := by
  classical
  have low := (optimal_free_bounds res.opt).2
  have jf : f∈blockers G {a,b} B := by simp [block]
  obtain ⟨fB,fP,d3f,dfpos⟩ := mem_blockers.mp jf
  have wB : w∉B := fun hw => notMem_erase w univ (res.opt.domain hw)
  have xB := mem_compl.mp (mem_erase.mp xA).2
  have wx : ¬G.Adj w x := fun e => xB (res.opt.pins ((wp x).1 e))
  have ord : d G Bᶜ x ≤ 1 := by
    rw [external_degree_noear wB wx]; by_contra! n; exact xord (mem_filter.mpr ⟨xA,n⟩)
  obtain ⟨cv,cv'⟩ := iv82_inside_cover G res block deg wp xA xf xord
  have pos := res.positiveDefect
  have high : 2*h-1 ≤ triangleCount G x := by omega
  have aB := res.opt.pins (show a∈({a,b}:Finset V) by simp)
  have bB := res.opt.pins (show b∈({a,b}:Finset V) by simp)
  have xa : G.Adj x a := by
    by_contra no
    have bd := triangle_bound_of_missing G B x a b aB bB ab no ord; omega
  have xb : G.Adj x b := by
    by_contra no
    have bd := triangle_bound_of_missing G B x b a bB aB ab.symm no ord; omega
  have xt (t : V) (tp : t∈({a,b}:Finset V)) : G.Adj x t := by
    simp only [mem_insert,mem_singleton] at tp
    rcases tp with rfl|rfl <;> assumption
  have sc := cv' (fun t ht => xt t (mem_filter.mp ht).1)
  have bound := triangle_atmost_one_outside G B x ord
  have empty : tight G {a,b} B=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    have tc := card_pos.mpr (show (tight G {a,b} B).Nonempty from ⟨t,ht⟩)
    obtain ⟨z,zB,xz,_,see⟩ := saturated_ordinary G ⟨a,aB⟩ ord (by omega)
    have zw : z≠w := fun e => wx (e ▸ xz.symm)
    obtain ⟨tp,dt⟩ := mem_filter.mp ht
    have sz := d_insert G (notMem_erase w Bᶜ) t
    rw [insert_erase (mem_compl.mpr wB)] at sz
    simp [(wp t).2 tp] at sz
    have lo : 2≤d G (Bᶜ.erase w) t := one_lt_card.mpr
      ⟨x,mem_filter.mpr ⟨xA,(xt t tp).symm⟩,z,mem_filter.mpr
      ⟨mem_erase.mpr ⟨zw,mem_compl.mpr zB⟩,(see t (res.opt.pins tp)).2.symm⟩,xz.ne⟩
    omega
  have noSwap (c : V) (cB : c∈B) (cP : c∉({a,b}:Finset V)) (cf : c≠f) (cp : c≠p) :
      d G B c=0 := by
    have hd := low c cB cP
    by_contra! e
    have dc : d G B c=1 := by omega
    have nc : ¬ G.Adj x c := by
      intro xc
      obtain ⟨t,tp,_,_,dt,_⟩ := exc c cB cP cf cp dc x xA xf.symm xc.symm
      have tm : t∈tight G {a,b} B := mem_filter.mpr ⟨tp,dt⟩
      simp [empty] at tm
    obtain ⟨r,rm⟩ := card_pos.mp (show 0 < d G B c by omega)
    have bd := triangle_bound_of_missing G B x c r cB (mem_filter.mp rm).1 (mem_filter.mp rm).2 nc ord
    omega
  have edge2 : (edges G B).card≤2 := by
    by_contra! e
    obtain ⟨c,cB,cP,cf,cp,dc⟩ := iv82_exists_swappable G fB pB fp fP low e
    have := noSwap c cB cP cf cp
    omega
  exact ⟨by omega,by omega,by omega,empty,noSwap⟩
#print axioms iv82_inside_cover
#print axioms iv82_ordinary_in_reduces_to_four
end Audit017.Unique
