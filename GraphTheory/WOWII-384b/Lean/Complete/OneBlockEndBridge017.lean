import OneEndCompare017
import OneBlockU017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {B : Finset V} {w a b f p c x y : V} {h : ℕ}

/-- The only special points outside the blocker endpoints are chosen as
A-neighbors of tight centers, at most one per center. -/
theorem OneBlockData.cover_tight (H : OneBlockData G B w a b f p c x y h) :
    ∃ T : Finset V, T.card ≤ (tight G {a,b} B).card ∧
      special G B w ⊆ insert x (insert y T) := by
  classical
  let N := fun z : V => (Bᶜ.erase w).filter (G.Adj z)
  let L := tight G {a,b} B
  let T := L.biUnion N
  have wB : w∉B := fun m => (notMem_erase w univ) (H.res.opt.domain m)
  have ns : ∀ z∈({a,b}:Finset V), G.Adj w z := by
    intro z hz
    rcases (show z=a ∨ z=b by simpa using hz) with rfl|rfl
    · exact H.wa
    · exact H.wb
  have cardT : T.card ≤ L.card := calc
    _ ≤ ∑ s ∈ L, (N s).card := card_biUnion_le
    _ ≤ ∑ _ ∈ L, 1 := Finset.sum_le_sum (by
      intro z hz
      obtain ⟨zp,ze⟩ := mem_filter.mp hz
      have ds := d_insert G (notMem_erase w Bᶜ) z
      rw [insert_erase (mem_compl.mpr wB)] at ds
      simp [ns z zp] at ds
      change d G (Bᶜ.erase w) z ≤ 1
      omega)
    _ = _ := by simp
  refine ⟨T,cardT,?_⟩
  intro z hz
  have zi := mem_filter.mp hz
  have zb := mem_compl.mp (mem_erase.mp zi.1).2
  have hd := zi.2.trans (d_mono G (erase_subset w Bᶜ) z)
  obtain ⟨v,av,blk|⟨vp,ve⟩⟩ := special_cover G H.res.remB H.res.maxB zb hd
    (optimal_free_bounds H.res.opt).2 (fun u ub _ => H.deg u (mem_erase.mp (H.res.opt.domain ub)).1)
  · rw [H.block] at blk
    have ff := mem_singleton.mp blk; subst v
    rcases H.facts.2.2 z av with rfl|rfl|rfl
    · exact False.elim (zb H.pB)
    · simp
    · simp
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
      ⟨v,mem_filter.mpr ⟨vp,ve⟩,mem_filter.mpr ⟨zi.1,av⟩⟩))

/-- All R\A vertices outside nontight centers are either below the tight
center threshold, or free vertices with at most one neighbor off A.
The blocker mate, if free, sees only f on the B side. -/
theorem OneBlockData.classify (H : OneBlockData G B w a b f p c x y h)
    (hB : B.card=h+1) (hh : 1≤h)
    (he : (edges G (Bᶜ.erase w)).card≤h-1) :
    ∀v∈(univ.erase w : Finset V), v∉({a,b}:Finset V)\tight G {a,b} B → v∉Bᶜ.erase w →
      triangleCount G v ≤ h+1 ∨ (d G (Bᶜ.erase w)ᶜ v≤1 ∧ v≠f ∧ v≠p) := by
  classical
  let A := Bᶜ.erase w
  have wB : w∉B := fun m => notMem_erase w univ (H.res.opt.domain m)
  have abB : a∈B := H.res.opt.pins (by simp)
  have bbB : b∈B := H.res.opt.pins (by simp)
  have lo := (optimal_free_bounds H.res.opt).2
  have low : ∀ t∈B, t≠a → t≠b → d G B t ≤1 :=
    fun t tb ta tv => lo t tb (by simp [ta,tv])
  intro v vr vn va
  have vb : v∈B := by
    by_contra n
    exact va (mem_erase.mpr ⟨(mem_erase.mp vr).1,mem_compl.mpr n⟩)
  by_cases pin : v∈({a,b}:Finset V)
  · left
    have tightv : v∈tight G {a,b} B := by
      by_contra n
      exact vn (mem_sdiff.mpr ⟨pin,n⟩)
    have dd := (mem_filter.mp tightv).2
    rcases (show v=a ∨ v=b by simpa using pin) with rfl|rfl
    · exact (tight_center_count G abB bbB wB H.wa H.only low dd).trans_eq hB
    · exact (tight_center_count G bbB abB wB H.wb (fun u hu => (H.only u hu).symm)
        (fun t tb nb na => low t tb na nb) dd).trans_eq hB
  have vw : ¬G.Adj w v := fun e => pin (by simpa using H.only v e)
  have eqcomp : Aᶜ = insert w B := by
    ext t; by_cases tw : t=w <;> simp [A,tw]
  have dout : d G Aᶜ v≤1 := by
    rw [eqcomp,d_insert G wB]
    simpa [vw] using lo v vb pin
  by_cases vf : v=f
  · subst v
    have cap := cubic_triangles_le G f H.facts.2.1
    -- With just three triangles, h=1 would not suffice; in fact e(A)
    -- is not needed here. The theorem below uses h≥4.
    by_cases small : h=1
    · have cardB : B.card=2 := by omega
      have fi := H.facts.1
      have cf := H.cB
      have fpin : f∉({a,b}:Finset V) := (mem_blockers.mp (show f∈blockers G {a,b} B by simp [H.block])).2.1
      have ps := H.res.opt.pins
      have hi : insert f ({a,b}:Finset V) ⊆ B := insert_subset fi ps
      have hcount := card_le_card hi
      rw [card_insert_of_notMem fpin] at hcount
      simp [H.ab] at hcount
      omega
    · left; omega
  by_cases vp : v=p
  · subst v
    have fdeg : d G A f ≤2 := by
      have ss : A.filter (G.Adj f) ⊆ ({x,y}:Finset V) := by
        intro z hz
        obtain ⟨za,az⟩ := mem_filter.mp hz
        rcases H.facts.2.2 z az with rfl|rfl|rfl
        · exact False.elim (mem_compl.mp (mem_erase.mp za).2 H.pB)
        · simp
        · simp
      exact (card_le_card ss).trans card_le_two
    have fa : f∈Aᶜ := mem_compl.mpr (fun az => mem_compl.mp (mem_erase.mp az).2 H.facts.1)
    have cap := triangle_bound_by_witness G A p 2 dout (by
      intro z zn pz
      have eq := card_le_one.mp dout z (mem_filter.mpr ⟨mem_compl.mpr zn,pz⟩) f
        (mem_filter.mpr ⟨fa,H.fp.symm⟩)
      exact eq ▸ fdeg)
    change (edges G A).card≤_ at he
    left; omega
  exact Or.inr ⟨dout,vf,vp⟩

/-- IV.8.1, single endpoint subcase for the actual residual (not a numeric
surrogate). Only the forest bound e(A)≤h−1 from the preceding IV.7 remains
an input; the endpoint geometry, cardinalities, cubic rigidity, free/center
split, refined cover, and final extremal contradiction are all derived here. -/
theorem one_block_single_end_impossible (H : OneBlockData G B w a b f p c x y h)
    (hh : 4≤h) (hr : (univ.erase w : Finset V).card=2*h+1)
    (he : (edges G (Bᶜ.erase w)).card≤h-1)
    (na : ¬G.Adj x y) (cx : G.Adj c x) (ncy : ¬G.Adj c y) : False := by
  classical
  let A := Bᶜ.erase w
  have wB : w∉B := fun m => notMem_erase w univ (H.res.opt.domain m)
  have ac := card_erase_add_one (mem_compl.mpr wB)
  have bc := card_compl_add_card B
  have rr := card_erase_add_one (mem_univ w)
  rw [card_univ] at rr
  have mb := H.res.maxB
  have mc := H.res.maxCompl
  have bN : B.card=h+1 := by omega
  have aN : A.card=h := by change (Bᶜ.erase w).card=_; omega
  have ⟨_,_,_,endY⟩ := one_block_nonedge_end H na cx
  have yw : ¬G.Adj w y := by
    intro e
    have pn : y∈({a,b}:Finset V) := by simpa using H.only y e
    exact mem_compl.mp (mem_erase.mp H.yA).2 (H.res.opt.pins pn)
  have yN : ∀z, G.Adj y z → z∈A ∨ z=f ∨ z=p := by
    intro z az
    by_cases zb : z∈B
    · right
      rcases endY z zb az with hf|hp|⟨_,cy⟩
      · exact Or.inl hf
      · exact Or.inr hp
      · exact False.elim (ncy cy)
    · exact Or.inl (mem_erase.mpr ⟨fun e => yw (e ▸ az.symm),mem_compl.mpr zb⟩)
  have yy := (mem_erase.mp H.yA).1
  have yR : y∈(univ.erase w : Finset V) := by simp [yy]
  have ySp := only_two_forces_special G H.fy.symm (H.deg y yy) H.facts.2.1 yN yR
    (H.res.opt.domain H.facts.1) H.inj H.tri
  obtain ⟨T,ts,xcover⟩ := H.cover_tight
  refine one_end_count_contradiction G hh hr aN bN (erase_subset w Bᶜ) (by simp [H.ab])
    (filter_subset ..) ts xcover (mem_filter.mpr ⟨H.yA,ySp⟩) H.yA he (by have := H.res.positiveDefect; omega)
    H.facts.1 H.pB H.fp na ?_ yN ?_ (H.classify bN (by omega) he) H.inj H.tri
  · intro z zb fz
    exact (H.facts.2.2 z fz).resolve_left (fun e => mem_compl.mp zb (e ▸ H.pB))
  · intro z za zn
    have notsp : ¬2≤d G A z := fun hh => zn (mem_filter.mpr ⟨za,hh⟩)
    have wz : ¬G.Adj w z := fun az => mem_compl.mp (mem_erase.mp za).2
      (H.res.opt.pins (by simpa using H.only z az))
    rw [external_degree_noear wB wz]
    change d G A z≤1
    omega
#print axioms one_block_single_end_impossible
end Audit017.Unique
