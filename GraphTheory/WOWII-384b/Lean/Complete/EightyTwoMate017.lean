import EightyTwoFour017
import PartIIEnd017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All extremal prerequisites of the last line of IV.8.2 are consequences of
p reaching the required threshold, not assumptions about the extremal graph. -/
theorem iv82_mate_threshold (G : SimpleGraph V) {B : Finset V} {w a b f p u v : V} {h : ℕ}
    (res : PositiveBlockerResidual G w a b h B) (block : blockers G {a,b} B={f})
    (hh : 4≤h) (ac : (Bᶜ.erase w).card=h) (wp : ∀ y, G.Adj w y ↔ y ∈ ({a,b}:Finset V))
    (pP : p∉({a,b}:Finset V))
    (nB : B.filter (G.Adj f)={p}) (nA : (Bᶜ.erase w).filter (G.Adj f)={u,v}) (uv : u≠v)
    (s3 : (special G B w).card≤3) (outside : ((special G B w) \ {u,v}).card≤1)
    (eA : (edges G (Bᶜ.erase w)).card≤h)
    (need : 2*h+(tight G {a,b} B).card≤triangleCount G p+(special G B w).card) :
    h=4 ∧ (edges G (Bᶜ.erase w)).card=4 ∧ (special G B w).card=3 ∧
      (tight G {a,b} B).card=1 ∧
      ({u,v}:Finset V) ⊆ special G B w ∧ G.IsClique (special G B w) ∧
      (∀ y∈Bᶜ.erase w,G.Adj p y) ∧ triangleCount G f=3 := by
  classical
  let A := Bᶜ.erase w
  let X := special G B w
  let N := A.filter (G.Adj p)
  have jf : f∈blockers G {a,b} B := by simp [block]
  obtain ⟨fB,fP,d3f,dfpos⟩ := mem_blockers.mp jf
  have pm : p∈B.filter (G.Adj f) := by simp [nB]
  obtain ⟨pB,fp⟩ := mem_filter.mp pm
  have pLow := (optimal_free_bounds res.opt).2 p pB pP
  have pw : ¬G.Adj p w := fun e => pP ((wp p).1 e.symm)
  have cover : univ.filter (G.Adj p) ⊆ insert f N := by
    intro y ym
    have py := (mem_filter.mp ym).2
    by_cases yB : y∈B
    · exact mem_insert.mpr (Or.inl (card_le_one.mp pLow y (mem_filter.mpr ⟨yB,py⟩)
        f (mem_filter.mpr ⟨fB,fp.symm⟩)))
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => pw (e ▸ py),mem_compl.mpr yB⟩,py⟩)
  have nsub : N ⊆ A := filter_subset _ _
  have ne := card_le_card (edges_mono G nsub)
  have nb := (triangle_le_edges G p).trans ((card_le_card (edges_mono G cover)).trans (edges_insert_le G N f))
  have df := d_mono G nsub f
  have fa : d G A f=2 := by change ((Bᶜ.erase w).filter (G.Adj f)).card=2; rw [nA,card_pair uv]
  have sv := res.cover
  simp only [block,card_singleton,Nat.mul_one] at sv
  change (edges G A).card≤h at eA
  have eqh : h=4 := by omega
  have eqe : (edges G A).card=4 := by omega
  have low (z : V) (za : z∈A) (zx : z∉X) : d G A z≤1 := by
    by_contra! n
    exact zx (mem_filter.mpr ⟨za,n⟩)
  have xs : X.card=3 := by
    change X.card≤3 at s3
    by_contra! no
    have pp := edges_few_special G A X (by omega) low A Subset.rfl (card_pos.mp (by change 0<(Bᶜ.erase w).card; omega))
    change A.card=h at ac
    omega
  change (special G B w).card=3 at xs
  have tl : (tight G {a,b} B).card=1 := by omega
  have ee : (edges G N).card=4 := by omega
  have Nfull : N=A := by
    apply eq_of_subset_of_card_le nsub
    by_contra! lt
    change A.card=h at ac
    have sm : N.card≤3 := by omega
    have bd := (edges_le_choose G N).trans (Nat.choose_le_choose 2 sm)
    change (edges G N).card≤3 at bd
    omega
  have see (y : V) (ym : y∈A) : G.Adj p y := (mem_filter.mp (Nfull.symm ▸ ym)).2
  have full : G.IsClique X := by
    have bd := edge_bound_from_high_subset G A X (filter_subset _ _) low
    have xx : X.card=3 := xs
    change A.card=h at ac
    apply isClique_of_edges_card_max
    rw [xx]
    change 3 ≤ (edges G X).card
    omega
  have Usub : ({u,v}:Finset V) ⊆ X := by
    have dI := card_sdiff_add_card_inter X ({u,v}:Finset V)
    have isub : X ∩ {u,v} ⊆ {u,v} := inter_subset_right
    have Uc := card_pair uv
    change (X \ {u,v}).card≤1 at outside
    change X.card=3 at xs
    have eq := eq_of_subset_of_card_le isub (by omega)
    exact fun i im => (mem_inter.mp (eq.symm ▸ im)).1
  have fcount : triangleCount G f=3 := by
    let S := univ.filter (G.Adj f)
    have wm : ¬ G.Adj f w := fun e => fP ((wp f).1 e.symm)
    have eq : S=insert p {u,v} := by
      ext y
      by_cases yB : y∈B
      · have rr : G.Adj f y ↔ y=p := by
          have hh' := Finset.ext_iff.mp nB y
          simpa [yB] using hh'
        have yu : y≠u := by
          have m : u∈A.filter (G.Adj f) := by simp [A,nA]
          exact fun e => mem_compl.mp (mem_erase.mp (mem_filter.mp m).1).2 (e ▸ yB)
        have yv : y≠v := by
          have m : v∈A.filter (G.Adj f) := by simp [A,nA]
          exact fun e => mem_compl.mp (mem_erase.mp (mem_filter.mp m).1).2 (e ▸ yB)
        simp [S,rr,yu,yv]
      · have yp : y≠p := fun e => yB (e ▸ pB)
        by_cases yw : y=w
        · subst y
          have wn : w ∉ ({u,v}: Finset V) := by rw [← nA]; simp
          simp only [mem_insert,mem_singleton] at wn
          simp [S,wm,yp,not_or.mp wn]
        · have rr := Finset.ext_iff.mp nA y
          simp [yB,yw] at rr
          simpa [S,yp] using rr
    have uv' := full (Usub (by simp)) (Usub (by simp)) uv
    have ua : u ∈ A := by
      have m : u∈A.filter (G.Adj f) := by simp [A,nA]
      exact (mem_filter.mp m).1
    have va : v ∈ A := by
      have m : v∈A.filter (G.Adj f) := by simp [A,nA]
      exact (mem_filter.mp m).1
    have cl : G.IsClique S := by
      rw [eq]
      intro i hi j hj ij
      simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first
        | exact False.elim (ij rfl)
        | exact see _ ua
        | exact (see _ ua).symm
        | exact see _ va
        | exact (see _ va).symm
        | exact uv'
        | exact uv'.symm
    have bd : S.powersetCard 2 ⊆ edges G S := by
      intro e he
      obtain ⟨es,ec⟩ := mem_powersetCard.mp he
      exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨cl.subset es,ec⟩,es⟩
    have le := card_le_card bd
    have suc : S.card=3 := d3f
    rw [card_powersetCard,suc] at le
    change 3≤(edges G S).card at le
    rw [triangle_eq_edges]
    have upper := cubic_triangles_le G f d3f
    rw [triangle_eq_edges] at upper
    exact le_antisymm upper le
  exact ⟨eqh,eqe,xs,tl,Usub,full,see,fcount⟩
#print axioms iv82_mate_threshold
end Audit017.Unique
