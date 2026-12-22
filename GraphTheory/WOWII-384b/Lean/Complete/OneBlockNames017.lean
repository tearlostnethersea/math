import OneBlockForest017
import PartIIEnd017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extract all three blocker neighbors from the positive residual. The pair x,y
is fixed before and independently of any proposed swap leaf. -/
theorem one_block_named (G : SimpleGraph V) {B : Finset V} {w a b : V} {h : ℕ}
    (R : PositiveBlockerResidual G w a b h B) (jc : (blockers G {a,b} B).card=1)
    (ab : a ≠ b) (wa : G.Adj w a) (wb : G.Adj w b)
    (only : ∀ v, G.Adj w v → v=a ∨ v=b)
    (supp : ∀ u v, G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (deg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u) :
    ∃ f p x y, blockers G {a,b} B={f} ∧
      B.filter (G.Adj f)={p} ∧ (Bᶜ.erase w).filter (G.Adj f)={x,y} ∧ x ≠ y ∧
      (∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
        OneBlockData G B w a b f p c x y h) := by
  classical
  obtain ⟨f,bf⟩ := card_eq_one.mp jc
  have j : f∈blockers G {a,b} B := by simp [bf]
  obtain ⟨fb,fp,degf,pos⟩ := mem_blockers.mp j
  have db : d G B f=1 := by have bound := (optimal_free_bounds R.opt).2 f fb fp; omega
  obtain ⟨p,bn⟩ := card_eq_one.mp db
  have pM : p∈B.filter (G.Adj f) := by simp [bn]
  have wB : w∉B := fun m => notMem_erase w _ (R.opt.domain m)
  have wf : ¬G.Adj w f := by intro v; rcases only f v with eq|eq <;> exact fp (by simp [eq])
  have da : d G (Bᶜ.erase w) f=2 := by
    have e := d_split G B f
    rw [external_degree_noear wB wf] at e
    omega
  obtain ⟨x,y,xy,eA⟩ := card_eq_two.mp da
  have xm : x∈(Bᶜ.erase w).filter (G.Adj f) := by simp [eA]
  have ym : y∈(Bᶜ.erase w).filter (G.Adj f) := by simp [eA]
  refine ⟨f,p,x,y,bf,bn,eA,xy,?_⟩
  intro c cb cp cf cn dc
  exact ⟨R,bf,deg,ab,wa,wb,only,supp,inj,tri,cb,cp,cf,cn,dc,(mem_filter.mp pM).1,(mem_filter.mp pM).2,
    (mem_filter.mp xm).1,(mem_filter.mp ym).1,(mem_filter.mp xm).2,(mem_filter.mp ym).2,xy⟩

/-- Once the two-tight-center exchange excludes two exterior specials, |X|≤3,
and e(A)≤h; if x,y are nonadjacent, e(A)≤h-1. -/
theorem one_block_sparse_specials (G : SimpleGraph V) {A X : Finset V} {x y : V} {h : ℕ}
    (size : A.card=h) (pos : 1≤h) (Xsub : X ⊆ A)
    (low : ∀ z∈A, z ∉ X → d G A z ≤ 1) (xy : x≠y)
    (few : (X \ {x,y}).card ≤ 1) :
    X.card≤3 ∧ (edges G A).card ≤ h ∧ (¬G.Adj x y → (edges G A).card<h) := by
  classical
  have us : X ⊆ (X \ {x,y}) ∪ {x,y} := by intro z hz; by_cases m : z∈({x,y}:Finset V); exact mem_union_right _ m; exact mem_union_left _ (mem_sdiff.mpr ⟨hz,m⟩)
  have un := card_union_le (X \ {x,y}) ({x,y}:Finset V)
  rw [card_pair xy] at un
  have cap : X.card≤3 := by have q := card_le_card us; omega
  by_cases small : X.card ≤ 2
  · have p := edges_few_special G A X small low A Subset.rfl (card_pos.mp (by omega))
    exact ⟨cap,by omega,fun _ => by omega⟩
  have three : X.card =3 := by omega
  have e := edge_bound_from_high_subset G A X Xsub low
  have eb := edges_le_choose G X
  rw [three] at eb
  have ecap : (edges G X).card ≤ 3 := by simpa using eb
  refine ⟨cap,by omega,?_⟩
  intro na
  have isub : ({x,y}:Finset V) ∩ X ⊆ {x,y} := inter_subset_left
  have cI := card_le_card isub
  rw [card_pair xy] at cI
  have cU : (({x,y}:Finset V) ∩ X).card = 2 := by
    have q := card_sdiff_add_card_inter X ({x,y}:Finset V)
    rw [inter_comm X] at q
    omega
  have Usub : ({x,y}:Finset V) ⊆ X := by
    have eq := eq_of_subset_of_card_le isub (by rw [card_pair xy,cU])
    intro v vm
    exact (mem_inter.mp (eq ▸ vm)).2
  have notmax : (edges G X).card ≠ 3 := by
    intro maxed
    have full := isClique_of_edges_card_max G X (by simp [three,maxed])
    exact na (full (Usub (by simp)) (Usub (by simp)) xy)
  omega

#print axioms one_block_named
#print axioms one_block_sparse_specials
end Audit017.Unique
