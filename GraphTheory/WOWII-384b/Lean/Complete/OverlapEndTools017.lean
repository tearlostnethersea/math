import EarDoubleData017
import EarSaturation017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Asymmetric saturation in IV.5.1: it is the exterior witness, not necessarily
the ordinary point, that misses b. -/
theorem external_missing_saturation (G : SimpleGraph V) {B : Finset V} {x y b : V} {h : ℕ}
    (card : B.card=h+1) (ec : (edges G B).card < h)
    (bB : b ∈ B) (yb : y ∉ B) (xy : G.Adj x y) (miss : ¬G.Adj y b)
    (one : d G Bᶜ x ≤ 1) (large : 2*h-1 ≤ triangleCount G x) :
    (edges G B).card=h-1 ∧ ∀ u ∈ B.erase b, G.Adj x u ∧ G.Adj y u := by
  classical
  let I := B.filter (G.Adj x)
  let N := univ.filter (G.Adj x)
  let K := I.filter (G.Adj y)
  have sub : N ⊆ insert y I := by
    intro u un
    have xu := (mem_filter.mp un).2
    by_cases ub : u ∈ B
    · exact mem_insert_of_mem (mem_filter.mpr ⟨ub,xu⟩)
    · exact mem_insert.mpr (Or.inl (card_le_one.mp one u (mem_filter.mpr ⟨mem_compl.mpr ub,xu⟩)
        y (mem_filter.mpr ⟨mem_compl.mpr yb,xy⟩)))
  have ki : K ⊆ B.erase b := by
    intro u hu
    obtain ⟨ui,yu⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨fun e => miss (e ▸ yu),(mem_filter.mp ui).1⟩
  have hk := card_le_card ki
  have bk := card_erase_add_one bB
  have tl := ((triangle_le_edges G x).trans (card_le_card (edges_mono G sub))).trans (edges_insert_le G I y)
  change triangleCount G x ≤ (edges G I).card + K.card at tl
  have ib := card_le_card (edges_mono G (show I ⊆ B from filter_subset _ _))
  have same := eq_of_subset_of_card_le ki (by omega)
  refine ⟨by omega,?_⟩
  intro u hu
  have ku := same.symm ▸ hu
  exact ⟨(mem_filter.mp (mem_filter.mp ku).1).2,(mem_filter.mp ku).2⟩

/-- If every free non-partner misses its unique possible internal edge, then
the only B-edges are the center-center edge and the two blocker edges. -/
theorem no_swappable_three_edges (G : SimpleGraph V) {B : Finset V} {l r b p f q : V}
    (pB : p ∈ B) (qB : q ∈ B) (bB : b ∈ B) (fB : f ∈ B)
    (bp : G.Adj b p) (fq : G.Adj f q) (_bf : b ≠ f)
    (bfree : b ∉ ({l,r}:Finset V)) (ffree : f ∉ ({l,r}:Finset V))
    (low : ∀ u ∈ B, u ∉ ({l,r}:Finset V) → d G B u ≤ 1)
    (zero : ∀ u ∈ B, u ∉ ({l,r}:Finset V) → u ∉ ({b,p,f,q}:Finset V) → d G B u ≠ 1) :
    (edges G B).card ≤ 3 := by
  classical
  let F : Finset (Finset V) := {{l,r},{b,p},{f,q}}
  have sub : edges G B ⊆ F := by
    intro e he
    obtain ⟨hc,es⟩ := mem_filter.mp he
    have cl := SimpleGraph.mem_cliqueFinset_iff.mp hc
    obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp cl.card_eq
    have uB := es (show u ∈ ({u,v}:Finset V) by simp)
    have vB := es (show v ∈ ({u,v}:Finset V) by simp)
    have adj : G.Adj u v := cl.isClique (by simp) (by simp) uv
    have force : ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B, i ∉ ({l,r}:Finset V) → G.Adj i j → G.Adj i k → j=k := by
      intro i ib j jb k kb free ij ik
      exact card_le_one.mp (low i ib free) j (mem_filter.mpr ⟨jb,ij⟩) k (mem_filter.mpr ⟨kb,ik⟩)
    by_cases ub : u=b
    · subst u; have vp := force b bB v vB p pB bfree adj bp; simp [vp,F]
    by_cases vb : v=b
    · subst v; have up := force b bB u uB p pB bfree adj.symm bp; simp [up,F,pair_comm p b]
    by_cases uf : u=f
    · subst u; have vq := force f fB v vB q qB ffree adj fq; simp [vq,F]
    by_cases vf : v=f
    · subst v; have uq := force f fB u uB q qB ffree adj.symm fq; simp [uq,F,pair_comm q f]
    have cen : ∀ i ∈ B, ∀ j ∈ B, i≠b → i≠f → j≠b → j≠f → G.Adj i j → i ∈ ({l,r}:Finset V) := by
      intro i ib j jb inb inf jnb jnf ij
      by_contra ip
      by_cases eq : i=p
      · subst i; exact jnb (force p ib j jb b bB ip ij bp.symm)
      by_cases eq' : i=q
      · subst i; exact jnf (force q ib j jb f fB ip ij fq.symm)
      have z := zero i ib ip (by simp [inb,inf,eq,eq'])
      have e := low i ib ip
      have po : 0 < d G B i := card_pos.mpr ⟨j,mem_filter.mpr ⟨jb,ij⟩⟩
      omega
    have uc := cen u uB v vB ub uf vb vf adj
    have vc := cen v vB u uB vb vf ub uf adj.symm
    simp only [mem_insert,mem_singleton] at uc vc
    rcases uc with rfl|rfl <;> rcases vc with rfl|rfl <;> simp_all [F,pair_comm]
  have cap : F.card ≤ 3 := by
    change (insert _ (insert _ (singleton _ : Finset (Finset V)))).card ≤ 3
    exact (card_insert_le ..).trans (by have e := card_le_two (a:=({b,p}:Finset V)) (b:=({f,q}:Finset V)); omega)
  exact (card_le_card sub).trans cap

#print axioms external_missing_saturation
#print axioms no_swappable_three_edges
theorem narrow_spike_precise (G : SimpleGraph V) {A : Finset V} {z b p : V}
    (_za : z ∈ A) (_bz : G.Adj z b)
    (outside : ∀ u ∉ A, G.Adj z u → u=b ∨ u=p)
    (no_common : ∀ u ∈ A, G.Adj z u → ¬ G.Adj b u) : triangleCount G z ≤ (edges G (A.filter (G.Adj z))).card + d G A z + 1 := by
  classical
  let I := A.filter (G.Adj z)
  let N := univ.filter (G.Adj z)
  have sub : N ⊆ insert b (insert p I) := by
    intro u un
    obtain ⟨_,zu⟩ := mem_filter.mp un
    by_cases ua : u ∈ A
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨ua,zu⟩))
    rcases outside u ua zu with rfl|rfl <;> simp
  have fi : (insert p I).filter (G.Adj b) ⊆ {p} := by
    intro u hu
    obtain ⟨un,bu⟩ := mem_filter.mp hu
    rcases mem_insert.mp un with rfl|ui
    · simp
    · exact False.elim (no_common u (mem_filter.mp ui).1 (mem_filter.mp ui).2 bu)
  have i1 : d G (insert p I) b ≤ 1 := by simpa [d] using card_le_card fi
  have ip : d G I p ≤ I.card := card_filter_le _ _
  have small := edges_insert_le G I p
  have big := ((triangle_le_edges G z).trans (card_le_card (edges_mono G sub))).trans
    (edges_insert_le G (insert p I) b)
  change triangleCount G z ≤ (edges G I).card + I.card + 1
  omega


/-- A triangle in A would make all three of its vertices special. Thus ≤3
special vertices which do not form a triangle leave every internal neighborhood
independent, even if the rest of A is large. -/
theorem three_special_no_local_edge (G : SimpleGraph V) {A X : Finset V} {z : V} (za : z ∈ A)
    (xDef : ∀ u ∈ A, 2 ≤ d G A u → u ∈ X)
    (x3 : X.card ≤ 3) (ncl : ¬ G.IsNClique 3 X) : edges G (A.filter (G.Adj z))=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hc,es⟩ := mem_filter.mp he
  have cl := SimpleGraph.mem_cliqueFinset_iff.mp hc
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp cl.card_eq
  obtain ⟨ua,zu⟩ := mem_filter.mp (es (show u ∈ ({u,v}:Finset V) by simp))
  obtain ⟨va,zv⟩ := mem_filter.mp (es (show v ∈ ({u,v}:Finset V) by simp))
  have ad := cl.isClique (show u ∈ ({u,v}:Finset V) by simp) (show v ∈ ({u,v}:Finset V) by simp) uv
  have UX := xDef u ua (witness2 G A u z v za va zv.ne zu.symm ad)
  have VX := xDef v va (witness2 G A v z u za ua zu.ne zv.symm ad.symm)
  have ZX := xDef z za (witness2 G A z u v ua va uv zu zv)
  have eq : ({z,u,v}:Finset V)=X := eq_of_subset_of_card_le
    (insert_subset ZX (insert_subset UX (singleton_subset_iff.mpr VX)))
    (by rw [card_triple_eq_three_iff.mpr ⟨zu.ne,zv.ne,uv⟩]; exact x3)
  exact ncl (eq ▸ SimpleGraph.is3Clique_triple_iff.mpr ⟨zu,zv,ad⟩)

#print axioms three_special_no_local_edge
end Audit017.Unique
