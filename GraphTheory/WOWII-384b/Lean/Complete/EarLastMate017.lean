import EarDisjointPath017
import EarMateTwo017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Once A is the path x-z-u-y, the fifth B vertex cannot be isolated and
cannot be p. Consequently the fifth vertex is q and p is a center. -/
theorem ear_terminal_mate_layout (G : SimpleGraph V) {B U W : Finset V}
    {w l r b p f q x y z u : V}
    (D : EarDoubleData G B w l r 4 b p f q U W)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ k ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G k)
    (wo : ∀ k, G.Adj w k → k=l ∨ k=r) (dis : Disjoint U W)
    (eA : Bᶜ.erase w={x,z,y,u}) (eU : U={y,u}) (eW : W={x,z})
    (uy : G.Adj u y) (xz : x ≠ z)
    (see : ∀ k ∈ B.erase b, G.Adj x k ∧ G.Adj z k)
    (edges3 : (edges G (Bᶜ.erase w)).card=3) :
    q ∉ ({l,r}:Finset V) ∧ p ∈ ({l,r}:Finset V) ∧ B={l,r,b,f,q} := by
  classical
  let A := Bᶜ.erase w
  let P : Finset V := {l,r}
  have o := D.res.opt
  have F := disjoint_facts G D inj lo
  have H := D.shape b F.bB F.bP
  have noear : ∀ c ∉ P, ¬ G.Adj c w := by
    intro c cp cw; exact cp (by simpa [P] using wo c cw.symm)
  have low := (optimal_free_bounds o).2
  have B5 := D.cardB
  have xW : x∈W := by simp [eW]
  have zW : z∈W := by simp [eW]
  have yU : y∈U := by simp [eU]
  have uU : u∈U := by simp [eU]
  have bf := H.diff.2.1
  have pP : p ∈ P := by
    by_contra pp
    have npq : p≠q := by
      intro e
      have fP : G.Adj p f := e ▸ D.fq.symm
      have eq := card_le_one.mp (low p D.pB pp) b (mem_filter.mpr ⟨F.bB,D.bp.symm⟩) f (mem_filter.mpr ⟨F.fB,fP⟩)
      exact bf eq
    have onlyB : ∀ k∈B, G.Adj p k → k=b := fun k kb pk => card_le_one.mp (low p D.pB pp)
      k (mem_filter.mpr ⟨kb,pk⟩) b (mem_filter.mpr ⟨F.bB,D.bp.symm⟩)
    have pxz := see p (mem_erase.mpr ⟨D.bp.ne.symm,D.pB⟩)
    have py : p≠y := fun e => mem_compl.mp (H.UA yU) (e ▸ D.pB)
    have pu : p≠u := fun e => mem_compl.mp (H.UA uU) (e ▸ D.pB)
    have by' := (H.nb y (H.UA yU)).2 yU
    have bu := (H.nb u (H.UA uU)).2 uU
    have miss := two_tri_blocker_edge_missing G D.bp bu by' uy pu py D.bCount
    have ex : ∃ a∈U, G.Adj a p ∧ ∀ k∈U, G.Adj k p → k=a := by
      rcases miss with up|yp
      · have hit := (H.uRescue u uU up y yU uy.ne.symm).2
        refine ⟨y,yU,hit,?_⟩
        intro k ku kp
        rw [eU] at ku
        rcases mem_insert.mp ku with eq|eq; exact eq
        exact False.elim (up (mem_singleton.mp eq ▸ kp))
      · have hit := (H.uRescue y yU yp u uU uy.ne).2
        refine ⟨u,uU,hit,?_⟩
        intro k ku kp
        rw [eU] at ku
        rcases mem_insert.mp ku with eq|eq
        · exact False.elim (yp (eq ▸ kp))
        · exact mem_singleton.mp eq
    obtain ⟨a,au,ap,sole⟩ := ex
    have Np : univ.filter (G.Adj p) = {b,a,x,z} := by
      ext k
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro pk
        by_cases kb : k∈B
        · exact Or.inl (onlyB k kb pk)
        have kw : k≠w := fun e => noear p pp (e ▸ pk)
        have ka : k ∈ Bᶜ.erase w := mem_erase.mpr ⟨kw,mem_compl.mpr kb⟩
        rw [eA] at ka
        simp only [mem_insert,mem_singleton] at ka
        rcases ka with eq|eq|eq|eq
        · exact Or.inr (Or.inr (Or.inl eq))
        · exact Or.inr (Or.inr (Or.inr eq))
        · exact Or.inr (Or.inl (sole k (eq ▸ yU) pk.symm))
        · exact Or.inr (Or.inl (sole k (eq ▸ uU) pk.symm))
      · rintro (rfl|rfl|rfl|rfl)
        exacts [D.bp.symm,ap.symm,pxz.1.symm,pxz.2.symm]
    have two := paired_p_count_two G H npq dis au xz eW Np
    exact D.bp.ne (inj (o.domain F.bB) (o.domain D.pB) (D.bCount.trans two.symm))
  have cover : B ⊆ ({l,r,b,f,q}:Finset V) := by
    intro c cb
    by_contra cn
    have nl : c≠l := fun e => cn (by simp [e])
    have nr : c≠r := fun e => cn (by simp [e])
    have cp : c∉P := by simp [P,nl,nr]
    have nb : c≠b := fun e => cn (by simp [e])
    have nf : c≠f := fun e => cn (by simp [e])
    have nq : c≠q := fun e => cn (by simp [e])
    have np : c≠p := fun e => cp (e ▸ pP)
    have z := four_no_swappable G D wo inj lo c cb cp (by simp [nb,np,nf,nq])
    have le := low c cb cp
    have zero : d G B c=0 := by omega
    have sub : univ.filter (G.Adj c) ⊆ A := by
      intro k km
      have ck := (mem_filter.mp km).2
      have nk : k∉B := by
        intro kb
        have pos : 0<d G B c := card_pos.mpr ⟨k,mem_filter.mpr ⟨kb,ck⟩⟩
        omega
      exact mem_erase.mpr ⟨fun eq => noear c cp (eq ▸ ck),mem_compl.mpr nk⟩
    have tc := (triangle_le_edges G c).trans (card_le_card (edges_mono G sub))
    have t4 := (F.hi c (o.domain cb) nb nf).1
    change (edges G A).card=3 at edges3
    omega
  have eqB : B={l,r,b,f,q} := subset_antisymm cover (insert_subset (o.pins (by simp))
    (insert_subset (o.pins (by simp)) (insert_subset F.bB (insert_subset F.fB (singleton_subset_iff.mpr D.qB)))))
  have qP : q ∉ P := by
    intro qp
    have c4 : B ⊆ ({l,r,b,f}:Finset V) := by
      intro k km; rw [eqB] at km
      simp only [mem_insert,mem_singleton] at km ⊢
      rcases km with k|k|k|k|k
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl k))
      · exact Or.inr (Or.inr (Or.inr k))
      · rcases mem_insert.mp qp with e|e
        · exact Or.inl (k.trans e)
        · exact Or.inr (Or.inl (k.trans (mem_singleton.mp e)))
    have bd := card_le_card c4
    have a := card_insert_le l ({r,b,f}:Finset V)
    have a' := card_insert_le r ({b,f}:Finset V)
    have a'' : ({b,f}:Finset V).card ≤ 2 := card_le_two
    omega
  exact ⟨qP,pP,eqB⟩

#print axioms ear_terminal_mate_layout
end Audit017.Unique
