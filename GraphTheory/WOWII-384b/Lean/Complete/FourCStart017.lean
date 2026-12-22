import OverlapComplete017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem no_swappable_edge_list (G : SimpleGraph V) {B : Finset V} {l r b p f q : V}
    (pB : p ∈ B) (qB : q ∈ B) (bB : b ∈ B) (fB : f ∈ B)
    (bp : G.Adj b p) (fq : G.Adj f q) (_bf : b ≠ f)
    (bfree : b ∉ ({l,r}:Finset V)) (ffree : f ∉ ({l,r}:Finset V))
    (low : ∀ u ∈ B, u ∉ ({l,r}:Finset V) → d G B u ≤ 1)
    (zero : ∀ u ∈ B, u ∉ ({l,r}:Finset V) → u ∉ ({b,p,f,q}:Finset V) → d G B u ≠ 1) :
    edges G B ⊆ ({{l,r},{b,p},{f,q}} : Finset (Finset V)) := by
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
  exact sub

/-- At h=4 no swappable C-vertex can have its B-mate: its three A-neighbors
would have to avoid the two-point set W in the four-point set A. -/
theorem four_no_swappable (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V}
    (D : EarDoubleData G B w l r 4 b p f q U W)
    (hwonly : ∀ x, G.Adj w x → x=l ∨ x=r)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ z ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G z) :
    ∀ c ∈ B, c ∉ ({l,r}:Finset V) → c ∉ ({b,p,f,q}:Finset V) → d G B c ≠ 1 := by
  classical
  intro c cb cp outside one
  let A := Bᶜ.erase w
  have o := D.res.opt
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have b2 := D.bCount
  have f3 := D.fCount
  have bf : b ≠ f := by rintro rfl; omega
  have two : (blockers G {l,r} B).card=2 := by rw [D.jEq,card_pair bf]
  have nj : c ∉ blockers G {l,r} B := by
    rw [D.jEq]
    simp only [mem_insert,mem_singleton] at outside ⊢; tauto
  have four := (two_blockers_other_high G o inj tri two (o.domain cb) nj).2
  have split := d_split G B c
  have wc : ¬ G.Adj w c := by intro e; rcases hwonly c e with rfl|rfl <;> simp at cp
  have da := external_degree_noear hw wc
  change d G Bᶜ c=d G A c at da
  have avoid := ear_shape_avoids_W G c (D.shape c cb cp) cb outside (by simpa using one)
  have sub : A.filter (G.Adj c) ⊆ (A \ W) := fun x hx =>
    mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun xW => avoid x xW (mem_filter.mp hx).2⟩
  have upper := card_le_card sub
  change d G A c ≤ ((A \ W)).card at upper
  have card := card_sdiff_add_card_eq_card (show W ⊆ A from D.wA)
  have a4 : A.card=4 := D.cardA
  have w2 := D.w2
  omega

/-- Common A-neighbors are the only cross edges when there is one B-neighbor
outside A. This does not count non-neighbors of the apex as witnesses. -/
theorem ordinary_local_cross (G : SimpleGraph V) {B : Finset V} {x : V} {L : ℕ}
    (one : d G Bᶜ x ≤ 1)
    (cross : ∀ y ∉ B, G.Adj x y → d G (B.filter (G.Adj x)) y ≤ L) :
    triangleCount G x ≤ (edges G (B.filter (G.Adj x))).card + L := by
  classical
  let I := B.filter (G.Adj x)
  have ext : Iᶜ.filter (G.Adj x) ⊆ Bᶜ.filter (G.Adj x) := by
    intro k hk
    obtain ⟨ki,xk⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_compl.mpr (fun kb => mem_compl.mp ki (mem_filter.mpr ⟨kb,xk⟩)),xk⟩
  apply triangle_bound_by_witness G I x L ((card_le_card ext).trans one)
  intro y yn xy
  exact cross y (fun yb => yn (mem_filter.mpr ⟨yb,xy⟩)) xy

#print axioms four_no_swappable
end Audit017.Unique
