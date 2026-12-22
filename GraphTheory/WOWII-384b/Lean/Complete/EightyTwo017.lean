import OneBlockCases017
import EarSaturation017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With only the two pinned centers and the blocker edge available, there are
at most two edges in B. This uses no forest assumption. -/
theorem iv82_exists_swappable (G : SimpleGraph V) {B : Finset V} {a b f p : V}
    (fB : f ∈ B) (pB : p ∈ B) (fp : G.Adj f p) (fP : f ∉ ({a,b}:Finset V))
    (low : ∀ y ∈ B, y ∉ ({a,b}:Finset V) → d G B y ≤ 1)
    (large : 3 ≤ (edges G B).card) :
    ∃ c ∈ B, c ∉ ({a,b}:Finset V) ∧ c ≠ f ∧ c ≠ p ∧ d G B c=1 := by
  classical
  by_contra no
  have pairEdge {u v : V} (uB : u ∈ B) (vB : v ∈ B) (uv : G.Adj u v)
      (uP : u ∉ ({a,b}:Finset V)) : ({u,v}:Finset V) = {f,p} := by
    have hd := low u uB uP
    have pos : 0 < d G B u := card_pos.mpr ⟨v,mem_filter.mpr ⟨vB,uv⟩⟩
    by_cases uf : u=f
    · subst u
      have vp := card_le_one.mp hd v (mem_filter.mpr ⟨vB,uv⟩) p (mem_filter.mpr ⟨pB,fp⟩)
      simp [vp]
    by_cases up : u=p
    · subst u
      have vf := card_le_one.mp hd v (mem_filter.mpr ⟨vB,uv⟩) f (mem_filter.mpr ⟨fB,fp.symm⟩)
      simp [vf,Finset.pair_comm]
    exact False.elim (no ⟨u,uB,uP,uf,up,by omega⟩)
  have sub : edges G B ⊆ {({a,b}:Finset V),{f,p}} := by
    intro e he
    obtain ⟨hc,hs⟩ := mem_filter.mp he
    have cl := SimpleGraph.mem_cliqueFinset_iff.mp hc
    obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp cl.card_eq
    have uv := cl.isClique (show u ∈ ({u,v}:Finset V) by simp) (show v ∈ ({u,v}:Finset V) by simp) ne
    have uB := hs (show u ∈ ({u,v}:Finset V) by simp)
    have vB := hs (show v ∈ ({u,v}:Finset V) by simp)
    by_cases uP : u ∈ ({a,b}:Finset V)
    · by_cases vP : v ∈ ({a,b}:Finset V)
      · simp only [mem_insert,mem_singleton] at uP vP ⊢
        left
        rcases uP with rfl|rfl <;> rcases vP with rfl|rfl <;> simp_all [Finset.pair_comm]
      · have eq := pairEdge vB uB uv.symm vP
        simp [← eq,Finset.pair_comm]
    · simp [pairEdge uB vB uv uP]
  have hi := card_le_card sub
  have hi' := Finset.card_insert_le ({a,b}:Finset V) {({f,p}:Finset V)}
  simp only [card_singleton] at hi'
  omega

/-- A saturated exterior pair seeing B minus its blocker yields a double
exchange as soon as it misses the two blocker endpoints (which are both special). -/
theorem iv82_double_exchange (G : SimpleGraph V) {B : Finset V} {f x z u v : V}
    (bm : B.card = M G) (fB : f ∈ B) (uf : G.Adj u f) (vf : G.Adj v f)
    (uB : u ∉ B) (vB : v ∉ B) (uv : u ≠ v)
    (du : 2 ≤ d G Bᶜ u) (dv : 2 ≤ d G Bᶜ v)
    (xB : x ∉ B) (zB : z ∉ B) (xz : x ≠ z)
    (xu : x ≠ u) (xv : x ≠ v) (zu : z ≠ u) (zv : z ≠ v)
    (see : ∀ y ∈ B.erase f, G.Adj x y ∧ G.Adj z y) : False := by
  classical
  let S := swapTwo B f u v
  have keep {y : V} (hy : y ∉ B) (yu : y ≠ u) (yv : y ≠ v) : y ∈ Sᶜ := by
    simp [S,swapTwo,hy,yu,yv]
  have fS : f ∈ Sᶜ := by simp [S,swapTwo,uf.ne.symm,vf.ne.symm]
  have newOK {i j : V} (ii : i=u ∧ j=v ∨ i=v ∧ j=u) (iF : G.Adj i f)
      (di : 2 ≤ d G Bᶜ i) : 2 ≤ d G Sᶜ i := by
    obtain ⟨r,hr,q,hq,n⟩ := one_lt_card.mp di
    have ex : ∃ y, y ∈ Bᶜ.filter (G.Adj i) ∧ y ≠ j := by
      by_cases rj : r=j
      · exact ⟨q,hq,fun h => n (rj.trans h.symm)⟩
      · exact ⟨r,hr,rj⟩
    obtain ⟨y,ym,yj⟩ := ex
    obtain ⟨yb,iy⟩ := mem_filter.mp ym
    have yi := iy.ne.symm
    have ys : y ∈ Sᶜ := by
      rcases ii with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact keep (mem_compl.mp yb) yi yj
      · exact keep (mem_compl.mp yb) yj yi
    exact one_lt_card.mpr ⟨f,mem_filter.mpr ⟨fS,iF⟩,y,mem_filter.mpr ⟨ys,iy⟩,
      fun e => (mem_compl.mp yb) (e ▸ fB)⟩
  have rem : Removable G S := by
    intro y hy
    simp only [S,swapTwo,mem_insert] at hy
    rcases hy with rfl|rfl|hy
    · exact newOK (Or.inl ⟨rfl,rfl⟩) uf du
    · exact newOK (Or.inr ⟨rfl,rfl⟩) vf dv
    · obtain ⟨xy,zy⟩ := see y hy
      exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨keep xB xu xv,xy.symm⟩,
        z,mem_filter.mpr ⟨keep zB zu zv,zy.symm⟩,xz⟩
  have h := (rem_iff_le_M G S.card).2 ⟨S,rem,le_rfl⟩
  change (swapTwo B f u v).card ≤ M G at h
  rw [swapTwo_card fB uB vB uv,bm] at h
  omega
#print axioms iv82_exists_swappable
#print axioms iv82_double_exchange
end Audit017.Unique
