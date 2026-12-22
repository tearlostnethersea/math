import OneBlockEndBridge017
import OneBlockForest017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {B : Finset V} {w a b f p c x y : V} {h : ℕ}

theorem OneBlockData.away (H : OneBlockData G B w a b f p c x y h)
    (xp : G.Adj x p) (yp : G.Adj y p) :
    ¬G.Adj f c ∧ 3≤d G Bᶜ p := by
  classical
  have fb := H.facts.1
  have fd := H.facts.2.2
  have nx := mem_compl.mp (mem_erase.mp H.xA).2
  have ny := mem_compl.mp (mem_erase.mp H.yA).2
  have fc : ¬G.Adj f c := by
    intro ac
    rcases fd c ac with e|e|e
    · exact H.cp e
    · exact nx (e ▸ H.cB)
    · exact ny (e ▸ H.cB)
  refine ⟨fc,?_⟩
  by_cases pp : p∈({a,b}:Finset V)
  · have wp : G.Adj w p := by
      rcases (show p=a ∨ p=b by simpa using pp) with rfl|rfl
      · exact H.wa
      · exact H.wb
    have ww : w∉B := fun m => notMem_erase w univ (H.res.opt.domain m)
    have ss : ({x,y,w}:Finset V) ⊆ Bᶜ.filter (G.Adj p) := by
      exact insert_subset (mem_filter.mpr ⟨(mem_erase.mp H.xA).2,xp.symm⟩)
        (insert_subset (mem_filter.mpr ⟨(mem_erase.mp H.yA).2,yp.symm⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_compl.mpr ww,wp.symm⟩)))
    simpa [H.ne,(mem_erase.mp H.xA).1,(mem_erase.mp H.yA).1,d] using card_le_card ss
  · have lo := (optimal_free_bounds H.res.opt).2 p H.pB pp
    have deg := H.deg p (mem_erase.mp (H.res.opt.domain H.pB)).1
    have split := d_split G B p
    by_contra! he
    have b : p∈blockers G {a,b} B := mem_blockers.mpr ⟨H.pB,pp,by omega,by omega⟩
    rw [H.block] at b
    exact H.fp.ne.symm (mem_singleton.mp b)

/-- When c sees both nonadjacent endpoints, x cannot have no remaining
A-neighbor: then it is cubic, the distinct count from f must be 3, and
its three neighbors would be a clique, despite fc being a nonedge. -/
theorem double_endpoint_ext_pos (H : OneBlockData G B w a b f p c x y h)
    (na : ¬G.Adj x y) (cx : G.Adj c x) (cy : G.Adj c y) :
    1 ≤ d G Bᶜ x := by
  classical
  have na' : ¬G.Adj y x := fun a => na a.symm
  obtain ⟨tf,yp,xp,xN⟩ := one_block_nonedge_end H.flip na' cy
  have nfc := (H.away xp yp).1
  have cap : B.filter (G.Adj x) ⊆ ({f,p,c}:Finset V) := by
    intro v hv
    obtain ⟨vb,av⟩ := mem_filter.mp hv
    rcases xN v vb av with rfl|rfl|⟨rfl,_⟩ <;> simp
  have c3 : d G B x ≤ 3 := (card_le_card cap).trans (by
    calc _ ≤ ({p,c}:Finset V).card+1 := card_insert_le ..
         _ ≤ 3 := by have e : ({p,c}:Finset V).card≤2 := card_le_two; omega)
  by_contra! n
  have dg := H.deg x (mem_erase.mp H.xA).1
  have spl := d_split G B x
  have cub : d G univ x=3 := by omega
  have xR : x∈(univ.erase w : Finset V) := by simp [(mem_erase.mp H.xA).1]
  have hi := cubic_triangles_le G x cub
  have lo := H.tri x xR
  have nt : triangleCount G x ≠2 := by
    intro e
    exact H.fx.ne (H.inj (H.res.opt.domain H.facts.1) xR (tf.trans e.symm))
  have clique := cubic_three_neighbor_clique G x cub (by omega)
  exact nfc (clique (mem_filter.mpr ⟨mem_univ _,H.fx.symm⟩) (mem_filter.mpr ⟨mem_univ _,cx.symm⟩) H.cf.symm)

/-- The exchange B-f+x+y is attempted regardless of whether the endpoints
have one or two internal neighbors; f is gained by both. All blockers
except c are ruled out by their neighborhoods. -/
theorem double_end_exchange (H : OneBlockData G B w a b f p c x y h)
    (na : ¬G.Adj x y) (cx : G.Adj c x) (cy : G.Adj c y) :
    d G Bᶜ c ≤ 3 ∧ triangleCount G c ≤ 6 := by
  classical
  have na' : ¬G.Adj y x := fun a => na a.symm
  obtain ⟨_,xp,yp,yN⟩ := one_block_nonedge_end H na cx
  obtain ⟨_,_,_,xN⟩ := one_block_nonedge_end H.flip na' cy
  have ppos := (H.away xp yp).2
  have xp1 := double_endpoint_ext_pos H na cx cy
  have yp1 := double_endpoint_ext_pos H.flip na' cy cx
  have xn := mem_compl.mp (mem_erase.mp H.xA).2
  have yn := mem_compl.mp (mem_erase.mp H.yA).2
  let S := swapTwo B f x y
  have nf : ¬Removable G S := by
    intro good
    have hc := swapTwo_card H.facts.1 xn yn H.ne
    have hm := (rem_iff_le_M G S.card).2 ⟨S,good,le_rfl⟩
    change S.card = _ at hc
    have := H.res.maxB
    omega
  unfold Removable at nf
  push Not at nf
  obtain ⟨z,zs,fail⟩ := nf
  have eq := swapTwo_d G H.facts.1 xn yn H.ne z
  change d G Sᶜ _ + _ + _ = _ at eq
  have zx : z≠x := by
    intro e; subst z; simp [na',H.fx] at eq; omega
  have zy : z≠y := by
    intro e; subst z; simp [na,H.fy] at eq; omega
  have zb : z∈B.erase f := by simpa [S,swapTwo,zx,zy] using zs
  have zf := (mem_erase.mp zb).1
  have zB := (mem_erase.mp zb).2
  have old := H.res.remB z zB
  have zp : z≠p := by
    intro e; subst z; simp [xp,yp,H.fp] at eq; omega
  have zc : z=c := by
    by_contra noC
    have nxz : ¬G.Adj x z := fun az =>
      (xN z zB az).elim zf (fun e => e.elim zp (fun ee => noC ee.1))
    have nyz : ¬G.Adj y z := fun az =>
      (yN z zB az).elim zf (fun e => e.elim zp (fun ee => noC ee.1))
    simp [nxz,nyz] at eq
    split at eq <;> omega
  subst z
  have nfc := (H.away xp yp).1
  simp [cx.symm,cy.symm,nfc] at eq
  have cap : d G Bᶜ c ≤3 := by omega
  have ds := d_split G B c
  have deg : d G univ c≤4 := by have := H.dc; omega
  have tri := (triangle_le_edges G c).trans (edges_le_choose G _)
  change triangleCount G c ≤ (d G univ c).choose 2 at tri
  exact ⟨cap,tri.trans (by exact (Nat.choose_le_choose 2 deg).trans_eq (by decide))⟩
#print axioms double_endpoint_ext_pos
#print axioms double_end_exchange
end Audit017.Unique
