import SingleComponent017
import AttachedZero017
namespace Audit017
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem component_full_degree (H : SimpleGraph V) (q : H.ConnectedComponent) (x : q) :
    d q.toSimpleGraph univ x = d H univ x.val := by
  classical
  let emb : q ↪ V := Function.Embedding.subtype (· ∈ q)
  have eq : (univ.filter (q.toSimpleGraph.Adj x)).map emb = univ.filter (H.Adj x.val) := by
    ext y
    constructor
    · intro hy
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
    · intro h
      have e := (mem_filter.mp h).2
      let z : q := ⟨y,q.mem_supp_of_adj_mem_supp x.property e⟩
      exact mem_map.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  rw [d,d,←eq,card_map]

/-- If the connected original graph contains ANY zero-triangle vertex of
degree ≥2, its full double-domination bound holds. In particular, a genuine
counterexample could only attach pendant leaves to a single positive core. -/
theorem original_nonleaf_zero (G : SimpleGraph V) (hg : G.Connected)
    (hn : 2 < Fintype.card V) (v : V) (tv : triangleCount G v = 0)
    (dv : 2 ≤ d G univ v) : γ G + (t G+1)/2 ≤ Fintype.card V := by
  classical
  by_contra bad
  let H := triCore G
  obtain ⟨q,active,uq,_,_,_⟩ := counterexample_single_component_nine G hg hn bad
  have hq : q ∈ activeComponents H := active ▸ mem_singleton_self _
  have sup : ∀ x y, H.Adj x y → ∃ z, H.Adj x z ∧ H.Adj y z := by
    rintro x y ⟨xy,z,xz,yz⟩
    exact ⟨z,⟨xz,y,xy,yz.symm⟩,⟨yz,x,xy.symm,xz.symm⟩⟩
  have iso : ∀ y, ¬ H.Adj v y := by
    intro y vy
    have dp : 0 < d H univ v := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,vy⟩⟩
    have p := positive_triangleCount_of_supported_edge H sup v dp
    have eq : triangleCount H v = 0 := by simpa [H,triangleCount,core_triangles] using tv
    omega
  have iz : d H univ v = 0 := by simp [d,iso]
  let C := q.toSimpleGraph
  let R := univ.filter (fun x => 3 ≤ d C univ x)
  obtain ⟨w,dw,wu⟩ := uq
  have supC : ∀ x y, C.Adj x y → ∃ z, C.Adj x z ∧ C.Adj y z := fun _ _ h => core_component_edgeTriangle G q h
  have noIso := active_component_no_iso H q hq
  have tight := (counterexample_shape G bad).2.2.1 q hq
  change t C = 2*M C at tight
  have ⟨bu,tc,odd,inj⟩ := supported_ear_tight_state C supC noIso w dw (by omega)
  change R.card % 2 = 1 at odd
  change t C = R.card + 1 at tc
  change Set.InjOn (triangleCount C) R at inj
  have unique (y : q) : d C univ y = 2 ↔ y=w := ⟨fun h => wu y h,fun e => e ▸ dw⟩
  have high : 7 ≤ R.card := unique_ear_high_order_seven C supC noIso w unique (by omega)
  have dE : d H univ w.val = 2 := (component_full_degree H q w).symm.trans dw
  let X := R.filter (fun x => G.Adj v x.val)
  by_cases many : 1 < X.card
  · obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp many
    obtain ⟨ar,va⟩ := mem_filter.mp ha
    obtain ⟨br,vb⟩ := mem_filter.mp hb
    have degH (z : q) (zr : z ∈ R) : 3 ≤ d H univ z.val := by
      rw [← component_full_degree H q z]
      exact (mem_filter.mp zr).2
    exact bad (original_two_high_attachment G w.val v a.val b.val dE
      (fun e => ab (Subtype.ext e)) iso va vb (degH a ar) (degH b br))
  · have base : ∃ z ∈ R, ∀ u ∈ X, u=z := by
      by_cases has : X.Nonempty
      · obtain ⟨z,hz⟩ := has
        exact ⟨z,(mem_filter.mp hz).1,fun u hu => card_le_one.mp (by omega : X.card ≤ 1) u hu z hz⟩
      · obtain ⟨z,zr⟩ := card_pos.mp (by omega : 0 < R.card)
        exact ⟨z,zr,fun u hu => (has ⟨u,hu⟩).elim⟩
    obtain ⟨z,zr,cov⟩ := base
    let J := R.erase z
    let m := J.card / 2
    have jr : J ⊆ R := erase_subset _ _
    have jc := card_erase_of_mem zr
    change J.card = R.card - 1 at jc
    have jm : J.card = 2*m := by dsimp [m]; omega
    have mp : 0 < m := by omega
    have deg (u : q) (uj : u ∈ J) : 3 ≤ d C univ u := (mem_filter.mp (jr uj)).2
    obtain ⟨S,sj,srem,sc⟩ := Pair.partII_majority C J m mp jm deg
      (fun u uj => high_triangleCount_ge_two C supC u (deg u uj)) (inj.mono jr)
    let S' : Finset V := S.map (.subtype (· ∈ q))
    have rem : Removable G S' := removable_mono (core_le G) (component_lift_removable H q srem)
    have sep (x : V) (hx : x ∈ S') : ¬ G.Adj x v := by
      obtain ⟨u,us,rfl⟩ := mem_map.mp hx
      intro uv
      exact (mem_erase.mp (sj us)).1 (cov u (mem_filter.mpr ⟨jr (sj us),uv.symm⟩))
    have nv : v ∉ S' := by
      intro hv
      obtain ⟨u,us,e⟩ := mem_map.mp hv
      change u.val = v at e
      have h3 := deg u (sj us)
      change 3 ≤ d q.toSimpleGraph univ u at h3
      rw [component_full_degree H q u,e,iz] at h3
      omega
    have rv : Removable G ({v}:Finset V) := ear_independent_removable G (by simp) (by simpa using dv)
    have all := removable_union_cross_free G S' {v} rem rv (by simpa using sep)
    have bound := (rem_iff_le_M G _).2 ⟨_,all,le_rfl⟩
    rw [card_union_of_disjoint (disjoint_singleton_right.mpr nv),card_singleton] at bound
    change (S.map _).card + 1 ≤ M G at bound
    rw [card_map] at bound
    have covered := positive_covered H
    change positiveValues H ⊆ (activeComponents H).biUnion (componentCounts H) at covered
    rw [active,singleton_biUnion] at covered
    have full : univ.image (triangleCount H) ⊆ insert 0 (componentCounts H q) := by
      intro k hk
      by_cases zero : k=0
      · simp [zero]
      · exact mem_insert_of_mem (covered (mem_erase.mpr ⟨zero,hk⟩))
    have size := (card_le_card full).trans (card_insert_le 0 (componentCounts H q))
    change t H ≤ (componentCounts H q).card + 1 at size
    rw [← component_t H q] at size
    change t H ≤ t C + 1 at size
    have eq : t H = t G := core_counts G
    exact bad ((bound_iff G).2 (by omega))
#print axioms original_nonleaf_zero
end Audit017
