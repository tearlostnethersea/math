import TripleDone017
import PartII017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 1200000 in
theorem zero_defect_three_small_impossible (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (hab : a ≠ b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hdeg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (o : Optimal G {a,b} (univ.erase w) B) (sat : (Pair.edges G B).card + 1 = B.card)
    (bm : B.card = M G) (bal : Bᶜ.card = B.card)
    (hR : (univ.erase w : Finset V).card = 7)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (three : ((Bᶜ.erase w).filter (fun x => 2 ≤ d G (moveBase B w a b)ᶜ x)).card = 3) : False := by
  classical
  let P : Finset V := {a,b}
  let A := Bᶜ.erase w
  let C := B \ P
  let E := moveBase B w a b
  let Y := A.filter (fun x => 2 ≤ d G Eᶜ x)
  change Y.card = 3 at three
  obtain ⟨x,xY,y,yY,xy,nxy,onlygap,c,cj,ct,cn⟩ :=
    zero_defect_three_path G hab hwa hwb hwonly hdeg o sat bm inj tri three
  have cc : c ∈ C := mem_sdiff.mpr ⟨(mem_blockers.mp cj).1,(mem_blockers.mp cj).2.1⟩
  have cd := (mem_blockers.mp cj).2.2.1
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have pc : P.card=2 := card_pair hab
  have cbEq := card_sdiff_add_card_eq_card o.pins
  change C.card+P.card=B.card at cbEq
  have bc := card_compl_add_card B
  have rc := card_erase_add_one (mem_univ w); rw [card_univ] at rc
  have ac := card_erase_add_one (mem_compl.mpr hw)
  have aN : A.card=3 := by change (Bᶜ.erase w).card=3; omega
  have cN : C.card=2 := by omega
  have ya : Y ⊆ A := filter_subset _ _
  have ye : Y=A := eq_of_subset_of_card_le ya (by omega)
  have one := (zero_defect_structure G hab o sat).1
  have ⟨cB,cP⟩ := mem_sdiff.mp cc
  have db := (one c cB cP).1
  obtain ⟨p,ph⟩ := card_pos.mp (show 0 < d G B c by omega)
  obtain ⟨pb,cp⟩ := mem_filter.mp ph
  have pp : p∈P := (one c cB cP).2 p pb cp
  have pca := cp.symm
  have aNot : ∀ {u}, u ∈ A → u ∉ B := fun h => mem_compl.mp (mem_erase.mp h).2
  have sep : ∀ {u t}, u ∈ Y → t ∈ P → u ≠ t :=
    fun yu tp e => aNot (ya yu) (e ▸ o.pins tp)
  have xne := sep xY pp
  have yne := sep yY pp
  have xc : G.Adj x c := (mem_filter.mp (show x ∈ (Bᶜ.erase w).filter (G.Adj c) by simp [cn])).2.symm
  have yc : G.Adj y c := (mem_filter.mp (show y ∈ (Bᶜ.erase w).filter (G.Adj c) by simp [cn])).2.symm
  obtain ⟨xp,yp⟩ := cubic_nonedge_sees_third G cd pca xc yc (Ne.symm xne) (Ne.symm yne) xy nxy supp
  have noSubset : ¬ Y ⊆ {x,y} := fun sub => by
    have le := card_le_card sub; rw [three,card_pair xy] at le; omega
  obtain ⟨m,mY,notpair⟩ := not_subset.mp noSubset
  have mx : m ≠ x := fun e => notpair (by simp [e])
  have my : m ≠ y := fun e => notpair (by simp [e])
  have allY : ({m,x,y} : Finset V) = Y := eq_of_subset_of_card_le
    (insert_subset mY (insert_subset xY (singleton_subset_iff.mpr yY)))
    (by rw [three,card_triple_eq_three_iff.mpr ⟨mx,my,xy⟩])
  have xm : G.Adj x m := by
    by_contra no
    have eq := onlygap x xY m mY (Ne.symm mx) no
    exact notpair (by rw [eq]; simp)
  have ym : G.Adj y m := by
    by_contra no
    have eq := onlygap y yY m mY (Ne.symm my) no
    exact notpair (by rw [eq]; simp)
  obtain ⟨q,qp,pq,only⟩ : ∃ q ∈ P, p ≠ q ∧ ∀ t ∈ P, t = p ∨ t = q := by
    rcases mem_insert.mp pp with rfl|pp'
    · exact ⟨b,by simp [P],hab,fun t ht => by simpa [P] using ht⟩
    · rcases mem_singleton.mp pp' with rfl
      exact ⟨a,by simp [P],Ne.symm hab,fun t ht => Or.symm (by simpa [P] using ht)⟩
  have qb := o.pins qp
  have pE : P ⊆ Eᶜ := fun t tp => mem_compl.mpr (fun he => (mem_insert.mp he).elim
    (fun e => hw (e ▸ o.pins tp)) (fun h => (mem_sdiff.mp h).2 tp))
  have yE : Y ⊆ Eᶜ := fun t ty => mem_compl.mpr (fun he => (mem_insert.mp he).elim
    (mem_erase.mp (ya ty)).1 (fun h => aNot (ya ty) (mem_sdiff.mp h).1))
  have adjCenter := (zero_defect_structure G hab o sat).2 m (by simp [(mem_erase.mp (ya mY)).1]) (aNot (ya mY))
  have center : ∃ t ∈ P, G.Adj m t := adjCenter.elim (fun adj => ⟨a,by simp [P],adj⟩) (fun adj => ⟨b,by simp [P],adj⟩)
  obtain ⟨r,rp,mr⟩ := center
  have mh := degree_three_witness G Eᶜ m (yE xY) (yE yY) (pE rp) xm.symm ym.symm mr xy (sep xY rp) (sep yY rp)
  have cne : ¬ C ⊆ {c} := by intro h; have := card_le_card h; simp at this; omega
  obtain ⟨v,vc,vnc⟩ := not_subset.mp cne
  have vC : v ≠ c := fun e => vnc (e ▸ mem_singleton_self c)
  have cset : ({v,c} : Finset V) = C := eq_of_subset_of_card_le
    (insert_subset vc (singleton_subset_iff.mpr cc)) (by rw [cN,card_pair vC])
  obtain ⟨vB,vP⟩ := mem_sdiff.mp vc
  have all : ∀ z : V, z=w ∨ z=p ∨ z=q ∨ z=c ∨ z=v ∨ z=m ∨ z=x ∨ z=y := by
    intro z
    by_cases zw : z=w
    · simp [zw]
    by_cases zb : z∈B
    · by_cases zp : z∈P
      · rcases only z zp with e|e <;> simp [e]
      · have zc : z∈C := mem_sdiff.mpr ⟨zb,zp⟩
        rw [←cset] at zc; simp at zc; grind
    · have za : z∈A := mem_erase.mpr ⟨zw,mem_compl.mpr zb⟩
      rw [←ye,←allY] at za; simp at za; grind
  have a_sep : ∀ z∈Y, ∀ k∈B, z≠k := fun z hz k hk e => aNot (ya hz) (e ▸ hk)
  have wn : ∀ z, z∉P → ¬ G.Adj w z := by
    intro z hz he; rcases hwonly z he with e|e <;> apply hz <;> simp [P,e]
  have yn : ∀ z∈Y, z∉P := fun z hz h => aNot (ya hz) (o.pins h)
  have m_nc : ¬ G.Adj c m := by
    intro adj
    have e : m∈A.filter (G.Adj c) := mem_filter.mpr ⟨ya mY,adj⟩
    exact notpair (cn ▸ e)
  have q_nc : ¬ G.Adj c q := by
    intro he
    have lone := card_le_one.mp (by change d G B c ≤ 1; omega) q (mem_filter.mpr ⟨qb,he⟩) p (mem_filter.mpr ⟨pb,cp⟩)
    exact pq lone.symm
  have vmax := (one v vB vP).1
  have no_cv : ¬G.Adj v c := fun e => cP ((one v vB vP).2 c cB e)
  have w_n_v := wn v vP
  have w_n_m := wn m (yn m mY)
  -- An endpoint seeing both centers and the middle requires an additional blocker.
  have bridge : ∀ u∈Y, u≠m → G.Adj u m → G.Adj u p → G.Adj u q →
      (A.filter (G.Adj v)) = {u,m} := by
    intro u uy un um up uq
    have hi := degree_three_witness G Eᶜ u (pE pp) (pE qp) (yE mY) up uq um pq
      (Ne.symm (sep mY pp)) (Ne.symm (sep mY qp))
    obtain ⟨k,kj,_,_,kn,_⟩ := zero_defect_pair_obstructor G hab hwa hwb hwonly hdeg o sat bm
      (ya uy) (ya mY) un (mem_filter.mp uy).2 (mem_filter.mp mY).2 (Or.inr ⟨hi,mh⟩)
    have kc : k∈C := mem_sdiff.mpr ⟨(mem_blockers.mp kj).1,(mem_blockers.mp kj).2.1⟩
    rw [←cset] at kc
    rcases mem_insert.mp kc with e|hc
    · simpa [e] using kn
    · have ek := mem_singleton.mp hc
      have memk : m∈A.filter (G.Adj k) := kn ▸ (by simp)
      exact False.elim (m_nc (ek ▸ (mem_filter.mp memk).2))
  have sees : ∀ u∈Y, u≠m → G.Adj u m → G.Adj u p → (u=x ∨ u=y) → G.Adj u v := by
    intro u uy un um up eu
    by_contra nv
    have nq : ¬G.Adj u q := by
      intro uq; have kn := bridge u uy un um up uq
      have mm : u∈A.filter (G.Adj v) := kn ▸ (by simp)
      exact nv (mem_filter.mp mm).2.symm
    have nuw := wn u (yn u uy)
    have hN : univ.filter (G.Adj u) ⊆ {p,c,m} := by
      intro z hz
      have hz := (mem_filter.mp hz).2
      simp only [mem_insert,mem_singleton]
      rcases all z with e|e|e|e|e|e|e|e <;> subst z <;> grind only [SimpleGraph.adj_comm,SimpleGraph.irrefl]
    have ec := Pair.edges_le_choose G ({p,m}:Finset V)
    rw [card_pair (sep mY pp).symm] at ec
    change (Pair.edges G {p,m}).card ≤ 1 at ec
    have ec' := Pair.edges_insert_le G ({p,m}:Finset V) c
    have dc : d G {p,m} c ≤ 1 := by
      unfold d; simp [Finset.filter_insert,Finset.filter_singleton,cp,m_nc]
    have eql : ({p,c,m}:Finset V) = insert c {p,m} := by ext k; simp; grind
    have upper := (Pair.triangle_le_edges G u).trans (card_le_card (Pair.edges_mono G hN))
    rw [eql] at upper
    have ur : u ∈ univ.erase w := mem_erase.mpr ⟨(mem_erase.mp (ya uy)).1,mem_univ _⟩
    have lo := tri u ur
    exact aNot (ya uy) ((inj ur (o.domain cB) (by omega)) ▸ cB)
  have xv := sees x xY (Ne.symm mx) xm xp (Or.inl rfl)
  have yv := sees y yY (Ne.symm my) ym yp (Or.inr rfl)
  have nxq : ¬G.Adj x q := by
    intro h
    have e := bridge x xY mx.symm xm xp h
    have mm : y∈A.filter (G.Adj v) := mem_filter.mpr ⟨ya yY,yv.symm⟩
    rw [e] at mm; simp [xy.symm,my.symm] at mm
  have nyq : ¬G.Adj y q := by
    intro h
    have e := bridge y yY my.symm ym yp h
    have mm : x∈A.filter (G.Adj v) := mem_filter.mpr ⟨ya xY,xv.symm⟩
    rw [e] at mm; simp [xy,mx.symm] at mm
  have c_neq_q : c ≠ q := fun e => cP (e ▸ qp)
  have qlo := tri q (o.domain qb)
  have vlo := tri v (o.domain vB)
  have q3 : 3 ≤ triangleCount G q := by
    have hn : triangleCount G c ≠ triangleCount G q := fun h => c_neq_q (inj (o.domain cB) (o.domain qb) h)
    omega
  have v3 : 3 ≤ triangleCount G v := by
    have hn : triangleCount G v ≠ triangleCount G c := fun h => vC (inj (o.domain vB) (o.domain cB) h)
    omega
  have nqw : q≠w := (mem_erase.mp (o.domain qb)).1
  have wp : w ≠ p := (mem_erase.mp (o.domain pb)).1.symm
  have wm : w ≠ m := (mem_erase.mp (ya mY)).1.symm
  have mv := a_sep m mY v vB
  have vp : v ≠ p := fun e => vP (e ▸ pp)
  have qp' := pq.symm
  have qmn := (sep mY qp).symm
  have qxn := (sep xY qp).symm
  have qyn := (sep yY qp).symm
  have hvq : G.Adj v q := by
    by_contra hn
    have hN : univ.filter (G.Adj q) ⊆ insert w {p,m} := by
      intro z hz; have hh := (mem_filter.mp hz).2
      simp only [mem_insert,mem_singleton]
      rcases all z with e|e|e|e|e|e|e|e <;> subst z <;> grind only [SimpleGraph.adj_comm,SimpleGraph.irrefl]
    have ec := Pair.edges_le_choose G ({p,m}:Finset V)
    rw [card_pair (sep mY pp).symm] at ec
    change (Pair.edges G {p,m}).card ≤ 1 at ec
    have dw : d G {p,m} w ≤ 1 := by
      have hc : ({p,m}:Finset V).filter (G.Adj w) ⊆ {p} := by intro t ht; simp only [mem_filter,mem_insert,mem_singleton] at ht ⊢; grind only
      simpa [d] using card_le_card hc
    have up := (Pair.triangle_le_edges G q).trans (card_le_card (Pair.edges_mono G hN))
    have := Pair.edges_insert_le G ({p,m}:Finset V) w; omega
  have hvp : ¬G.Adj v p := by
    intro h; have := card_le_one.mp (by change d G B v ≤ 1; omega) p (mem_filter.mpr ⟨pb,h⟩) q (mem_filter.mpr ⟨qb,hvq⟩); contradiction
  have upperQ : triangleCount G q ≤ 3 := by
    have hN : univ.filter (G.Adj q) ⊆ insert m {w,p,v} := by
      intro z hz; have hh := (mem_filter.mp hz).2
      simp only [mem_insert,mem_singleton]
      rcases all z with e|e|e|e|e|e|e|e <;> subst z <;> grind only [SimpleGraph.adj_comm,SimpleGraph.irrefl]
    have epv : (Pair.edges G {p,v}).card=0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro e he
      have hi : e ⊆ {p,v} := (mem_filter.mp he).2
      have h := SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp he).1
      have eq := eq_of_subset_of_card_le hi (by rw [card_pair vp.symm,h.card_eq])
      have ha : v∈e := eq ▸ (by simp); have hb : p∈e := eq ▸ (by simp)
      exact hvp (h.isClique ha hb vp)
    have dw : d G {p,v} w ≤1 := by
      have hi : ({p,v}:Finset V).filter (G.Adj w) ⊆ {p} := by intro t ht; simp only [mem_filter,mem_insert,mem_singleton] at ht ⊢; grind only
      simpa [d] using card_le_card hi
    have dm : d G {w,p,v} m ≤2 := by
      have hi : ({w,p,v}:Finset V).filter (G.Adj m) ⊆ {p,v} := by intro t ht; simp only [mem_filter,mem_insert,mem_singleton] at ht ⊢; grind only [SimpleGraph.adj_comm]
      simpa [d,card_pair vp.symm] using card_le_card hi
    have e1 := Pair.edges_insert_le G ({p,v}:Finset V) w
    have e2 := Pair.edges_insert_le G ({w,p,v}:Finset V) m
    have up := (Pair.triangle_le_edges G q).trans (card_le_card (Pair.edges_mono G hN)); omega
  have upperV : triangleCount G v ≤ 3 := by
    have hN : univ.filter (G.Adj v) ⊆ insert m {q,x,y} := by
      intro z hz; have hh := (mem_filter.mp hz).2
      simp only [mem_insert,mem_singleton]
      rcases all z with e|e|e|e|e|e|e|e <;> subst z <;> grind only [SimpleGraph.adj_comm,SimpleGraph.irrefl]
    have equ : Pair.edges G ({q,x,y}:Finset V) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro e he
      obtain ⟨hcl,hsub⟩ := mem_filter.mp he
      have h := SimpleGraph.mem_cliqueFinset_iff.mp hcl
      obtain ⟨r,s,ne,rfl⟩ := card_eq_two.mp h.card_eq
      have hr := hsub (show r∈({r,s}:Finset V) by simp)
      have hs := hsub (show s∈({r,s}:Finset V) by simp)
      have he' := h.isClique (show r∈({r,s}:Finset V) by simp) (show s∈({r,s}:Finset V) by simp) ne
      simp only [mem_insert,mem_singleton] at hr hs
      grind [SimpleGraph.adj_comm]
    have e2 := Pair.edges_insert_le G ({q,x,y}:Finset V) m
    rw [equ,card_empty] at e2
    have hi : d G {q,x,y} m ≤ 3 := (card_filter_le ..).trans (by simp [qxn,qyn,xy])
    have up := (Pair.triangle_le_edges G v).trans (card_le_card (Pair.edges_mono G hN)); omega
  have vq : v≠q := fun e => vP (e ▸ qp)
  exact vq (inj (o.domain vB) (o.domain qb) (by omega))

#print axioms zero_defect_three_small_impossible
end Audit017.Unique
