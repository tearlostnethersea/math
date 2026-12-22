import EarShape017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete local data and the W-avoidance exchange for two actual blockers in
the unique-ear graph. The two partners need not be distinct. -/
theorem two_blockers_shape (G : SimpleGraph V) {B : Finset V} {w l r : V}
    (hwl : G.Adj w l) (hwr : G.Adj w r) (hwonly : ∀ x, G.Adj w x → x=l ∨ x=r)
    (o : Optimal G {l,r} (univ.erase w) B) (rB : Removable G B) (rA : Removable G Bᶜ)
    (bm : B.card = M G) (am : Bᶜ.card = M G)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ x ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G x)
    (two : (blockers G {l,r} B).card = 2) :
    ∃ (b f p q : V) (U W : Finset V),
      blockers G {l,r} B = {b,f} ∧ triangleCount G b = 2 ∧ triangleCount G f = 3 ∧
      U = Bᶜ.filter (G.Adj b) ∧ W = Bᶜ.filter (G.Adj f) ∧ U.card=2 ∧ W.card=2 ∧
      p ∈ B ∧ q ∈ B ∧ G.Adj b p ∧ G.Adj f q ∧
      (∀ c ∈ B, c ∉ ({l,r} : Finset V) →
        EarSwapShape G Bᶜ B U W b p f q c) ∧
      (∀ c ∈ B, c ∉ ({l,r} : Finset V) → c ∉ ({b,p,f,q} : Finset V) → d G B c = 1 →
        ∀ v ∈ W, ¬ G.Adj c v) := by
  classical
  let P : Finset V := {l,r}
  let A := Bᶜ
  let J := blockers G P B
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have lB : l ∈ B := o.pins (by simp)
  have rB' : r ∈ B := o.pins (by simp)
  have low := (optimal_free_bounds o).2
  have kB : J ⊆ B := fun _ j => (mem_blockers.mp j).1
  obtain ⟨b,bj,f,fj,bf,bt,ft,nadj⟩ := (blockers_classified G o inj lo).2 two
  have bB := kB bj
  have fB := kB fj
  have jeq : J = {b,f} := (eq_of_subset_of_card_le (insert_subset bj (singleton_subset_iff.mpr fj))
    (by change J.card ≤ _; rw [card_pair bf]; exact two.le)).symm
  have partner : ∀ z ∈ J, ∃ t ∈ B, G.Adj z t ∧ d G B z=1 ∧ (A.filter (G.Adj z)).card=2 ∧
      univ.filter (G.Adj z)=insert t (A.filter (G.Adj z)) := by
    intro z zj
    obtain ⟨zb,zp,deg,pos⟩ := mem_blockers.mp zj
    have one := low z zb zp
    obtain ⟨t,ts⟩ := card_pos.mp pos
    obtain ⟨tb,zt⟩ := mem_filter.mp ts
    have ds := d_split G B z
    refine ⟨t,tb,zt,by omega,by change d G Bᶜ z = 2; omega,?_⟩
    ext u
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    constructor
    · intro zu
      by_cases ub : u ∈ B
      · exact Or.inl (card_le_one.mp one u (mem_filter.mpr ⟨ub,zu⟩) t ts)
      · exact Or.inr ⟨mem_compl.mpr ub,zu⟩
    · rintro (rfl|⟨_,zu⟩) <;> assumption
  obtain ⟨p,pB,bp,db,cU,nU⟩ := partner b bj
  obtain ⟨q,qB,fq,df,cW,nW⟩ := partner f fj
  let U := A.filter (G.Adj b)
  let W := A.filter (G.Adj f)
  have uA : U ⊆ A := filter_subset _ _
  have wA : W ⊆ A := filter_subset _ _
  have nqb : b ≠ q := fun e => nadj (e ▸ fq.symm)
  have npf : p ≠ f := fun e => nadj (e ▸ bp)
  have diff : b ≠ p ∧ b ≠ f ∧ b ≠ q ∧ p ≠ f ∧ f ≠ q :=
    ⟨bp.ne,bf,nqb,npf,fq.ne⟩
  have cl := cubic_three_neighbor_clique G f (mem_blockers.mp fj).2.2.1 ft
  have wN : W ⊆ univ.filter (G.Adj f) := by rw [nW]; exact subset_insert _ _
  have qN : q ∈ univ.filter (G.Adj f) := mem_filter.mpr ⟨mem_univ _,fq⟩
  have wq : ∀ z ∈ W, G.Adj z q := fun z hz => cl (wN hz) qN (fun e => (mem_compl.mp (wA hz)) (e ▸ qB))
  have rescue : ∀ z ∈ U, ¬G.Adj z p → ∀ s ∈ U, s≠z → G.Adj s z ∧ G.Adj s p := by
    intro z hz hzp s hs hsz
    have hsub : ({s,z}:Finset V) ⊆ U := insert_subset hs (singleton_subset_iff.mpr hz)
    have equ : U = {s,z} := (eq_of_subset_of_card_le hsub (by change U.card=2 at cU; simp [cU,hsz])).symm
    have hpz : p ≠ z := fun e => mem_compl.mp (uA hz) (e ▸ pB)
    have hps : p ≠ s := fun e => mem_compl.mp (uA hs) (e ▸ pB)
    have tr := triangle_eq_edges G b
    change univ.filter (G.Adj b)=insert p U at nU
    rw [nU,equ,edges_insert_eq _ _ p (by simp [hps,hpz]),edges_insert_eq _ _ s (by simp [hsz])] at tr
    have es : (edges G {z}).card=0 := by have h := edges_le_choose G ({z}:Finset V); simpa using h
    have hpza : ¬ G.Adj p z := fun e => hzp e.symm
    by_cases h1 : G.Adj s z <;> by_cases h2 : G.Adj p s <;> simp [d,Finset.filter_insert,Finset.filter_singleton,h1,h2,hpza,es] at tr
    all_goals first | exact ⟨h1,h2.symm⟩ | omega
  have shape : ∀ c ∈ B, c ∉ P → EarSwapShape G A B U W b p f q c := by
    intro c cb cp
    have noear : ¬ G.Adj c w := by
      intro adj; rcases hwonly c adj.symm with rfl|rfl <;> simp [P] at cp
    have tightA : ∀ z ∈ A, G.Adj c z → d G Aᶜ z ≤ 2 → z ∈ U ∨ z ∈ W := by
      intro z za cz zle
      have zw : z ≠ w := fun e => noear (e ▸ cz)
      have zR : z ∈ univ.erase w := mem_erase.mpr ⟨zw,mem_univ _⟩
      have zB := mem_compl.mp za
      have zlo := rA z za
      rw [compl_compl] at zlo
      change d G Bᶜᶜ z ≤ 2 at zle
      rw [compl_compl] at zle
      have z2 : d G B z=2 := by omega
      have zj : z ∉ J := fun h => zB (kB h)
      have z4 := (two_blockers_other_high G o inj lo two zR zj).2
      have split := d_split G B z
      have zA2 : 2 ≤ d G Bᶜ z := by omega
      have fh : ∀ y ∈ B, y ∉ P → 3 ≤ d G univ y := by
        intro y yB yp
        have yR := o.domain yB
        have yt := lo y yR
        have hu := (triangle_le_edges G y).trans (edges_le_choose G _)
        change triangleCount G y ≤ (d G univ y).choose 2 at hu
        by_contra! sm
        have e := Nat.choose_le_choose 2 (by omega : d G univ y ≤ 2)
        change (d G univ y).choose 2 ≤ 1 at e
        omega
      obtain ⟨v,vz,vj|⟨vp,vt⟩⟩ := special_cover G rB bm zB zA2 low fh
      · change v ∈ J at vj
        rw [jeq] at vj
        rcases mem_insert.mp vj with rfl|vj
        · exact Or.inl (mem_filter.mpr ⟨za,vz⟩)
        · rcases mem_singleton.mp vj with rfl
          exact Or.inr (mem_filter.mpr ⟨za,vz⟩)
      · exact False.elim (two_blockers_avoid_tight G hwl hwr hwonly o inj lo two
          (mem_erase.mpr ⟨zw,za⟩) z2 v (mem_filter.mpr ⟨vp,vt⟩) vz)
    have noSwap : ∀ v ∈ A, ∀ x ∈ B, ∀ y ∈ B, x≠y → ¬ Removable G (swapTwo A v x y) := by
      intro v va x xb y yb xy rem
      have xn : x ∉ A := fun h => mem_compl.mp h xb
      have yn : y ∉ A := fun h => mem_compl.mp h yb
      have e := swapTwo_card va xn yn xy
      have up := (rem_iff_le_M G _).2 ⟨_,rem,le_rfl⟩
      change A.card = M G at am
      omega
    refine ⟨Finset.disjoint_left.mpr (fun _ ea eb => mem_compl.mp ea eb),bB,pB,fB,qB,diff,bp,fq,by simpa [A] using And.intro db.le df.le,
      rA,uA,wA,?_,?_,wq,cl.subset wN,rescue,tightA,noSwap⟩
    · intro z hz; simp [U,hz]
    · intro z hz; simp [W,hz]
  refine ⟨b,f,p,q,U,W,jeq,bt,ft,rfl,rfl,cU,cW,pB,qB,bp,fq,shape,?_⟩
  intro c cb cp outside one
  exact ear_shape_avoids_W G c (shape c cb cp) cb outside (by simpa [A] using one)

#print axioms two_blockers_shape
end Audit017.Unique
