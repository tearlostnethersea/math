import WHFinish017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Final q-mate contradiction, lines 213–217. All inputs are actual
adjacency neighborhoods (the path is forced by WHFourPath017). -/
theorem terminal_q_case_impossible (G : SimpleGraph V) {B U W : Finset V}
    {w l r b p f q x z y u : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (only : ∀ a, G.Adj w a → a=l ∨ a=r)
    (hi : Set.InjOn (triangleCount G) (univ.erase w : Finset V))
    (lo : ∀ a ∈ univ.erase w, 2 ≤ triangleCount G a)
    (h4 : h=4) (lr : l ≠ r) (wl : G.Adj w l) (wr : G.Adj w r)
    (qx : q ∉ ({l,r}:Finset V)) (pP : p ∈ ({l,r}:Finset V))
    (hB : B = {l,r,b,f,q})
    (Aeq : Bᶜ.erase w = {x,z,y,u}) (Upair : U = {y,u}) (Wpair : W = {x,z})
    (hdis : Disjoint U W) (xz : G.Adj x z) (uz : G.Adj u z) (uy : G.Adj u y)
    (xNB : ∀ t ∈ Bᶜ.erase w, G.Adj x t ↔ t=z)
    (yNB : ∀ t ∈ Bᶜ.erase w, G.Adj y t ↔ t=u)
    (see : ∀ t ∈ B.erase b, G.Adj x t ∧ G.Adj z t) : False := by
  classical
  let A := Bᶜ.erase w
  let P : Finset V := {l,r}
  have xW : x ∈ W := Wpair ▸ (by simp)
  have zW : z ∈ W := Wpair ▸ (by simp)
  have yU : y ∈ U := Upair ▸ (by simp)
  have uU : u ∈ U := Upair ▸ (by simp)
  have xA := D.wA xW
  have zA := D.wA zW
  have yA := D.uA yU
  have uA := D.uA uU
  have bJ : b ∈ blockers G P B := D.jEq.symm ▸ (by simp)
  have fJ : f ∈ blockers G P B := D.jEq.symm ▸ (by simp)
  have bSpec := mem_blockers.mp bJ
  have fSpec := mem_blockers.mp fJ
  have o := D.res.opt
  have hdiff := (D.shape b bSpec.1 bSpec.2.1).diff
  obtain ⟨bp,bf,bq,pf,fq⟩ := hdiff
  have noW (t : V) (ht : t ∉ P) : ¬G.Adj t w := by
    intro he
    have := only t he.symm
    exact ht (by simpa [P] using this)
  have vBnotW (v : V) (hv : v ∈ B) : v ∈ univ.erase w := o.domain hv
  have vAnotW (v : V) (hv : v ∈ A) : v ∈ univ.erase w :=
    mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩
  have q4 : 4 ≤ triangleCount G q := by
    have hqR := vBnotW q D.qB
    have ne₂ : triangleCount G q ≠ 2 := fun e =>
      bq.symm (hi hqR (vBnotW b bSpec.1) (e.trans D.bCount.symm))
    have ne₃ : triangleCount G q ≠ 3 := fun e =>
      fq.symm (hi hqR (vBnotW f fSpec.1) (e.trans D.fCount.symm))
    have := lo q hqR
    omega
  have y4 : 4 ≤ triangleCount G y := by
    have yR := vAnotW y yA
    have yb : y ≠ b := fun e => (mem_compl.mp (mem_of_mem_erase yA)) (e.symm ▸ bSpec.1)
    have yf : y ≠ f := fun e => (mem_compl.mp (mem_of_mem_erase yA)) (e.symm ▸ fSpec.1)
    have ne₂ : triangleCount G y ≠ 2 := fun e =>
      yb (hi yR (vBnotW b bSpec.1) (e.trans D.bCount.symm))
    have ne₃ : triangleCount G y ≠ 3 := fun e =>
      yf (hi yR (vBnotW f fSpec.1) (e.trans D.fCount.symm))
    have := lo y yR
    omega
  have hyq : G.Adj y q := by
    by_contra hno
    have ndq := (optimal_free_bounds o).2 q D.qB qx
    have nq (v : V) (hv : v ∈ B) (h : G.Adj q v) : v=f :=
      card_le_one.mp ndq v (mem_filter.mpr ⟨hv,h⟩) f (mem_filter.mpr ⟨fSpec.1,D.fq.symm⟩)
    have sq : ∀ v, G.Adj q v → v ∈ ({f,x,z,u} : Finset V) := by
      intro v adj
      by_cases h : v ∈ B
      · simp [nq v h adj]
      · have vA : v ∈ A := mem_erase.mpr ⟨fun e => noW q qx (e ▸ adj),mem_compl.mpr h⟩
        change v ∈ Bᶜ.erase w at vA
        rw [Aeq] at vA
        simp only [mem_insert,mem_singleton] at vA
        rcases vA with rfl|rfl|rfl|rfl
        · simp
        · simp
        · exact False.elim (hno adj.symm)
        · simp
    have xu : ¬G.Adj x u := fun e => disjoint_left.mp hdis uU (((xNB u uA).1 e).symm ▸ zW)
    have fu : ¬G.Adj f u := by
      intro e
      exact disjoint_left.mp hdis uU (D.wDef.symm ▸ mem_filter.mpr ⟨mem_of_mem_erase uA,e⟩)
    have fx : f ≠ x := fun e => (mem_compl.mp (mem_of_mem_erase xA)) (e ▸ fSpec.1)
    have fz : f ≠ z := fun e => (mem_compl.mp (mem_of_mem_erase zA)) (e ▸ fSpec.1)
    have fU : f ≠ u := fun e => (mem_compl.mp (mem_of_mem_erase uA)) (e ▸ fSpec.1)
    have qcap := (count_of_neighbors_in G q _ sq).trans (cap_four_path_fan G xz uz xu fu fx fz fU)
    have nyf : ¬G.Adj y f := by
      intro e
      exact disjoint_left.mp hdis yU (D.wDef.symm ▸ mem_filter.mpr ⟨mem_of_mem_erase yA,e.symm⟩)
    obtain ⟨t,het,pt⟩ : ∃ t, P = {p,t} ∧ p ≠ t := by
      simp only [mem_insert,mem_singleton] at pP
      rcases pP with rfl | rfl
      · exact ⟨r,rfl,lr⟩
      · exact ⟨l,by ext v; simp [P,or_comm],lr.symm⟩
    have nb := (optimal_free_bounds o).2 b bSpec.1 bSpec.2.1
    have tP : t ∈ P := het.symm ▸ (by simp : t ∈ ({p,t}:Finset V))
    have tB : t ∈ B := o.pins tP
    have bt : ¬G.Adj b t := fun he => pt
      ((card_le_one.mp nb t (mem_filter.mpr ⟨tB,he⟩) p (mem_filter.mpr ⟨D.pB,D.bp⟩)).symm)
    have sy : ∀ v, G.Adj y v → v ∈ ({u,b,p,t} : Finset V) := by
      intro v he
      by_cases h : v ∈ B
      · have vv : v ∈ P ∨ v=b ∨ v=f ∨ v=q := by
          rw [hB] at h
          simp only [P,mem_insert,mem_singleton] at h ⊢
          tauto
        obtain ep|eb|ef|eq := vv
        · have eP : v ∈ ({p,t}:Finset V) := het ▸ ep
          simp only [mem_insert,mem_singleton] at eP ⊢
          tauto
        · simp [eb]
        · exact False.elim (nyf (ef ▸ he))
        · exact False.elim (hno (eq ▸ he))
      · have yW : ¬G.Adj w y := ear_no_adj_to_w G o only yA
        have vA : v ∈ A := mem_erase.mpr ⟨fun eq => yW (eq ▸ he.symm),mem_compl.mpr h⟩
        simp [(yNB v vA).1 he]
    have ycap : triangleCount G y ≤ 4 := by
      by_cases hyp : G.Adj y p
      · have by' : G.Adj b y := (mem_filter.mp (D.uDef ▸ yU)).2
        have bu : G.Adj b u := (mem_filter.mp (D.uDef ▸ uU)).2
        have py : p ≠ y := fun e => (mem_compl.mp (mem_of_mem_erase yA)) (e ▸ D.pB)
        have pu : p ≠ u := fun e => (mem_compl.mp (mem_of_mem_erase uA)) (e ▸ D.pB)
        have up := (two_tri_blocker_edge_missing G D.bp by' bu uy.symm py pu D.bCount).resolve_left (fun hh => hh hyp)
        exact (count_of_neighbors_in G y _ sy).trans (cap_four_center_fan G bt up)
      · have sub : ∀ v, G.Adj y v → v ∈ ({u,b,t}:Finset V) := by
          intro v he
          have := sy v he
          simp only [mem_insert,mem_singleton] at this ⊢
          rcases this with rfl|rfl|rfl|rfl
          · simp
          · simp
          · exact False.elim (hyp he)
          · simp
        have hh := count_of_neighbors_in G y _ sub
        have hh' := edges_le_choose G ({u,b,t}:Finset V)
        have hb : ({u,b,t}:Finset V).card ≤ 3 := by
          have h1 := card_insert_le u ({b,t}:Finset V)
          have h2 := card_insert_le b ({t}:Finset V)
          rw [card_singleton] at h2
          omega
        have cb := Nat.choose_le_choose 2 hb
        simp at cb
        omega
    have yq : y ≠ q := fun e => (mem_compl.mp (mem_of_mem_erase yA)) (e.symm ▸ D.qB)
    exact yq (hi (vAnotW y yA) (vBnotW q D.qB) (by omega))
  exact terminal_six_swap G D h4 lr wl wr Aeq xz xW zW yU uU qx (fun t ht => (see t ht).2) hyq uz

#print axioms terminal_q_case_impossible
end Audit017.Unique
