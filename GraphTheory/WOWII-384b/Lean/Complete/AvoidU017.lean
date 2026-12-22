import DoubleWitness017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Generic division of labor in the two-for-one swap with the value-two blocker.
The new vertices are immediately protected by their mates; non-U survivors can
only be tight W vertices, and they keep their value-three blocker and its mate. -/
theorem blockSwap_forces_other_U (G : SimpleGraph V) {A B U W : Finset V} {b p f q c v : V}
    (H : EarSwapShape G A B U W b p f q c) (cB : c ∈ B) (hc : c ∉ ({b,p,f,q} : Finset V))
    (de : d G Aᶜ c = 1) (vU : v ∈ U) (cv : G.Adj c v) :
    ∃ z ∈ U, z ≠ v ∧ d G (swapTwo A v b c)ᶜ z < 2 := by
  classical
  have diff := H.diff
  simp at hc
  have out : B ⊆ Aᶜ := fun _ bx => mem_compl.mpr (disjoint_right.mp H.dis bx)
  have vA := H.UA vU
  have bn := mem_compl.mp (out H.bB)
  have cn := mem_compl.mp (out cB)
  have bc : b ≠ c := by grind
  have cp : c ≠ p := by grind
  have cf : c ≠ f := by grind
  have cq : c ≠ q := by grind
  have cbn : ¬ G.Adj c b := by
    intro cb
    have ex := card_le_one.mp H.outsideB.1 p (mem_filter.mpr ⟨out H.pB,H.bp⟩)
      c (mem_filter.mpr ⟨out cB,cb.symm⟩)
    grind
  obtain ⟨r,rm⟩ := card_pos.mp (show 0 < d G Aᶜ c by omega)
  obtain ⟨rout,cr⟩ := mem_filter.mp rm
  have ins : ∀ {y}, y ∈ Aᶜ → y ≠ b → y ≠ c → y ∈ (swapTwo A v b c)ᶜ := by
    intro y ya yb yc
    simp [swapTwo,yb,yc,mem_compl.mp ya]
  have vout : v ∈ (swapTwo A v b c)ᶜ := by
    have vb : v ≠ b := fun eq => bn (eq ▸ vA)
    have vc : v ≠ c := fun eq => cn (eq ▸ vA)
    simp [swapTwo,vb,vc]
  have pf : p ∈ (swapTwo A v b c)ᶜ := ins (out H.pB) H.bp.ne.symm (Ne.symm cp)
  have ff : f ∈ (swapTwo A v b c)ᶜ := ins (out H.fB) (by grind) (Ne.symm cf)
  have qf : q ∈ (swapTwo A v b c)ᶜ := ins (out H.qB) (by grind) (Ne.symm cq)
  have rf : r ∈ (swapTwo A v b c)ᶜ := ins rout (fun h => cbn (h ▸ cr)) cr.ne.symm
  have fail := H.noSwap v vA b H.bB c cB bc
  simp only [Removable,not_forall,not_le] at fail
  obtain ⟨z,zm,zd⟩ := fail
  have ze : z ∈ A.erase v := by
    rcases mem_insert.mp zm with eq|zs
    · subst z
      have hi := witness2 G _ b p v pf vout (fun e => mem_compl.mp (out H.pB) (e ▸ vA)) H.bp ((H.nb v vA).2 vU)
      omega
    · rcases mem_insert.mp zs with eq|zr
      · subst z
        have hi := witness2 G _ c r v rf vout (fun e => mem_compl.mp rout (e ▸ vA)) cr cv
        omega
      · exact zr
  obtain ⟨zv,zA⟩ := mem_erase.mp ze
  by_cases zU : z ∈ U
  · exact ⟨z,zU,zv,zd⟩
  have bnot : ¬ G.Adj b z := fun bz => zU ((H.nb z zA).1 bz)
  obtain ⟨zt,cz,_⟩ := swapTwo_one_loss G vA bn cn bc H.remA zA bnot zd
  have zW := (H.tightA z zA cz zt.le).resolve_left zU
  have hi := witness2 G _ z f q ff qf H.fq.ne ((H.nf z zA).2 zW).symm (H.wq z zW)
  omega

/-- A swappable vertex avoids both ends of U when U is an edge.  The first
exchange excludes the endpoint missing p; in the second exchange that endpoint
gains its opposite endpoint, so a lost blocker is harmless. -/
theorem ear_swap_avoids_edge_U (G : SimpleGraph V) {A B U W : Finset V} {b p f q c : V}
    (H : EarSwapShape G A B U W b p f q c) (cB : c ∈ B)
    (hc : c ∉ ({b,p,f,q} : Finset V)) (de : d G Aᶜ c = 1)
    {x y : V} (xU : x ∈ U) (yU : y ∈ U) (xy : x ≠ y) (U2 : U.card = 2)
    (adj : G.Adj x y) (missing : ¬ G.Adj x p) : ∀ v ∈ U, ¬ G.Adj c v := by
  classical
  have eqU : U = {x,y} := (eq_of_subset_of_card_le (insert_subset xU (singleton_subset_iff.mpr yU))
    (by rw [U2,card_pair xy])).symm
  have bc : b ≠ c := by simp at hc; grind
  have cn := disjoint_right.mp H.dis cB
  have bn := disjoint_right.mp H.dis H.bB
  have yn := H.UA yU
  have xn := H.UA xU
  have yp := (H.uRescue x xU missing y yU (Ne.symm xy)).2
  have Nvx : ¬ G.Adj c x := by
    intro cx
    obtain ⟨z,zu,zx,dz⟩ := blockSwap_forces_other_U G H cB hc de xU cx
    have zy : z = y := by rw [eqU] at zu; simpa [zx] using zu
    subst z
    have px : p ≠ x := fun eq => (disjoint_right.mp H.dis H.pB) (eq ▸ xn)
    have xout : x ∈ (swapTwo A x b c)ᶜ := by
      have xb : x ≠ b := fun eq => bn (eq ▸ xn)
      have xc : x ≠ c := fun eq => cn (eq ▸ xn)
      simp [swapTwo,xb,xc]
    have pout : p ∈ (swapTwo A x b c)ᶜ := by
      have pa := disjoint_right.mp H.dis H.pB
      have pb := H.bp.ne.symm
      have pc : p ≠ c := by simp at hc; grind
      simp [swapTwo,pa,pb,pc]
    have hi := witness2 G _ y p x pout xout px yp adj.symm
    omega
  have Nvy : ¬ G.Adj c y := by
    intro cy
    obtain ⟨z,zu,zy,dz⟩ := blockSwap_forces_other_U G H cB hc de yU cy
    have zx : z = x := by rw [eqU] at zu; simpa [zy] using zu
    subst z
    have ds := swapTwo_d G yn bn cn bc x
    have bx := (H.nb x xn).2 xU
    simp only [bx,Nvx,adj.symm,ite_true,ite_false,add_zero] at ds
    have orig := H.remA x xn
    omega
  intro v vu
  rw [eqU] at vu; simp only [mem_insert,mem_singleton] at vu
  rcases vu with rfl|rfl <;> assumption

/-- In the value-two case an adjacent outside pair cannot both see the B-mate:
otherwise those three neighbors form a clique (which gives three triangles). -/
theorem two_tri_blocker_edge_missing (G : SimpleGraph V) {b p x y : V}
    (bp : G.Adj b p) (bx : G.Adj b x) (by' : G.Adj b y) (xy : G.Adj x y)
    (px : p ≠ x) (py : p ≠ y) (b2 : triangleCount G b = 2) :
    ¬ G.Adj x p ∨ ¬ G.Adj y p := by
  classical
  by_contra! h
  have a := h.1.symm
  have f := h.2.symm
  have N : ({p,x,y} : Finset V) ⊆ univ.filter (G.Adj b) :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,bp⟩) (insert_subset (mem_filter.mpr ⟨mem_univ _,bx⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,by'⟩)))
  have e := card_le_card (edges_mono G N)
  rw [← triangle_eq_edges,b2] at e
  have pn : p ∉ ({x,y} : Finset V) := by simp [px,py]
  have xn : x ∉ ({y} : Finset V) := by simpa using xy.ne
  rw [edges_insert_exact G pn,edges_insert_exact G xn] at e
  have xx : d G {y} x = 1 := by simp [d,Finset.filter_singleton,xy]
  have pp : d G {x,y} p = 2 := by simp [d,Finset.filter_insert,Finset.filter_singleton,a,f,xy.ne]
  omega

#print axioms ear_swap_avoids_edge_U
#print axioms two_tri_blocker_edge_missing

/-- Both avoidance assertions of IV.4, allowing coincident B-mates. -/
theorem both_swappable_avoidances (G : SimpleGraph V) {A B U W : Finset V} {b p f q c : V}
    (H : EarSwapShape G A B U W b p f q c) (cB : c ∈ B) (C : c ∉ ({b,p,f,q}:Finset V))
    (one : d G Aᶜ c = 1) (U2 : U.card=2) (τb : triangleCount G b = 2) :
    (∀ v ∈ W, ¬ G.Adj c v) ∧
    ((∃ x ∈ U, ∃ y ∈ U, G.Adj x y) → ∀ v ∈ U, ¬ G.Adj c v) := by
  refine ⟨ear_shape_avoids_W G c H cB C one,?_⟩
  rintro ⟨x,xU,y,yU,xy⟩
  have npx : p ≠ x := fun h => disjoint_left.mp H.dis (H.UA xU) (h ▸ H.pB)
  have npy : p ≠ y := fun h => disjoint_left.mp H.dis (H.UA yU) (h ▸ H.pB)
  obtain nx|ny := two_tri_blocker_edge_missing G H.bp ((H.nb x (H.UA xU)).2 xU)
    ((H.nb y (H.UA yU)).2 yU) xy npx npy τb
  · exact ear_swap_avoids_edge_U G H cB C one xU yU xy.ne U2 xy nx
  · exact ear_swap_avoids_edge_U G H cB C one yU xU xy.ne.symm U2 xy.symm ny

#print axioms both_swappable_avoidances
end Audit017.Unique
