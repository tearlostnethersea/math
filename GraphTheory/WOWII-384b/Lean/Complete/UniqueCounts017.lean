import Audit017Root
import Unique017
import Pair017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equality for the ordinary-vertex triangle estimate forces both endpoints of its
unique external edge to see every vertex of B. -/
theorem saturated_ordinary (G : SimpleGraph V) {B : Finset V} {x : V}
    (bne : B.Nonempty) (low : d G Bᶜ x ≤ 1)
    (sat : (Pair.edges G B).card + B.card ≤ triangleCount G x) :
    ∃ z ∉ B, G.Adj x z ∧ (∀ y ∉ B, G.Adj x y → y = z) ∧
      (∀ y ∈ B, G.Adj x y ∧ G.Adj z y) := by
  classical
  let N := univ.filter (G.Adj x)
  let I := B.filter (G.Adj x)
  let O := Bᶜ.filter (G.Adj x)
  have he : triangleCount G x ≤ (Pair.edges G N).card := Pair.triangle_le_edges G x
  have isub : I ⊆ B := filter_subset _ _
  have il := card_le_card isub
  have el := card_le_card (Pair.edges_mono G isub)
  have bp := card_pos.mpr bne
  by_cases hp : O.Nonempty
  case neg =>
    have sub : N ⊆ B := by
      intro y hy
      by_contra hn
      exact hp ⟨y,mem_filter.mpr ⟨mem_compl.mpr hn,(mem_filter.mp hy).2⟩⟩
    have := card_le_card (Pair.edges_mono G sub)
    omega
  obtain ⟨z,hz⟩ := hp
  have outside : ∀ y ∉ B, G.Adj x y → y = z := by
    intro y hy ha
    exact card_le_one.mp low y (mem_filter.mpr ⟨mem_compl.mpr hy,ha⟩) z hz
  have sub : N ⊆ insert z I := by
    intro y hy
    by_cases yb : y ∈ B
    · exact mem_insert_of_mem (mem_filter.mpr ⟨yb,(mem_filter.mp hy).2⟩)
    · exact mem_insert.mpr (Or.inl (outside y yb (mem_filter.mp hy).2))
  have est := (he.trans (card_le_card (Pair.edges_mono G sub))).trans (Pair.edges_insert_le G I z)
  have dz : d G I z ≤ I.card := card_filter_le _ _
  have ieq : I = B := eq_of_subset_of_card_le isub (by omega)
  have satI : (I.filter (G.Adj z)).card = I.card := by
    change d G I z = I.card; omega
  have iz : I.filter (G.Adj z) = I :=
    eq_of_subset_of_card_le (filter_subset _ _) satI.ge
  refine ⟨z,mem_compl.mp (mem_filter.mp hz).1,(mem_filter.mp hz).2,outside,?_⟩
  intro y hy
  have yi : y ∈ I := ieq ▸ hy
  exact ⟨(mem_filter.mp yi).2,(mem_filter.mp (iz.symm ▸ yi)).2⟩

#print axioms saturated_ordinary

/-- Upper bound at a tight center. Its B-neighbors induce no edge: any edge there
would force a free vertex of B-degree at least two. The ear meets only the other
center in this neighborhood, and there is only one other exterior neighbor. -/
theorem tight_center_count (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (ha : a ∈ B) (hb : b ∈ B) (hw : w ∉ B) (hwa : G.Adj w a)
    (hwonly : ∀ y, G.Adj w y → y = a ∨ y = b)
    (hlow : ∀ y ∈ B, y ≠ a → y ≠ b → d G B y ≤ 1)
    (ht : d G Bᶜ a = 2) : triangleCount G a ≤ B.card := by
  classical
  let N := univ.filter (G.Adj a)
  let I := B.filter (G.Adj a)
  let O := (Bᶜ.erase w).filter (G.Adj a)
  have noedge : Pair.edges G I = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hc,sub⟩ := mem_filter.mp he
    have cl := SimpleGraph.mem_cliqueFinset_iff.mp hc
    obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp cl.card_eq
    have huv : G.Adj u v := cl.isClique (by simp) (by simp) hne
    have ui := sub (show u ∈ ({u,v} : Finset V) by simp)
    have vi := sub (show v ∈ ({u,v} : Finset V) by simp)
    obtain ⟨ub,ua⟩ := mem_filter.mp ui
    obtain ⟨vb,va⟩ := mem_filter.mp vi
    have nofree : ∀ {x y}, x ∈ B → G.Adj a x → x ≠ b → y ∈ B → G.Adj x y → a ≠ y → False := by
      intro x y xb ax xne yb xy ane
      have hi := hlow x xb ax.ne.symm xne
      have lo : 2 ≤ d G B x := Finset.one_lt_card.mpr
        ⟨a,mem_filter.mpr ⟨ha,ax.symm⟩,y,mem_filter.mpr ⟨yb,xy⟩,ane⟩
      omega
    by_cases une : u = b
    · exact nofree vb va (fun eq => huv.ne (une.trans eq.symm)) ub huv.symm ua.ne
    · exact nofree ub ua une vb huv va.ne
  have hi : I ⊆ B.erase a := by
    intro y hy
    exact mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm,(mem_filter.mp hy).1⟩
  have wi := d_insert G (notMem_erase w Bᶜ) a
  rw [insert_erase (mem_compl.mpr hw)] at wi
  simp [hwa] at wi
  have oe : O.card = 1 := by change d G (Bᶜ.erase w) a = 1; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp oe
  have zO : z ∈ O := by simp [hz]
  have zB : z ∉ B := mem_compl.mp (mem_erase.mp (mem_filter.mp zO).1).2
  have subN : N ⊆ insert w (insert z I) := by
    intro y hy
    by_cases yb : y ∈ B
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨yb,(mem_filter.mp hy).2⟩))
    by_cases yw : y = w
    · simp [yw]
    have yo : y ∈ O := mem_filter.mpr ⟨mem_erase.mpr ⟨yw,mem_compl.mpr yb⟩,(mem_filter.mp hy).2⟩
    rw [hz] at yo; simp [mem_singleton.mp yo]
  have dow : (insert z I).filter (G.Adj w) ⊆ {b} := by
    intro y hy
    obtain ⟨ym,hyadj⟩ := mem_filter.mp hy
    rcases hwonly y hyadj with rfl|rfl
    · rcases mem_insert.mp ym with rfl|yi
      · exact False.elim (zB ha)
      · exact False.elim ((mem_filter.mp yi).2.ne rfl)
    · simp
  have d1 : d G (insert z I) w ≤ 1 := by
    simpa [d] using card_le_card dow
  have d2 : d G I z ≤ I.card := card_filter_le _ _
  have ic := card_le_card hi
  have bc := card_erase_add_one ha
  have tl := ((Pair.triangle_le_edges G a).trans (card_le_card (Pair.edges_mono G subN))).trans
    (Pair.edges_insert_le G (insert z I) w)
  have el := Pair.edges_insert_le G I z
  rw [noedge] at el
  simp at el
  omega

/-- Away from the centers, removing the ear makes no difference to exterior degree. -/
theorem external_degree_noear {G : SimpleGraph V} {B : Finset V} {w x : V}
    (hw : w ∉ B) (hx : ¬ G.Adj w x) : d G Bᶜ x = d G (Bᶜ.erase w) x := by
  have e := d_insert G (notMem_erase w Bᶜ) x
  rw [insert_erase (mem_compl.mpr hw)] at e
  simpa [hx] using e

/-- Equal cardinalities from the j=0 pigeonhole step cannot coexist with an ordinary
vertex which attains the extremal triangle count. A tight center sees both endpoints
and the ear; with no tight center both endpoints are ordinary true twins. -/
theorem jzero_saturation_impossible (G : SimpleGraph V) {B : Finset V} {a b w x : V}
    (ha : a ∈ B) (hb : b ∈ B) (hw : w ∉ B)
    (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (hx : x ∈ Bᶜ.erase w) (hn : x ∉ special G B w)
    (heq : (special G B w).card = (tight G {a,b} B).card)
    (hdist : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (sat : (Pair.edges G B).card + B.card ≤ triangleCount G x) : False := by
  classical
  have ear : ∀ {u}, u ∉ B → ¬ G.Adj w u := by
    intro u h hou
    rcases hwonly u hou with rfl|rfl <;> contradiction
  have ordinary : ∀ {u}, u ∈ Bᶜ.erase w → u ∉ special G B w → d G Bᶜ u ≤ 1 := by
    intro u hu hn
    rw [external_degree_noear hw (ear (mem_compl.mp (mem_erase.mp hu).2))]
    by_contra! hd
    exact hn (mem_filter.mpr ⟨hu,hd⟩)
  obtain ⟨z,hzb,hxz,huniq,sees⟩ := saturated_ordinary G ⟨a,ha⟩ (ordinary hx hn) sat
  have hxb := mem_compl.mp (mem_erase.mp hx).2
  have hzw : z ≠ w := fun e => ear hxb (e ▸ hxz.symm)
  have za : z ∈ Bᶜ.erase w := mem_erase.mpr ⟨hzw,mem_compl.mpr hzb⟩
  have Tem : tight G {a,b} B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hp,ht⟩ := mem_filter.mp hu
    have huB : u ∈ B := by
      simp only [mem_insert,mem_singleton] at hp; rcases hp with rfl|rfl <;> assumption
    have wu : G.Adj w u := by
      simp only [mem_insert,mem_singleton] at hp; rcases hp with rfl|rfl <;> assumption
    have e := d_insert G (notMem_erase w Bᶜ) u
    rw [insert_erase (mem_compl.mpr hw)] at e
    simp [wu] at e
    have de : 2 ≤ d G (Bᶜ.erase w) u := one_lt_card.mpr
      ⟨x,mem_filter.mpr ⟨hx,(sees u huB).1.symm⟩,
       z,mem_filter.mpr ⟨za,(sees u huB).2.symm⟩,hxz.ne⟩
    omega
  have Xem : special G B w = ∅ := card_eq_zero.mp (by simpa [Tem] using heq)
  have zlow := ordinary za (by simp [Xem])
  have same : triangleCount G x = triangleCount G z := triangleCount_eq_of_twins G x z (by
    intro u ux uz
    by_cases ub : u ∈ B
    · exact ⟨fun _ => (sees u ub).2,fun _ => (sees u ub).1⟩
    · have xnot : ¬ G.Adj x u := fun adj => uz (huniq u ub adj)
      have znot : ¬ G.Adj z u := by
        intro zu
        have e : 2 ≤ d G Bᶜ z := one_lt_card.mpr
          ⟨u,mem_filter.mpr ⟨mem_compl.mpr ub,zu⟩,
           x,mem_filter.mpr ⟨mem_compl.mpr hxb,hxz.symm⟩,ux⟩
        omega
      simp [xnot,znot])
  exact hxz.ne (hdist (by simp [(mem_erase.mp hx).1]) (by simp [hzw]) same)

#print axioms tight_center_count
#print axioms jzero_saturation_impossible

/-- Complete branch IV.3, with actual graph conditions. In a balanced optimal
partition of the unique-ear graph whose remaining triangle values are distinct
and at least 2, no blockers and positive edge defect are contradictory. No bounds
on triangle counts other than the hypothesis on R are supplied as assumptions. -/
theorem jzero_positive_defect_impossible (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (hab : a ≠ b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (hwonly : ∀ u, G.Adj w u → u = a ∨ u = b)
    (hdeg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (o : Optimal G {a,b} (univ.erase w) B)
    (r : Removable G B) (bmax : B.card = M G) (balanced : Bᶜ.card = B.card)
    {h : ℕ} (hh : 3 ≤ h) (hR : (univ.erase w : Finset V).card = 2*h+1)
    (hj : blockers G {a,b} B = ∅) (defect : (Pair.edges G B).card < h)
    (hdist : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (htri : ∀ x ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G x) : False := by
  classical
  let P : Finset V := {a,b}
  let R := (univ.erase w : Finset V)
  let A := Bᶜ.erase w
  let X := special G B w
  let L := tight G P B
  let C := B \ P
  have ha : a ∈ B := o.pins (by simp)
  have hb : b ∈ B := o.pins (by simp)
  have hw : w ∉ B := fun h => (notMem_erase _ _) (o.domain h)
  have hpw : ∀ y ∈ P, G.Adj w y := by
    intro y hy
    simp only [P,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption
  have ear : ∀ {y}, y ∉ B → ¬ G.Adj w y := by
    intro y hn hey; rcases hwonly y hey with rfl|rfl <;> contradiction
  have hBlen := card_compl_add_card B
  have hRlen := card_erase_add_one (mem_univ w)
  rw [card_univ] at hRlen
  have hB : B.card = h+1 := by omega
  have hAe := card_erase_add_one (mem_compl.mpr hw)
  have hA : A.card = h := by change (Bᶜ.erase w).card = h; omega
  have hP : P.card = 2 := card_pair hab
  have hL : L ⊆ P := filter_subset _ _
  have hXL : X.card ≤ L.card := by
    have b := special_card_le G r bmax hw hpw (optimal_free_bounds o).2
      (fun y hy _ => hdeg y (fun e => hw (e ▸ hy)))
    simpa [hj,X,L,P] using b
  have hlow : ∀ u ∈ A, u ∉ X → d G A u ≤ 1 := by
    intro u hu hn
    by_contra! hd
    exact hn (mem_filter.mpr ⟨hu,hd⟩)
  have hxb : X.card ≤ 2 := hXL.trans ((card_le_card hL).trans_eq hP)
  have an : A.Nonempty := card_pos.mp (by omega)
  have hAE := Pair.edges_few_special G A X hxb hlow A Subset.rfl an
  have hCover : R ⊆ A ∪ C ∪ P := by
    intro y hy
    by_cases hp : y ∈ P
    · exact mem_union_right _ hp
    by_cases yb : y ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨yb,hp⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_compl.mpr yb⟩))
  have bLow : ∀ x ∈ B, x ≠ a → x ≠ b → d G B x ≤ 1 := by
    intro u hu ua ub
    exact (optimal_free_bounds o).2 u hu (by simp [ua,ub])
  have Ac : Aᶜ = insert w B := by
    ext u
    simp [A]
  have Cbound : ∀ c ∈ C, triangleCount G c ≤ 2*h-1 := by
    intro c hc
    obtain ⟨cb,cp⟩ := mem_sdiff.mp hc
    have free := (optimal_free_bounds o).2 c cb cp
    have nwc : ¬ G.Adj w c := by
      intro wc; rcases hwonly c wc with rfl|rfl <;> simp [P] at cp
    have da : d G Aᶜ c ≤ 1 := by
      rw [Ac,d_insert G hw]
      simpa [nwc] using free
    have t := Pair.triangle_atmost_one_outside G A c da
    omega
  have Abound : ∀ x ∈ A \ X, triangleCount G x ≤ 2*h := by
    intro x hx
    obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
    have xo := mem_compl.mp (mem_erase.mp xa).2
    have low := hlow x xa xn
    have e := external_degree_noear hw (ear xo)
    have t := Pair.triangle_atmost_one_outside G B x (by rw [e]; exact low)
    omega
  have Lbound : ∀ u ∈ L, triangleCount G u ≤ h+1 := by
    intro u hu
    obtain ⟨up,ut⟩ := mem_filter.mp hu
    simp only [P,mem_insert,mem_singleton] at up
    rcases up with rfl|rfl
    · exact (tight_center_count G ha hb hw hwa hwonly bLow ut).trans_eq hB
    · exact (tight_center_count G hb ha hw hwb (fun y hy => (hwonly y hy).symm)
        (fun y hy yb ya => bLow y hy ya yb) ut).trans_eq hB
  obtain ⟨eq,x,hx,_,τx⟩ := no_blockers_count_saturation (triangleCount G) R X P A C L h
    hh hR hP hCover hL hXL hdist htri Abound Cbound Lbound
  exact jzero_saturation_impossible G ha hb hw hwa hwb hwonly (mem_sdiff.mp hx).1
    (mem_sdiff.mp hx).2 eq hdist (by omega)

#print axioms jzero_positive_defect_impossible
end Audit017.Unique
