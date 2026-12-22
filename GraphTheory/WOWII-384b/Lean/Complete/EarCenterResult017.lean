import EarPinPair017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

def SwLeaf (G : SimpleGraph V) (B P : Finset V) (b p f q c : V) :=
  c ∈ B ∧ c ∉ P ∧ c ∉ ({b,p,f,q}:Finset V) ∧ d G B c=1

structure DisjointFacts (G : SimpleGraph V) (B : Finset V) (w l r b p f q : V) (U W : Finset V) : Prop where
  bB : b ∈ B
  fB : f ∈ B
  bP : b ∉ ({l,r}:Finset V)
  fP : f ∉ ({l,r}:Finset V)
  hi : ∀ y ∈ univ.erase w, y ≠ b → y ≠ f → 4 ≤ triangleCount G y ∧ 4 ≤ d G univ y
  pinHigh : ∀ t ∈ ({l,r}:Finset V), 3 ≤ d G Bᶜ t
  noSwap : ∀ v ∈ B, ∀ x ∈ Bᶜ, ∀ y ∈ Bᶜ, x≠y → ¬ Removable G (swapTwo B v x y)
  avoidW : ∀ c, SwLeaf G B {l,r} b p f q c → ∀ v ∈ W, ¬ G.Adj c v

theorem disjoint_facts (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ y ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G y) :
    DisjointFacts G B w l r b p f q U W := by
  classical
  let P : Finset V := {l,r}
  have o := D.res.opt
  have bj : b ∈ blockers G P B := by change b∈blockers G {l,r} B; simp [D.jEq]
  have fj : f ∈ blockers G P B := by change f∈blockers G {l,r} B; simp [D.jEq]
  have bf : b ≠ f := by intro e; have h1 := D.bCount; have h2 := D.fCount; rw [e] at h1; omega
  have two : (blockers G P B).card=2 := by change (blockers G {l,r} B).card=2; rw [D.jEq, card_pair bf]
  refine ⟨(mem_blockers.mp bj).1,(mem_blockers.mp fj).1,(mem_blockers.mp bj).2.1,(mem_blockers.mp fj).2.1,?_,?_,?_,?_⟩
  · intro y yr yb yf
    exact two_blockers_other_high G o inj lo two yr (by simp [D.jEq,yb,yf])
  · intro t tp
    have low := D.res.remB t (o.pins tp)
    by_contra! small
    have eq : d G Bᶜ t=2 := by omega
    have tm : t ∈ tight G {l,r} B := mem_filter.mpr ⟨tp,eq⟩
    simp [D.noTight] at tm
  · intro v vb x xa y ya xy rem
    have plus := swapTwo_card vb (mem_compl.mp xa) (mem_compl.mp ya) xy
    have up := (rem_iff_le_M G _).2 ⟨_,rem,le_rfl⟩
    have maxB := D.res.maxB
    omega
  · intro c cs
    exact ear_shape_avoids_W G c (D.shape c cs.1 cs.2.1) cs.1 cs.2.2.1 (by simpa using cs.2.2.2)

structure SaturatedPin (G : SimpleGraph V) (B : Finset V) (w l r t : V) (K : Finset V) : Prop where
  pin : t ∈ ({l,r}:Finset V)
  count : triangleCount G t=4
  exterior : Bᶜ.filter (G.Adj t)=insert w K
  noLeaf : ∀ c ∈ B, c ∉ ({l,r}:Finset V) → ¬ G.Adj t c
  clique : G.IsClique K
  both : ∀ c ∈ ({l,r}:Finset V), ∀ x ∈ K, G.Adj c x

theorem assemble_pin (G : SimpleGraph V) {B U W K : Finset V} {w l r t b p f q : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (F : DisjointFacts G B w l r b p f q U W)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (tp : t ∈ ({l,r}:Finset V)) (deg : d G Bᶜ t=3) (K2 : K.card=2) (kA : K ⊆ Bᶜ.erase w)
    (tk : ∀ x ∈ K, G.Adj t x)
    (blk : ∀ z ∈ ({b,f}:Finset V), G.Adj t z → ∀ x ∈ K, ¬ G.Adj z x)
    (avoid : ∀ c, SwLeaf G B {l,r} b p f q c → ∀ v ∈ K, ¬ G.Adj c v) :
    SaturatedPin G B w l r t K := by
  classical
  have o := D.res.opt
  have tb := o.pins tp
  have tb' : t ≠ b := fun e => F.bP (e ▸ tp)
  have tf' : t ≠ f := fun e => F.fP (e ▸ tp)
  have thi := (F.hi t (o.domain tb) tb' tf').1
  have wn : w ∉ B := fun wb => notMem_erase _ _ (o.domain wb)
  have wP : ∀ k, G.Adj w k → k ∈ ({l,r}:Finset V) := by intro k wk; simpa using wo k wk
  have wt : G.Adj w t := by rcases mem_insert.mp tp with rfl|x; exact wl; rcases mem_singleton.mp x with rfl; exact wr
  have nb := pin_three_neighbors G wn wt K2 kA deg tk
  have no := pin_pair_no_leaf G tp tb wP supp (optimal_free_bounds o).2 F.bB F.fB F.bP F.fP D.bp D.fq nb blk
    (fun c cb cp c4 cd => avoid c ⟨cb,cp,c4,cd⟩)
  have lh : l ∈ B := o.pins (by simp); have rh : r ∈ B := o.pins (by simp)
  rcases mem_insert.mp tp with rfl|tp'
  · obtain ⟨co,cl,ot⟩ := pin_pair_saturates G rh wn wr wP lh K2 kA nb no thi
    refine ⟨by simp,co,nb,no,cl,?_⟩
    intro c cp
    rcases mem_insert.mp cp with rfl|cp; exact tk
    rcases mem_singleton.mp cp with rfl; exact ot
  · rcases mem_singleton.mp tp' with rfl
    have e : ({l,t}:Finset V) = {t,l} := pair_comm _ _
    obtain ⟨co,cl,ot⟩ := pin_pair_saturates G lh wn wl (fun z hz => e ▸ wP z hz) rh K2 kA nb (e ▸ no) thi
    refine ⟨by simp,co,nb,no,cl,?_⟩
    intro c cp
    rcases mem_insert.mp cp with rfl|cp; exact ot
    rcases mem_singleton.mp cp with rfl; exact tk

/-- The center outcome of IV.5.2, line 196. Verified on the shared residual. -/
theorem actual_fullW (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ y ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G y)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (dis : Disjoint U W) (full : W ⊆ special G B w) :
    ∃ t, t ≠ q ∧ SaturatedPin G B w l r t W := by
  classical
  have F := disjoint_facts G D inj lo
  have H := D.shape b F.bB F.bP
  have o := D.res.opt
  obtain ⟨t,tp,tb,tq,ft,td,tw⟩ := ear_fullW_center G H F.pinHigh (optimal_free_bounds o).2
    (fun c cb cp c4 cd => F.avoidW c ⟨cb,cp,c4,cd⟩)
    (fun z zb znb znf => (F.hi z (o.domain zb) znb znf).2) D.bCount
    (fun x xb y yb => inj (o.domain xb) (o.domain yb)) D.u2 D.w2 dis F.noSwap
    (fun x xW => (mem_filter.mp (full xW)).2.trans (d_mono G (erase_subset _ _) x))
  refine ⟨t,tq,assemble_pin G D F wl wr wo supp tp td D.w2 D.wA tw ?_ F.avoidW⟩
  intro z zm tz x xW zx
  rcases mem_insert.mp zm with rfl|zm
  · exact disjoint_right.mp dis xW ((H.nb x (H.WA xW)).1 zx)
  · rcases mem_singleton.mp zm with rfl; exact ft tz.symm

/-- IV.5.2, line 198 for all U endpoints avoided by swappable leaves. -/
theorem actual_fullU_no_touch (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ y ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G y)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (dis : Disjoint U W) (full : U ⊆ special G B w)
    (avoid : ∀ c, SwLeaf G B {l,r} b p f q c → ∀ x ∈ U, ¬ G.Adj c x) :
    ∃ t, t ≠ p ∧ SaturatedPin G B w l r t U := by
  classical
  have F := disjoint_facts G D inj lo
  have H := D.shape b F.bB F.bP
  have o := D.res.opt
  obtain ⟨t,tb,t4,bt,td,tu,pr⟩ := ear_fullU_obstruction G H F.pinHigh (optimal_free_bounds o).2
    (fun z zb znb znf => (F.hi z (o.domain zb) znb znf).2) D.u2 D.w2 dis F.noSwap
    (fun x xU => (mem_filter.mp (full xU)).2.trans (d_mono G (erase_subset _ _) x))
  have tp : t ∈ ({l,r}:Finset V) := by
    by_contra ne
    obtain ⟨x,xu⟩ := card_pos.mp (show 0 < U.card by rw [D.u2]; decide)
    exact avoid t ⟨tb,ne,t4,pr.resolve_left ne⟩ x xu (tu x xu)
  have tnp : t ≠ p := fun e => t4 (by simp [e])
  refine ⟨t,tnp,assemble_pin G D F wl wr wo supp tp td D.u2 D.uA tu ?_ avoid⟩
  intro z zm tz x xu zx
  rcases mem_insert.mp zm with rfl|zm
  · exact bt tz.symm
  · rcases mem_singleton.mp zm with rfl
    exact disjoint_left.mp dis xu ((H.nf x (H.UA xu)).1 zx)

#print axioms actual_fullU_no_touch
#print axioms actual_fullW
end Audit017.Unique
