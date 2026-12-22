import MateTight017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Full last exchange in IV.8.2, with the extremal properties supplied by the
preceding threshold theorem. The failed swap locates a center of count at most
two, different from the tight center already of count two. -/
theorem mate_terminal_swap (G : SimpleGraph V) {B : Finset V} {w a b f p x y : V}
    (res : PositiveBlockerResidual G w a b 4 B) (block : blockers G {a,b} B={f})
    (deg : ∀ k, k≠w → 3 ≤ d G univ k) (ab : a≠b)
    (wp : ∀ k, G.Adj w k ↔ k ∈ ({a,b}:Finset V))
    (supp : ∀ i j,G.Adj i j → ∃ z,G.Adj i z ∧ G.Adj j z)
    (pP : p∉({a,b}:Finset V)) (fN : B.filter (G.Adj f)={p})
    (fA : (Bᶜ.erase w).filter (G.Adj f)={x,y}) (xy : x≠y)
    (hB : B.card=5) (hA : (Bᶜ.erase w).card=4)
    (three : (special G B w).card=3) (uv : ({x,y}:Finset V)⊆special G B w)
    (cl : G.IsClique (special G B w)) (pall : ∀ k∈Bᶜ.erase w,G.Adj p k)
    (f3 : triangleCount G f=3)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ k∈(univ.erase w : Finset V),2≤triangleCount G k) : False := by
  classical
  let P : Finset V := {a,b}
  let A := Bᶜ.erase w
  let S := swapTwo B f x y
  have sx := uv (show x∈({x,y}:Finset V) by simp)
  have sy := uv (show y∈({x,y}:Finset V) by simp)
  have xyE : G.Adj x y := cl sx sy xy
  have ⟨pB,fp⟩ := mem_filter.mp (show p∈B.filter (G.Adj f) by simp [fN])
  have ⟨xa,fx⟩ := mem_filter.mp (show x∈(Bᶜ.erase w).filter (G.Adj f) by simp [fA])
  have ⟨ya,fy⟩ := mem_filter.mp (show y∈(Bᶜ.erase w).filter (G.Adj f) by simp [fA])
  have xn := mem_compl.mp (mem_erase.mp xa).2; have yn := mem_compl.mp (mem_erase.mp ya).2
  have wn : w∉B := fun e => notMem_erase _ _ (res.opt.domain e)
  have jf : f∈blockers G P B := by simp [P,block]
  obtain ⟨fB,fP,fd,_⟩ := mem_blockers.mp jf
  have free := (optimal_free_bounds res.opt).2
  have wo : ∀ k, G.Adj w k → k=a ∨ k=b := fun k e => by simpa using (wp k).1 e
  have wa := (wp a).2 (by simp); have wb := (wp b).2 (by simp)
  obtain ⟨t,tp,z,za,tz,zx,zy,tOnly,t2⟩ := mate_terminal_tight G res block deg ab wp pP fN fA hB three f3 inj tri
  have tB := res.opt.pins tp
  have avoid (c : V) (cb : c∈B) (cpn : c∉P) (cf : c≠f) (cp : c≠p) (dc : d G B c=1) :
      ¬G.Adj c x ∧ ¬G.Adj c y := by
    have H : OneBlockData G B w a b f p c x y 4 := ⟨res,block,deg,ab,wa,wb,wo,supp,inj,tri,cb,cpn,cf,cp,dc,pB,fp,xa,ya,fx,fy,xy⟩
    have no : ¬(G.Adj c x ∨ G.Adj c y) := by
      intro hit
      obtain ⟨t',tp',k,ka,_,_,tk,ck,kd,_⟩ := one_block_edge_avoid H xyE hit
      have dt := degree_three_witness G B k (res.opt.pins tp') cb pB tk.symm ck.symm (pall k ka).symm
        (fun eq => cpn (eq ▸ tp')) (fun eq => pP (eq ▸ tp')) cp
      omega
    exact ⟨fun e => no (Or.inl e),fun e => no (Or.inr e)⟩
  have fail : ¬Removable G S := by
    intro rem
    have h := (rem_iff_le_M G S.card).2 ⟨S,rem,le_rfl⟩
    change (swapTwo B f x y).card≤_ at h
    rw [swapTwo_card fB xn yn xy,res.maxB] at h; omega
  simp only [Removable,not_forall,not_le] at fail
  obtain ⟨r,rs,rd⟩ := fail
  have move := swapTwo_d G fB xn yn xy r
  change d G Sᶜ r+ _ + _ = d G Bᶜ r+_ at move
  have rold : r∈B.erase f := by
    rcases mem_insert.mp rs with e|rs
    · subst r
      have d0 := ((mem_filter.mp sx).2).trans (d_mono G (erase_subset w Bᶜ) x)
      simp only [SimpleGraph.irrefl,xyE.symm,fx,ite_true,ite_false,add_zero] at move
      omega
    · rcases mem_insert.mp rs with e|rs
      · subst r
        have d0 := ((mem_filter.mp sy).2).trans (d_mono G (erase_subset w Bᶜ) y)
        simp only [SimpleGraph.irrefl,xyE,fy,ite_true,ite_false,add_zero] at move
        omega
      · exact rs
  obtain ⟨rf,rB⟩ := mem_erase.mp rold
  have cap : d G Bᶜ r≤3 := by split at move <;> split at move <;> split at move <;> omega
  have rp : r≠p := by
    rintro rfl
    have sub : A⊆Bᶜ.filter (G.Adj r) := fun i hi => mem_filter.mpr ⟨(mem_erase.mp hi).2,pall i hi⟩
    have le := card_le_card sub; change A.card≤d G Bᶜ r at le; change A.card=4 at hA; omega
  have rpin : r∈P := by
    by_contra rn
    have up := free r rB rn
    by_cases dc : d G B r=1
    · obtain ⟨nx,ny⟩ := avoid r rB rn rf rp dc
      have nx' : ¬G.Adj x r := fun e => nx e.symm
      have ny' : ¬G.Adj y r := fun e => ny e.symm
      simp only [nx',ny',ite_false,add_zero] at move
      have rem := res.remB r rB; omega
    · have ds := d_split G B r; have dw := deg r (mem_erase.mp (res.opt.domain rB)).1
      have d3 : d G univ r=3 := by omega
      have lo := tri r (res.opt.domain rB); have hi := cubic_triangles_le G r d3
      rcases (show triangleCount G r=2 ∨ triangleCount G r=3 by omega) with tt|tt
      · exact rn (inj (res.opt.domain rB) (res.opt.domain tB) (tt.trans t2.symm) ▸ tp)
      · exact rf (inj (res.opt.domain rB) (res.opt.domain fB) (tt.trans f3.symm))
  have keep (k : V) (kn : k∉B) (kx : k≠x) (ky : k≠y) : k∈Sᶜ := by simp [S,swapTwo,kn,kx,ky]
  have wkeep := keep w wn (mem_erase.mp xa).1.symm (mem_erase.mp ya).1.symm
  have wr := (wp r).2 rpin
  have rOnly (k : V) (ka : k∈A) (rk : G.Adj r k) : k=x ∨ k=y := by
    by_contra! ns
    have := witness2 G _ r w k wkeep (keep k (mem_compl.mp (mem_erase.mp ka).2) ns.1 ns.2)
      (mem_erase.mp ka).1.symm wr.symm rk
    omega
  have rt : r≠t := by
    rintro rfl
    exact (rOnly z za tz).elim zx zy
  have pair : P={r,t} := (eq_of_subset_of_card_le (insert_subset rpin (singleton_subset_iff.mpr tp))
    (by simp [P,ab,rt])).symm
  have rInternal (k : V) (kb : k∈B) (rk : G.Adj r k) : k=t := by
    by_contra kt
    have kn : k∉P := by
      intro kp; rw [pair] at kp; rcases mem_insert.mp kp with e|e
      · exact rk.ne e.symm
      · exact kt (mem_singleton.mp e)
    have kf : k≠f := by
      intro eq; have nr := mem_singleton.mp (show r∈({p}:Finset V) from fN ▸ mem_filter.mpr ⟨rB,eq ▸ rk.symm⟩)
      exact rp nr
    have kp : k≠p := by
      intro eq; subst k
      exact rf (card_le_one.mp (free p pB pP) r (mem_filter.mpr ⟨rB,rk.symm⟩) f (mem_filter.mpr ⟨fB,fp.symm⟩))
    have km : r∈B.filter (G.Adj k) := mem_filter.mpr ⟨rB,rk.symm⟩
    have dk : d G B k=1 := Nat.le_antisymm (free k kb kn) (card_pos.mpr ⟨r,km⟩)
    have ⟨nx,ny⟩ := avoid k kb kn kf kp dk
    obtain ⟨j,rj,kj⟩ := supp r k rk
    have jn : j∉B := by
      intro jb
      exact rj.ne (card_le_one.mp (free k kb kn) r km j (mem_filter.mpr ⟨jb,kj⟩))
    have jw : j≠w := fun e => kn ((wp k).1 (e ▸ kj.symm))
    exact (rOnly j (mem_erase.mpr ⟨jw,mem_compl.mpr jn⟩) rj).elim (fun e => nx (e ▸ kj)) (fun e => ny (e ▸ kj))
  have N : univ.filter (G.Adj r) ⊆ ({w,t,x,y}:Finset V) := by
    intro k hk
    have rk := (mem_filter.mp hk).2
    by_cases kb : k∈B
    · simp [rInternal k kb rk]
    by_cases kw : k=w
    · simp [kw]
    rcases rOnly k (mem_erase.mpr ⟨kw,mem_compl.mpr kb⟩) rk with e|e <;> simp [e]
  have tx : ¬G.Adj t x := fun e => zx (tOnly x xa e).symm
  have ty : ¬G.Adj t y := fun e => zy (tOnly y ya e).symm
  have wx : ¬G.Adj w x := fun e => xn (res.opt.pins ((wp x).1 e))
  have wy : ¬G.Adj w y := fun e => yn (res.opt.pins ((wp y).1 e))
  have wt := (wp t).2 tp
  have b0 := (edges_le_choose G ({x,y}:Finset V)); rw [card_pair xy] at b0
  change (edges G ({x,y}:Finset V)).card≤1 at b0
  have b1 := edges_insert_le G ({x,y}:Finset V) t
  have b2 := edges_insert_le G ({t,x,y}:Finset V) w
  simp [d,filter_insert,filter_singleton,tx,ty] at b1
  simp [d,filter_insert,filter_singleton,wt,wx,wy] at b2
  have up := (triangle_le_edges G r).trans (card_le_card (edges_mono G N))
  have lo := tri r (res.opt.domain rB)
  have eq : triangleCount G r=triangleCount G t := by omega
  exact rt (inj (res.opt.domain rB) (res.opt.domain tB) eq)
#print axioms mate_terminal_swap
end Audit017.Unique
