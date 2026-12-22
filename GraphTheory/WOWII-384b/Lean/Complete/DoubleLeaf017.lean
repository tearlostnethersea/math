import UniqueStop017
import Exchange017
namespace Audit017.Unique
open Finset
open Audit017.Pair
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A tight center's B-leaves all meet its unique outside non-ear neighbor. -/
theorem leaf_sees_unique_neighbor (G : SimpleGraph V) {B : Finset V} {a b t v w c : V}
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hwonly : ∀ k, G.Adj w k → k=a ∨ k=b) (tB : t∈B)
    (un : ∀ z∈Bᶜ.erase w, G.Adj t z → z=v)
    (cP : c∉({a,b}:Finset V)) (dc : d G B c ≤ 1) (tc : G.Adj t c) : G.Adj c v := by
  classical
  obtain ⟨k,tk,ck⟩ := supp t c tc
  have kn : k∉B := by
    intro kb
    exact tk.ne (card_le_one.mp dc t (mem_filter.mpr ⟨tB,tc.symm⟩) k (mem_filter.mpr ⟨kb,ck⟩))
  have kw : k≠w := by
    intro e
    rcases hwonly c (e ▸ ck.symm) with eq|eq <;> exact cP (by simp [eq])
  exact un k (mem_erase.mpr ⟨kw,mem_compl.mpr kn⟩) tk ▸ ck

/-- The double-leaf substitution of IV.7. If neither removed leaf meets a
blocker endpoint that misses its mate, failure produces one actual ordinary
vertex of triangle count exactly 3, incident with both removed leaves. -/
theorem one_block_two_leaf_witness (G : SimpleGraph V) {B : Finset V}
    {w a b f p t v x y : V} {h : ℕ}
    (res : PositiveBlockerResidual G w a b h B) (j : blockers G {a,b} B={f})
    (hwonly : ∀ k, G.Adj w k → k=a ∨ k=b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (supp : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (deg : ∀ z, z≠w → 3 ≤ d G univ z)
    (pB : p∈B) (fp : G.Adj f p) (tp : t∈({a,b}:Finset V))
    (va : v∈Bᶜ.erase w) (tv : G.Adj t v) (uniq : ∀ z∈Bᶜ.erase w, G.Adj t z → z=v)
    (nf : ¬G.Adj f v)
    (xL : x∈(B \ {a,b}).filter (G.Adj t)) (yL : y∈(B \ {a,b}).filter (G.Adj t))
    (xy : x≠y) (guards : ∀ z∈Bᶜ.erase w, G.Adj f z → G.Adj x z ∨ G.Adj y z → G.Adj z p) :
    ∃ z ∈ Bᶜ.erase w, G.Adj x z ∧ G.Adj y z ∧ d G B z=3 ∧ triangleCount G z=3 := by
  classical
  let A := Bᶜ.erase w
  let P : Finset V := {a,b}
  have jf : f∈blockers G {a,b} B := j ▸ mem_singleton_self _
  have ⟨fB,fP,fd,fpos⟩ := mem_blockers.mp jf
  obtain ⟨xc,tx⟩ := mem_filter.mp xL
  obtain ⟨yc,ty⟩ := mem_filter.mp yL
  obtain ⟨xB,xP⟩ := mem_sdiff.mp xc
  obtain ⟨yB,yP⟩ := mem_sdiff.mp yc
  have tB := res.opt.pins tp
  have free := (optimal_free_bounds res.opt).2
  have dx := free x xB xP; have dy := free y yB yP
  have xv := leaf_sees_unique_neighbor G supp hwonly tB uniq xP dx tx
  have yv := leaf_sees_unique_neighbor G supp hwonly tB uniq yP dy ty
  have xf : x≠f := fun e => nf (e ▸ xv)
  have yf : y≠f := fun e => nf (e ▸ yv)
  have ft : f≠t := fun e => fP (e ▸ tp)
  have xp : x ≠ p := by
    intro eq
    exact ft (card_le_one.mp dx f (mem_filter.mpr ⟨fB,eq ▸ fp.symm⟩) t (mem_filter.mpr ⟨tB,tx.symm⟩))
  have yp : y ≠ p := by
    intro eq
    exact ft (card_le_one.mp dy f (mem_filter.mpr ⟨fB,eq ▸ fp.symm⟩) t (mem_filter.mpr ⟨tB,ty.symm⟩))
  have vc := (mem_erase.mp va).2
  have xn : x∉Bᶜ := by simpa using xB
  have yn : y∉Bᶜ := by simpa using yB
  let S := swapTwo Bᶜ v x y
  have hfail : ¬Removable G S := by
    intro rem; have h := (rem_iff_le_M G S.card).2 ⟨S,rem,le_rfl⟩
    change (swapTwo Bᶜ v x y).card ≤ _ at h; rw [swapTwo_card vc xn yn xy,res.maxCompl] at h; omega
  simp only [Removable,not_forall,not_le] at hfail
  obtain ⟨z,zm,bad⟩ := hfail
  have outside : ∀ k∈B, k≠x → k≠y → k∈Sᶜ := by intro k hk h1 h2; simp [S,swapTwo,hk,h1,h2]
  have vd : v ∈ Sᶜ := by have vb := mem_compl.mp vc; simp [S,swapTwo]; grind only
  have td := outside t tB tx.ne ty.ne
  have tvn : t≠v := tv.ne
  have old : z∈Bᶜ.erase v := by
    rcases mem_insert.mp zm with e|hs
    · subst z; have := witness2 G _ x t v td vd tvn tx.symm xv; omega
    · rcases mem_insert.mp hs with e|hs
      · subst z; have := witness2 G _ y t v td vd tvn ty.symm yv; omega
      · exact hs
  have ⟨zv,zc⟩ := mem_erase.mp old
  have zB := mem_compl.mp zc
  have move := swapTwo_d G vc xn yn xy z
  rw [compl_compl] at move; change d G Sᶜ z + _ + _ = d G B z + _ at move
  have bound := res.remCompl z zc; rw [compl_compl] at bound
  have upper : d G B z ≤ 3 := by split at move <;> split at move <;> split at move <;> omega
  have touched : G.Adj x z ∨ G.Adj y z := by
    by_contra! hn; simp only [hn.1,hn.2,ite_false,add_zero] at move; split at move <;> omega
  have zw : z ≠ w := by
    intro e; subst z
    have nn : ∀ k, k∉P → ¬G.Adj k w := by intro k hk had; rcases hwonly k had.symm with eq|eq <;> exact hk (by simp [P,eq])
    exact touched.elim (nn x xP) (nn y yP)
  have zA := mem_erase.mpr ⟨zw,zc⟩
  have fz : ¬G.Adj f z := by
    intro h
    have h2 := witness2 G _ z f p (outside f fB xf.symm yf.symm) (outside p pB xp.symm yp.symm)
      fp.ne h.symm (guards z zA h touched)
    omega
  have center : ∀ c∈P, G.Adj c z → d G Bᶜ c=2 → False := by
    intro r rp rz dr
    have rb := res.opt.pins rp
    have rt : r≠t := fun e => zv (uniq z zA (e ▸ rz))
    have rw' : G.Adj r w := by rcases mem_insert.mp rp with e|e; exact e ▸ hwa.symm; exact mem_singleton.mp e ▸ hwb.symm
    have rr := outside r rb (fun e => xP (e ▸ rp)) (fun e => yP (e ▸ rp))
    obtain ⟨k,rk,zk⟩ := supp r z rz
    have kw : k≠w := by intro e; rcases hwonly z (e ▸ zk.symm) with eq|eq <;> apply zB <;> apply res.opt.pins <;> simp [eq]
    have kb : k∈B := by
      by_contra hn
      have hh := tight_two_exhaust G dr.le (show w∈Bᶜ from mem_compl.mpr (fun h => notMem_erase _ _ (res.opt.domain h)))
        zc zw.symm rw' rz k (mem_compl.mpr hn) rk
      exact hh.elim kw zk.ne.symm
    have kx : k≠x := by
      intro e
      have r1 : G.Adj x r := e ▸ rk.symm
      exact rt (card_le_one.mp dx r (mem_filter.mpr ⟨rb,r1⟩) t (mem_filter.mpr ⟨tB,tx.symm⟩))
    have ky : k≠y := by
      intro e
      have r1 : G.Adj y r := e ▸ rk.symm
      exact rt (card_le_one.mp dy r (mem_filter.mpr ⟨rb,r1⟩) t (mem_filter.mpr ⟨tB,ty.symm⟩))
    have := witness2 G _ z r k rr (outside k kb kx ky) rk.ne rz.symm zk; omega
  have ordinary : d G Bᶜ z ≤ 1 := by
    by_contra! hi
    obtain ⟨r,rz,jh|⟨rp,dr⟩⟩ := special_cover G res.remB res.maxB zB hi free (fun k hk _ => deg k (mem_erase.mp (res.opt.domain hk)).1)
    · rw [j] at jh; exact fz (mem_singleton.mp jh ▸ rz)
    · exact center r rp rz dr
  have exact3 : d G B z=3 := by
    have h₀ := deg z zw; have h₁ := d_split G B z
    by_contra! hn
    have db2 : d G B z=2 := by omega
    have dt3 : d G univ z=3 := by omega
    have impossible : ∀ l∈B, l∉P → l≠f → G.Adj t l → G.Adj l z → False := by
      intro l lb lp lf tl lz
      have dd := free l lb lp
      have one : d G B l=1 := by have lp' := card_pos.mpr (show (B.filter (G.Adj l)).Nonempty from ⟨t,mem_filter.mpr ⟨tB,tl.symm⟩⟩); change 0<d G B l at lp'; omega
      have lh := deg l (mem_erase.mp (res.opt.domain lb)).1
      have d4 : 4≤d G univ l := by
        by_contra! h
        have lJ : l∈blockers G P B := mem_blockers.mpr ⟨lb,lp,by omega,by omega⟩
        exact lf (mem_singleton.mp (j ▸ lJ))
      have untouched : ∀ k∈blockers G P B, ¬G.Adj l k := by
        intro k hk; rw [j] at hk; have ek := mem_singleton.mp hk; subst k
        intro h
        exact ft (card_le_one.mp dd f (mem_filter.mpr ⟨fB,h⟩) t (mem_filter.mpr ⟨tB,tl.symm⟩))
      exact (exchange144 res.opt lb lp d4 one untouched (mem_erase.mpr ⟨zw,mem_univ _⟩) zB dt3 db2) lz
    exact touched.elim (impossible x xB xP xf tx) (impossible y yB yP yf ty)
  have both : G.Adj x z ∧ G.Adj y z := by split at move <;> split at move <;> split at move <;> first | exact ⟨by assumption,by assumption⟩ | omega
  let I := B.filter (G.Adj z)
  have xi : x∈I := mem_filter.mpr ⟨xB,both.1.symm⟩
  have yi : y∈I := mem_filter.mpr ⟨yB,both.2.symm⟩
  have nzT : ¬G.Adj z t := fun e => zv (uniq z zA e.symm)
  have iso (k : V) (kB : k∈B) (kt : G.Adj t k) (dk : d G B k≤1) (i : V) (hi : i∈I) : ¬G.Adj k i := by
    intro ki; obtain ⟨ib,zi⟩ := mem_filter.mp hi
    have eq := card_le_one.mp dk i (mem_filter.mpr ⟨ib,ki⟩) t (mem_filter.mpr ⟨tB,kt.symm⟩)
    exact nzT (eq ▸ zi)
  have independ : ∀ i∈I, ∀ k∈I, ¬ G.Adj i k := by
    intro i hi k hk had
    have ix : i≠x := fun e => iso x xB tx dx k hk (e ▸ had)
    have iy : i≠y := fun e => iso y yB ty dy k hk (e ▸ had)
    have kx : k≠x := fun e => iso x xB tx dx i hi (e ▸ had.symm)
    have ky : k≠y := fun e => iso y yB ty dy i hi (e ▸ had.symm)
    have sub := card_le_card (insert_subset hi (insert_subset hk (insert_subset xi (singleton_subset_iff.mpr yi))))
    simp [had.ne,ix,iy,kx,ky,xy] at sub
    change I.card=3 at exact3; omega
  have fan : ∀ i∈I, ∃ k∈Bᶜ, G.Adj z k ∧ G.Adj k i := by
    intro i hi; have zi := (mem_filter.mp hi).2
    obtain ⟨k,zk,ik⟩ := supp z i zi
    refine ⟨k,mem_compl.mpr (fun kb => independ i hi k (mem_filter.mpr ⟨kb,zk⟩) ik),zk,ik.symm⟩
  obtain ⟨o,oc,zo,_⟩ := fan x xi
  have sole : ∀ i∈Bᶜ, G.Adj z i → i=o := fun i ic zi => card_le_one.mp ordinary i (mem_filter.mpr ⟨ic,zi⟩) o (mem_filter.mpr ⟨oc,zo⟩)
  have whole : univ.filter (G.Adj z) = insert o I := by
    ext i; simp only [mem_filter,mem_univ,true_and,mem_insert]
    constructor
    · intro zz
      by_cases ib : i∈B
      · exact Or.inr (mem_filter.mpr ⟨ib,zz⟩)
      · exact Or.inl (sole i (mem_compl.mpr ib) zz)
    · rintro (rfl|h)
      · exact zo
      · exact (mem_filter.mp h).2
  have oi : o∉I := fun h => mem_compl.mp oc (mem_filter.mp h).1
  have connects : ∀ i∈I,G.Adj o i := by
    intro i hi; obtain ⟨k,kc,zk,ki⟩ := fan i hi; exact sole k kc zk ▸ ki
  have tr := triangle_fan G z o I whole oi connects independ
  exact ⟨z,zA,both.1,both.2,exact3,tr.trans exact3⟩
#print axioms one_block_two_leaf_witness
end Audit017.Unique
