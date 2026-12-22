import DoubleLeaf017
import OneBlockU017
namespace Audit017.Unique
open Finset
open Audit017.Pair
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem distinct_tight_cap (G : SimpleGraph V) {B : Finset V} {w a b t r v : V}
    (Ppair : ({a,b}:Finset V)={t,r}) (tr : t≠r)
    (tn : t∈B) (rn : r∈B) (aB:a∈B) (bB:b∈B)
    (hwonly : ∀ z, G.Adj w z → z=a ∨ z=b)
    (vA : v∈Bᶜ.erase w) (nr : ¬ G.Adj v r)
    (uniq : ∀ k∈Bᶜ.erase w, G.Adj t k → k=v)
    (free : ∀ k∈B,k∉({a,b}:Finset V) → d G B k≤1) :
    triangleCount G t ≤ ((B \ {a,b}).filter (G.Adj t)).card+1 := by
  classical
  let I := B.filter (G.Adj t)
  let L := (B \ {a,b}).filter (G.Adj t)
  have lc : ∀ k∈I, k≠r → k∈L := by
    intro k hk hkr; obtain ⟨kb,tk⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨kb,fun kp => by rw [Ppair] at kp; rcases mem_insert.mp kp with e|e; exact tk.ne e.symm; exact hkr (mem_singleton.mp e)⟩,tk⟩
  have ie : edges G I=∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro e he
    obtain ⟨hc,sub⟩ := mem_filter.mp he
    have cl := SimpleGraph.mem_cliqueFinset_iff.mp hc
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp cl.card_eq
    have hi := sub (by simp : i∈({i,j}:Finset V)); have hj := sub (by simp : j∈({i,j}:Finset V))
    have ha := cl.isClique (by simp : i∈({i,j}:Finset V)) (by simp : j∈({i,j}:Finset V)) ij
    have imp : ∀ u∈I, ∀ k∈I, u≠r → ¬G.Adj u k := by
      intro u hu k hk un uk
      obtain ⟨hlu,_⟩ := mem_filter.mp (lc u hu un)
      obtain ⟨ub,up⟩ := mem_sdiff.mp hlu
      exact (mem_filter.mp hk).2.ne (card_le_one.mp (free u ub up) t (mem_filter.mpr ⟨tn,(mem_filter.mp hu).2.symm⟩)
        k (mem_filter.mpr ⟨(mem_filter.mp hk).1,uk⟩))
    by_cases iN : i=r
    · exact imp j hj i hi (fun e => ij (iN.trans e.symm)) ha.symm
    · exact imp i hi j hj iN ha
  have input : univ.filter (G.Adj t) ⊆ insert w (insert v I) := by
    intro k hk; have h := (mem_filter.mp hk).2
    by_cases kw:k=w
    · simp [kw]
    by_cases kb:k∈B
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨kb,h⟩))
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (uniq k (mem_erase.mpr ⟨kw,mem_compl.mpr kb⟩) h)))
  have d1 : d G (insert v I) w ≤ 1 := by
    have sub : (insert v I).filter (G.Adj w) ⊆ {r} := by
      intro k hk; obtain ⟨km,wk⟩ := mem_filter.mp hk
      have kp : k∈({a,b}:Finset V) := by simpa using hwonly k wk
      have kb : k∈B := (hwonly k wk).elim (fun e => e ▸ aB) (fun e => e ▸ bB)
      rw [Ppair] at kp; rcases mem_insert.mp kp with kt|kr
      · rcases mem_insert.mp km with e|ki
        · exact False.elim (mem_compl.mp (mem_erase.mp vA).2 (e ▸ kb))
        · exact False.elim ((mem_filter.mp ki).2.ne kt.symm)
      · exact kr
    simpa [d] using card_le_card sub
  have dv : d G I v ≤ L.card := by
    apply card_le_card; intro k hk
    obtain ⟨ki,vk⟩ := mem_filter.mp hk
    exact lc k ki (fun e => nr (e ▸ vk))
  have h := (triangle_le_edges G t).trans (card_le_card (edges_mono G input))
  have h' := edges_insert_le G (insert v I) w
  have h'' := edges_insert_le G I v
  rw [ie,card_empty] at h''
  change triangleCount G t ≤ L.card+1; omega

/-- A two-leaf tight center away from U produces the exact 3-witness.
The exception-to-edge-avoidance case is ruled out because it has only one leaf. -/
theorem one_center_two_leaves_three (G : SimpleGraph V) {B : Finset V} {w a b f p x y t v : V} {h : ℕ}
    (res : PositiveBlockerResidual G w a b h B) (block : blockers G {a,b} B={f})
    (deg : ∀ k, k≠w → 3 ≤ d G univ k) (hab : a≠b) (wa : G.Adj w a) (wb : G.Adj w b)
    (wo : ∀ k, G.Adj w k → k=a ∨ k=b)
    (supp : ∀ i j,G.Adj i j → ∃ z,G.Adj i z ∧ G.Adj j z)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ k∈(univ.erase w : Finset V),2≤triangleCount G k)
    (pB : p∈B) (fp : G.Adj f p) (xa : x∈Bᶜ.erase w) (ya : y∈Bᶜ.erase w)
    (fx : G.Adj f x) (fy : G.Adj f y) (xy : x ≠ y)
    (tp : t∈({a,b}:Finset V)) (va : v∈Bᶜ.erase w) (tv : G.Adj t v)
    (uniq : ∀ z∈Bᶜ.erase w,G.Adj t z → z=v) (nf : ¬G.Adj f v)
    (enough : 2 ≤ ((B \ {a,b}).filter (G.Adj t)).card) :
    ∃ l∈(B \ {a,b}).filter (G.Adj t), ∃ k∈(B \ {a,b}).filter (G.Adj t), l≠k ∧
      ∃ z∈Bᶜ.erase w,G.Adj l z ∧ G.Adj k z ∧ d G B z=3 ∧ triangleCount G z=3 := by
  classical
  let L := (B \ {a,b}).filter (G.Adj t)
  have jf : f∈blockers G {a,b} B := block ▸ mem_singleton_self _
  obtain ⟨fB,fP,_,_⟩ := mem_blockers.mp jf
  have tB := res.opt.pins tp
  have data : ∀ l∈L, OneBlockData G B w a b f p l x y h := by
    intro l hl
    obtain ⟨lc,tl⟩ := mem_filter.mp hl
    obtain ⟨lb,lp⟩ := mem_sdiff.mp lc
    have dl := (optimal_free_bounds res.opt).2 l lb lp
    have lv := leaf_sees_unique_neighbor G supp wo tB uniq lp dl tl
    have lf : l≠f := fun e => nf (e ▸ lv)
    have lnp : l≠p := by
      intro eq; have fe := card_le_one.mp dl f (mem_filter.mpr ⟨fB,eq ▸ fp.symm⟩) t (mem_filter.mpr ⟨tB,tl.symm⟩)
      exact fP (fe ▸ tp)
    have pos := card_pos.mpr (show (B.filter (G.Adj l)).Nonempty from ⟨t,mem_filter.mpr ⟨tB,tl.symm⟩⟩)
    change 0 < d G B l at pos
    exact ⟨res,block,deg,hab,wa,wb,wo,supp,inj,tri,lb,lp,lf,lnp,by omega,pB,fp,xa,ya,fx,fy,xy⟩
  have guard : ∀ l∈L,∀ z∈Bᶜ.erase w,G.Adj f z → G.Adj l z → G.Adj z p := by
    intro l hl z za fz lz; have H := data l hl
    have zne : z≠p := fun e => mem_compl.mp (mem_erase.mp za).2 (e ▸ pB)
    have zx := (H.facts.2.2 z fz).resolve_left zne
    have touch : G.Adj l x ∨ G.Adj l y := zx.elim (fun e => Or.inl (e ▸ lz)) (fun e => Or.inr (e ▸ lz))
    by_cases ed : G.Adj x y
    · obtain ⟨r,rp,_,_,_,rl,_,_,_,sole,_,_⟩ := one_block_edge_avoid H ed touch
      have tl := (mem_filter.mp hl).2
      have re := card_le_one.mp H.dc.le r (mem_filter.mpr ⟨res.opt.pins rp,rl.symm⟩) t (mem_filter.mpr ⟨tB,tl.symm⟩)
      have ss : L ⊆ {l} := by
        intro k hk; obtain ⟨kc,tk⟩ := mem_filter.mp hk; obtain ⟨kb,kp⟩ := mem_sdiff.mp kc
        exact mem_singleton.mpr (sole k kb kp (re ▸ tk))
      have hc := card_le_card ss
      change 2≤L.card at enough; simp at hc; omega
    · rcases touch with e|e
      · have info := one_block_nonedge_end H ed e; exact zx.elim (fun q => q ▸ info.2.1) (fun q => q ▸ info.2.2.1)
      · have info := one_block_nonedge_end H.flip (fun a => ed a.symm) e; exact zx.elim (fun q => q ▸ info.2.2.1) (fun q => q ▸ info.2.1)
  obtain ⟨l,hl,k,hk,lk⟩ := one_lt_card.mp enough
  exact ⟨l,hl,k,hk,lk,one_block_two_leaf_witness G res block wo wa wb supp deg pB fp tp va tv uniq nf hl hk lk
    (fun z hz fz hit => hit.elim (guard l hl z hz fz) (guard k hk z hz fz))⟩
#print axioms one_center_two_leaves_three
end Audit017.Unique
