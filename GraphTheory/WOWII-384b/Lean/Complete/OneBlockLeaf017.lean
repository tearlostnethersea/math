import OneBlockExchange017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- IV.7, exceptional geometry. z sees exactly two B vertices: a tight center
t and the free c. Triangle support forces c to be t's sole leaf. Its center
has at most two triangles, independently of how many vertices the graph has. -/
theorem exceptional_tight_leaf (G : SimpleGraph V) {B : Finset V} {w t s c z : V}
    (ts : t ≠ s) (wt : G.Adj w t) (hwonly : ∀ u, G.Adj w u → u=t ∨ u=s)
    (supp : ∀ x y, G.Adj x y → ∃ v, G.Adj x v ∧ G.Adj y v)
    (wB : w ∉ B) (tB : t∈B) (sB : s∈B) (cB : c∈B)
    (ct : c ≠ t) (cs : c ≠ s)
    (low : ∀ y ∈ B, y ≠ t → y ≠ s → d G B y ≤ 1)
    (zA : z ∈ Bᶜ.erase w) (tz : G.Adj t z) (cz : G.Adj c z)
    (dt : d G Bᶜ t=2) (dz : d G B z=2) :
    G.Adj t c ∧ (∀ y ∈ B, G.Adj t y → y ≠ s → y=c) ∧
    (∀ y ∈ Bᶜ.erase w, G.Adj t y → y=z) ∧ ¬ G.Adj s z ∧ triangleCount G t ≤ 2 := by
  classical
  have zw := (mem_erase.mp zA).1
  have zb := mem_compl.mp (mem_erase.mp zA).2
  have zt : z ≠ t := fun e => zb (e ▸ tB)
  have zs : z ≠ s := fun e => zb (e ▸ sB)
  have wc : ¬ G.Adj w c := fun e => (hwonly c e).elim ct cs
  have wz : ¬ G.Adj w z := fun e => (hwonly z e).elim zt zs
  have ext := tight_two_exhaust G dt.le (mem_compl.mpr wB) (mem_erase.mp zA).2 zw.symm wt.symm tz
  have inside := tight_two_exhaust G dz.le tB cB ct.symm tz.symm cz.symm
  have na : ¬ G.Adj s z := fun e => (inside s sB e.symm).elim ts.symm cs.symm
  obtain ⟨u,tu,zu⟩ := supp t z tz
  have ub : u∈B := by
    by_contra n
    rcases ext u (mem_compl.mpr n) tu with rfl|rfl
    · exact wz zu.symm
    · exact zu.ne rfl
  have uc := (inside u ub zu).resolve_left tu.ne.symm
  have tc : G.Adj t c := uc ▸ tu
  have uniq : ∀ y ∈ B, G.Adj t y → y ≠ s → y=c := by
    intro y yb ty ys
    have cap := low y yb ty.ne.symm ys
    obtain ⟨v,tv,yv⟩ := supp t y ty
    have vn : v ∉ B := by
      intro vb
      exact tv.ne (card_le_one.mp cap t (mem_filter.mpr ⟨tB,ty.symm⟩) v (mem_filter.mpr ⟨vb,yv⟩))
    rcases ext v (mem_compl.mpr vn) tv with e|e
    · have hn := hwonly y (e ▸ yv.symm)
      exact False.elim (hn.elim ty.ne.symm ys)
    · have yz : G.Adj y z := e ▸ yv
      exact (inside y yb yz.symm).resolve_left ty.ne.symm
  have sc : ¬ G.Adj s c := by
    intro sc
    have cap := low c cB ct cs
    exact ts (card_le_one.mp cap t (mem_filter.mpr ⟨tB,tc.symm⟩) s (mem_filter.mpr ⟨sB,sc.symm⟩))
  have subN : univ.filter (G.Adj t) ⊆ ({c,z,w,s}:Finset V) := by
    intro y ym
    have ty := (mem_filter.mp ym).2
    by_cases yb : y ∈ B
    · by_cases ys : y=s
      · simp [ys]
      · simp [uniq y yb ty ys]
    · rcases ext y (mem_compl.mpr yb) ty with e|e <;> simp [e]
  have cap := (triangle_le_edges G t).trans (card_le_card (edges_mono G subN))
  have wc' : ¬ G.Adj c w := fun h => wc h.symm
  have sc' : ¬ G.Adj c s := fun h => sc h.symm
  have wz' : ¬ G.Adj z w := fun h => wz h.symm
  have sz' : ¬ G.Adj z s := fun h => na h.symm
  have sz : d G {w,s} z = 0 := by simp [d,filter_insert,filter_singleton,wz',sz']
  have cc : d G {z,w,s} c ≤ 1 := by
    simp [d,filter_insert,filter_singleton,cz,wc',sc']
  have ws : d G {s} w ≤ 1 := (card_filter_le _ _).trans (by simp)
  have e1 := edges_insert_le G ({z,w,s}:Finset V) c
  have e2 := edges_insert_le G ({w,s}:Finset V) z
  have e3 := edges_insert_le G ({s}:Finset V) w
  have es : (edges G {s}).card=0 := by
    have h := edges_le_choose G ({s}:Finset V)
    simpa using h
  exact ⟨tc,uniq,fun y hy ty => (ext y (mem_erase.mp hy).2 ty).resolve_left (mem_erase.mp hy).1,na,by omega⟩

#print axioms exceptional_tight_leaf
end Audit017.Unique
