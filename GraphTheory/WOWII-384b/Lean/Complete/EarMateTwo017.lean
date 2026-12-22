import NoTight017
namespace Audit017.Unique
open Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The mate obstruction does not require either W endpoint to be special. -/
theorem paired_p_count_two (G : SimpleGraph V) {A B U W : Finset V} {b p f q c z v w : V}
    (H : EarSwapShape G A B U W b p f q c) (hnotq : p≠q)
    (hdis : Disjoint U W) (hzU : z∈U) (hvw : v≠w) (hW : W={v,w})
    (hneighborhood : univ.filter (G.Adj p) = {b,z,v,w}) : triangleCount G p=2 := by
  classical
  have hv : v ∈ W := hW ▸ (by simp)
  have hw : w ∈ W := hW ▸ (by simp)
  have hvA := H.WA hv; have hwA := H.WA hw
  have hBA : ∀ {z : V}, z ∈ B → z ∉ A := fun hz => Finset.disjoint_right.mp H.dis hz
  have hAB : ∀ {z : V}, z ∈ A → z ∉ B := fun hz => Finset.disjoint_left.mp H.dis hz
  have hBAc : B ⊆ Aᶜ := fun z hz => Finset.mem_compl.mpr (hBA hz)
  have diff := H.diff
  have hfv := (H.nf v hvA).2 hv
  have hfw := (H.nf w hwA).2 hw
  have hbw : ¬ G.Adj b w := fun e => Finset.disjoint_right.mp hdis hw ((H.nb w hwA).1 e)
  have hbv : ¬ G.Adj b v := fun e => Finset.disjoint_right.mp hdis hv ((H.nb v hvA).1 e)
  have hwb := fun e : G.Adj w b => hbw e.symm
  have hvb := fun e : G.Adj v b => hbv e.symm
  have hvw' : G.Adj v w := H.wClique hv hw hvw
  have hzA := H.UA hzU
  have hzw : z ∉ W := Finset.disjoint_left.mp hdis hzU
  have hzv : z ≠ v := fun e => hzw (e ▸ hv)
  have hzw' : z ≠ w := fun e => hzw (e ▸ hw)
  have hbz := (H.nb z hzA).2 hzU

  have hvy : G.Adj v p := by
    have e : v ∈ univ.filter (G.Adj p) := by simp [hneighborhood]
    exact (mem_filter.mp e).2.symm
  have hwy : G.Adj w p := by
    have e : w ∈ univ.filter (G.Adj p) := by simp [hneighborhood]
    exact (mem_filter.mp e).2.symm
  have hnz : ∀ k ∈ W, ¬ G.Adj k z := by
    intro k hk hkz
    have hkA := H.WA hk
    have hkp : G.Adj k p := by rw [hW] at hk; rcases Finset.mem_insert.mp hk with rfl|h; exact hvy; simpa [Finset.mem_singleton.mp h] using hwy
    have hfp : f ≠ p := by grind
    have hfail := H.noSwap k hkA f H.fB p H.pB hfp
    simp only [Removable,not_forall,not_le] at hfail
    obtain ⟨l,hlS,hld⟩ := hfail
    let T := (swapTwo A k f p)ᶜ
    have hkD : k ∈ T := by
      have h₁ := hBA H.fB; have h₂ := hBA H.pB; simp [T,swapTwo]; grind
    have hqD : q ∈ T := by simp [T,swapTwo]; have := hBA H.qB; grind
    have hbD : b ∈ T := by simp [T,swapTwo]; have := hBA H.bB; grind
    have hlA : l ∈ A.erase k := by
      rcases Finset.mem_insert.mp hlS with e | h
      · subst l
        have := witness2 G T f q k hqD hkD (by have := hBA H.qB; grind) H.fq ((H.nf k hkA).2 hk)
        change d G T f < 2 at hld; omega
      · rcases Finset.mem_insert.mp h with e|h
        · subst l
          have := witness2 G T p b k hbD hkD (by have := hBA H.bB; grind) H.bp.symm hkp.symm
          change d G T p < 2 at hld; omega
        · exact h
    obtain ⟨hlk,hlA⟩ := Finset.mem_erase.mp hlA
    have hlW : l ∉ W := by
      intro hW'
      have := witness2 G T l q k hqD hkD (by have := hBA H.qB; grind) (H.wq l hW') (H.wClique hW' hk hlk)
      change d G T l < 2 at hld; omega
    have ⟨_,hpl,hnkl⟩ := swapTwo_one_loss G hkA (hBA H.fB) (hBA H.pB) hfp H.remA hlA (fun h => hlW ((H.nf l hlA).1 h)) hld
    have hm : l ∈ univ.filter (G.Adj p) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpl⟩
    rw [hneighborhood] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have hbl := hBA H.bB
    have hlz : l=z := by grind
    exact hnkl (hlz ▸ hkz)
  have hzvw := hnz v hv
  have hzww := hnz w hw
  have hval := triangle_eq_edges G p
  rw [hneighborhood] at hval
  have hbz' := hbz.ne
  have hbv' : b ≠ v := fun e => hBA H.bB (e ▸ hvA)
  have hbw' : b ≠ w := fun e => hBA H.bB (e ▸ hwA)
  have es : (edges G {w}).card=0 := by have h := edges_le_choose G ({w} : Finset V); simpa using h
  rw [edges_insert_eq _ _ b (by simp [hbz',hbv',hbw']),edges_insert_eq _ _ z (by simp [hzv,hzw']),edges_insert_eq _ _ v (by simp [hvw]),es] at hval
  simp [d,Finset.filter_insert,Finset.filter_singleton,hbv,hbw,hbz,hvw',show ¬ G.Adj z v from (fun h => hzvw h.symm),show ¬ G.Adj z w from (fun h => hzww h.symm)] at hval
  omega
#print axioms paired_p_count_two
end Audit017.Unique
