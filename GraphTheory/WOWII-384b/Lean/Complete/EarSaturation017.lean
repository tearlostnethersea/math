import PartII017
import PartIICount017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The precise one-missing-blocker bound used in IV.5. Equality forces
the vertex and its single exterior neighbor to see the remaining side. -/
theorem ordinary_missing_saturation (G : SimpleGraph V) (B : Finset V)
    (x u p : V) (h : ℕ) (hh : 1 ≤ h) (hB : B.card = h+1)
    (hE : (Pair.edges G B).card ≤ h-1)
    (hu : u ∈ B) (hp : p ∈ B) (hup : G.Adj u p)
    (hxu : ¬ G.Adj x u) (hxout : d G Bᶜ x ≤ 1)
    (ht : 2*h-2 ≤ triangleCount G x) :
    (Pair.edges G B).card = h-1 ∧
      ∃ z ∈ Bᶜ, G.Adj x z ∧
        univ.filter (G.Adj x) = insert z (B.erase u) ∧
        ∀ y ∈ B.erase u, G.Adj x y ∧ G.Adj z y := by
  classical
  let S := B.erase u
  have hs : S.card = h := by rw [show S = B.erase u from rfl,card_erase_of_mem hu,hB]; omega
  have he : (Pair.edges G B).card = (Pair.edges G S).card + d G S u := by
    have h' := Pair.edges_insert_eq G S u (notMem_erase _ _)
    rwa [show insert u S = B from insert_erase hu] at h'
  have hpS : p ∈ S := mem_erase.mpr ⟨hup.ne.symm,hp⟩
  have hdu : 1 ≤ d G S u := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpS,hup⟩⟩
  have heS : (Pair.edges G S).card + S.card ≤ 2*h-2 := by omega
  have hnS : S.Nonempty := card_pos.mp (by omega)
  have inc : Sᶜ.filter (G.Adj x) ⊆ Bᶜ.filter (G.Adj x) := by
    intro y hy
    obtain ⟨hn,hadj⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_compl.mpr ?_,hadj⟩
    intro hb
    apply (mem_compl.mp hn)
    exact mem_erase.mpr ⟨fun e => hxu (e ▸ hadj),hb⟩
  have hdS : d G Sᶜ x ≤ 1 := (card_le_card inc).trans hxout
  have hSat := Pair.saturated G S x hnS hdS (heS.trans ht)
  have hCap := Pair.triangle_atmost_one_outside G S x hdS
  have hrE : (Pair.edges G B).card = h-1 := by omega
  obtain ⟨z,hz,hxz,heq,hsee⟩ := hSat
  have hzB : z ∈ Bᶜ := (mem_filter.mp (inc (mem_filter.mpr ⟨hz,hxz⟩))).1
  exact ⟨hrE,z,hzB,hxz,heq,hsee⟩

/-- Missing both blockers costs two different internal edges and
two vertices from the allowed neighborhood. -/
theorem ordinary_missing_two_bound (G : SimpleGraph V) (B : Finset V)
    (x b p f q : V) (h : ℕ) (hB : B.card = h+1)
    (hE : (Pair.edges G B).card ≤ h-1)
    (hb : b ∈ B) (hp : p ∈ B) (hf : f ∈ B) (hq : q ∈ B)
    (hbp : G.Adj b p) (hfq : G.Adj f q)
    (hbq : b ≠ q) (hbf : b ≠ f) (hfb : f ≠ b)
    (hxb : ¬ G.Adj x b) (hxf : ¬ G.Adj x f) (hxout : d G Bᶜ x ≤ 1) :
    triangleCount G x + 4 ≤ (Pair.edges G B).card + B.card := by
  classical
  let B₀ := B.erase b
  have hf0 : f ∈ B₀ := mem_erase.mpr ⟨hfb,hf⟩
  let S := B₀.erase f
  have he₀ : (Pair.edges G B).card = (Pair.edges G B₀).card + d G B₀ b := by
    have h' := Pair.edges_insert_eq G B₀ b (notMem_erase _ _)
    rwa [show insert b B₀ = B from insert_erase hb] at h'
  have he₁ : (Pair.edges G B₀).card = (Pair.edges G S).card + d G S f := by
    have h' := Pair.edges_insert_eq G S f (notMem_erase _ _)
    rwa [show insert f S = B₀ from insert_erase hf0] at h'
  have hdb : 1 ≤ d G B₀ b :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_erase.mpr ⟨hbp.ne.symm,hp⟩,hbp⟩⟩
  have hdf : 1 ≤ d G S f :=
    card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_erase.mpr ⟨hfq.ne.symm,mem_erase.mpr ⟨hbq.symm,hq⟩⟩,hfq⟩⟩
  have hC : S.card + 2 = B.card := by
    have h₀ := card_erase_add_one hb
    have h₁ := card_erase_add_one hf0
    change B₀.card + 1 = B.card at h₀
    change S.card + 1 = B₀.card at h₁
    omega
  have inc : Sᶜ.filter (G.Adj x) ⊆ Bᶜ.filter (G.Adj x) := by
    intro y hy
    obtain ⟨hn,hadj⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_compl.mpr ?_,hadj⟩
    intro hby
    apply mem_compl.mp hn
    exact mem_erase.mpr ⟨fun e => hxf (e ▸ hadj),
      mem_erase.mpr ⟨fun e => hxb (e ▸ hadj),hby⟩⟩
  have hCap := Pair.triangle_atmost_one_outside G S x ((card_le_card inc).trans hxout)
  omega

#print axioms ordinary_missing_saturation
#print axioms ordinary_missing_two_bound
end Audit017.Unique
