import EarHighOrd017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ear_disjoint_path (G : SimpleGraph V) {B U W : Finset V} {w l r b p f q : V} {h : ℕ}
    (D : EarDoubleData G B w l r h b p f q U W) (lr : l≠r)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (lo : ∀ k ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G k)
    (wl : G.Adj w l) (wr : G.Adj w r) (wo : ∀ k, G.Adj w k → k=l ∨ k=r)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (R : (univ.erase w : Finset V).card=2*h+1) (dis : Disjoint U W) :
    h=4 ∧ ∃ x y u z,
      x ∈ Bᶜ.erase w ∧ x ∉ special G B w ∧ 2*h-2 ≤ triangleCount G x ∧
      x ≠ z ∧ y ≠ u ∧ U={y,u} ∧ W={x,z} ∧ Bᶜ.erase w = {x,z,y,u} ∧
      y ∉ special G B w ∧ u ∈ special G B w ∧ z ∈ special G B w ∧
      (univ.filter (G.Adj x)).erase b = insert z (B.erase b) ∧
      (∀ t ∈ B.erase b, G.Adj x t ∧ G.Adj z t) ∧
      (∀ t ∈ Bᶜ.erase w, G.Adj x t ↔ t=z) ∧
      (∀ t ∈ Bᶜ.erase w, G.Adj y t ↔ t=u) ∧
      G.Adj u z ∧ G.Adj u y ∧ G.Adj x z ∧ (edges G (Bᶜ.erase w)).card=3 := by
  classical
  obtain ⟨x,xa,xn,high,h4,hfull⟩ := ear_high_ordinary_witness G D lr inj lo wl wr wo supp R dis
  have hc : h=4 → ∀ c ∈ B, c ∉ ({l,r}:Finset V) → triangleCount G c ≤ 5 := by
    intro e; subst h; exact four_disjoint_free_le_five G D lr inj lo wl wr wo supp dis
  obtain ⟨y,u,z,data⟩ := high_ordinary_A_path G D wo dis xa xn high R inj lo hc hfull
  exact ⟨h4,x,y,u,z,xa,xn,high,data⟩

#print axioms ear_disjoint_path
end Audit017.Unique
