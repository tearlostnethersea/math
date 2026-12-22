import OneBlockHigh017
import SectionEightOne017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One-blocker large case, after IV.7 and IV.8.1, with the exact numerical
and combinatorial interface of the remaining three IV.8.2 endgames. -/
theorem one_block_eight_reduce (G : SimpleGraph V) {B : Finset V} {w a b : V} {h : ℕ}
    (R : PositiveBlockerResidual G w a b h B) (jc : (blockers G {a,b} B).card=1)
    (ab : a ≠ b) (wa : G.Adj w a) (wb : G.Adj w b)
    (only : ∀ u, G.Adj w u → u=a ∨ u=b)
    (supp : ∀ u v, G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (deg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (hR : (univ.erase w : Finset V).card=2*h+1) (hh : 4≤h) :
    ∃ f p x y, blockers G {a,b} B={f} ∧
      B.filter (G.Adj f)={p} ∧ (Bᶜ.erase w).filter (G.Adj f)={x,y} ∧ x ≠ y ∧
      (special G B w).card≤3 ∧ ((special G B w) \ {x,y}).card≤1 ∧
      (edges G (Bᶜ.erase w)).card ≤ h ∧
      (∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
         ∀ i∈Bᶜ.erase w, G.Adj f i → G.Adj c i → OneExceptional G B w a b f c) ∧
      ∃ z, 2*h+(tight G {a,b} B).card ≤ triangleCount G z+(special G B w).card ∧
        ((z∈Bᶜ.erase w ∧ z∉special G B w) ∨ (z=p ∧ p∈B \ {a,b})) := by
  classical
  obtain ⟨f,p,x,y,bf,nB,nA,xy,s3,few,eh,_,data⟩ :=
    one_block_section_seven G R jc ab wa wb only supp deg inj tri hR hh
  have restrict : ∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
      ∀ i∈Bᶜ.erase w, G.Adj f i → G.Adj c i → OneExceptional G B w a b f c := by
    intro c cb cP cf cp dc i ia fi ci
    obtain ⟨H,_,_,edge,_⟩ := data c cb cP cf cp dc
    have iu : i∈({x,y}:Finset V) := nA ▸ mem_filter.mpr ⟨ia,fi⟩
    have hit : G.Adj c x ∨ G.Adj c y := by rcases mem_insert.mp iu with e|e; exact Or.inl (e ▸ ci); exact Or.inr (mem_singleton.mp e ▸ ci)
    by_cases adj : G.Adj x y
    · exact edge adj hit
    · have avoid := one_block_section_eight_one H hh hR adj
      exact False.elim (hit.elim avoid.1 avoid.2)
  have cut : ∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
      triangleCount G c<2*h-2 := by
    intro c cb cP cf cp dc
    obtain ⟨H,avoids,exc,_,_⟩ := data c cb cP cf cp dc
    by_cases cx : G.Adj c x
    · have bound := exc (restrict c cb cP cf cp dc x H.xA H.fx cx)
      omega
    by_cases cy : G.Adj c y
    · have bound := exc (restrict c cb cP cf cp dc y H.yA H.fy cy)
      omega
    have bound := avoids ⟨cx,cy⟩
    omega
  exact ⟨f,p,x,y,bf,nB,nA,xy,s3,few,eh,restrict,
    one_block_high_class G R bf ab wa wb only inj tri hR hh eh cut⟩

#print axioms one_block_eight_reduce
end Audit017.Unique
