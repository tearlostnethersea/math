import EightyTwoMate017
import OneBlockSeven017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Both ordinary cases in IV.8.2, with the actual high-value inequality. -/
theorem iv82_ordinary_impossible (G : SimpleGraph V) {B : Finset V} {w a b f p x : V} {h : ℕ}
    (ab : G.Adj a b) (res : PositiveBlockerResidual G w a b h B)
    (block : blockers G {a,b} B = {f})
    (hB : B.card=h+1) (hh : 4 ≤ h) (deg : ∀ y, y≠w → 3 ≤ d G univ y)
    (wp : ∀ y, G.Adj w y ↔ y ∈ ({a,b}:Finset V)) (pB : p∈B) (fp : G.Adj f p)
    (exc : ∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
      ∀ i∈Bᶜ.erase w, G.Adj f i → G.Adj c i → OneExceptional G B w a b f c)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (xA : x ∈ Bᶜ.erase w) (xord : x∉special G B w)
    (need : 2*h+(tight G {a,b} B).card ≤ triangleCount G x+(special G B w).card) : False := by
  classical
  by_cases xf : G.Adj x f
  · obtain ⟨rfl,edge2,s1,_,no⟩ := iv82_ordinary_in_reduces_to_four G ab res block hB hh deg wp pB fp exc xA xord xf need
    exact iv82_four_ordinary_impossible G res block ab.ne wp pB fp hB edge2 s1 no inj tri
  · exact iv82_outside_ordinary_impossible G res block hB hh deg wp pB fp exc xA xord xf need

/-- Translating the named endpoint information from IV.7 to the hypothesis
for IV.8.2. The alternative is precisely the actual nonedge-hit IV.8.1 case. -/
theorem iv82_branch_data (G : SimpleGraph V) {B : Finset V} {w a b f p u v : V} {h : ℕ}
    (hh : 4≤h) (nA : (Bᶜ.erase w).filter (G.Adj f)={u,v})
    (ee : (edges G (Bᶜ.erase w)).card ≤ h)
    (sw : ∀ c∈B,c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
      ((¬G.Adj c u ∧ ¬G.Adj c v) → triangleCount G c≤2*h-5) ∧
      (OneExceptional G B w a b f c → triangleCount G c≤(edges G (Bᶜ.erase w)).card+1) ∧
      (G.Adj u v → (G.Adj c u ∨ G.Adj c v) → OneExceptional G B w a b f c)) :
    ((¬G.Adj u v) ∧ ∃ c∈B,c∉({a,b}:Finset V) ∧ c≠f ∧ c≠p ∧ d G B c=1 ∧ (G.Adj c u ∨ G.Adj c v))
    ∨ ((∀ c∈B,c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
      ∀ i∈Bᶜ.erase w, G.Adj f i → G.Adj c i → OneExceptional G B w a b f c) ∧
      (∀ c∈B,c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 → triangleCount G c<2*h-2)) := by
  classical
  by_cases sec : (¬G.Adj u v) ∧ ∃ c∈B,c∉({a,b}:Finset V) ∧ c≠f ∧ c≠p ∧ d G B c=1 ∧ (G.Adj c u ∨ G.Adj c v)
  · exact Or.inl sec
  right
  have hi (c : V) (cb : c∈B) (cP : c∉({a,b}:Finset V)) (cf : c≠f) (cp : c≠p) (dc : d G B c=1)
        (touch : G.Adj c u ∨ G.Adj c v) : OneExceptional G B w a b f c := by
    have edge : G.Adj u v := by
      by_contra no
      exact sec ⟨no,c,cb,cP,cf,cp,dc,touch⟩
    exact (sw c cb cP cf cp dc).2.2 edge touch
  constructor
  · intro c cb cP cf cp dc i ia fi ci
    have im : i∈(Bᶜ.erase w).filter (G.Adj f) := mem_filter.mpr ⟨ia,fi⟩
    simp only [nA,mem_insert,mem_singleton] at im
    exact hi c cb cP cf cp dc (im.elim (fun e => Or.inl (e ▸ ci)) (fun e => Or.inr (e ▸ ci)))
  · intro c cb cP cf cp dc
    obtain ⟨b1,b2,_⟩ := sw c cb cP cf cp dc
    by_cases see : G.Adj c u ∨ G.Adj c v
    · have := b2 (hi c cb cP cf cp dc see); omega
    · have := b1 (not_or.mp see); omega
#print axioms iv82_ordinary_impossible
#print axioms iv82_branch_data
end Audit017.Unique
