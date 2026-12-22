import Shape017
import PartIIEnd017
namespace Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Manuscript II in stronger residual-set form. For any nonempty even
set of high-degree vertices with distinct triangle counts at least two,
a strict majority of that set can be simultaneously omitted. -/
theorem partII_majority (G : SimpleGraph V) (J : Finset V) (m : ℕ)
    (hm : 0 < m) (hcard : J.card = 2*m)
    (hdeg : ∀ z ∈ J, 3 ≤ d G univ z) (htri : ∀ z ∈ J, 2 ≤ triangleCount G z)
    (hinj : Set.InjOn (triangleCount G) J) :
    ∃ S ⊆ J, Removable G S ∧ m < S.card := by
  classical
  by_contra! cap
  obtain ⟨A,B,X,U,W,b,p,f,q,C⟩ := extract_double_case G J m hm hcard hdeg htri hinj cap
  exact partII_double_shape_impossible G J A B U W X b p f q m C.shape
    C.sizeA C.sizeB C.cover hcard htri hinj C.sizeU C.sizeW C.triB C.triF
    C.outb C.outf C.restDeg C.xsub C.xdef cap

#print axioms partII_majority
end Audit017.Pair
