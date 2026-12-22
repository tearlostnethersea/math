import PartII017
set_option linter.unusedSectionVars false
namespace Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def edgeBit (G : SimpleGraph V) (u v : V) : ℕ := if G.Adj u v then 1 else 0
theorem edgeBit_comm (G : SimpleGraph V) (u v : V) : edgeBit G u v = edgeBit G v u := by
  unfold edgeBit; rw [SimpleGraph.adj_comm]
theorem edgeBit_le_one (G : SimpleGraph V) (u v : V) : edgeBit G u v ≤ 1 := by
  unfold edgeBit; split <;> decide
theorem edgeBit_eq_zero (G : SimpleGraph V) {u v : V} (h : ¬ G.Adj u v) : edgeBit G u v = 0 := by simp [edgeBit,h]
theorem edgeBit_eq_one (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : edgeBit G u v = 1 := by simp [edgeBit,h]
@[simp] theorem edgeBit_refl (G : SimpleGraph V) (u : V) : edgeBit G u u = 0 := by simp [edgeBit]
noncomputable def L (G : SimpleGraph V) (u : V) (S : Finset V) := (edges G (S.filter (G.Adj u))).card
noncomputable def C (G : SimpleGraph V) (u v : V) (S : Finset V) := d G (S.filter (G.Adj u)) v
theorem link_insert (G : SimpleGraph V) (u k : V) (S : Finset V) (hn : k∉S) :
     L G u (insert k S) = L G u S + edgeBit G u k * C G u k S := by
  classical
  by_cases he : G.Adj u k
  · have hi : k ∉ S.filter (G.Adj u) := fun h => hn (mem_filter.mp h).1
    simp [L,C,edgeBit,Finset.filter_insert,he,edges_insert_eq _ _ _ hi]
  · simp [L,edgeBit,Finset.filter_insert,he]
theorem common_insert (G : SimpleGraph V) (u v k : V) (S : Finset V) (hn : k∉S) :
    C G u v (insert k S) = C G u v S + edgeBit G u k * edgeBit G k v := by
  classical
  by_cases hh : G.Adj u k
  · have hi : k∉S.filter (G.Adj u) := fun h => hn (mem_filter.mp h).1
    simp [C,edgeBit,Finset.filter_insert,hh,d_insert G hi v]
  · simp [C,edgeBit,Finset.filter_insert,hh]
theorem L_single (G : SimpleGraph V) (u z : V) : L G u {z}=0 := by
  classical
  have h := edges_le_choose G (({z}:Finset V).filter (G.Adj u))
  have hi : (({z}:Finset V).filter (G.Adj u)).card ≤ 1 := (card_filter_le ..).trans (by simp)
  have h0 := Nat.choose_le_choose 2 hi
  change _ ≤ 0 at h0
  change (edges G _).card=0; omega
theorem C_single (G : SimpleGraph V) (u v z : V) : C G u v {z}=edgeBit G u z*edgeBit G z v := by
  classical
  by_cases h : G.Adj u z
  · by_cases e : G.Adj z v
    · simp [C,edgeBit,d,filter_singleton,h,e,e.symm]
    · have e' : ¬G.Adj v z := fun a => e a.symm
      simp [C,edgeBit,d,filter_singleton,h,e,e']
  · simp [C,edgeBit,d,filter_singleton,h]
theorem triangle_eq_L (G : SimpleGraph V) (u : V) : triangleCount G u = L G u univ := triangle_eq_edges G u
#print axioms triangle_eq_L
end Audit017.Pair
