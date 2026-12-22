import Audit017
/-! Exact definitional comparison for the 384b statement, without importing its open
conjecture. The three declarations in the namespace `WOW384bSpec` reproduce the
mathematical definitions in the upstream Domination.lean and Degrees.lean; their
separate namespace avoids collisions with the benchmark package. -/
namespace WOW384bSpec
variable {α : Type*} [Fintype α] [DecidableEq α]
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominating G k D ∧ D.card = n}
noncomputable def numTrianglesAtVertex (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card
omit [Fintype α] [DecidableEq α] in
theorem gamma_exact (G : SimpleGraph α) [adj : DecidableRel G.Adj] :
    kDominationNumber G 2 = Audit017.γ G := by
  cases Subsingleton.elim adj (fun x y => Classical.propDecidable (G.Adj x y))
  rfl
theorem triangles_exact (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    numTrianglesAtVertex G v = Audit017.triangleCount G v := by
  unfold numTrianglesAtVertex Audit017.triangleCount
  congr 1
  ext s
  simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
theorem image_card_exact (G : SimpleGraph α) [DecidableRel G.Adj] :
    (Finset.univ.image (numTrianglesAtVertex G)).card = Audit017.t G := by
  rw [show numTrianglesAtVertex G = Audit017.triangleCount G from funext (triangles_exact G)]
  rfl
#print axioms gamma_exact
#print axioms triangles_exact
#print axioms image_card_exact
end WOW384bSpec
