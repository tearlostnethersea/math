import OneBlockLeaf017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exceptional leaf in IV.7 has a uniquely named tight center, triangle
values two and three, and no second free leaf at that center. -/
def OneExceptional (G : SimpleGraph V) (B : Finset V) (w a b f c : V) : Prop :=
  ∃ t ∈ ({a,b}:Finset V), ∃ z ∈ Bᶜ.erase w,
    d G Bᶜ t=2 ∧ G.Adj t c ∧ G.Adj t z ∧ G.Adj c z ∧ d G B z=2 ∧
    (∀ y ∈ B, y ∉ ({a,b}:Finset V) → G.Adj t y → y=c) ∧
    triangleCount G t=2 ∧ triangleCount G f=3

theorem one_block_swap_final (G : SimpleGraph V) {B : Finset V} {w a b f p c x : V} {h : ℕ}
    (res : PositiveBlockerResidual G w a b h B)
    (block : blockers G {a,b} B = {f}) (deg : ∀ u, u ≠ w → 3 ≤ d G univ u)
    (ab : a ≠ b) (wa : G.Adj w a) (wb : G.Adj w b)
    (hwonly : ∀ u, G.Adj w u → u=a ∨ u=b)
    (supp : ∀ u v, G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u)
    (cB : c ∈ B) (cP : c ∉ ({a,b}:Finset V)) (cf : c ≠ f) (cp : c ≠ p)
    (dc : d G B c=1) (pB : p ∈ B) (fp : G.Adj f p)
    (xA : x ∈ Bᶜ.erase w) (fx : G.Adj f x) (cx : G.Adj c x) :
    (∃ z ∈ Bᶜ.erase w, G.Adj f z ∧ z ≠ x ∧ d G (swapTwo Bᶜ x f c)ᶜ z < 2) ∨
    OneExceptional G B w a b f c := by
  classical
  obtain fail|⟨z,zA,_,cz,_,dz,_,t,tp,tz,dt⟩ :=
    one_block_swap_obstruction G res block deg hwonly cB cP cf cp dc pB fp xA fx cx
  · exact Or.inl fail
  right
  have abB := res.opt.pins
  have aB : a ∈ B := abB (by simp)
  have bB : b ∈ B := abB (by simp)
  have wB : w ∉ B := fun h => notMem_erase w univ (res.opt.domain h)
  have low := (optimal_free_bounds res.opt).2
  have Binfo : G.Adj t c ∧
      (∀ y ∈ B, y ∉ ({a,b}:Finset V) → G.Adj t y → y=c) ∧ triangleCount G t ≤ 2 := by
    rcases mem_insert.mp tp with rfl|rt
    · obtain ⟨ac,L,_,_,count⟩ := exceptional_tight_leaf G ab wa hwonly supp wB aB bB cB
        (fun eq => cP (by simp [eq])) (fun eq => cP (by simp [eq]))
        (fun y yb ya ybb => low y yb (by simp [ya,ybb])) zA tz cz dt dz
      exact ⟨ac,fun y yb yp ay => L y yb ay (fun eq => yp (by simp [eq])),count⟩
    · obtain rfl := mem_singleton.mp rt
      obtain ⟨bc,L,_,_,count⟩ := exceptional_tight_leaf G ab.symm wb
        (fun y wy => (hwonly y wy).symm) supp wB bB aB cB
        (fun eq => cP (by simp [eq])) (fun eq => cP (by simp [eq]))
        (fun y yb ybb ya => low y yb (by simp [ya,ybb])) zA tz cz dt dz
      exact ⟨bc,fun y yb yp by' => L y yb by' (fun eq => yp (by simp [eq])),count⟩
  have jb : f ∈ blockers G {a,b} B := by simp [block]
  obtain ⟨fB,fP,dg,_⟩ := mem_blockers.mp jb
  have ft : f ≠ t := fun e => fP (e ▸ tp)
  have tq := res.opt.domain (res.opt.pins tp)
  have fq := res.opt.domain fB
  have tlo := tri t tq
  have flo := tri f fq
  have fhi := cubic_triangles_le G f dg
  have fn : triangleCount G f ≠ triangleCount G t := fun eq => ft (inj fq tq eq)
  exact ⟨t,tp,z,zA,dt,Binfo.1,tz,cz,dz,Binfo.2.1,by have := Binfo.2.2; omega,by have := Binfo.2.2; omega⟩

#print axioms one_block_swap_final
end Audit017.Unique
