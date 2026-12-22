import EightyTwoIn017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No residual four-point case after the ordinary endpoint reaches the target:
if p is a center, three distinct counts lie in [2,3]; otherwise B is a
matching, and all but the sole special vertex have count at most eight. -/
theorem iv82_four_ordinary_impossible (G : SimpleGraph V) {B : Finset V} {w a b f p : V}
    (res : PositiveBlockerResidual G w a b 4 B) (block : blockers G {a,b} B = {f})
    (ab : a≠b) (wp : ∀ y, G.Adj w y ↔ y ∈ ({a,b}:Finset V))
    (pB : p∈B) (fp : G.Adj f p) (hB : B.card=5) (edge2 : (edges G B).card=2)
    (special1 : (special G B w).card=1)
    (noSwap : ∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=0)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ u ∈ (univ.erase w : Finset V), 2 ≤ triangleCount G u) : False := by
  classical
  let P := ({a,b}:Finset V)
  let R := (univ.erase w : Finset V)
  let A := Bᶜ.erase w
  let X := special G B w
  have low := (optimal_free_bounds res.opt).2
  have jf : f∈blockers G {a,b} B := by simp [block]
  obtain ⟨fB,fP,d3f,dfpos⟩ := mem_blockers.mp jf
  have wB : w∉B := fun hw => notMem_erase w univ (res.opt.domain hw)
  have bal := res.maxCompl.trans res.maxB.symm
  have bN : Bᶜ.card=5 := bal.trans hB
  have Ac : A.card=4 := by rw [show A=Bᶜ.erase w from rfl,card_erase_of_mem (mem_compl.mpr wB),bN]
  have Rc : R.card=9 := by
    have eq := card_compl_add_card B
    have eq' := card_erase_add_one (mem_univ w)
    rw [card_univ] at eq'
    change (univ.erase w : Finset V).card=9
    omega
  have we : d G A w=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    obtain ⟨hy,wy⟩ := mem_filter.mp ym
    exact mem_compl.mp (mem_erase.mp hy).2 (res.opt.pins ((wp y).1 wy))
  have ae : (edges G Bᶜ).card≤3 := by
    have fH := edges_few_special G A X (by change (special G B w).card≤2; omega)
      (fun z zA zX => by by_contra! hd; exact zX (mem_filter.mpr ⟨zA,hd⟩)) A Subset.rfl
      (card_pos.mp (by omega))
    have sp := edges_insert_eq G A w (notMem_erase w Bᶜ)
    change (edges G (insert w (Bᶜ.erase w))).card = _ at sp
    rw [insert_erase (mem_compl.mpr wB)] at sp
    omega
  by_cases pP : p ∈ P
  · let C := B \ P
    have Pc : P.card=2 := by simp [P,ab]
    have Cc : C.card=3 := by rw [show C=B\P from rfl,card_sdiff_of_subset res.opt.pins,hB,Pc]
    have cr : C ⊆ R := sdiff_subset.trans res.opt.domain
    obtain ⟨y,hy,bound⟩ := large_count_after_exceptions (triangleCount G) C ∅ (inj.mono cr)
      (fun v hv => tri v (cr hv)) (by simp [Cc])
    simp only [sdiff_empty] at hy
    obtain ⟨yB,yP⟩ := mem_sdiff.mp hy
    have lo : 4 ≤ triangleCount G y := by simpa [Cc] using bound
    by_cases yf : y=f
    · subst y; have hi := cubic_triangles_le G f d3f; omega
    · have zero := noSwap y yB yP yf (fun eq => yP (eq ▸ pP))
      have ids : univ.filter (G.Adj y) ⊆ Bᶜ := by
        intro i hi
        apply mem_compl.mpr
        intro ib
        have ie : i∈B.filter (G.Adj y) := mem_filter.mpr ⟨ib,(mem_filter.mp hi).2⟩
        have mpos : 0<d G B y := card_pos.mpr ⟨i,ie⟩
        omega
      have hi := (triangle_le_edges G y).trans (card_le_card (edges_mono G ids))
      omega
  · have pLow := low p pB pP
    have fLow := low f fB fP
    have internal (y : V) (yb : y∈B) : d G B y≤1 := by
      by_cases yp : y∈P
      swap
      · exact low y yb yp
      have sub : B.filter (G.Adj y) ⊆ P.erase y := by
        intro v vm
        obtain ⟨vB,yv⟩ := mem_filter.mp vm
        refine mem_erase.mpr ⟨yv.ne.symm,?_⟩
        by_contra vp
        by_cases vf : v=f
        · subst v
          have yy := card_le_one.mp fLow y (mem_filter.mpr ⟨yb,yv.symm⟩) p (mem_filter.mpr ⟨pB,fp⟩)
          exact pP (yy ▸ yp)
        by_cases vpp : v=p
        · subst v
          have yy := card_le_one.mp pLow y (mem_filter.mpr ⟨yb,yv.symm⟩) f (mem_filter.mpr ⟨fB,fp.symm⟩)
          exact fP (yy ▸ yp)
        have zero := noSwap v vB vp vf vpp
        have pos : 0<d G B v := card_pos.mpr ⟨y,mem_filter.mpr ⟨yb,yv.symm⟩⟩
        omega
      have bd := card_le_card sub
      have ec : (P.erase y).card=1 := by rw [card_erase_of_mem yp]; simp [P,ab]
      exact bd.trans ec.le
    obtain ⟨y,hy,bound⟩ := large_count_after_exceptions (triangleCount G) R X inj tri (by
      change (special G B w).card<R.card; omega)
    obtain ⟨yR,yX⟩ := mem_sdiff.mp hy
    have lo : 9≤triangleCount G y := by change R.card+1-(special G B w).card≤triangleCount G y at bound; omega
    by_cases yB : y∈B
    · have hd : d G (Bᶜ)ᶜ y≤1 := by simpa using internal y yB
      have bd := triangle_atmost_one_outside G Bᶜ y hd
      omega
    · have yw : y≠w := (mem_erase.mp yR).1
      have yA : y∈A := mem_erase.mpr ⟨yw,mem_compl.mpr yB⟩
      have wy : ¬G.Adj w y := fun e => yB (res.opt.pins ((wp y).1 e))
      have hd : d G Bᶜ y≤1 := by
        rw [external_degree_noear wB wy]; by_contra! n; exact yX (mem_filter.mpr ⟨yA,n⟩)
      have bd := triangle_atmost_one_outside G B y hd
      omega

#print axioms iv82_four_ordinary_impossible
end Audit017.Unique
