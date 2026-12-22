import EightyTwo017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- IV.8.2, outside U: an ordinary vertex cannot be the vertex attaining
the required maximum. The only branch-specific assumption is precisely
that any swappable which hits U is exceptional in the sense of IV.7. -/
theorem iv82_outside_ordinary_impossible (G : SimpleGraph V) {B : Finset V} {w a b f p x : V} {h : ℕ}
    (res : PositiveBlockerResidual G w a b h B) (block : blockers G {a,b} B = {f})
    (hB : B.card=h+1) (hh : 4 ≤ h) (deg : ∀ y, y≠w → 3 ≤ d G univ y)
    (wp : ∀ y, G.Adj w y ↔ y ∈ ({a,b}:Finset V))
    (pB : p∈B) (fp : G.Adj f p)
    (exc : ∀ c∈B, c∉({a,b}:Finset V) → c≠f → c≠p → d G B c=1 →
      ∀ i∈Bᶜ.erase w, G.Adj f i → G.Adj c i → OneExceptional G B w a b f c)
    (xA : x ∈ Bᶜ.erase w) (xord : x∉special G B w) (xf : ¬ G.Adj x f)
    (need : 2*h+(tight G {a,b} B).card ≤ triangleCount G x+(special G B w).card) : False := by
  classical
  have jf : f∈blockers G {a,b} B := by simp [block]
  obtain ⟨fB,fP,d3f,dfpos⟩ := mem_blockers.mp jf
  have low := (optimal_free_bounds res.opt).2
  let U := (Bᶜ.erase w).filter (G.Adj f)
  have wB : w∉B := fun hw => notMem_erase w univ (res.opt.domain hw)
  have xw := (mem_erase.mp xA).1
  have xB := mem_compl.mp (mem_erase.mp xA).2
  have wx : ¬G.Adj w x := fun e => xB (res.opt.pins ((wp x).1 e))
  have wf : ¬G.Adj w f := fun e => fP ((wp f).1 e)
  have ord : d G Bᶜ x ≤ 1 := by
    rw [external_degree_noear wB wx]
    by_contra! n
    exact xord (mem_filter.mpr ⟨xA,n⟩)
  have cv := res.cover
  simp only [block,card_singleton,Nat.mul_one] at cv
  have hi := triangle_bound_of_missing G B x f p fB pB fp xf ord
  have pos := res.positiveDefect
  have lower : 2*h-2 ≤ triangleCount G x := by omega
  obtain ⟨eqE,z,zBc,xz,_,see⟩ := ordinary_missing_saturation G B x f p h (by omega) hB
    (by omega) fB pB fp xf ord lower
  have zB := mem_compl.mp zBc
  have zw : z≠w := fun e => wx (e ▸ xz.symm)
  have zA : z ∈ Bᶜ.erase w := mem_erase.mpr ⟨zw,zBc⟩
  have empty : tight G {a,b} B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨tp,dt⟩ := mem_filter.mp ht
    have tf : t≠f := fun eq => fP (eq ▸ tp)
    obtain ⟨xt,zt⟩ := see t (mem_erase.mpr ⟨tf,res.opt.pins tp⟩)
    have sub : ({w,x,z}:Finset V) ⊆ Bᶜ.filter (G.Adj t) := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_compl.mpr wB,((wp _).2 tp).symm⟩
      · exact mem_filter.mpr ⟨(mem_erase.mp xA).2,xt.symm⟩
      · exact mem_filter.mpr ⟨zBc,zt.symm⟩
    have sz := card_le_card sub
    have triple : ({w,x,z}:Finset V).card = 3 := by simp [Ne.symm xw,Ne.symm zw,xz.ne]
    change _ ≤ d G Bᶜ t at sz
    omega
  have usz : U.card=2 := by
    have ee := d_split G B f
    have df := low f fB fP
    have eq := external_degree_noear wB wf
    change d G (Bᶜ.erase w) f = 2
    omega
  have xs : (special G B w).card=2 := by
    simp [empty] at cv need
    omega
  have coverU : special G B w ⊆ U := by
    intro y hy
    obtain ⟨yA,dy⟩ := mem_filter.mp hy
    have dy' := dy.trans (d_mono G (erase_subset w Bᶜ) y)
    obtain ⟨t,ty,tf|⟨tp,dt⟩⟩ := special_cover G res.remB res.maxB
      (mem_compl.mp (mem_erase.mp yA).2) dy' low (fun u ub _ => deg u (mem_erase.mp (res.opt.domain ub)).1)
    · rw [block] at tf
      exact mem_filter.mpr ⟨yA,mem_singleton.mp tf ▸ ty⟩
    · have tm : t∈tight G {a,b} B := mem_filter.mpr ⟨tp,dt⟩
      simp [empty] at tm
  have eqU : special G B w = U := eq_of_subset_of_card_le coverU (by omega)
  obtain ⟨c,cB,cP,cf,cp,dc⟩ := iv82_exists_swappable G fB pB fp fP low (by omega)
  have noZ : z ∉ U := by
    intro zm
    obtain ⟨t,tp,_,_,dt,_⟩ := exc c cB cP cf cp dc z zA (mem_filter.mp zm).2
      (see c (mem_erase.mpr ⟨cf,cB⟩)).2.symm
    have tm : t∈tight G {a,b} B := mem_filter.mpr ⟨tp,dt⟩
    simp [empty] at tm
  have noX : x ∉ U := fun xm => xf (mem_filter.mp xm).2.symm
  obtain ⟨u,v,uv,Ueq⟩ := card_eq_two.mp usz
  have um : u∈U := by simp [Ueq]
  have vm : v∈U := by simp [Ueq]
  have uA := (mem_filter.mp um).1
  have vA := (mem_filter.mp vm).1
  have du := (mem_filter.mp (eqU.symm ▸ um)).2.trans (d_mono G (erase_subset w Bᶜ) u)
  have dv := (mem_filter.mp (eqU.symm ▸ vm)).2.trans (d_mono G (erase_subset w Bᶜ) v)
  exact iv82_double_exchange G res.maxB fB (mem_filter.mp um).2.symm (mem_filter.mp vm).2.symm
    (mem_compl.mp (mem_erase.mp uA).2) (mem_compl.mp (mem_erase.mp vA).2) uv du dv
    xB zB xz.ne (fun e => noX (e ▸ um)) (fun e => noX (e ▸ vm))
    (fun e => noZ (e ▸ um)) (fun e => noZ (e ▸ vm)) see

#print axioms iv82_outside_ordinary_impossible
end Audit017.Unique
