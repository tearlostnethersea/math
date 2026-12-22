import TripleDone017
import Exchange017
namespace Audit017.Unique
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Width-three residual of IV.6. X,Y are the two A-neighbors of the cubic f,
z is the third A-vertex, and g is the remaining free vertex on the other side. -/
structure H3Layout (G : SimpleGraph V) (w a b f g x y z : V) : Prop where
  all : (univ : Finset V) = {w,a,b,f,g,x,y,z}
  distinct : [w,a,b,f,g,x,y,z].Pairwise (· ≠ ·)
  wa : G.Adj w a
  wb : G.Adj w b
  ab : G.Adj a b
  ew : ∀ k, G.Adj w k → k=a ∨ k=b
  fx : G.Adj f x
  fy : G.Adj f y
  fz : ¬ G.Adj f z
  gx : G.Adj g x
  gy : G.Adj g y
  gz : G.Adj g z
  ga : ¬ G.Adj g a
  gb : ¬ G.Adj g b
  fb : ¬ G.Adj f b
  alternative : (G.Adj f g ∧ ¬G.Adj f a) ∨ (¬G.Adj f g ∧ G.Adj f a)
  tri : ∀ k, k≠w → 2≤triangleCount G k
  inj : ∀ i j, i≠w → j≠w → triangleCount G i=triangleCount G j → i=j
  specialZ : G.Adj z x → G.Adj z y → ∃ t ∈ ({a,b}:Finset V), G.Adj t z ∧ ¬G.Adj t x ∧ ¬G.Adj t y
  deg : ∀ k, k≠w → 3 ≤ d G univ k

set_option maxHeartbeats 1500000 in
theorem h3_extract (G : SimpleGraph V) {B : Finset V} {w a b : V}
    (hab : a≠b) (hwa : G.Adj w a) (hwb : G.Adj w b) (ab : G.Adj a b)
    (hwonly : ∀ k, G.Adj w k → k=a ∨ k=b)
    (hdeg : ∀ k, k≠w → 3 ≤ d G univ k)
    (o : Optimal G {a,b} (univ.erase w) B) (rem : Removable G B)
    (bm : B.card=M G) (bal : Bᶜ.card=B.card)
    (hR : (univ.erase w : Finset V).card = 7)
    (hj : (blockers G {a,b} B).card=1) (he : (Pair.edges G B).card < 3)
    (inj : Set.InjOn (triangleCount G) (↑(univ.erase w : Finset V)))
    (tri : ∀ k∈(univ.erase w : Finset V), 2≤triangleCount G k) :
    ∃ a' b' f g x y z : V, H3Layout G w a' b' f g x y z := by
  classical
  let P : Finset V := {a,b}
  let A := Bᶜ.erase w
  let C := B \ P
  obtain ⟨f,ej⟩ := card_eq_one.mp hj
  have fj : f ∈ blockers G {a,b} B := ej ▸ mem_singleton_self _
  obtain ⟨fB,fP,fd,fpos⟩ := mem_blockers.mp fj
  have aB := o.pins (show a∈({a,b}:Finset V) by simp)
  have bB := o.pins (show b∈({a,b}:Finset V) by simp)
  have hw : w ∉ B := fun h => notMem_erase _ _ (o.domain h)
  have pc : P.card=2 := card_pair hab
  have cbEq := card_sdiff_add_card_eq_card o.pins
  change C.card+P.card=B.card at cbEq
  have bc := card_compl_add_card B
  have rc := card_erase_add_one (mem_univ w); rw [card_univ] at rc
  have ac := card_erase_add_one (mem_compl.mpr hw)
  have aN : A.card=3 := by change (Bᶜ.erase w).card=3; omega
  have cN : C.card=2 := by omega
  have fC : f∈C := mem_sdiff.mpr ⟨fB,fP⟩
  have hh : ¬ C ⊆ {f} := by intro h; have := card_le_card h; simp at this; omega
  obtain ⟨g,gC,gn⟩ := not_subset.mp hh
  have gf : g ≠ f := by simpa using gn
  have ce : C={g,f} := (eq_of_subset_of_card_le (insert_subset gC (singleton_subset_iff.mpr fC)) (by rw [cN,card_pair gf])).symm
  obtain ⟨gB,gP⟩ := mem_sdiff.mp gC
  have bcov : ∀ k∈B, k=a ∨ k=b ∨ k=f ∨ k=g := by
    intro k hk
    by_cases hp : k∈P
    · simp [P] at hp; tauto
    · have h : k∈C := mem_sdiff.mpr ⟨hk,hp⟩
      rw [ce] at h; simp at h; tauto
  have rAdj : ∀ k∈C, ¬ G.Adj w k := by intro k hk e; rcases hwonly k e with eq|eq <;> exact (mem_sdiff.mp hk).2 (by simp [P,eq])
  have bnd := (optimal_free_bounds o).2
  have fD := bnd f fB fP
  have fDc := d_split G B f
  have fAc := d_insert G (notMem_erase w Bᶜ) f
  rw [insert_erase (mem_compl.mpr hw)] at fAc
  have fr := rAdj f fC
  simp [fr] at fAc
  have f2 : (A.filter (G.Adj f)).card=2 := by change d G (Bᶜ.erase w) f=2; omega
  obtain ⟨x,y,xy,exy⟩ := card_eq_two.mp f2
  have xm : x∈A.filter (G.Adj f) := exy ▸ (by simp)
  have ym : y∈A.filter (G.Adj f) := exy ▸ (by simp)
  obtain ⟨xA,fx⟩ := mem_filter.mp xm
  obtain ⟨yA,fy⟩ := mem_filter.mp ym
  have hZ : ¬A⊆{x,y} := by intro h; have le := card_le_card h; rw [card_pair xy,aN] at le; omega
  obtain ⟨z,zA,zn⟩ := not_subset.mp hZ
  have zx : z≠x := by intro e; apply zn; simp [e]
  have zy : z≠y := by intro e; apply zn; simp [e]
  have ae : A={x,y,z} := (eq_of_subset_of_card_le (insert_subset xA (insert_subset yA (singleton_subset_iff.mpr zA))) (by rw [aN,card_triple_eq_three_iff.mpr ⟨xy,zx.symm,zy.symm⟩])).symm
  have fz : ¬G.Adj f z := by intro h; have he : z∈A.filter (G.Adj f) := mem_filter.mpr ⟨zA,h⟩; exact zn (exy ▸ he)
  have sep : ∀ k∈A, ∀ u∈B, k≠u := fun k hk u hu e => mem_compl.mp (mem_erase.mp hk).2 (e ▸ hu)
  have uw : ∀ k∈A, k≠w := fun k hk => (mem_erase.mp hk).1
  have bw : ∀ k∈B, k≠w := fun k hk => (mem_erase.mp (o.domain hk)).1
  have gc : 3 ≤ d G univ g := hdeg g (bw g gB)
  have gD := bnd g gB gP
  have gcOut := d_split G B g
  have gAc := d_insert G (notMem_erase w Bᶜ) g
  rw [insert_erase (mem_compl.mpr hw)] at gAc
  have gr := rAdj g gC
  simp [gr] at gAc
  have gOnly : d G B g>0 → 4 ≤ d G univ g := by
    intro gp; by_contra! hh
    have inJ := mem_blockers.mpr (show g∈B ∧ g∉({a,b}:Finset V) ∧ d G univ g=3 ∧ 0<d G B g from ⟨gB,gP,by omega,gp⟩)
    exact gf (mem_singleton.mp (ej ▸ inJ))
  have gfull : A.filter (G.Adj g)=A := eq_of_subset_of_card_le (filter_subset _ _) (by
    change A.card ≤ d G (Bᶜ.erase w) g; by_cases h : 0 < d G B g <;> first | have := gOnly h; omega | omega)
  have gAall : ∀ k∈A,G.Adj g k := fun k hk => (mem_filter.mp (Eq.mpr (congrArg (fun T:Finset V => k∈T) gfull) hk)).2
  have erep : ∀ i j, G.Adj i j → i∈B → j∈B → ({i,j}:Finset V)∈Pair.edges G B := by
    intro i j gI iB jB; exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨by simpa [gI.ne] using gI,by simp [gI.ne]⟩,insert_subset iB (singleton_subset_iff.mpr jB)⟩
  have wfree : ∀ k∈C, ∀ p∈P, G.Adj g p → G.Adj f k ∨ k=g := by
    intro k kc p hp gp
    rw [ce] at kc
    simp only [mem_insert,mem_singleton] at kc
    rcases kc with e|e
    · exact Or.inr e
    · subst k
      exfalso
      obtain ⟨t,ht⟩ := card_pos.mp fpos
      obtain ⟨tB,ft⟩ := mem_filter.mp ht
      have abE := erep a b ab aB bB
      have ftE := erep f t ft fB tB
      have gpE := erep g p gp gB (o.pins hp)
      have nn : ({a,b}:Finset V) ≠ {f,t} := fun e => fP (Eq.mpr (congrArg (fun T:Finset V => f∈T) e) (by simp))
      have nn' : ({a,b}:Finset V) ≠ {g,p} := fun e => gP (Eq.mpr (congrArg (fun T:Finset V => g∈T) e) (by simp))
      have n2 : ({f,t}:Finset V) ≠ {g,p} := by
        intro e; have hm : f∈({g,p}:Finset V) := e ▸ (by simp : f∈({f,t}:Finset V))
        simp at hm; rcases hm with e|e
        · exact gf e.symm
        · exact fP (e ▸ hp)
      have le := card_le_card (insert_subset abE (insert_subset ftE (singleton_subset_iff.mpr gpE)))
      rw [card_triple_eq_three_iff.mpr ⟨nn,nn',n2⟩] at le; omega
  have gnp : ∀ t∈P, ¬G.Adj g t := by intro t ht gt; have := wfree f fC t ht gt; grind [SimpleGraph.irrefl]
  obtain ⟨k,hk⟩ := Finset.card_pos.mp fpos
  obtain ⟨kB,fk⟩ := mem_filter.mp hk
  have fonly : ∀ t∈B, G.Adj f t → t=k := fun t ht hh => card_le_one.mp fD t (mem_filter.mpr ⟨ht,hh⟩) k (mem_filter.mpr ⟨kB,fk⟩)
  have kas : k=a ∨ k=b ∨ k=g := by have h := bcov k kB; rcases h with e|e|e|e <;> grind [SimpleGraph.irrefl]
  obtain ⟨p,pp,q,qp,pq,full,alt,hfb⟩ : ∃ p∈P, ∃ q∈P,p≠q ∧ P={p,q} ∧ ((G.Adj f g ∧ ¬G.Adj f p) ∨ (¬G.Adj f g ∧ G.Adj f p)) ∧ ¬G.Adj f q := by
    have af : a∈P := by simp [P]
    have bf : b∈P := by simp [P]
    have ag : a≠g := fun e => gP (e ▸ af)
    have bg : b≠g := fun e => gP (e ▸ bf)
    rcases kas with e|e|e
    · exact ⟨a,af,b,bf,hab,rfl,Or.inr ⟨fun h => ag ((fonly g gB h).trans e).symm,e ▸ fk⟩,fun h => hab ((fonly b bB h).trans e).symm⟩
    · exact ⟨b,bf,a,af,hab.symm,pair_comm ..,Or.inr ⟨fun h => bg ((fonly g gB h).trans e).symm,e ▸ fk⟩,fun h => hab ((fonly a aB h).trans e)⟩
    · exact ⟨a,af,b,bf,hab,rfl,Or.inl ⟨e ▸ fk, fun h => ag ((fonly a aB h).trans e)⟩,fun h => bg ((fonly b bB h).trans e)⟩
  have Pp : ∀ k∈P, G.Adj w k := by intro k hk; rcases mem_insert.mp hk with e|h <;> grind
  have pB := o.pins pp; have qB := o.pins qp
  have SP : ∀ k∈P, ∀ t∈P, k≠t → G.Adj k t := by intro k hk t ht ne; simp [P] at hk ht; grind [SimpleGraph.adj_comm]
  have all : (univ:Finset V)={w,p,q,f,g,x,y,z} := by
    ext i; simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    by_cases ii : i=w
    · exact Or.inl ii
    by_cases ib : i∈B
    · by_cases ip : i∈P
      · rw [full] at ip; simp only [mem_insert,mem_singleton] at ip
        rcases ip with e|e <;> simp [e]
      · have ic : i∈C := mem_sdiff.mpr ⟨ib,ip⟩
        rw [ce] at ic; simp only [mem_insert,mem_singleton] at ic
        rcases ic with e|e <;> simp [e]
    · have ia : i∈A := mem_erase.mpr ⟨ii,mem_compl.mpr ib⟩
      rw [ae] at ia; simp only [mem_insert,mem_singleton] at ia
      rcases ia with e|e|e <;> simp [e]
  have pairwise : [w,p,q,f,g,x,y,z].Pairwise (·≠·) := by
    have pn : ∀ k∈P, ∀ l∈C,k≠l := fun k hk l hl e => (mem_sdiff.mp hl).2 (e ▸ hk)
    have nwp : w ≠ p := (bw p pB).symm
    have nwq : w ≠ q := (bw q qB).symm
    have nwf : w ≠ f := (bw f fB).symm
    have nwg : w ≠ g := (bw g gB).symm
    have nwx : w ≠ x := (uw x xA).symm
    have nwy : w ≠ y := (uw y yA).symm
    have nwz : w ≠ z := (uw z zA).symm
    have npq : p ≠ q := pq
    have npf : p ≠ f := pn p pp f fC
    have npg : p ≠ g := pn p pp g gC
    have npx : p ≠ x := (sep x xA p pB).symm
    have npy : p ≠ y := (sep y yA p pB).symm
    have npz : p ≠ z := (sep z zA p pB).symm
    have nqf : q ≠ f := pn q qp f fC
    have nqg : q ≠ g := pn q qp g gC
    have nqx : q ≠ x := (sep x xA q qB).symm
    have nqy : q ≠ y := (sep y yA q qB).symm
    have nqz : q ≠ z := (sep z zA q qB).symm
    have nfg : f ≠ g := gf.symm
    have nfx : f ≠ x := (sep x xA f fB).symm
    have nfy : f ≠ y := (sep y yA f fB).symm
    have nfz : f ≠ z := (sep z zA f fB).symm
    have ngx : g ≠ x := (sep x xA g gB).symm
    have ngy : g ≠ y := (sep y yA g gB).symm
    have ngz : g ≠ z := (sep z zA g gB).symm
    have nxy : x ≠ y := xy
    have nxz : x ≠ z := zx.symm
    have nyz : y ≠ z := zy.symm
    simp [nwp,nwq,nwf,nwg,nwx,nwy,nwz,npq,npf,npg,npx,npy,npz,nqf,nqg,nqx,nqy,nqz,nfg,nfx,nfy,nfz,ngx,ngy,ngz,nxy,nxz,nyz]
  have ewx : ∀ t, G.Adj w t → t=p ∨ t=q := by
    intro t ht; have ip : t∈P := by simpa [P] using hwonly t ht
    simpa [full] using ip
  have zxCover : G.Adj z x → G.Adj z y → ∃ t ∈ ({p,q}:Finset V), G.Adj t z ∧ ¬G.Adj t x ∧ ¬G.Adj t y := by
    intro hx hy
    have hBc : A⊆Bᶜ := erase_subset _ _
    have zd : 2 ≤ d G Bᶜ z := Pair.witness2 G Bᶜ z x y (hBc xA) (hBc yA) xy hx hy
    obtain ⟨t,tz,jh⟩ := special_cover G rem bm (mem_compl.mp (hBc zA)) zd bnd
      (fun y hy _ => hdeg y (bw y hy))
    rcases jh with jt | ⟨tp,td⟩
    · rw [ej] at jt; exact False.elim (fz ((mem_singleton.mp jt) ▸ tz))
    · have tw := (Pp t tp).symm
      have exc := Pair.tight_two_exhaust G td.le (mem_compl.mpr hw) (hBc zA) (uw z zA).symm tw tz
      exact ⟨t,full ▸ tp,tz,fun h => by have := exc x (hBc xA) h; grind,fun h => by have := exc y (hBc yA) h; grind⟩
  exact ⟨p,q,f,g,x,y,z,all,pairwise,Pp p pp,Pp q qp,SP p pp q qp pq,ewx,fx,fy,fz,gAall x xA,gAall y yA,gAall z zA,gnp p pp,gnp q qp,hfb,alt,
    fun t tw => tri t (mem_erase.mpr ⟨tw,mem_univ _⟩),
    fun i j iw jw => inj (mem_erase.mpr ⟨iw,mem_univ _⟩) (mem_erase.mpr ⟨jw,mem_univ _⟩),zxCover,hdeg⟩
#print axioms h3_extract
end Audit017.Unique
