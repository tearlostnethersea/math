import Exchange017
import Cubic017

namespace Audit017.Pair
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

structure DoubleCase (G : SimpleGraph V) (J A B X U W : Finset V) (m : ℕ) (b p f q : V) : Prop where
  shape : DoubleShape G A B U W b p f q
  cover : A ∪ B = J
  sizeA : A.card = m
  sizeB : B.card = m
  xdef : X = A.filter (fun z => 2 ≤ d G Bᶜ z)
  xsub : X ⊆ U ∪ W
  sizeU : U.card = 2
  sizeW : W.card = 2
  triB : triangleCount G b = 2
  triF : triangleCount G f = 3
  outb : d G Bᶜ b = 2
  outf : d G Bᶜ f = 2
  restDeg : ∀ y ∈ B, y ≠ b → y ≠ f → 4 ≤ d G univ y
  injB : ∀ x ∈ B, ∀ y ∈ B, triangleCount G x = triangleCount G y → x=y
  noSwapB : ∀ v ∈ B, ∀ x ∈ A, ∀ y ∈ A, x≠y → ¬ Removable G (swapTwo B v x y)

theorem extract_double_case (G : SimpleGraph V) (J : Finset V) (m : ℕ)
    (hm : 0<m) (hcard : J.card=2*m) (hdeg : ∀ z ∈ J, 3 ≤ d G univ z)
    (htri : ∀ z ∈ J, 2 ≤ triangleCount G z) (hinj : Set.InjOn (triangleCount G) J)
    (cap : ∀ S ⊆ J, Removable G S → S.card ≤ m) :
    ∃ A B X U W : Finset V, ∃ b p f q : V, DoubleCase G J A B X U W m b p f q := by
  classical
  obtain ⟨A,B,X,K,ab,dis,ca,cb,remA,_,outB,xdef,kdef,cov,hmin,_,kmin,kmax⟩ :=
    partII_obstruction G J m hm hcard hdeg htri hinj cap
  have kn : K.card ≠ 1 := fun h => partII_single_impossible G J A B X K m hcard htri hinj ab dis ca cb outB xdef kdef cov hmin h
  have kc : K.card=2 := by omega
  obtain ⟨i,j,hij,ke⟩ := card_eq_two.mp kc
  have hi : i∈K := ke ▸ (by simp)
  have hj : j∈K := ke ▸ (by simp)
  have kB : K ⊆ B := kdef ▸ filter_subset _ _
  have aJ : A ⊆ J := ab ▸ subset_union_left
  have bJ : B ⊆ J := ab ▸ subset_union_right
  have kinfo : ∀ {z : V}, z∈K → d G univ z=3 ∧ d G Bᶜ z=2 := by
    intro z hz; rw [kdef] at hz; exact (mem_filter.mp hz).2
  have vals : ∃ b f, b∈K ∧ f∈K ∧ b≠f ∧ K={b,f} ∧ triangleCount G b=2 ∧ triangleCount G f=3 := by
    have i1 := htri i (bJ (kB hi)); have j1 := htri j (bJ (kB hj))
    have i2 := cubic_triangles_le G i (kinfo hi).1; have j2 := cubic_triangles_le G j (kinfo hj).1
    have nd : triangleCount G i ≠ triangleCount G j := fun e => hij (hinj (bJ (kB hi)) (bJ (kB hj)) e)
    by_cases eq : triangleCount G i=2
    · exact ⟨i,j,hi,hj,hij,ke,eq,by omega⟩
    · exact ⟨j,i,hj,hi,hij.symm,ke.trans (Finset.pair_comm ..),by omega,by omega⟩
  obtain ⟨b,f,bK,fK,hbf,ke,τb,τf⟩ := vals
  have bB := kB bK; have fB := kB fK
  have bAc : B ⊆ Aᶜ := fun _ hz => mem_compl.mpr (disjoint_right.mp dis hz)
  have aBc : A ⊆ Bᶜ := fun _ hz => mem_compl.mpr (disjoint_left.mp dis hz)
  have partner : ∀ z ∈ K, ∃ r ∈ B, G.Adj z r ∧
      (∀ k ∈ Aᶜ, G.Adj z k → k=r) ∧
      (A.filter (G.Adj z)).card = 2 ∧ univ.filter (G.Adj z)=insert r (A.filter (G.Adj z)) := by
    intro z hz
    have ⟨hd,ho⟩ := kinfo hz
    have := d_split G B z
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < d G B z by omega)
    obtain ⟨hr,hzr⟩ := mem_filter.mp hr
    have outside : ∀ k ∈ Aᶜ, G.Adj z k → k=r := fun k hk ha =>
      card_le_one.mp (outB z (kB hz)) k (mem_filter.mpr ⟨hk,ha⟩) r (mem_filter.mpr ⟨bAc hr,hzr⟩)
    have h1 : 0 < d G Aᶜ z := card_pos.mpr ⟨r,mem_filter.mpr ⟨bAc hr,hzr⟩⟩
    have := d_split G A z; have := outB z (kB hz)
    refine ⟨r,hr,hzr,outside,show d G A z = 2 by omega,?_⟩
    ext s; simp only [mem_filter,mem_univ,true_and,mem_insert]
    constructor
    · intro he; by_cases ha : s∈A
      · exact Or.inr ⟨ha,he⟩
      · exact Or.inl (outside s (mem_compl.mpr ha) he)
    · rintro (rfl | ⟨_,h⟩)
      · exact hzr
      · exact h
  obtain ⟨p,pB,bp,bout,cU,nU⟩ := partner b bK
  obtain ⟨q,qB,fq,fout,cW,nW⟩ := partner f fK
  let U := A.filter (G.Adj b)
  let W := A.filter (G.Adj f)
  have uA : U ⊆ A := filter_subset _ _
  have wA : W ⊆ A := filter_subset _ _
  have nebf : ¬ G.Adj f b := by intro he; have := adjacent_cubic_same_three G f b he (kinfo fK).1 (kinfo bK).1 τf; omega
  have nqb : q ≠ b := fun e => nebf (e ▸ fq)
  have npf : p ≠ f := fun e => nebf (e ▸ bp.symm)
  have npq : p ≠ q := by
    intro e
    apply hbf
    exact card_le_one.mp (outB p pB) b (mem_filter.mpr ⟨bAc bB,bp.symm⟩) f (mem_filter.mpr ⟨bAc fB,e ▸ fq.symm⟩)
  have diff : [b,p,f,q].Pairwise (· ≠ ·) := by simp [bp.ne,hbf,nqb.symm,npf,npq,fq.ne]
  have nb : ∀ z ∈ A, G.Adj b z ↔ z∈U := fun z hz => by simp [U,hz]
  have nf : ∀ z ∈ A, G.Adj f z ↔ z∈W := fun z hz => by simp [W,hz]
  have xA : X ⊆ A := xdef ▸ filter_subset _ _
  have cover : X ⊆ U ∪ W := by
    intro z hz
    obtain ⟨y,hy,hzy⟩ := mem_biUnion.mp (cov hz)
    rw [ke] at hy
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_union_left _ (mem_filter.mpr ⟨xA hz,(mem_filter.mp hzy).2⟩)
    · have eq := mem_singleton.mp hy; subst y
      exact mem_union_right _ (mem_filter.mpr ⟨xA hz,(mem_filter.mp hzy).2⟩)
  have hdeg4 : ∀ z ∈ J, z≠b → z≠f → 4 ≤ d G univ z := by
    intro z hz h1 h2
    have h := hdeg z hz
    by_contra! hh
    have a := cubic_triangles_le G z (by omega)
    have a' := htri z hz
    have c1 : triangleCount G z ≠ triangleCount G b := fun e => h1 (hinj hz (bJ bB) e)
    have c2 : triangleCount G z ≠ triangleCount G f := fun e => h2 (hinj hz (bJ fB) e)
    omega
  have cF := cubic_three_neighbor_clique G f (kinfo fK).1 τf
  have wN : W ⊆ univ.filter (G.Adj f) := by rw [nW]; exact subset_insert _ _
  have hqN : q ∈ univ.filter (G.Adj f) := mem_filter.mpr ⟨mem_univ _,fq⟩
  have wq : ∀ z ∈ W, G.Adj z q := fun z hz => cF (wN hz) hqN (fun e => disjoint_left.mp dis (wA hz) (e ▸ qB))
  have uRescue : ∀ z ∈ U, ¬G.Adj z p → ∀ s ∈ U, s≠z → G.Adj s z ∧ G.Adj s p := by
    intro z hz hzp s hs hsz
    have hsub : ({s,z}:Finset V) ⊆ U := insert_subset hs (singleton_subset_iff.mpr hz)
    have equ : U = {s,z} := (eq_of_subset_of_card_le hsub (by change U.card=2 at cU; simp [cU,hsz])).symm
    have hpz : p ≠ z := fun e => disjoint_right.mp dis pB (e ▸ uA hz)
    have hps : p ≠ s := fun e => disjoint_right.mp dis pB (e ▸ uA hs)
    have tr := triangle_eq_edges G b
    change univ.filter (G.Adj b)=insert p U at nU
    rw [nU,equ,edges_insert_eq _ _ p (by simp [hps,hpz]),edges_insert_eq _ _ s (by simp [hsz])] at tr
    have es : (edges G {z}).card=0 := by have h := edges_le_choose G ({z}:Finset V); simpa using h
    have hpza : ¬ G.Adj p z := fun e => hzp e.symm
    by_cases h1 : G.Adj s z <;> by_cases h2 : G.Adj p s <;> simp [d,Finset.filter_insert,Finset.filter_singleton,h1,h2,hpza,es] at tr
    all_goals first | exact ⟨h1,h2.symm⟩ | omega
  have tightA : ∀ z ∈ A, d G Aᶜ z ≤ 2 → z∈U ∨ z∈W := by
    intro z hz hh
    have h1 : z≠b := fun e => disjoint_left.mp dis hz (e ▸ bB)
    have h2 : z≠f := fun e => disjoint_left.mp dis hz (e ▸ fB)
    have := hdeg4 z (aJ hz) h1 h2; have := d_split G A z; have := d_mono G aBc z
    have hx : z∈X := xdef ▸ mem_filter.mpr ⟨hz,by omega⟩
    exact mem_union.mp (cover hx)
  have noSwap : ∀ (S T:Finset V), S ⊆ J → T ⊆ J → Disjoint S T → S.card=m →
      ∀ v∈S, ∀ x∈T, ∀ y∈T, x≠y → ¬ Removable G (swapTwo S v x y) := by
    intro S T hs ht dst hsz v hv x hx y hy hxy rem
    have sJ := insert_subset (ht hx) (insert_subset (ht hy) ((erase_subset v S).trans hs))
    have hh := cap _ sJ rem
    have hh' := swapTwo_card hv (disjoint_right.mp dst hx) (disjoint_right.mp dst hy) hxy
    change (swapTwo S v x y).card ≤ m at hh
    omega
  refine ⟨A,B,X,U,W,b,p,f,q,⟨?_,ab,ca,cb,xdef,cover,cU,cW,τb,τf,(kinfo bK).2,(kinfo fK).2,fun z hz => hdeg4 z (bJ hz),fun z hz z' hz' => hinj (bJ hz) (bJ hz'),noSwap B A bJ aJ dis.symm cb⟩⟩
  exact ⟨dis,bB,pB,fB,qB,diff,bp,fq,outB,remA,uA,wA,nb,nf,wq,cF.subset wN,uRescue,tightA,noSwap A B aJ bJ dis ca⟩

#print axioms extract_double_case
end Audit017.Pair
