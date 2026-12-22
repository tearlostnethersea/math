import EarFullU017
import EarDoubleData017
namespace Audit017.Unique
open Finset
open scoped Classical
open Audit017.Pair
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact external neighborhood of a blocking center; the ear is counted in
Bᶜ and is not one of the two moved vertices. -/
theorem pin_three_neighbors (G : SimpleGraph V) {B K : Finset V} {w t : V}
    (wn : w ∉ B) (wt : G.Adj w t) (K2 : K.card=2) (kA : K ⊆ Bᶜ.erase w)
    (three : d G Bᶜ t=3) (tk : ∀ x ∈ K, G.Adj t x) :
    Bᶜ.filter (G.Adj t) = insert w K := by
  classical
  symm
  apply eq_of_subset_of_card_le
  · apply insert_subset (mem_filter.mpr ⟨mem_compl.mpr wn,wt.symm⟩)
    intro x hx; exact mem_filter.mpr ⟨(mem_erase.mp (kA hx)).2,tk x hx⟩
  · have wK : w ∉ K := fun e => notMem_erase _ _ (kA e)
    rw [card_insert_of_notMem wK,K2]; exact three.le

/-- With no swappable leaf seeing K and both blocker leaves accounted for,
triangle support rules out every free leaf incident to the obstructing pin. -/
theorem pin_pair_no_leaf (G : SimpleGraph V) {B K P : Finset V} {w t b p f q : V}
    (tp : t ∈ P) (tb : t ∈ B) (wtOnly : ∀ z, G.Adj w z → z ∈ P)
    (supp : ∀ i j, G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k)
    (low : ∀ z ∈ B, z ∉ P → d G B z ≤ 1)
    (bB : b ∈ B) (fB : f ∈ B) (bP : b ∉ P) (fP : f ∉ P)
    (bp : G.Adj b p) (fq : G.Adj f q)
    (nb : Bᶜ.filter (G.Adj t)=insert w K)
    (blockers : ∀ z ∈ ({b,f}:Finset V), G.Adj t z → ∀ x ∈ K, ¬ G.Adj z x)
    (avoid : ∀ z ∈ B, z ∉ P → z ∉ ({b,p,f,q}:Finset V) → d G B z=1 → ∀ x ∈ K, ¬ G.Adj z x) :
    ∀ z ∈ B, z ∉ P → ¬ G.Adj t z := by
  classical
  intro z zb zp tz
  have zlow := low z zb zp
  have tmem : t ∈ B.filter (G.Adj z) := mem_filter.mpr ⟨tb,tz.symm⟩
  have zone : d G B z=1 := by have pos := card_pos.mpr ⟨_,tmem⟩; change 0 < d G B z at pos; omega
  have uniq : ∀ k ∈ B, G.Adj z k → k=t := fun k kb zk => card_le_one.mp zlow _ (mem_filter.mpr ⟨kb,zk⟩) _ tmem
  obtain ⟨k,tk,zk⟩ := supp t z tz
  have kn : k ∉ B := fun kb => tk.ne (uniq k kb zk).symm
  have km : k ∈ Bᶜ.filter (G.Adj t) := mem_filter.mpr ⟨mem_compl.mpr kn,tk⟩
  rw [nb] at km
  have kK : k ∈ K := (mem_insert.mp km).resolve_left (fun e => zp (wtOnly z (e ▸ zk.symm)))
  by_cases bli : z ∈ ({b,f}:Finset V)
  · exact blockers z bli tz k kK zk
  have znp : z ≠ p := by
    rintro rfl
    exact bP ((uniq b bB bp.symm) ▸ tp)
  have znq : z ≠ q := by
    rintro rfl
    exact fP ((uniq f fB fq.symm) ▸ tp)
  have znb : z ≠ b := fun e => bli (by simp [e])
  have znf : z ≠ f := fun e => bli (by simp [e])
  exact avoid z zb zp (by simp [znb,znp,znf,znq]) zone k kK zk

/-- Classification at a blocking pin: the count reaches exactly four and
forces all three edges on the opposite pin and the two moved endpoints. -/
theorem pin_pair_saturates (G : SimpleGraph V) {B K : Finset V} {w t m : V}
    (mb : m ∈ B) (_wn : w ∉ B) (wm : G.Adj w m)
    (wo : ∀ k, G.Adj w k → k ∈ ({t,m}:Finset V)) (tb : t ∈ B)
    (K2 : K.card=2) (kA : K ⊆ Bᶜ.erase w)
    (nb : Bᶜ.filter (G.Adj t)=insert w K)
    (noLeaf : ∀ z ∈ B, z ∉ ({t,m}:Finset V) → ¬ G.Adj t z)
    (hi : 4 ≤ triangleCount G t) :
    triangleCount G t=4 ∧ G.IsClique K ∧ ∀ z ∈ K, G.Adj m z := by
  classical
  obtain ⟨x,y,xy,hK⟩ := card_eq_two.mp K2
  have xK : x ∈ K := by simp [hK]
  have yK : y ∈ K := by simp [hK]
  have xn := mem_compl.mp (mem_erase.mp (kA xK)).2
  have yn := mem_compl.mp (mem_erase.mp (kA yK)).2
  have xw := (mem_erase.mp (kA xK)).1; have yw := (mem_erase.mp (kA yK)).1
  have wxm : ¬ G.Adj w x := by
    intro e; have h := wo x e; rcases mem_insert.mp h with rfl|h
    · exact xn tb
    · rcases mem_singleton.mp h with rfl; exact xn mb
  have wym : ¬ G.Adj w y := by
    intro e; have h := wo y e; rcases mem_insert.mp h with rfl|h
    · exact yn tb
    · rcases mem_singleton.mp h with rfl; exact yn mb
  have sub : univ.filter (G.Adj t) ⊆ ({w,m,x,y}:Finset V) := by
    intro z hz
    have tz := (mem_filter.mp hz).2
    by_cases zb : z ∈ B
    · have zp : z ∈ ({t,m}:Finset V) := by by_contra zz; exact noLeaf z zb zz tz
      rcases mem_insert.mp zp with rfl|h
      · exact False.elim (tz.ne rfl)
      · rcases mem_singleton.mp h with rfl; simp
    have hm : z ∈ Bᶜ.filter (G.Adj t) := mem_filter.mpr ⟨mem_compl.mpr zb,tz⟩
    rw [nb,hK] at hm
    simp only [mem_insert,mem_singleton] at hm ⊢
    grind
  have tl := (triangle_le_edges G t).trans (card_le_card (edges_mono G sub))
  have mx : m ≠ x := fun e => xn (e ▸ mb)
  have my : m ≠ y := fun e => yn (e ▸ mb)
  have ey : (edges G {y}).card = 0 := by have z := edges_le_choose G ({y}:Finset V); simpa using z
  rw [edges_insert_eq _ _ w (by simp [wm.ne,xw.symm,yw.symm]),edges_insert_eq _ _ m (by simp [mx,my]),edges_insert_eq _ _ x (by simp [xy]),ey] at tl
  have tri : triangleCount G t=4 ∧ G.Adj x y ∧ G.Adj m x ∧ G.Adj m y := by
    by_cases exy : G.Adj x y <;> by_cases emx : G.Adj m x <;> by_cases emy : G.Adj m y <;>
      simp [d,filter_insert,filter_singleton,wxm,wym,wm,xy,exy,emx,emy] at tl ⊢ <;> omega
  refine ⟨tri.1,?_,?_⟩
  · intro a ha b hb ab
    have ha' : a=x ∨ a=y := by simpa [hK] using ha
    have hb' : b=x ∨ b=y := by simpa [hK] using hb
    rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;> first | exact False.elim (ab rfl) | exact tri.2.1 | exact tri.2.1.symm
  · intro a ha
    have ha' : a=x ∨ a=y := by simpa [hK] using ha
    rcases ha' with rfl|rfl <;> first | exact tri.2.2.1 | exact tri.2.2.2
#print axioms pin_pair_saturates
#print axioms pin_pair_no_leaf
end Audit017.Unique
