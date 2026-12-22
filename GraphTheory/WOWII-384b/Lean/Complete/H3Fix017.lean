import H3Counts017
namespace Audit017.Unique
open Finset
open Audit017.Pair
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 2800000 in
set_option linter.unusedSimpArgs false in
/-- Neither of the two structural cases of IV.6 is possible. Nonedge arguments
only split on edges of the three named vertices actually under consideration. -/
theorem h3_layout_impossible (G : SimpleGraph V) {w a b f g x y z : V}
    (H : H3Layout G w a b f g x y z) : False := by
  classical
  have ds := H.distinct
  simp at ds
  have dwa : w ≠ a := by grind only
  have dwb : w ≠ b := by grind only
  have dwf : w ≠ f := by grind only
  have dwg : w ≠ g := by grind only
  have dwx : w ≠ x := by grind only
  have dwy : w ≠ y := by grind only
  have dwz : w ≠ z := by grind only
  have dab : a ≠ b := by grind only
  have daf : a ≠ f := by grind only
  have dag : a ≠ g := by grind only
  have dax : a ≠ x := by grind only
  have day : a ≠ y := by grind only
  have daz : a ≠ z := by grind only
  have dbf : b ≠ f := by grind only
  have dbg : b ≠ g := by grind only
  have dbx : b ≠ x := by grind only
  have dby : b ≠ y := by grind only
  have dbz : b ≠ z := by grind only
  have dfg : f ≠ g := by grind only
  have dfx : f ≠ x := by grind only
  have dfy : f ≠ y := by grind only
  have dfz : f ≠ z := by grind only
  have dgx : g ≠ x := by grind only
  have dgy : g ≠ y := by grind only
  have dgz : g ≠ z := by grind only
  have dxy : x ≠ y := by grind only
  have dxz : x ≠ z := by grind only
  have dyz : y ≠ z := by grind only
  obtain ⟨tw,ta,tb,tf,tg,tx,ty,tz⟩ := h3_counts G H
  let af := edgeBit G a f
  have haf : af ≤ 1 := edgeBit_le_one G ..
  let ax := edgeBit G a x
  have hax : ax ≤ 1 := edgeBit_le_one G ..
  let ay := edgeBit G a y
  have hay : ay ≤ 1 := edgeBit_le_one G ..
  let az := edgeBit G a z
  have haz : az ≤ 1 := edgeBit_le_one G ..
  let bx := edgeBit G b x
  have hbx : bx ≤ 1 := edgeBit_le_one G ..
  let uBy := edgeBit G b y
  have hby : uBy ≤ 1 := edgeBit_le_one G ..
  let bz := edgeBit G b z
  have hbz : bz ≤ 1 := edgeBit_le_one G ..
  let fg := edgeBit G f g
  have hfg : fg ≤ 1 := edgeBit_le_one G ..
  let xy := edgeBit G x y
  have hxy : xy ≤ 1 := edgeBit_le_one G ..
  let xz := edgeBit G x z
  have hxz : xz ≤ 1 := edgeBit_le_one G ..
  let yz := edgeBit G y z
  have hyz : yz ≤ 1 := edgeBit_le_one G ..
  change triangleCount G a = 1 + ax*bx + ay*uBy + az*bz + af*ax + af*ay + ax*ay*xy + ax*az*xz + ay*az*yz at ta
  have loa := H.tri a (by grind only)
  change triangleCount G b = 1 + bx*ax + uBy*ay + bz*az + bx*uBy*xy + bx*bz*xz + uBy*bz*yz at tb
  have lob := H.tri b (by grind only)
  change triangleCount G f = af*ax + af*ay + fg + fg + xy at tf
  have lof := H.tri f (by grind only)
  change triangleCount G g = fg + fg + xy + xz + yz at tg
  have log := H.tri g (by grind only)
  change triangleCount G x = ax*bx + ax*af + ax*xy*ay + ax*xz*az + bx*xy*uBy + bx*xz*bz + fg + xy + xy + xz + xy*xz*yz at tx
  have lox := H.tri x (by grind only)
  change triangleCount G y = ay*uBy + ay*af + ay*xy*ax + ay*yz*az + uBy*xy*bx + uBy*yz*bz + fg + xy + xy + yz + xy*yz*xz at ty
  have loy := H.tri y (by grind only)
  change triangleCount G z = az*bz + az*xz*ax + az*yz*ay + bz*xz*bx + bz*yz*uBy + xz + yz + xz*yz*xy at tz
  have loz := H.tri z (by grind only)
  have nexy : triangleCount G x ≠ triangleCount G y := fun e => (show x ≠ y by grind only) (H.inj x y (by grind only) (by grind only) e)
  have nezg : triangleCount G z ≠ triangleCount G g := fun e => (show z ≠ g by grind only) (H.inj z g (by grind only) (by grind only) e)
  have nefg : triangleCount G f ≠ triangleCount G g := fun e => (show f ≠ g by grind only) (H.inj f g (by grind only) (by grind only) e)
  have nebf : triangleCount G b ≠ triangleCount G f := fun e => (show b ≠ f by grind only) (H.inj b f (by grind only) (by grind only) e)
  have neaf : triangleCount G a ≠ triangleCount G f := fun e => (show a ≠ f by grind only) (H.inj a f (by grind only) (by grind only) e)
  have nezf : triangleCount G z ≠ triangleCount G f := fun e => (show z ≠ f by grind only) (H.inj z f (by grind only) (by grind only) e)
  have nezb : triangleCount G z ≠ triangleCount G b := fun e => (show z ≠ b by grind only) (H.inj z b (by grind only) (by grind only) e)
  have neza : triangleCount G z ≠ triangleCount G a := fun e => (show z ≠ a by grind only) (H.inj z a (by grind only) (by grind only) e)
  have nexb : triangleCount G x ≠ triangleCount G b := fun e => (show x ≠ b by grind only) (H.inj x b (by grind only) (by grind only) e)
  have neyb : triangleCount G y ≠ triangleCount G b := fun e => (show y ≠ b by grind only) (H.inj y b (by grind only) (by grind only) e)
  have haf_ax : af*ax ≤ 1 := by simpa using Nat.mul_le_mul haf hax
  have haf_ay : af*ay ≤ 1 := by simpa using Nat.mul_le_mul haf hay
  have hax_af : ax*af ≤ 1 := by simpa using Nat.mul_le_mul hax haf
  have hax_ay : ax*ay ≤ 1 := by simpa using Nat.mul_le_mul hax hay
  have hax_ay_xy : ax*ay*xy ≤ 1 := by simpa using Nat.mul_le_mul hax_ay hxy
  have hax_az : ax*az ≤ 1 := by simpa using Nat.mul_le_mul hax haz
  have hax_az_xz : ax*az*xz ≤ 1 := by simpa using Nat.mul_le_mul hax_az hxz
  have hax_bx : ax*bx ≤ 1 := by simpa using Nat.mul_le_mul hax hbx
  have hax_xy : ax*xy ≤ 1 := by simpa using Nat.mul_le_mul hax hxy
  have hax_xy_ay : ax*xy*ay ≤ 1 := by simpa using Nat.mul_le_mul hax_xy hay
  have hax_xz : ax*xz ≤ 1 := by simpa using Nat.mul_le_mul hax hxz
  have hax_xz_az : ax*xz*az ≤ 1 := by simpa using Nat.mul_le_mul hax_xz haz
  have hay_af : ay*af ≤ 1 := by simpa using Nat.mul_le_mul hay haf
  have hay_ax : ay*ax ≤ 1 := by simpa using Nat.mul_le_mul hay hax
  have hay_az : ay*az ≤ 1 := by simpa using Nat.mul_le_mul hay haz
  have hay_az_yz : ay*az*yz ≤ 1 := by simpa using Nat.mul_le_mul hay_az hyz
  have hay_by : ay*uBy ≤ 1 := by simpa using Nat.mul_le_mul hay hby
  have hay_xy : ay*xy ≤ 1 := by simpa using Nat.mul_le_mul hay hxy
  have hay_xy_ax : ay*xy*ax ≤ 1 := by simpa using Nat.mul_le_mul hay_xy hax
  have hay_yz : ay*yz ≤ 1 := by simpa using Nat.mul_le_mul hay hyz
  have hay_yz_az : ay*yz*az ≤ 1 := by simpa using Nat.mul_le_mul hay_yz haz
  have haz_ax : az*ax ≤ 1 := by simpa using Nat.mul_le_mul haz hax
  have haz_ay : az*ay ≤ 1 := by simpa using Nat.mul_le_mul haz hay
  have haz_bz : az*bz ≤ 1 := by simpa using Nat.mul_le_mul haz hbz
  have haz_xz : az*xz ≤ 1 := by simpa using Nat.mul_le_mul haz hxz
  have haz_xz_ax : az*xz*ax ≤ 1 := by simpa using Nat.mul_le_mul haz_xz hax
  have haz_yz : az*yz ≤ 1 := by simpa using Nat.mul_le_mul haz hyz
  have haz_yz_ay : az*yz*ay ≤ 1 := by simpa using Nat.mul_le_mul haz_yz hay
  have hbx_ax : bx*ax ≤ 1 := by simpa using Nat.mul_le_mul hbx hax
  have hbx_by : bx*uBy ≤ 1 := by simpa using Nat.mul_le_mul hbx hby
  have hbx_by_xy : bx*uBy*xy ≤ 1 := by simpa using Nat.mul_le_mul hbx_by hxy
  have hbx_bz : bx*bz ≤ 1 := by simpa using Nat.mul_le_mul hbx hbz
  have hbx_bz_xz : bx*bz*xz ≤ 1 := by simpa using Nat.mul_le_mul hbx_bz hxz
  have hbx_xy : bx*xy ≤ 1 := by simpa using Nat.mul_le_mul hbx hxy
  have hbx_xy_by : bx*xy*uBy ≤ 1 := by simpa using Nat.mul_le_mul hbx_xy hby
  have hbx_xz : bx*xz ≤ 1 := by simpa using Nat.mul_le_mul hbx hxz
  have hbx_xz_bz : bx*xz*bz ≤ 1 := by simpa using Nat.mul_le_mul hbx_xz hbz
  have hby_ay : uBy*ay ≤ 1 := by simpa using Nat.mul_le_mul hby hay
  have hby_bx : uBy*bx ≤ 1 := by simpa using Nat.mul_le_mul hby hbx
  have hby_bz : uBy*bz ≤ 1 := by simpa using Nat.mul_le_mul hby hbz
  have hby_bz_yz : uBy*bz*yz ≤ 1 := by simpa using Nat.mul_le_mul hby_bz hyz
  have hby_xy : uBy*xy ≤ 1 := by simpa using Nat.mul_le_mul hby hxy
  have hby_xy_bx : uBy*xy*bx ≤ 1 := by simpa using Nat.mul_le_mul hby_xy hbx
  have hby_yz : uBy*yz ≤ 1 := by simpa using Nat.mul_le_mul hby hyz
  have hby_yz_bz : uBy*yz*bz ≤ 1 := by simpa using Nat.mul_le_mul hby_yz hbz
  have hbz_az : bz*az ≤ 1 := by simpa using Nat.mul_le_mul hbz haz
  have hbz_bx : bz*bx ≤ 1 := by simpa using Nat.mul_le_mul hbz hbx
  have hbz_by : bz*uBy ≤ 1 := by simpa using Nat.mul_le_mul hbz hby
  have hbz_xz : bz*xz ≤ 1 := by simpa using Nat.mul_le_mul hbz hxz
  have hbz_xz_bx : bz*xz*bx ≤ 1 := by simpa using Nat.mul_le_mul hbz_xz hbx
  have hbz_yz : bz*yz ≤ 1 := by simpa using Nat.mul_le_mul hbz hyz
  have hbz_yz_by : bz*yz*uBy ≤ 1 := by simpa using Nat.mul_le_mul hbz_yz hby
  have hxy_ax : xy*ax ≤ 1 := by simpa using Nat.mul_le_mul hxy hax
  have hxy_ay : xy*ay ≤ 1 := by simpa using Nat.mul_le_mul hxy hay
  have hxy_bx : xy*bx ≤ 1 := by simpa using Nat.mul_le_mul hxy hbx
  have hxy_by : xy*uBy ≤ 1 := by simpa using Nat.mul_le_mul hxy hby
  have hxy_xz : xy*xz ≤ 1 := by simpa using Nat.mul_le_mul hxy hxz
  have hxy_xz_yz : xy*xz*yz ≤ 1 := by simpa using Nat.mul_le_mul hxy_xz hyz
  have hxy_yz : xy*yz ≤ 1 := by simpa using Nat.mul_le_mul hxy hyz
  have hxy_yz_xz : xy*yz*xz ≤ 1 := by simpa using Nat.mul_le_mul hxy_yz hxz
  have hxz_ax : xz*ax ≤ 1 := by simpa using Nat.mul_le_mul hxz hax
  have hxz_az : xz*az ≤ 1 := by simpa using Nat.mul_le_mul hxz haz
  have hxz_bx : xz*bx ≤ 1 := by simpa using Nat.mul_le_mul hxz hbx
  have hxz_bz : xz*bz ≤ 1 := by simpa using Nat.mul_le_mul hxz hbz
  have hxz_xy : xz*xy ≤ 1 := by simpa using Nat.mul_le_mul hxz hxy
  have hxz_yz : xz*yz ≤ 1 := by simpa using Nat.mul_le_mul hxz hyz
  have hxz_yz_xy : xz*yz*xy ≤ 1 := by simpa using Nat.mul_le_mul hxz_yz hxy
  have hyz_ay : yz*ay ≤ 1 := by simpa using Nat.mul_le_mul hyz hay
  have hyz_az : yz*az ≤ 1 := by simpa using Nat.mul_le_mul hyz haz
  have hyz_by : yz*uBy ≤ 1 := by simpa using Nat.mul_le_mul hyz hby
  have hyz_bz : yz*bz ≤ 1 := by simpa using Nat.mul_le_mul hyz hbz
  have hyz_xy : yz*xy ≤ 1 := by simpa using Nat.mul_le_mul hyz hxy
  have hyz_xz : yz*xz ≤ 1 := by simpa using Nat.mul_le_mul hyz hxz
  have impossible6 (S : Finset V) (cs : S.card=6) (wn : w∉S)
      (hu : ∀ i ∈ S, triangleCount G i ≤ 6) : False := by
    have sub : S.image (triangleCount G) ⊆ Icc 2 6 := by
      intro n hn; obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨H.tri i (fun e => wn (e ▸ hi)), hu i hi⟩
    have h := card_le_card sub
    rw [card_image_of_injOn (fun i hi j hj e => H.inj i j (fun e => wn (e ▸ hi)) (fun e => wn (e ▸ hj)) e),Nat.card_Icc,cs] at h
    clear * - h
    omega
  have endpoints : xy=1 → xz=1 → yz=1 → (ax=0 ∧ ay=0 ∧ az=1) ∨ (bx=0 ∧ uBy=0 ∧ bz=1) := by
    intro _ e1 e2
    have zx : G.Adj z x := by by_contra h; have h' : ¬G.Adj x z := fun g => h g.symm; have q : xz=0 := edgeBit_eq_zero G h'; clear * - q e1 e2; omega
    have zy : G.Adj z y := by by_contra h; have h' : ¬G.Adj y z := fun g => h g.symm; have q : yz=0 := edgeBit_eq_zero G h'; clear * - q e1 e2; omega
    obtain ⟨k,hk,hz,hx,hy⟩ := H.specialZ zx zy
    rcases mem_insert.mp hk with e|hh
    · subst k; exact Or.inl ⟨edgeBit_eq_zero G hx,edgeBit_eq_zero G hy,edgeBit_eq_one G hz⟩
    · obtain rfl := mem_singleton.mp hh
      exact Or.inr ⟨edgeBit_eq_zero G hx,edgeBit_eq_zero G hy,edgeBit_eq_one G hz⟩
  rcases H.alternative with ⟨hfg1,hfa0⟩ | ⟨hfg0,hfa1⟩
  · -- The mate is the other free vertex. A nonedge leaves two ordinary endpoints.
    have efg : fg=1 := edgeBit_eq_one G hfg1
    have eaf : af=0 := edgeBit_eq_zero G (fun he => hfa0 he.symm)
    by_cases nxy : xy=0
    · have caps : triangleCount G a ≤ 6 ∧ triangleCount G b ≤ 6 ∧ triangleCount G f ≤ 6 ∧ triangleCount G g ≤ 6 ∧ triangleCount G x ≤ 6 ∧ triangleCount G y ≤ 6 := by
        simp only [efg,eaf,nxy,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at ta tb tf tg tx ty
        clear * - ta tb tf tg tx ty hax_az_xz hax_bx hax_xz_az hay_az_yz hay_by hay_yz_az haz_bz hbx_ax hbx_bz_xz hbx_xz_bz hby_ay hby_bz_yz hby_yz_bz hbz_az hxz hyz
        omega
      obtain ⟨ca,cb,cf,cg,c1,c2⟩ := caps
      apply impossible6 {a,b,f,g,x,y} (by simp [dwa,dwa.symm,dwb,dwb.symm,dwf,dwf.symm,dwg,dwg.symm,dwx,dwx.symm,dwy,dwy.symm,dwz,dwz.symm,dab,dab.symm,daf,daf.symm,dag,dag.symm,dax,dax.symm,day,day.symm,daz,daz.symm,dbf,dbf.symm,dbg,dbg.symm,dbx,dbx.symm,dby,dby.symm,dbz,dbz.symm,dfg,dfg.symm,dfx,dfx.symm,dfy,dfy.symm,dfz,dfz.symm,dgx,dgx.symm,dgy,dgy.symm,dgz,dgz.symm,dxy,dxy.symm,dxz,dxz.symm,dyz,dyz.symm]) (by simp [dwa,dwa.symm,dwb,dwb.symm,dwf,dwf.symm,dwg,dwg.symm,dwx,dwx.symm,dwy,dwy.symm,dwz,dwz.symm,dab,dab.symm,daf,daf.symm,dag,dag.symm,dax,dax.symm,day,day.symm,daz,daz.symm,dbf,dbf.symm,dbg,dbg.symm,dbx,dbx.symm,dby,dby.symm,dbz,dbz.symm,dfg,dfg.symm,dfx,dfx.symm,dfy,dfy.symm,dfz,dfz.symm,dgx,dgx.symm,dgy,dgy.symm,dgz,dgz.symm,dxy,dxy.symm,dxz,dxz.symm,dyz,dyz.symm])
      intro k hk; simp only [mem_insert,mem_singleton] at hk
      rcases hk with e|e|e|e|e|e <;> subst k <;> assumption
    by_cases nxz : xz=0
    · have caps : triangleCount G a ≤ 6 ∧ triangleCount G b ≤ 6 ∧ triangleCount G f ≤ 6 ∧ triangleCount G g ≤ 6 ∧ triangleCount G x ≤ 6 ∧ triangleCount G z ≤ 6 := by
        simp only [efg,eaf,nxz,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at ta tb tf tg tx tz
        clear * - ta tb tf tg tx tz hax_ay_xy hax_bx hax_xy_ay hay_az_yz hay_by haz_bz haz_yz_ay hbx_ax hbx_by_xy hbx_xy_by hby_ay hby_bz_yz hbz_az hbz_yz_by hxy hyz
        omega
      obtain ⟨ca,cb,cf,cg,c1,c2⟩ := caps
      apply impossible6 {a,b,f,g,x,z} (by simp [dwa,dwa.symm,dwb,dwb.symm,dwf,dwf.symm,dwg,dwg.symm,dwx,dwx.symm,dwy,dwy.symm,dwz,dwz.symm,dab,dab.symm,daf,daf.symm,dag,dag.symm,dax,dax.symm,day,day.symm,daz,daz.symm,dbf,dbf.symm,dbg,dbg.symm,dbx,dbx.symm,dby,dby.symm,dbz,dbz.symm,dfg,dfg.symm,dfx,dfx.symm,dfy,dfy.symm,dfz,dfz.symm,dgx,dgx.symm,dgy,dgy.symm,dgz,dgz.symm,dxy,dxy.symm,dxz,dxz.symm,dyz,dyz.symm]) (by simp [dwa,dwa.symm,dwb,dwb.symm,dwf,dwf.symm,dwg,dwg.symm,dwx,dwx.symm,dwy,dwy.symm,dwz,dwz.symm,dab,dab.symm,daf,daf.symm,dag,dag.symm,dax,dax.symm,day,day.symm,daz,daz.symm,dbf,dbf.symm,dbg,dbg.symm,dbx,dbx.symm,dby,dby.symm,dbz,dbz.symm,dfg,dfg.symm,dfx,dfx.symm,dfy,dfy.symm,dfz,dfz.symm,dgx,dgx.symm,dgy,dgy.symm,dgz,dgz.symm,dxy,dxy.symm,dxz,dxz.symm,dyz,dyz.symm])
      intro k hk; simp only [mem_insert,mem_singleton] at hk
      rcases hk with e|e|e|e|e|e <;> subst k <;> assumption
    by_cases nyz : yz=0
    · have caps : triangleCount G a ≤ 6 ∧ triangleCount G b ≤ 6 ∧ triangleCount G f ≤ 6 ∧ triangleCount G g ≤ 6 ∧ triangleCount G y ≤ 6 ∧ triangleCount G z ≤ 6 := by
        simp only [efg,eaf,nyz,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at ta tb tf tg ty tz
        clear * - ta tb tf tg ty tz hax_ay_xy hax_az_xz hax_bx hay_by hay_xy_ax haz_bz haz_xz_ax hbx_ax hbx_by_xy hbx_bz_xz hby_ay hby_xy_bx hbz_az hbz_xz_bx hxy hxz
        omega
      obtain ⟨ca,cb,cf,cg,c1,c2⟩ := caps
      apply impossible6 {a,b,f,g,y,z} (by simp [dwa,dwa.symm,dwb,dwb.symm,dwf,dwf.symm,dwg,dwg.symm,dwx,dwx.symm,dwy,dwy.symm,dwz,dwz.symm,dab,dab.symm,daf,daf.symm,dag,dag.symm,dax,dax.symm,day,day.symm,daz,daz.symm,dbf,dbf.symm,dbg,dbg.symm,dbx,dbx.symm,dby,dby.symm,dbz,dbz.symm,dfg,dfg.symm,dfx,dfx.symm,dfy,dfy.symm,dfz,dfz.symm,dgx,dgx.symm,dgy,dgy.symm,dgz,dgz.symm,dxy,dxy.symm,dxz,dxz.symm,dyz,dyz.symm]) (by simp [dwa,dwa.symm,dwb,dwb.symm,dwf,dwf.symm,dwg,dwg.symm,dwx,dwx.symm,dwy,dwy.symm,dwz,dwz.symm,dab,dab.symm,daf,daf.symm,dag,dag.symm,dax,dax.symm,day,day.symm,daz,daz.symm,dbf,dbf.symm,dbg,dbg.symm,dbx,dbx.symm,dby,dby.symm,dbz,dbz.symm,dfg,dfg.symm,dfx,dfx.symm,dfy,dfy.symm,dfz,dfz.symm,dgx,dgx.symm,dgy,dgy.symm,dgz,dgz.symm,dxy,dxy.symm,dxz,dxz.symm,dyz,dyz.symm])
      intro k hk; simp only [mem_insert,mem_singleton] at hk
      rcases hk with e|e|e|e|e|e <;> subst k <;> assumption
    have ixy : xy=1 := by clear * - nxy hxy; omega
    have ixz : xz=1 := by clear * - nxz hxz; omega
    have iyz : yz=1 := by clear * - nyz hyz; omega
    rcases endpoints ixy ixz iyz with ⟨cx,cy,cz⟩ | ⟨cx,cy,cz⟩
    · simp only [efg,eaf,ixy,ixz,iyz,cx,cy,cz,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at ta tx ty tz tg
      have hlast : bz=1 := by clear * - ta loa hbz; omega
      have nne : bx ≠ uBy := by
        intro e; rw [e] at tx ty
        exact nexy (by clear * - tx ty; omega)
      have hs : bx+uBy=1 := by clear * - nne hbx hby; omega
      rw [hlast] at tz; simp only [one_mul,mul_one] at tz
      exact nezg (by clear * - tz tg hs; omega)
    · simp only [efg,eaf,ixy,ixz,iyz,cx,cy,cz,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at tb tx ty tz tg
      have hlast : az=1 := by clear * - tb lob haz; omega
      have nne : ax ≠ ay := by
        intro e; rw [e] at tx ty
        exact nexy (by clear * - tx ty; omega)
      have hs : ax+ay=1 := by clear * - nne hax hay; omega
      rw [hlast] at tz; simp only [one_mul,mul_one] at tz
      exact nezg (by clear * - tz tg hs; omega)
  · -- The mate is the center a. The isolated free vertex sees all three A-vertices.
    have efg : fg=0 := edgeBit_eq_zero G hfg0
    have eaf : af=1 := edgeBit_eq_one G hfa1.symm
    simp only [efg,eaf,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at ta tb tf tg tx ty tz
    by_cases hcl : 3 ≤ xy+xz+yz
    · have ixy : xy=1 := by clear * - hcl hxy hxz hyz; omega
      have ixz : xz=1 := by clear * - hcl hxy hxz hyz; omega
      have iyz : yz=1 := by clear * - hcl hxy hxz hyz; omega
      have txc : triangleCount G f=2 := by clear * - tf tg nefg ixy ixz iyz lof hax hay; omega
      rcases endpoints ixy ixz iyz with ⟨cx,cy,cz⟩ | ⟨cx,cy,cz⟩
      · clear * - tf txc ixy cx cy; omega
      · simp only [cx,cy,cz,ixy,ixz,iyz,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at tb
        exact nebf (by clear * - tb lob haz txc; omega)
    have hgp : triangleCount G g=2 := by clear * - tg log hcl; omega
    have hf3 : triangleCount G f=3 := by clear * - tf hax hay hxy hgp nefg lof; omega
    have ha1 : ax=1 := by clear * - tf hf3 hax hay hxy; omega
    have ha2 : ay=1 := by clear * - tf hf3 hax hay hxy; omega
    have ixy : xy=1 := by clear * - tf hf3 hax hay hxy; omega
    have long : xz=0 ∧ yz=1 ∨ xz=1 ∧ yz=0 := by clear * - tg hgp ixy hxz hyz; omega
    rcases long with ⟨cxz,cyz⟩ | ⟨cxz,cyz⟩
    · simp only [ixy,cxz,cyz,ha1,ha2,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at tb tx tz
      have c4 : 4 ≤ triangleCount G z := by clear * - loz nezf nezg hf3 hgp; omega
      have hP : az*bz=1 ∧ az=1 ∧ bz*uBy=1 := by clear * - tz c4 haz_bz haz hbz_by; omega
      obtain ⟨hprod,haz,hprod2⟩ := hP
      have hbz' : bz=1 := by
        by_contra hn
        have hz : bz=0 := by clear * - hn hbz; omega
        simp [hz] at hprod
      have hbi' : uBy=1 := by simpa [hbz'] using hprod2
      have hz4 : triangleCount G z=4 := by clear * - tz hprod hprod2 haz; omega
      by_cases cu : bx=0
      · simp only [hbz',haz,hbi',cu,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at tb
        exact nezb (by clear * - tb hz4; omega)
      · have cu' : bx=1 := by clear * - cu hbx; omega
        simp only [hbz',haz,hbi',cu',mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at tb tx
        exact nexb (by clear * - tb tx; omega)
    · simp only [ixy,cxz,cyz,ha1,ha2,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at tb ty tz
      have c4 : 4 ≤ triangleCount G z := by clear * - loz nezf nezg hf3 hgp; omega
      have hP : az*bz=1 ∧ az=1 ∧ bz*bx=1 := by clear * - tz c4 haz_bz haz hbz_bx; omega
      obtain ⟨hprod,haz,hprod2⟩ := hP
      have hbz' : bz=1 := by
        by_contra hn
        have hz : bz=0 := by clear * - hn hbz; omega
        simp [hz] at hprod
      have hbi' : bx=1 := by simpa [hbz'] using hprod2
      have hz4 : triangleCount G z=4 := by clear * - tz hprod hprod2 haz; omega
      by_cases cu : uBy=0
      · simp only [hbz',haz,hbi',cu,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at tb
        exact nezb (by clear * - tb hz4; omega)
      · have cu' : uBy=1 := by clear * - cu hby; omega
        simp only [hbz',haz,hbi',cu',mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at tb ty
        exact neyb (by clear * - tb ty; omega)

#print axioms h3_layout_impossible
end Audit017.Unique
