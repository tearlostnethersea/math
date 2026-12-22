import H3Layout017
import TriangleExpr017
namespace Audit017.Unique
open Finset
open Audit017.Pair
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
/-- Exact local link identities in the order-eight layout; edges remain symbolic. -/
theorem h3_counts (G : SimpleGraph V) {w a b f g x y z : V} (H : H3Layout G w a b f g x y z) :
    triangleCount G w = 1 ∧
    triangleCount G a = 1 + (edgeBit G a x)*(edgeBit G b x) + (edgeBit G a y)*(edgeBit G b y) + (edgeBit G a z)*(edgeBit G b z) + (edgeBit G a f)*(edgeBit G a x) + (edgeBit G a f)*(edgeBit G a y) + (edgeBit G a x)*(edgeBit G a y)*(edgeBit G x y) + (edgeBit G a x)*(edgeBit G a z)*(edgeBit G x z) + (edgeBit G a y)*(edgeBit G a z)*(edgeBit G y z) ∧
    triangleCount G b = 1 + (edgeBit G b x)*(edgeBit G a x) + (edgeBit G b y)*(edgeBit G a y) + (edgeBit G b z)*(edgeBit G a z) + (edgeBit G b x)*(edgeBit G b y)*(edgeBit G x y) + (edgeBit G b x)*(edgeBit G b z)*(edgeBit G x z) + (edgeBit G b y)*(edgeBit G b z)*(edgeBit G y z) ∧
    triangleCount G f = (edgeBit G a f)*(edgeBit G a x) + (edgeBit G a f)*(edgeBit G a y) + (edgeBit G f g) + (edgeBit G f g) + (edgeBit G x y) ∧
    triangleCount G g = (edgeBit G f g) + (edgeBit G f g) + (edgeBit G x y) + (edgeBit G x z) + (edgeBit G y z) ∧
    triangleCount G x = (edgeBit G a x)*(edgeBit G b x) + (edgeBit G a x)*(edgeBit G a f) + (edgeBit G a x)*(edgeBit G x y)*(edgeBit G a y) + (edgeBit G a x)*(edgeBit G x z)*(edgeBit G a z) + (edgeBit G b x)*(edgeBit G x y)*(edgeBit G b y) + (edgeBit G b x)*(edgeBit G x z)*(edgeBit G b z) + (edgeBit G f g) + (edgeBit G x y) + (edgeBit G x y) + (edgeBit G x z) + (edgeBit G x y)*(edgeBit G x z)*(edgeBit G y z) ∧
    triangleCount G y = (edgeBit G a y)*(edgeBit G b y) + (edgeBit G a y)*(edgeBit G a f) + (edgeBit G a y)*(edgeBit G x y)*(edgeBit G a x) + (edgeBit G a y)*(edgeBit G y z)*(edgeBit G a z) + (edgeBit G b y)*(edgeBit G x y)*(edgeBit G b x) + (edgeBit G b y)*(edgeBit G y z)*(edgeBit G b z) + (edgeBit G f g) + (edgeBit G x y) + (edgeBit G x y) + (edgeBit G y z) + (edgeBit G x y)*(edgeBit G y z)*(edgeBit G x z) ∧
    triangleCount G z = (edgeBit G a z)*(edgeBit G b z) + (edgeBit G a z)*(edgeBit G x z)*(edgeBit G a x) + (edgeBit G a z)*(edgeBit G y z)*(edgeBit G a y) + (edgeBit G b z)*(edgeBit G x z)*(edgeBit G b x) + (edgeBit G b z)*(edgeBit G y z)*(edgeBit G b y) + (edgeBit G x z) + (edgeBit G y z) + (edgeBit G x z)*(edgeBit G y z)*(edgeBit G x y) := by
  classical
  have ds := H.distinct
  simp at ds
  have nwf : ¬G.Adj w f := by intro h; have := H.ew f h; grind only
  have nwg : ¬G.Adj w g := by intro h; have := H.ew g h; grind only
  have nwx : ¬G.Adj w x := by intro h; have := H.ew x h; grind only
  have nwy : ¬G.Adj w y := by intro h; have := H.ew y h; grind only
  have nwz : ¬G.Adj w z := by intro h; have := H.ew z h; grind only
  have nw : w ∉ ({a,b,f,g,x,y,z}:Finset V) := by simp; grind only
  have na : a ∉ ({b,f,g,x,y,z}:Finset V) := by simp; grind only
  have nb : b ∉ ({f,g,x,y,z}:Finset V) := by simp; grind only
  have nf : f ∉ ({g,x,y,z}:Finset V) := by simp; grind only
  have ng : g ∉ ({x,y,z}:Finset V) := by simp; grind only
  have nx : x ∉ ({y,z}:Finset V) := by simp; grind only
  have ny : y ∉ ({z}:Finset V) := by simp; grind only
  have twa := edgeBit_eq_one G H.wa
  have taw := (edgeBit_comm G a w).trans twa
  have twb := edgeBit_eq_one G H.wb
  have tbw := (edgeBit_comm G b w).trans twb
  have twf := edgeBit_eq_zero G nwf
  have tfw := (edgeBit_comm G f w).trans twf
  have twg := edgeBit_eq_zero G nwg
  have tgw := (edgeBit_comm G g w).trans twg
  have twx := edgeBit_eq_zero G nwx
  have txw := (edgeBit_comm G x w).trans twx
  have twy := edgeBit_eq_zero G nwy
  have tyw := (edgeBit_comm G y w).trans twy
  have twz := edgeBit_eq_zero G nwz
  have tzw := (edgeBit_comm G z w).trans twz
  have tab := edgeBit_eq_one G H.ab
  have tba := (edgeBit_comm G b a).trans tab
  have tfa := edgeBit_comm G f a
  have tag := edgeBit_eq_zero G (fun e : G.Adj a g => H.ga e.symm)
  have tga := (edgeBit_comm G g a).trans tag
  have txa := edgeBit_comm G x a
  have tya := edgeBit_comm G y a
  have tza := edgeBit_comm G z a
  have tbf := edgeBit_eq_zero G (fun e : G.Adj b f => H.fb e.symm)
  have tfb := (edgeBit_comm G f b).trans tbf
  have tbg := edgeBit_eq_zero G (fun e : G.Adj b g => H.gb e.symm)
  have tgb := (edgeBit_comm G g b).trans tbg
  have txb := edgeBit_comm G x b
  have tyb := edgeBit_comm G y b
  have tzb := edgeBit_comm G z b
  have tgf := edgeBit_comm G g f
  have tfx := edgeBit_eq_one G H.fx
  have txf := (edgeBit_comm G x f).trans tfx
  have tfy := edgeBit_eq_one G H.fy
  have tyf := (edgeBit_comm G y f).trans tfy
  have tfz := edgeBit_eq_zero G H.fz
  have tzf := (edgeBit_comm G z f).trans tfz
  have tgx := edgeBit_eq_one G H.gx
  have txg := (edgeBit_comm G x g).trans tgx
  have tgy := edgeBit_eq_one G H.gy
  have tyg := (edgeBit_comm G y g).trans tgy
  have tgz := edgeBit_eq_one G H.gz
  have tzg := (edgeBit_comm G z g).trans tgz
  have tyx := edgeBit_comm G y x
  have tzx := edgeBit_comm G z x
  have tzy := edgeBit_comm G z y
  have lw (k : V) := link_insert G k w {a,b,f,g,x,y,z} nw
  have cw (k k2 : V) := common_insert G k k2 w {a,b,f,g,x,y,z} nw
  have la (k : V) := link_insert G k a {b,f,g,x,y,z} na
  have ca (k k2 : V) := common_insert G k k2 a {b,f,g,x,y,z} na
  have lb (k : V) := link_insert G k b {f,g,x,y,z} nb
  have cb (k k2 : V) := common_insert G k k2 b {f,g,x,y,z} nb
  have lf (k : V) := link_insert G k f {g,x,y,z} nf
  have cf (k k2 : V) := common_insert G k k2 f {g,x,y,z} nf
  have lg (k : V) := link_insert G k g {x,y,z} ng
  have cg (k k2 : V) := common_insert G k k2 g {x,y,z} ng
  have lx (k : V) := link_insert G k x {y,z} nx
  have cx (k k2 : V) := common_insert G k k2 x {y,z} nx
  have ly (k : V) := link_insert G k y {z} ny
  have cy (k k2 : V) := common_insert G k k2 y {z} ny
  simp only [triangle_eq_L,H.all,L_single,C_single,lw,cw,la,ca,lb,cb,lf,cf,lg,cg,lx,cx,ly,cy,edgeBit_refl,twa,taw,twb,tbw,twf,tfw,twg,tgw,twx,txw,twy,tyw,twz,tzw,tab,tba,tfa,tag,tga,txa,tya,tza,tbf,tfb,tbg,tgb,txb,tyb,tzb,tgf,tfx,txf,tfy,tyf,tfz,tzf,tgx,txg,tgy,tyg,tgz,tzg,tyx,tzx,tzy,zero_mul,mul_zero,add_zero,zero_add,mul_one,one_mul]
  repeat' constructor <;> simp only [Nat.mul_add,Nat.add_mul,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.add_zero,Nat.zero_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]; omega

#print axioms h3_counts
end Audit017.Unique
