import Operators15
/-! Three relevant coefficient formulas, valid on the whole truncated algebra. -/
noncomputable section
namespace Cyclotomic15.Nine
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
open Series Matrix

local instance : CurveTopo := CurveTopo.assembled
local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled
local instance : Curves.Perfect := Curves.Perfect.assembled

abbrev XX (f : C3) := f [false,false]
abbrev XY (f : C3) := f [false,true]
abbrev XXY (f : C3) := f [false,false,true]
abbrev fx (f : C3) := f [false]
abbrev fy (f : C3) := f [true]
abbrev X0 : C3 := X false
abbrev Y0 : C3 := X true

namespace Standard
variable {L : Op} {s : ℂ} (h : Standard L s)
include h

theorem pair (f : C3) (i j : Bool) : L f [i,j] = s^2 * f [i,j] +
    L X0 [i,j] * f [false] + L Y0 [i,j] * f [true] := by
  induction f using Series.induction with
  | zero => simp
  | add f g u v =>
    simp only [map_add,Series.add_apply,u,v]
    ring
  | smul r f u =>
    simp only [map_smul,Series.smul_apply,smul_eq_mul,u]
    ring
  | word l _ =>
    cases l with
    | nil => simp [h.one]
    | cons c l =>
      rw [W_cons,h.mul,mul2 (b := .fin 3) _ _ _ _ (by decide),h.nil,h.nil,h.lin,h.lin,
        X_mul_apply_cons _ _ _ (by change 2 ≤ 3; decide),
        X_mul_apply_cons _ _ _ (by change 1 ≤ 3; decide),
        X_mul_apply_cons _ _ _ (by change 1 ≤ 3; decide)]
      cases c <;> cases i <;> simp [X0,Y0,-W_apply] <;> ring

theorem triple (f : C3) (hy : L Y0 [false,false] = 0) :
    L f [false,false,true] = s^3 * f [false,false,true] +
      s * L X0 [false,true] * f [false,false] +
      s * (L Y0 [false,true] + L X0 [false,false]) * f [false,true] +
      L X0 [false,false,true] * f [false] + L Y0 [false,false,true] * f [true] := by
  induction f using Series.induction with
  | zero => simp
  | add f g u v =>
    simp only [map_add,Series.add_apply,u,v]
    ring
  | smul r f u =>
    simp only [map_smul,Series.smul_apply,smul_eq_mul,u]
    ring
  | word l _ =>
    cases l with
    | nil => simp [h.one]
    | cons c l =>
      rw [W_cons,h.mul,mul3 (b := .fin 3) _ _ _ _ _ (by decide),h.nil,h.nil,h.lin,h.lin,
        h.pair (Series.W l) false true,
        X_mul_apply_cons _ _ _ (by change 3 ≤ 3; decide),
        X_mul_apply_cons _ _ _ (by change 2 ≤ 3; decide),
        X_mul_apply_cons _ _ _ (by change 2 ≤ 3; decide),
        X_mul_apply_cons _ _ _ (by change 1 ≤ 3; decide),
        X_mul_apply_cons _ _ _ (by change 1 ≤ 3; decide)]
      unfold Y0 at hy
      cases c <;> simp [X0,Y0,hy,-W_apply]
      ring

end Standard

def Deep (f : C3) := fx f = 0 ∧ fy f = 0 ∧ XX f = 0

theorem deep_formula {L : Op} {s : ℂ} (h : Standard L s) (hy : XX (L Y0) = 0)
    {f : C3} (d : Deep f) :
    Deep (L f) ∧ XY (L f) = s^2 * XY f ∧
    XXY (L f) = s^3 * XXY f + s * (XY (L Y0) + XX (L X0)) * XY f := by
  obtain ⟨hx,ht,hxx⟩ := d
  unfold fx at hx
  unfold fy at ht
  unfold XX at hxx
  unfold Deep fx fy XX XY XXY
  rw [h.lin,h.lin,h.pair f false false,h.pair f false true,h.triple f hy,hx,ht,hxx]
  simp

variable {b : Basis15}

theorem pure_pro (b : Basis15) (p : Loop) : 2*XX (pro b p) = fx (pro b p)*(fx (pro b p)-1) := by
  have h := congrArg E (pure b O p)
  rw [map_mul,map_ofNat,map_mul,map_sub,map_one] at h
  exact h

theorem pure_bet (b : Basis15) (p : PathLoop) :
    2 * XX (bet b p) = fx (bet b p) * (fx (bet b p)-1) := by
  rw [← pro_of]; exact pure_pro _ _

theorem fx0 (b : Basis15) (p : PathLoop) (h : fx (bet b p) = 0 ∨ fx (bet b p) = 1) :
    XX (bet b p) = 0 := by
  have e := pure_bet b p
  rcases h with h|h <;> rw [h] at e <;> linear_combination e/2

theorem G_second (hb : Aligned b) (g : GK K) (hg : Kummer.FixMu (liftGQ g)) (l : Bool) :
    XX (G b g (X l)) = 0 := by
  have h := G_standard b hb g hg
  have e := pure_pro b (tau g (.of (b.gen x l)))
  rw [← G_bet,bet,b.betti_gen,map_add,h.one] at e
  unfold XX fx at e
  rw [Series.add_apply,Series.add_apply,h.lin] at e
  unfold XX
  cases l <;> simp at e <;> exact e

theorem bet_lin (hb : Aligned b) (p : PathLoop) (i : Bool) :
    hol p [i] = tatePeriod * bet b p [i] := by
  rw [← H_word b p _ (by simp), (H_standard b hb).lin]

theorem bet_xy_int (b : Basis15) (p : PathLoop) :
    XY (bet b p) = ((b.betti ℤ 3 p [false,true] : ℤ) : ℂ) := by
  rw [XY,bet,← b.map_betti (Int.castRingHom ℂ),Series.map_apply]
  rfl

theorem H_second (hb : Aligned b) :
    XX (H b X0) = tatePeriod^2/2 ∧ XX (H b Y0) = 0 ∧
    ∃ m : ℤ, XY (H b Y0) = tatePeriod^2 * (1/4-(m:ℂ)) := by
  obtain ⟨p,px,py,pxx,_⟩ := loopA
  obtain ⟨q,qx,qy,qxx,qxy⟩ := loopB
  have h := H_standard b hb
  rw [bet_lin hb] at px py qx qy
  have e1 : bet b p [false] = 1 := mul_left_cancel₀ tatePeriod_ne_zero
    (px.trans (mul_one _).symm)
  have e2 := (mul_eq_zero.mp py).resolve_left tatePeriod_ne_zero
  have e3 := (mul_eq_zero.mp qx).resolve_left tatePeriod_ne_zero
  have e4 : bet b q [true] = 1 := mul_left_cancel₀ tatePeriod_ne_zero
    (qy.trans (mul_one _).symm)
  have ep := fx0 b p (.inr e1)
  have eq := fx0 b q (.inl e3)
  unfold XX at ep eq
  rw [← H_word b p _ (by simp), h.pair,ep,e1,e2] at pxx
  rw [← H_word b q _ (by simp), h.pair,eq,e3,e4] at qxx
  rw [← H_word b q _ (by simp), h.pair,e3,e4] at qxy
  refine ⟨by simpa [XX] using pxx,by simpa [XX] using qxx, b.betti ℤ 3 q [false,true],?_⟩
  rw [← bet_xy_int]
  unfold XY
  linear_combination qxy

end Cyclotomic15.Nine

#print axioms Cyclotomic15.Nine.deep_formula
#print axioms Cyclotomic15.Nine.H_second
#print axioms Cyclotomic15.Nine.G_second
