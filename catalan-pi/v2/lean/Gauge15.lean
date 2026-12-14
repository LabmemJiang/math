import Dilog15
import Winding15
import OAI.NumberTheory.Transcendence.Curves.Integrals.PoleGauge

/-! Explicit ordinary loops from the logarithmic gauge at the two poles. -/
noncomputable section
namespace Cyclotomic15.Nine
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
open Complex Series

local instance : CurveTopo := CurveTopo.assembled
local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled

open Set
attribute [local instance] analyticCurve

theorem mul2 {R : Type} [Semiring R] {b : Bound} (f g : Series R Bool b)
    (i j : Bool) (h : b.Allows 2) :
    (f*g : Series R Bool b) [i,j] = f [] * g [i,j] + f [i] * g [j] + f [i,j]*g [] := by
  rw [Series.mul_apply _ _ h, sum_splits_cons, sum_splits_cons, splits_nil, Finset.sum_singleton]
  exact (add_assoc _ _ _).symm

theorem mul3 {R : Type} [Semiring R] {b : Bound} (f g : Series R Bool b)
    (i j k : Bool) (h : b.Allows 3) :
    (f*g : Series R Bool b) [i,j,k] = f []*g [i,j,k] + f [i]*g [j,k] +
      f [i,j]*g [k] + f [i,j,k]*g [] := by
  rw [Series.mul_apply _ _ h,sum_splits_cons,sum_splits_cons,sum_splits_cons,
    splits_nil, Finset.sum_singleton]
  simp only [add_assoc]

abbrev pp := poleMap poles j
theorem pf : pp false = 0 := by
  rw [pp,poleMap_apply,show poles false = 0 by rfl,map_zero]
theorem pt : pp true = -I := by
  rw [pp,poleMap_apply,show poles true = -ii by rfl,map_neg]
  rfl

theorem quotient (z : ℂ) : (z-pp true)/(0-pp true) = 1-I*z := by
  rw [pt,sub_neg_eq_add,sub_neg_eq_add,zero_add,div_eq_iff I_ne_zero]
  linear_combination z*I_sq

theorem ray_mem (t : ℝ) : (t:ℂ) ∈ Tangent.slit pp 0 := by
  intro i hi
  cases i
  · exact (hi pf.symm).elim
  · rw [quotient,mem_slitPlane_iff]
    left
    simp

theorem other_mem : (1:ℂ) ∈ Tangent.slit pp (-I) := by
  intro i hi
  cases i
  · rw [pf,sub_zero,sub_zero,one_div,inv_neg,Complex.inv_I,neg_neg]
    simp [mem_slitPlane_iff]
  · exact (hi pt.symm).elim

def radial (t : ℝ) : ℂ := Tangent.gauge pp 0 t [false,true]

theorem radial_deriv (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt radial (Complex.log (1-I*t) / t) t := by
  have hn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  have d := Tangent.deriv_gauge_ne pp 0 (ray_mem t) hn [false,true]
  rw [Series.sub_apply,Series.smul_apply,mul2 (b := .top) _ _ _ _ trivial,mul2 (b := .top) _ _ _ _ trivial,
    Tangent.residue_eq_X pp 0 false pf.symm,Tangent.gauge_letter pp 0 (ray_mem t) true,
    quotient] at d
  apply HasDerivAt.comp_ofReal (e := fun z => Tangent.gauge pp 0 z [false,true])
  simpa [Tangent.coeff,show poles false = 0 by rfl, div_eq_inv_mul] using d

theorem radial_one : Tangent.gauge pp 0 1 [false,true] = -dilog I := by
  let f (t : ℝ) := radial t + dilog (I*t)
  have d (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f 0 t := by
    have e := (radial_deriv t ht).add (dilog_deriv t ht)
    rw [neg_div,add_neg_cancel] at e
    exact e
  have c : Continuous radial := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((Tangent.analytic_gauge pp 0 [false,true] _ (ray_mem t)).continuousAt).comp
      continuous_ofReal.continuousAt
  obtain ⟨a,ha⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ f (Ioo 0 1) from fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (d t ht).deriv)
  have cc : ContinuousOn f (Icc 0 1) := c.continuousOn.add dilog_cont
  have h : Icc 0 1 ⊆ Icc (0:ℝ) 1 ∩ f ⁻¹' {a} := by
    conv_lhs => rw [← closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact closure_minimal (fun t ht => ⟨Ioo_subset_Icc_self ht,ha t ht⟩)
      (cc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  have h0 : f 0 = a := (h (left_mem_Icc.mpr (by norm_num))).2
  have h1 : f 1 = a := (h (right_mem_Icc.mpr (by norm_num))).2
  have he := h1.trans h0.symm
  simp [f,radial,dilog_zero] at he
  exact eq_neg_of_add_eq_zero_left he

abbrev hol (p : PathLoop) : Words ℂ Bool := regularHolonomy (poleDlog poles) .top p
abbrev gauge (i : Bool) := Tangent.gauge pp (pp i) 1
abbrev expX (i : Bool) : Words ℂ Bool := Series.exp (tatePeriod • X i)

theorem both_mem (i : Bool) : (1:ℂ) ∈ Tangent.slit pp (pp i) := by
  cases i
  · rw [pf]
    simpa using ray_mem 1
  · rw [pt]; exact other_mem

theorem gauge_nil (i : Bool) : gauge i [] = 1 :=
  Tangent.aug_gauge pp _ (both_mem i)

theorem exp_period : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I

theorem meridian (i : Bool) :
    ∃ p : PathLoop, hol p * gauge i = gauge i * expX i := by
  let y := poleEquiv poles j x
  have hy : (y:ℂ) = 1 := xt
  have hn : 1 - pp i ≠ 0 := sub_ne_zero.mpr (hy ▸ ne_pole pp y i)
  let e : Endpoint ℂ := (pp i, Units.mk0 _ hn)
  have hm : (y:ℂ) ∈ Tangent.slit pp e.1 := by rw [hy]; exact both_mem i
  let A : Tangent.Anchor pp e := ⟨y,0,hm,.inr (by rw [hy,Complex.exp_zero,one_mul]; rfl)⟩
  let B : Tangent.Anchor pp e := ⟨y,tatePeriod,hm,.inr (by rw [hy,exp_period,one_mul]; rfl)⟩
  obtain ⟨q,hq⟩ := A.transport B
  obtain ⟨p,hp⟩ := (PathBasis.viaHomeo (poleEquiv poles j) x x).surjective q
  subst q
  change Tangent.frame pp (pp i) y tatePeriod =
    poleHolonomy pp .top (PathBasis.viaHomeo (poleEquiv poles j) x x p) * Tangent.frame pp (pp i) y 0 at hq
  have he : poleHolonomy pp .top (PathBasis.viaHomeo (poleEquiv poles j) x x p) = hol p :=
    poleHolonomy_map poles p .top
  rw [he,hy,Tangent.frame,Tangent.frame,
    Tangent.residue_eq_X pp _ i rfl,zero_smul, Series.exp_zero, mul_one] at hq
  exact ⟨p,hq.symm⟩

theorem hol_nil (p : PathLoop) : hol p [] = 1 := holonomy_nil ..
theorem exp_nil (i : Bool) : expX i [] = 1 := Series.aug_exp (tatePeriod • (X i : Words ℂ Bool))

theorem hol_letter {p : PathLoop} {i : Bool}
    (e : hol p * gauge i = gauge i * expX i) (l : Bool) :
    hol p [l] = if l = i then tatePeriod else 0 := by
  have h := congrArg (fun f : Words ℂ Bool => f [l]) e
  rw [Series.mul_singleton,Series.mul_singleton,Series.aug_apply,Series.aug_apply,
    Series.aug_apply,hol_nil,gauge_nil,exp_nil,one_mul,one_mul,mul_one,mul_one] at h
  have hh := add_left_cancel ((h.trans (add_comm _ _)))
  rw [hh]
  cases i <;> cases l <;> simp [expX]

theorem exp_pair (i : Bool) :
    expX i [false,true] = 0 ∧
    expX i [false,false] = (if i then 0 else tatePeriod^2/2) := by
  cases i <;> norm_num [expX,Series.exp,univariate_smul_X_apply,List.replicate_succ,
    Nat.factorial]
  ring

theorem exp_triple : expX false [false,false,true] = 0 := by
  norm_num [expX,Series.exp,univariate_smul_X_apply,List.replicate_succ]

theorem eq2 {p : PathLoop} {i : Bool} (e : hol p * gauge i = gauge i * expX i)
    (l : Bool) : hol p [false,l] =
      expX i [false,l] + gauge i [false] * expX i [l] - hol p [false]*gauge i [l] := by
  have h := congrArg (fun f : Words ℂ Bool => f [false,l]) e
  rw [mul2 (b := .top) _ _ _ _ trivial,mul2 (b := .top) _ _ _ _ trivial,hol_nil,gauge_nil,
    exp_nil] at h
  linear_combination h

theorem loopA : ∃ p : PathLoop, hol p [false] = tatePeriod ∧ hol p [true] = 0 ∧
    hol p [false,false] = tatePeriod^2/2 ∧
    hol p [false,false,true] - tatePeriod * hol p [false,true] / 2 =
      tatePeriod * (tatePeriod^2/192 + I * (catalan:ℂ)) := by
  obtain ⟨p,e⟩ := meridian false
  have hx : hol p [false] = tatePeriod := hol_letter e false
  have hy : hol p [true] = 0 := hol_letter e true
  have ex : expX false [false] = tatePeriod := by simp [expX]
  have ey : expX false [true] = 0 := by simp [expX]
  have hxx := eq2 e false
  rw [hx,ex,(exp_pair false).2] at hxx
  simp only [Bool.false_eq_true,ite_false] at hxx
  have hxx' : hol p [false,false] = tatePeriod^2/2 := by linear_combination hxx
  refine ⟨p,hx,hy,hxx',?_⟩
  have hxy := eq2 e true
  rw [hx,ey,(exp_pair false).1] at hxy
  have h := congrArg (fun f : Words ℂ Bool => f [false,false,true]) e
  rw [mul3 (b := .top) _ _ _ _ _ trivial,mul3 (b := .top) _ _ _ _ _ trivial,hol_nil,gauge_nil,
    exp_nil,exp_triple,(exp_pair false).1,ey,hx,hxx'] at h
  have g : gauge false [false,true] = -dilog I := by rw [gauge,pf,radial_one]
  rw [g,dilog_I] at h
  linear_combination h - tatePeriod/2*hxy

theorem loopB : ∃ p : PathLoop, hol p [false] = 0 ∧ hol p [true] = tatePeriod ∧
    hol p [false,false] = 0 ∧ hol p [false,true] = tatePeriod^2/4 := by
  obtain ⟨p,e⟩ := meridian true
  have hx : hol p [false] = 0 := hol_letter e false
  have hy : hol p [true] = tatePeriod := hol_letter e true
  have ex : expX true [false] = 0 := by simp [expX]
  have ey : expX true [true] = tatePeriod := by simp [expX]
  refine ⟨p,hx,hy,?_,?_⟩
  · rw [eq2 e,hx,ex,(exp_pair true).2]
    simp
  · have g : gauge true [false] = tatePeriod / 4 := by
      rw [gauge,Tangent.gauge_letter pp _ (both_mem true),pt,pf,sub_zero,sub_zero,one_div,
        inv_neg,Complex.inv_I,neg_neg,Complex.log_I,tatePeriod]
      ring
    rw [eq2 e,hx,ey,(exp_pair true).1,g]
    ring

end Cyclotomic15.Nine
#print axioms Cyclotomic15.Nine.loopA
#print axioms Cyclotomic15.Nine.loopB
