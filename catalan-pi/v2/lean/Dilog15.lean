import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import OAI.NumberTheory.Transcendence.Shared.TatePeriod

noncomputable section
namespace Cyclotomic15
open OAI.NumberTheory.Transcendence Complex Set Filter Topology

/-- Catalan's constant, using its usual real series. -/
def catalan : ℝ := ∑' n : ℕ, (-1 : ℝ)^n / (2*n+1:ℝ)^2

def dilog (z : ℂ) : ℂ := ∑' n : ℕ, z^n / (n:ℂ)^2

theorem summable_catalan : Summable (fun n : ℕ => (-1 : ℝ)^n / (2*n+1:ℝ)^2) := by
  have h := hasSum_zeta_two.summable.comp_injective
    (i := fun n => 2*n+1) (by intro a b e; dsimp at e; omega)
  exact Summable.of_norm_bounded h (by intro i; simp [norm_div,norm_pow])

theorem dilog_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z^n / (n:ℂ)^2‖ ≤ 1 / (n:ℝ)^2 := by
  rw [norm_div,norm_pow,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

theorem dilog_sum {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => z^n / (n:ℂ)^2) (dilog z) :=
  (Summable.of_norm_bounded hasSum_zeta_two.summable (dilog_bound hz)).hasSum

theorem dilog_zero : dilog 0 = 0 := by
  unfold dilog
  rw [show (fun n : ℕ => (0:ℂ)^n/(n:ℂ)^2) = (fun _ => (0:ℂ)) by
    funext n; cases n <;> simp]
  simp

theorem dilog_neg_one : dilog (-1) = -(Real.pi:ℂ)^2 / 12 := by
  have z2 : HasSum (fun n : ℕ => (1:ℂ)/(n:ℂ)^2) ((Real.pi:ℂ)^2/6) := by
    simpa using Complex.hasSum_ofReal.mpr hasSum_zeta_two
  have odd : Summable (fun n : ℕ => (1:ℂ)/((2*n+1:ℕ):ℂ)^2) :=
    z2.summable.comp_injective (i := fun n => 2*n+1) (by intro a b e; dsimp at e; omega)
  have even : HasSum (fun n : ℕ => (1:ℂ)/((2*n:ℕ):ℂ)^2) ((Real.pi:ℂ)^2/6/4) := by
    convert z2.div_const 4 using 1
    ext1 n
    push_cast
    rw [mul_pow]
    ring
  have pair := HasSum.even_add_odd (f := fun n : ℕ => (1:ℂ)/(n:ℂ)^2) even odd.hasSum
  have e := pair.unique z2
  have alt : HasSum (fun n : ℕ => (-1:ℂ)^n/(n:ℂ)^2)
      ((Real.pi:ℂ)^2/6/4 + -(∑' n : ℕ, (1:ℂ)/((2*n+1:ℕ):ℂ)^2)) := by
    apply HasSum.even_add_odd
    · simpa only [pow_mul,neg_sq,one_pow] using even
    · simp only [pow_add,pow_mul,neg_sq,one_pow,pow_one,one_mul,neg_div]
      exact odd.hasSum.neg
  rw [dilog,alt.tsum_eq]
  linear_combination -e

theorem dilog_I : dilog I = tatePeriod^2 / 192 + I * (catalan : ℂ) := by
  have even := (dilog_sum (z := -1) (by simp)).div_const 4
  have odd := (Complex.hasSum_ofReal.mpr summable_catalan.hasSum).mul_left I
  have h : HasSum (fun n : ℕ => I^n / (n:ℂ)^2) (dilog (-1) / 4 + I * (catalan:ℂ)) := by
    apply HasSum.even_add_odd
    · convert even using 1
      ext1 n
      rw [pow_mul,I_sq]
      push_cast
      rw [mul_pow]
      ring
    · unfold catalan
      convert odd using 1
      ext1 n
      rw [pow_add,pow_mul,I_sq]
      push_cast
      ring
  rw [dilog,h.tsum_eq,dilog_neg_one,tatePeriod,mul_pow,I_sq]
  ring

theorem dilog_cont : ContinuousOn (fun t : ℝ => dilog (I*t)) (Icc 0 1) := by
  apply continuousOn_tsum (f := fun (n : ℕ) (t : ℝ) => (I*t)^n / (n:ℂ)^2)
    (by intro n; fun_prop) hasSum_zeta_two.summable
  intro n t ht
  exact dilog_bound (by simpa [abs_of_nonneg ht.1] using ht.2) n

theorem dilog_deriv (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r : ℝ => dilog (I*r)) (-Complex.log (1-I*t) / t) t := by
  obtain ⟨a,ha,hat⟩ := exists_between ht.1
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have hb0 := ht.1.trans htb
  let f (n : ℕ) (r : ℝ) := (I*(r:ℂ)) ^ n / (n:ℂ)^2
  let g (n : ℕ) (r : ℝ) := (I*(r:ℂ)) ^ n / n / (r:ℂ)
  have d (n : ℕ) (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt (f n) (g n r) r := by
    cases n with
    | zero => simp [f,g,hasDerivAt_const]
    | succ n =>
      have e := ((((hasDerivAt_id' (r:ℂ)).const_mul I).pow (n+1)).div_const
        ((↑(n+1:ℕ):ℂ)^2)).comp_ofReal
      have hn : (↑(n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr0 : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ha.trans hr.1).ne'
      convert e using 1
      dsimp only [g]
      rw [pow_succ,Nat.add_sub_cancel]
      field_simp
  have bound (n : ℕ) (r : ℝ) (hr : r ∈ Ioo a b) : ‖g n r‖ ≤ b^n/a := by
    have hr0 := ha.trans hr.1
    dsimp only [g]
    rw [norm_div,norm_div,norm_pow,norm_mul,norm_I,one_mul,Complex.norm_natCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr0]
    refine div_le_div₀ (pow_nonneg hb0.le _) ?_ ha hr.1.le
    cases n with
    | zero => simp
    | succ n =>
      refine (div_le_self (pow_nonneg hr0.le (n+1)) (show (1:ℝ) ≤ ↑(n+1:ℕ) by norm_cast; omega)).trans ?_
      exact pow_le_pow_left₀ hr0.le hr.2.le _
  have hn : ‖I*(t:ℂ)‖ < 1 := by simpa [abs_of_pos ht.1] using ht.2
  have e := hasDerivAt_tsum_of_isPreconnected
    ((summable_geometric_of_lt_one hb0.le hb).div_const a)
    isOpen_Ioo isPreconnected_Ioo d bound (show t ∈ Ioo a b from ⟨hat,htb⟩)
    (dilog_sum hn.le).summable (show t ∈ Ioo a b from ⟨hat,htb⟩)
  change HasDerivAt (fun r : ℝ => dilog (I*r)) (∑' n, g n t) t at e
  rw [show (∑' n, g n t) = _ from ((hasSum_taylorSeries_neg_log hn).div_const (t:ℂ)).tsum_eq] at e
  exact e

end Cyclotomic15
#print axioms Cyclotomic15.dilog_I
#print axioms Cyclotomic15.dilog_deriv
