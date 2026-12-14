import Catalan15
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc

noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
open Complex IntermediateField
open scoped ComplexConjugate
namespace Cyclotomic15

/-! Construct the detecting element by two commutators, without passing to an
infinite Kummer extension. Its action will be stated on the cover fibre itself. -/
namespace Kummer

abbrev Aut := Gal(ℂ/ℚ)
def z : ℂ := tateRoot 3

theorem prim : IsPrimitiveRoot z 3 := by
  exact (isPrimitiveRoot_tateRoot 3).map_of_injective qbar.val.injective

theorem z3 : z ^ 3 = 1 := prim.pow_eq_one
theorem zne : z ≠ 1 := prim.ne_one (by decide)
theorem z0 : z ≠ 0 := prim.ne_zero (by decide)
theorem zsum : z ^ 2 + z + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr zne)
  linear_combination z3

theorem zi (s : ℂ) (hs : s^3 = 1) : s - I ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h, pow_succ, I_sq] at hs
  simpa using congrArg re hs

theorem zcases {s : ℂ} (h : s^3 = 1) : s = 1 ∨ s = z ∨ s = z^2 := by
  obtain ⟨n, hn, rfl⟩ := prim.eq_pow_of_pow_eq_one h
  interval_cases n <;> simp

def FixMu (g : Aut) : Prop := ∀ (n : ℕ) [NeZero n] (u : ℂ), u ^ n = 1 → g u = u

theorem int_mu {n : ℕ} [NeZero n] (u : ℂ) (h : u^n = 1) : IsIntegral ℚ u :=
  IsIntegral.of_pow (NeZero.pos n) (by rw [h]; exact isIntegral_one)

theorem cyc_apply (g : Aut) {n : ℕ} [NeZero n] (u : ℂ) (h : u ^ n = 1) :
    g u = u ^ (modCyc n (galRes g)).val.val := by
  let v : qbar := ⟨u, mem_algebraicClosure_iff.mpr (int_mu u h).isAlgebraic⟩
  have hv : v ^ n = 1 := Subtype.ext h
  rw [show g u = (galRes g v : ℂ) from (coe_galRes g v).symm, modCyc_spec _ hv]
  rfl

/-- Left division of g ∘ h by h ∘ g. -/
def diff (g h : Aut) := (h * g)⁻¹ * (g * h)

theorem diff_eq (g h : Aut) (x y : ℂ) :
    diff g h x = y ↔ g (h x) = h (g y) := by
  change (h * g).symm (g (h x)) = y ↔ _
  exact (h * g).symm_apply_eq

theorem fix_diff (g h : Aut) : FixMu (diff g h) := by
  intro n hn u hu
  rw [diff_eq, cyc_apply h u hu, map_pow, cyc_apply g u hu, map_pow,
    cyc_apply h u hu, pow_right_comm]

theorem flip : ∃ h : Aut, h z = z ∧ h I = -I := by
  let a : (ZMod 12)ˣ := ⟨7, 7, by decide, by decide⟩
  obtain ⟨σ,hσ⟩ := Arith.Local.modCyc_surjective 12 a
  have hh (x : ℂ) (hx : x^12 = 1) : liftGQ σ x = x ^ 7 := by
    rw [cyc_apply _ _ hx, galRes_liftGQ, hσ]
    rfl
  refine ⟨liftGQ σ, ?_, ?_⟩
  · rw [hh z (by rw [show 12 = 3*4 from rfl, pow_mul, z3, one_pow]),
      show 7 = 3*2+1 from rfl, pow_add, pow_mul, z3]
    ring
  · rw [hh I (by rw [show 12 = 2*6 from rfl, pow_mul, I_sq]; norm_num),
      show 7 = 2*3+1 from rfl, pow_add, pow_mul, I_sq]
    ring

open Polynomial in
theorem cubic_not_rat (s : ℚ) (hs : s^3 = 3*s+4) : False := by
  have hi : IsIntegral ℤ s := by
    refine ⟨X^3 - (C 3 * X + C 4), monic_X_pow_sub ?_, ?_⟩
    · exact lt_of_le_of_lt (degree_add_le _ _)
        (max_lt (by exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num))
          (lt_of_le_of_lt degree_C_le (by norm_num)))
    · simp [hs]
  obtain ⟨m, hm⟩ := (isIntegrallyClosed_iff ℚ).mp (inferInstance : IsIntegrallyClosed ℤ) hi
  change (m : ℚ) = s at hm
  rw [← hm] at hs
  have hm' : m^3 = 3*m+4 := by exact_mod_cast hs
  have hm5 := congrArg (Int.castRingHom (ZMod 5)) hm'
  have hn : ∀ t : ZMod 5, t^3 ≠ 3*t+4 := by decide
  exact hn m (by simpa using hm5)

theorem unique_real (s t : ℂ) (hs : s^3 = 3*s+4) (ht : t^3 = 3*t+4)
    (h : conj s = s) (k : conj t = t) : s = t := by
  rw [← conj_eq_iff_re.mp h] at hs ⊢
  rw [← conj_eq_iff_re.mp k] at ht ⊢
  have e : s.re^3 = 3*s.re+4 := by exact_mod_cast hs
  have f : t.re^3 = 3*t.re+4 := by exact_mod_cast ht
  have big (x : ℝ) (hx : x^3 = 3*x+4) : 2 < x := by
    by_contra! h'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (sq_nonneg (x+1))]
  have ne : s.re^2 + s.re*t.re + t.re^2 - 3 ≠ 0 := by
    nlinarith [big _ e, big _ f, sq_nonneg (s.re + t.re), sq_nonneg (s.re - t.re)]
  apply congrArg ofReal
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ ne
  linear_combination e - f

theorem moves {v : ℂ} (hv : v^3 = z-I) : ∃ b : Aut, FixMu b ∧ b v ≠ v := by
  let x := v * conj v
  have hzc : conj z = z^2 := by
    rw [← Complex.inv_eq_conj (norm_eq_one_of_pow_eq_one z3 (by decide))]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', z3])
  have hx : x^3 = 2 + (z-z^2)*I := by
    dsimp [x]
    rw [mul_pow, ← map_pow, hv, map_sub, hzc, conj_I]
    linear_combination z3 - I_sq
  have hn : x^3 * (4-x^3) = 1 := by
    rw [hx]
    linear_combination -((z-z^2)^2)*I_sq + (z-2)*z3 + zsum
  have hx0 : x ≠ 0 := by intro h; simp [h] at hn
  let s := x+x⁻¹
  have hs : s^3 = 3*s+4 := by
    dsimp [s]
    field_simp
    linear_combination -hn
  have hs' : conj s = s := by simp [s, x, mul_comm]
  have hi : s ∈ qbar := by
    apply mem_algebraicClosure_iff.mpr
    have hi' : IsAlgebraic ℚ x := by
      apply IsAlgebraic.of_pow (n := 3) (by decide)
      rw [hx]
      have iz := (int_mu z z3).isAlgebraic
      have ii' := (int_mu I (n := 4) (by rw [show 4 = 2*2 from rfl, pow_mul,I_sq]; norm_num)).isAlgebraic
      rw [show (2 : ℂ) = 1 + 1 by norm_num]
      exact (isAlgebraic_one.add isAlgebraic_one).add ((iz.sub (iz.pow 2)).mul ii')
    exact hi'.add hi'.inv
  by_contra! bad
  have hfix : (⟨s,hi⟩ : qbar) ∈ Set.range (algebraMap ℚ qbar) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    let a := liftGQ σ
    let c : Aut := conjAe.restrictScalars ℚ
    have e : conj (a v) = a (conj v) := (diff_eq c a v v).mp (bad _ (fix_diff c a))
    have hs'' : conj (a s) = a s := by
      have k : a x = a v * conj (a v) := by rw [e, ← map_mul]
      simp [s, k, mul_comm]
    apply Subtype.ext
    rw [← liftGQ_apply]
    exact unique_real _ _ (by simpa only [map_pow,map_add,map_mul,map_ofNat] using congrArg a hs) hs hs'' hs'
  obtain ⟨r,hr⟩ := hfix
  have e : (r : ℂ) = s := by simpa using congrArg (fun y : qbar => (y : ℂ)) hr
  rw [← e] at hs
  exact cubic_not_rat r (by exact_mod_cast hs)

theorem fixI {g : Aut} (hg : FixMu g) : g I = I :=
  hg 4 _ (by rw [show 4 = 2*2 from rfl,pow_mul,I_sq]; norm_num)

theorem cube_ne {v s : ℂ} (hs : s^3 = 1) (hv : v^3 = s-I) : v ≠ 0 := by
  intro h
  apply zi s hs
  rw [← hv, h]
  norm_num

theorem cube_fixed {h : Aut} (hh : h z = z) {u : ℂ} (hu : u^3 = 1) : h u = u := by
  rcases zcases hu with h' | h' | h' <;> simp [h', hh]

theorem ratio {b : Aut} (hb : FixMu b) {v s : ℂ} (hs : s^3 = 1) (hv : v^3 = s-I) :
    (b v / v)^3 = 1 := by
  rw [div_pow, ← map_pow, hv, map_sub, hb 3 s hs, fixI hb, div_self (zi s hs)]

theorem moves_one {b h : Aut} (hb : FixMu b) (hz : h z = z) (hi : h I = -I)
    {v : ℂ} (hv : v^3 = z-I) :
    diff b h v = (b v / v)*v := by
  let r := b v / v
  have hr := ratio hb z3 hv
  have h0 := cube_ne z3 hv
  have hv' : b v = r*v := (div_mul_cancel₀ _ h0).symm
  have hμ : b (h v * v) = h v * v := by
    apply hb 18
    rw [show 18 = 3*6 from rfl, pow_mul, mul_pow, ← map_pow, hv, map_sub, hz, hi]
    rw [show (z - -I)*(z-I) = -z by linear_combination zsum - I_sq]
    rw [show 6 = 3*2 from rfl, pow_mul, (by decide : Odd 3).neg_pow, z3]
    norm_num
  rw [map_mul, hv'] at hμ
  change r^3 = 1 at hr
  change diff b h v = r * v
  rw [diff_eq, map_mul b, hb 3 r hr, hv', map_mul h, map_mul h, cube_fixed hz hr]
  apply mul_right_cancel₀ (mul_ne_zero (show r ≠ 0 by intro h'; simp [h'] at hr) h0)
  rw [hμ]
  linear_combination -(h v * v)*hr

theorem fixes_zero {b h : Aut} (hb : FixMu b) (hz : h z = z) (hi : h I = -I)
    {v : ℂ} (hv : v^3 = 1-I) : diff b h v = v := by
  have h0 := cube_ne (by norm_num : (1:ℂ)^3=1) hv
  have hμ : b (h v / v) = h v / v := by
    apply hb 12
    rw [show 12 = 3*4 from rfl, pow_mul, div_pow, ← map_pow, hv, map_sub, map_one, hi,
      show (1 - -I)/(1-I) = I by
        rw [div_eq_iff (zi 1 (by norm_num))]
        linear_combination I_sq]
    rw [show 4 = 2*2 from rfl, pow_mul, I_sq]
    norm_num
  rw [map_div₀, div_eq_div_iff ((map_ne_zero b).mpr h0) h0] at hμ
  have hr := cube_fixed hz (ratio hb (by norm_num : (1:ℂ)^3=1) hv)
  rw [map_div₀, div_eq_div_iff ((map_ne_zero h).mpr h0) h0] at hr
  rw [diff_eq]
  exact mul_right_cancel₀ h0 (hμ.trans ((mul_comm _ _).trans hr.symm))

theorem oriented : ∃ g : Aut, FixMu g ∧ (∀ u : ℂ, u^3 = 1-I → g u = u) ∧
    ∃ v : ℂ, v^3 = z-I ∧ g v = z*v := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (z-I) (by decide : 0 < 3)
  obtain ⟨b,hb,hne⟩ := moves hv
  obtain ⟨h,hz,hi⟩ := flip
  have hm := moves_one hb hz hi hv
  let g := diff b h
  have hg : FixMu g := fix_diff b h
  have h0 (u : ℂ) (hu : u^3 = 1-I) : g u = u := fixes_zero hb hz hi hu
  rcases zcases (ratio hb z3 hv) with e | e | e
  · exact (hne ((div_eq_one_iff_eq (cube_ne z3 hv)).mp e)).elim
  · exact ⟨g,hg,h0,v,hv,by rw [← e]; exact hm⟩
  · refine ⟨g*g, ?_, fun u hu => ?_, v, hv, ?_⟩
    · intro n hn u hu
      change g (g u) = u
      rw [hg n u hu, hg n u hu]
    · change g (g u) = u
      rw [h0 u hu, h0 u hu]
    · have hm' : g v = z^2 * v := by rw [← e]; exact hm
      change g (g v) = z*v
      rw [hm', map_mul, map_pow, hg 3 z z3, hm']
      linear_combination (z*v)*z3

/-- The action at all nine points. No choice of cube roots occurs in the result. -/
def FibreAction (g : Aut) := ∀ s v : ℂ, s^3 = 1 → v^3 = s-I → g v = s*v

theorem on_fibre : ∃ g : Aut, FixMu g ∧ FibreAction g := by
  obtain ⟨g,hg,h0,v,hv,hm⟩ := oriented
  refine ⟨g,hg,?_⟩
  intro s u hs hu
  have vn := cube_ne z3 hv
  rcases zcases hs with rfl | rfl | e
  · rw [h0 _ hu, one_mul]
  · have h : g (u/v) = u/v := hg 3 _ (by
      rw [div_pow, hu, hv, div_self (zi z z3)])
    rw [map_div₀, hm, div_eq_div_iff (mul_ne_zero z0 vn) vn] at h
    apply mul_right_cancel₀ vn
    rw [h]
    ring
  · subst s
    have h : g (u*v) = u*v := by
      apply hg 12
      rw [show 12 = 3*4 from rfl, pow_mul, mul_pow, hu, hv,
        show (z^2-I)*(z-I) = I by linear_combination z3 - I*zsum + I_sq,
        show 4 = 2*2 from rfl,pow_mul,I_sq]
      norm_num
    rw [map_mul,hm] at h
    apply mul_right_cancel₀ (mul_ne_zero z0 vn)
    rw [h]
    linear_combination -(u*v)*z3

theorem restrict (g : Aut) (hg : FixMu g) : galRes g ∈ GK K := by
  apply (galRes_mem_GK K).mpr
  intro x hx
  refine IntermediateField.adjoin_induction ℚ (s := {I}) (p := fun y _ => g y = y)
    ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy,fixI hg]
  · exact g.commutes
  · intro a b _ _ ha hb
    rw [map_add,ha,hb]
  · intro a _ ha
    rw [map_inv₀,ha]
  · intro a b _ _ ha hb
    rw [map_mul,ha,hb]

theorem same_algebraic (g : Aut) (x : ℂ) (hx : IsIntegral ℚ x) :
    liftGQ (galRes g) x = g x := by
  let y : qbar := ⟨x, mem_algebraicClosure_iff.mpr hx.isAlgebraic⟩
  exact (liftGQ_apply (galRes g) y).trans (coe_galRes g y)

/-- A single absolute Galois element, in the subgroup required by DQual. -/
theorem exists_element : ∃ g : GK K, FixMu (liftGQ g) ∧ FibreAction (liftGQ g) := by
  obtain ⟨g,hg,hf⟩ := on_fibre
  refine ⟨⟨galRes g, restrict g hg⟩, ?_, ?_⟩
  · intro n hn u hu
    exact (same_algebraic g u (int_mu _ hu)).trans (hg n u hu)
  · intro s v hs hv
    apply (same_algebraic g v ?_).trans (hf s v hs hv)
    apply IsIntegral.of_pow (n := 3) (by decide)
    rw [hv]
    exact (int_mu s hs).sub (int_mu I (n := 4)
      (by rw [show 4 = 2*2 from rfl,pow_mul,I_sq]; norm_num))

end Kummer
end Cyclotomic15

#print axioms Cyclotomic15.Kummer.exists_element
