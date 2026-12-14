import Poly15

/-! Joint algebraic independence of π and Catalan's constant. -/
noncomputable section
namespace Cyclotomic15
open OAI.NumberTheory.Transcendence
open Polynomial

namespace Nine

abbrev Sπ := Algebra.adjoin K {(Real.pi:ℂ)}

theorem y_transcendental : Transcendental Sπ yValue := by
  rintro ⟨p,hp,he⟩
  let e := Polynomial.algEquivOfTranscendental K (Real.pi:ℂ) pi_K
  obtain ⟨f,rfl⟩ := Polynomial.map_surjective e.toRingEquiv.toRingHom e.surjective p
  have ec : (algebraMap Sπ ℂ).comp e.toRingEquiv.toRingHom =
      (aeval (Real.pi:ℂ) : Polynomial K →ₐ[K] ℂ).toRingHom := by
    ext
    · simp [e]
    · simp [e]
  have eq : (f.map (aeval (Real.pi:ℂ)).toRingHom).eval yValue = 0 := by
    rw [← ec, ← Polynomial.map_map, Polynomial.eval_map]
    exact he
  have hz := no_poly f eq
  exact hp (by rw [hz,Polynomial.map_zero])

theorem catalan_over_pi : Transcendental Sπ (catalan:ℂ) := by
  intro h
  have hk (z : K) : j z ∈ Sπ := Sπ.algebraMap_mem z
  have hi : Complex.I ∈ Sπ := hk ii
  have ht : tatePeriod ∈ Sπ := by
    rw [tatePeriod]
    exact Sπ.mul_mem (Sπ.mul_mem (by norm_num) (Algebra.self_mem_adjoin_singleton _ _)) hi
  have hc : tatePeriod^2 / 192 ∈ Sπ := by
    have h' : (192:ℂ)⁻¹ ∈ Sπ := by
      have e := hk (192⁻¹)
      rw [map_inv₀,map_ofNat] at e
      exact e
    rw [div_eq_mul_inv]
    exact Sπ.mul_mem (Sπ.pow_mem ht _) h'
  have hmem (z : ℂ) (hz : z ∈ Sπ) : IsAlgebraic Sπ z :=
    isAlgebraic_algebraMap (R := Sπ) (A := ℂ) ⟨z,hz⟩
  exact y_transcendental ((hmem _ ht).mul ((hmem _ hc).add ((hmem _ hi).mul h)))

theorem pair_K : AlgebraicIndependent K ![(Real.pi:ℂ),(catalan:ℂ)] := by
  have hx := algebraicIndependent_iff_transcendental.mpr pi_K
  have st : Set.range ![(Real.pi:ℂ)] = {(Real.pi:ℂ)} := by
    ext z
    simp
  have hy := (hx.option_iff_transcendental (catalan:ℂ)).mpr (by rw [st]; exact catalan_over_pi)
  let f : Fin 2 → Option (Fin 1) := ![some 0,none]
  have eq : (fun o : Option (Fin 1) => o.elim (catalan:ℂ) ![(Real.pi:ℂ)]) ∘ f =
      ![(Real.pi:ℂ),(catalan:ℂ)] := by
    funext i; fin_cases i <;> rfl
  rw [← eq]
  exact hy.comp f (by intro i j; fin_cases i <;> fin_cases j <;> simp [f])

end Nine

/-- π and the usual real Catalan series, independent even over the algebraic numbers. -/
theorem pi_catalan : AlgebraicIndependent qbar ![(Real.pi:ℂ),(catalan:ℂ)] := by
  have h := Nine.pair_K.restrictScalars (algebraMap ℚ K).injective
  exact h.extendScalars qbar

theorem catalan_transcendental : Transcendental ℚ (catalan:ℂ) :=
  (pi_catalan.transcendental 1).of_tower_top ℚ

theorem pi_catalan_series :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), Complex.ofReal (∑' n : ℕ, (-1 : ℝ)^n / (2*n+1:ℝ)^2)] :=
  pi_catalan

/-- The same result with real target and rational base field. -/
theorem pi_catalan_real :
    AlgebraicIndependent ℚ ![Real.pi, (∑' n : ℕ, (-1 : ℝ)^n / (2*n+1:ℝ)^2)] := by
  have h := pi_catalan.restrictScalars (algebraMap ℚ qbar).injective
  apply AlgebraicIndependent.of_comp Complex.ofRealHom.toRatAlgHom
  have e : ⇑Complex.ofRealHom.toRatAlgHom ∘ ![Real.pi,catalan] =
      ![(Real.pi:ℂ),(catalan:ℂ)] := by
    funext i; fin_cases i <;> rfl
  change AlgebraicIndependent ℚ (⇑Complex.ofRealHom.toRatAlgHom ∘ ![Real.pi,catalan])
  rw [e]
  exact h

theorem catalan_real_transcendental :
    Transcendental ℚ (∑' n : ℕ, (-1 : ℝ)^n / (2*n+1:ℝ)^2) :=
  pi_catalan_real.transcendental 1

end Cyclotomic15

#print axioms Cyclotomic15.pi_catalan
#print axioms Cyclotomic15.catalan_transcendental
#print axioms Cyclotomic15.pi_catalan_series
#check Cyclotomic15.pi_catalan_series
#print axioms Cyclotomic15.pi_catalan_real
#print axioms Cyclotomic15.catalan_real_transcendental
#check Cyclotomic15.pi_catalan_real
#check Cyclotomic15.catalan_real_transcendental
