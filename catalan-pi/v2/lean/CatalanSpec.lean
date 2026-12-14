import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Independent targets. Only Mathlib is imported. The proofs do not import
this module. The replay driver compares each type with the corresponding body. -/

namespace CatalanSpec

def realPair : Prop :=
  AlgebraicIndependent ℚ ![Real.pi, (∑' n : ℕ, (-1 : ℝ)^n / (2*n+1:ℝ)^2)]

def complexPair : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ)
    ![(Real.pi : ℂ), Complex.ofReal (∑' n : ℕ, (-1 : ℝ)^n / (2*n+1:ℝ)^2)]

def realTranscendence : Prop :=
  Transcendental ℚ (∑' n : ℕ, (-1 : ℝ)^n / (2*n+1:ℝ)^2)

end CatalanSpec
