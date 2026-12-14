import OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise
import OAI.NumberTheory.Transcendence.Shared.DenseNF
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
import OAI.NumberTheory.Transcendence.Curves.Integrals.Systems
import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual
import Mathlib.Algebra.BigOperators.Fin

/-! A polynomial orbit with a fixed transcendental coordinate and a moving second coordinate. -/

noncomputable section
namespace Cyclotomic15
open Polynomial

variable {k : Type} [Field k] [Algebra k ℂ] {J : Type}

/-- Evaluation after substituting two matrix polynomials into a bivariate equation. -/
theorem specialize (x y : MvPolynomial J k) (v : J → ℂ) (f : Polynomial (Polynomial k)) :
    MvPolynomial.aeval v (f.eval₂ (aeval x).toRingHom y) =
      (f.map (aeval (MvPolynomial.aeval v x)).toRingHom).eval (MvPolynomial.aeval v y) := by
  let h : MvPolynomial J k →ₐ[k] ℂ := MvPolynomial.aeval v
  change h.toRingHom (f.eval₂ (aeval x).toRingHom y) =
    (f.map (aeval (h x)).toRingHom).eval (h y)
  rw [hom_eval₂, eval_map, aeval_algHom]
  rfl

/-- No rank or density assertion is used here. One cyclic orbit suffices. -/
theorem noRelation (x y : MvPolynomial J k) (v : J → ℂ) (w : ℕ → J → ℂ)
    (move : ∀ f : MvPolynomial J k, MvPolynomial.aeval v f = 0 →
      ∀ n, MvPolynomial.aeval (w n) f = 0)
    (tr : Transcendental k (MvPolynomial.aeval v x))
    (fixed : ∀ n, MvPolynomial.aeval (w n) x = MvPolynomial.aeval v x)
    (p : Polynomial ℂ)
    (orbit : ∀ n, MvPolynomial.aeval (w n) y = p.eval (n : ℂ))
    (different : p.eval 1 ≠ p.eval 0)
    (f : Polynomial (Polynomial k))
    (eqn : (f.map (aeval (MvPolynomial.aeval v x)).toRingHom).eval
      (MvPolynomial.aeval v y) = 0) : f = 0 := by
  rw [← specialize] at eqn
  have van := move _ eqn
  let h : Polynomial k →+* ℂ := (aeval (MvPolynomial.aeval v x)).toRingHom
  have zero : (f.map h).comp p = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective
      (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨n, rfl⟩
    have hn := van n
    rw [specialize, fixed n, orbit n] at hn
    change ((f.map h).comp p).eval (n : ℂ) = 0
    rw [eval_comp]
    exact hn
  rcases comp_eq_zero_iff.mp zero with hz | ⟨_, hc⟩
  · have hi : Function.Injective h := transcendental_iff_injective.mp tr
    apply Polynomial.map_injective h hi
    rw [hz, Polynomial.map_zero]
  · exact (different (by rw [hc, eval_C, eval_C])).elim

end Cyclotomic15

noncomputable section
namespace Cyclotomic15

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open IntermediateField Matrix

def K : IntermediateField ℚ ℂ := ℚ⟮Complex.I⟯

instance kNumberField : NumberField K := by
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isIntegral_one.neg)
  exact NumberField.of_module_finite ℚ K

def ii : K := ⟨Complex.I, mem_adjoin_simple_self _ _⟩

theorem ii_ne : ii ≠ 0 := by
  intro h
  exact Complex.I_ne_zero (congrArg (fun a : K => (a : ℂ)) h)

def poles : Bool ↪ K where
  toFun j := if j then -ii else 0
  inj' := by
    intro a b
    cases a <;> cases b <;> simp [ii_ne]

def base : Sol (RingHom.id K) (poleLine poles).R :=
  polePt poles (RingHom.id K) 1 (by
    intro j
    rw [isUnit_iff_ne_zero, sub_ne_zero, RingHom.id_apply]
    cases j
    · exact one_ne_zero
    · change (1 : K) ≠ -ii
      intro h
      have hx : (1 : ℂ) = -Complex.I := congrArg (fun a : K => (a : ℂ)) h
      simpa using congrArg Complex.re hx)

abbrev W := Word Bool 3
theorem dimension : Fintype.card W = 15 := by
  rw [Word.card, Fintype.card_bool]
  simp [Fin.sum_univ_succ]

abbrev Basis15 := PathBasis (Sol (algebraMap K ℂ) (poleLine poles).R) Bool

local instance : Curves.Perfect := Curves.Perfect.assembled
local instance : CurveTopo := CurveTopo.assembled
local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled
local instance : CoverReady False := CoverReadyQual.assembled

variable (b : Basis15)

def frame : PathFrame K (poleLine poles).R Bool :=
  ⟨base, base, b, poleDlog poles, poleDlog_basis poles (algebraMap K ℂ)⟩

abbrev V := (frame b).vertex 3
def three : Nat.Primes := ⟨3, by decide⟩

def original (ij : W × W) : ℂ := (V b).P.val ij.1 ij.2
def moved (e : ℤ_[three.val] →+* ℂ) (g : GK K) (ij : W × W) : ℂ :=
  ((V b).P * GeneralLinearGroup.map (e.comp (ZHat.proj three)) ((V b).gal g)).val ij.1 ij.2

theorem holonomy_check (p : πpath (frame b).xc (frame b).yc) :
    (V b).P.val *ᵥ (b.betti ℂ 3 p).coeff =
    (regularHolonomy (poleDlog poles) (.fin 3) p).coeff :=
  b.compGL_betti (frame b).basis 3 p

theorem action_check (g : GK K) (p : ProPath (frame b).xc (frame b).yc) :
    (GeneralLinearGroup.map (ZHat.proj three) ((V b).gal g)).val *ᵥ
      (b.proBetti ℤ_[three.val] 3 p).coeff =
    (b.proBetti ℤ_[three.val] 3 (ProPath.galK base base g p)).coeff :=
  b.map_gal_proBetti 3 base base (ZHat.continuous_proj three) g p

theorem cover_check (g : GK K) (p : ProPath (frame b).xc (frame b).yc) :
    ProPath.GalRel (liftGQ g) p (ProPath.galK base base g p) :=
  ProPath.galK_rel base base g p (galRes_liftGQ _)

/-- The index type really admits the required free path basis. -/
theorem hasBasis : Nonempty Basis15 := by
  obtain ⟨b₀, _⟩ := poleLine_normal poles (algebraMap K ℂ)
  exact ⟨b₀⟩

/-- Includes the nested integral comparison for all piecewise smooth representatives. -/
theorem ordinary_integrals : IteratedComparison :=
  @IteratedComparison.assemblyStep CurveCoord.assembled

/-- Fixed-prime relation transport, without a readiness, density or DQual hypothesis. -/
theorem transport (e : ℤ_[three.val] →+* ℂ) (g : GK K)
    (f : MvPolynomial (W × W) K) (hf : MvPolynomial.aeval (original b) f = 0) :
    MvPolynomial.aeval (moved b e g) f = 0 := by
  have dense : Dense (K : Set ℂ) := dense_of_I_mem (mem_adjoin_simple_self _ _)
  have hr : (V b).Ready False :=
    CoverReady.ready dense (Cover.unit (poleLine poles)) (frame b) 3
  exact LoopD.DQual.assembled (V b) hr ((frame b).continuous_gal 3) f hf three e g

/-- The only remaining hypotheses describe the two particular readings on one orbit.
The analytic and Kummer arguments instantiating them are on paper. -/
theorem orbitCriterion (e : ℤ_[three.val] →+* ℂ) (g : GK K)
    (x y : MvPolynomial (W × W) K)
    (tr : Transcendental K (MvPolynomial.aeval (original b) x))
    (fixed : ∀ n : ℕ, MvPolynomial.aeval (moved b e (g ^ n)) x =
      MvPolynomial.aeval (original b) x)
    (p : Polynomial ℂ)
    (orbit : ∀ n : ℕ, MvPolynomial.aeval (moved b e (g ^ n)) y = p.eval (n : ℂ))
    (different : p.eval 1 ≠ p.eval 0)
    (f : Polynomial (Polynomial K))
    (eqn : (f.map (Polynomial.aeval (MvPolynomial.aeval (original b) x)).toRingHom).eval
      (MvPolynomial.aeval (original b) y) = 0) : f = 0 :=
  noRelation x y (original b) (fun n : ℕ => moved b e (g ^ n))
    (fun F hF n => transport b e (g ^ n) F hF) tr fixed p orbit different f eqn

end Cyclotomic15

#print axioms OAI.NumberTheory.Transcendence.LoopD.DQual.assembled
#print axioms OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled
#print axioms OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled
#print axioms Cyclotomic15.dimension
#print axioms Cyclotomic15.hasBasis
#print axioms Cyclotomic15.ordinary_integrals
#print axioms Cyclotomic15.holonomy_check
#print axioms Cyclotomic15.action_check
#print axioms Cyclotomic15.cover_check
#print axioms Cyclotomic15.transport
#print axioms Cyclotomic15.orbitCriterion
#check Cyclotomic15.transport
#check Cyclotomic15.orbitCriterion
