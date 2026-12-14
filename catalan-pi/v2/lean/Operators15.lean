import Readout15
import Gauge15
import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
/-! The comparison operator and the fixed-prime Galois operator on the very same
15-dimensional algebra. All maps below use the left action on columns. -/
noncomputable section
namespace Cyclotomic15.Nine
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
open Series Matrix

local instance : CurveTopo := CurveTopo.assembled
local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled
local instance : Curves.Perfect := Curves.Perfect.assembled

attribute [local instance] analyticCurve

abbrev C3 := TWords ℂ Bool 3
abbrev Op := C3 →ₗ[ℂ] C3
abbrev E := Arith.Local.stdEmbInt three.val
abbrev bet (b : Basis15) (p : PathLoop) : C3 := b.betti ℂ 3 p
abbrev pro (b : Basis15) (p : Loop) : C3 := Series.map E (b.proBetti O 3 p)
abbrev tau (g : GK K) := ProPath.galK base base g
abbrev M (b : Basis15) (g : GK K) : Matrix W W ℂ :=
  (GeneralLinearGroup.map (E.comp (ZHat.proj three)) ((V b).gal g)).val
def G (b : Basis15) (g : GK K) : Op := Series.toMatrix.symm (M b g)
def H (b : Basis15) : Op := Series.toMatrix.symm (V b).P.val

variable (b : Basis15)

theorem pro_of (p : PathLoop) : pro b (.of p) = bet b p := by
  rw [pro,b.proBetti_of,bet]
  have h : E.comp (Int.castRingHom O) = Int.castRingHom ℂ := Subsingleton.elim _ _
  rw [← b.map_betti (Int.castRingHom O),← b.map_betti (Int.castRingHom ℂ)]
  apply Series.ext
  intro l _
  rw [Series.map_apply,Series.map_apply,Series.map_apply]
  exact DFunLike.congr_fun h _

theorem pro_trans (p q : Loop) : pro b (p.trans q) = pro b q * pro b p := by
  rw [pro,b.proBetti_trans,map_mul]
theorem pro_nil (p : Loop) : pro b p [] = 1 := by
  rw [pro,Series.map_apply,← aug_apply,b.aug_proBetti,map_one]

theorem G_pro (g : GK K) (p : Loop) : G b g (pro b p) = pro b (tau g p) := by
  apply Series.coeff_injective
  rw [← Series.toMatrix_mulVec,G,LinearEquiv.apply_symm_apply]
  have h (q : Loop) : (pro b q).coeff = E ∘ (b.proBetti O 3 q).coeff := by
    funext i
    simp [pro]
  rw [h,h]
  funext i
  exact (E.map_mulVec _ (b.proBetti O 3 p).coeff i).symm.trans
    (congrArg E (congrFun (action_check b g p) i))

theorem H_bet (p : PathLoop) : H b (bet b p) = regularHolonomy (poleDlog poles) (.fin 3) p := by
  apply Series.coeff_injective
  rw [← Series.toMatrix_mulVec,H,LinearEquiv.apply_symm_apply]
  exact holonomy_check b p

theorem H_word (p : PathLoop) (l : List Bool) (hl : l.length ≤ 3) :
    H b (bet b p) l = hol p l := by
  rw [H_bet,hol,regularHolonomy_apply (b := .fin 3) (l := l) _ _ hl,
    regularHolonomy_apply (b := .top) (l := l) _ _ trivial]

theorem G_bet (g : GK K) (p : PathLoop) : G b g (bet b p) = pro b (tau g (.of p)) := by
  rw [← pro_of,G_pro]

/-- Extension from ordinary loop columns; no choice of meridians is involved. -/
structure Standard (L : Op) (s : ℂ) : Prop where
  mul : ∀ f g, L (f*g) = L f * L g
  one : L 1 = 1
  nil : ∀ f, L f [] = f []
  lin : ∀ f i, L f [i] = s*f [i]

theorem standard (L : Op) (s : ℂ)
    (h : ∀ p q : PathLoop, L (bet b (p.trans q)) = L (bet b q) * L (bet b p))
    (h0 : L (bet b (.refl x)) = 1) (hn : ∀ p, L (bet b p) [] = 1)
    (hl : ∀ p i, L (bet b p) [i] = s*bet b p [i]) : Standard L s := by
  constructor
  · intro f g
    induction f using b.betti_induction x x with
    | add _ _ i k => rw [add_mul,map_add,i,k,map_add,add_mul]
    | smul _ _ i => rw [smul_mul_assoc,map_smul,i,map_smul,smul_mul_assoc]
    | path q =>
      induction g using b.betti_induction x x with
      | add _ _ i k => rw [mul_add,map_add,i,k,map_add,mul_add]
      | smul _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]
      | path p => rw [← b.betti_trans]; exact h p q
  · simpa only [bet,b.betti_refl] using h0
  · intro f
    induction f using b.betti_induction x x with
    | add _ _ i k => rw [map_add,Series.add_apply,Series.add_apply,i,k]
    | smul _ _ i => rw [map_smul,Series.smul_apply,Series.smul_apply,i]
    | path p => rw [b.betti_nil]; exact hn p
  · intro f i
    induction f using b.betti_induction x x with
    | add _ _ u k => rw [map_add,Series.add_apply,Series.add_apply,u,k,mul_add]
    | smul _ _ u => rw [map_smul,Series.smul_apply,Series.smul_apply,u,smul_eq_mul,smul_eq_mul]; ring
    | path p => exact hl p i

theorem H_standard (hb : Aligned b) : Standard (H b) tatePeriod := by
  apply standard b
  · intro p q
    rw [H_bet,H_bet,H_bet]
    exact holonomy_trans ..
  · rw [H_bet]; exact holonomy_refl ..
  · intro p
    rw [H_bet]; exact holonomy_nil ..
  · intro p i
    rw [H_word _ _ _ (by simp),hol,regularHolonomy_apply (b := .top) (l := [i]) _ _ trivial]
    change regularWord p [poleDlog poles i] = _
    rw [wind b hb,bet,← b.map_betti (Int.castRingHom ℂ),Series.map_apply]
    rfl

theorem G_standard (hb : Aligned b) (g : GK K) (hg : Kummer.FixMu (liftGQ g)) :
    Standard (G b g) 1 := by
  apply standard b
  · intro p q
    rw [G_bet,G_bet,G_bet,ProPath.of_trans,tau,ProPath.galK_trans,pro_trans]
  · rw [G_bet,ProPath.of_refl]
    have e : tau g (.refl x) = .refl x := by
      have h := ProPath.galK_trans base base base g (.refl x) (.refl x)
      simp only [ProPath.refl_trans] at h
      exact (ProPath.trans_left_cancel_iff _ _ _).mp ((ProPath.trans_refl _).trans h) |>.symm
    rw [e,pro,b.proBetti_refl,map_one]
  · intro p; rw [G_bet,pro_nil]
  · intro p i
    rw [G_bet,one_mul,← pro_of,pro,pro,Series.map_apply,Series.map_apply,
      fixed_letter b hb hg (ProPath.galK_rel base base g _ (galRes_liftGQ _))]

theorem G_pow (g : GK K) (n : ℕ) (f : C3) :
    G b (g^(n+1)) f = G b g (G b (g^n) f) := by
  apply Series.coeff_injective
  rw [← Series.toMatrix_mulVec,← Series.toMatrix_mulVec,← Series.toMatrix_mulVec,G,G,G,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rw [pow_succ',M,map_mul,map_mul,Units.val_mul,← mulVec_mulVec]

theorem G_id (g : GK K) (f : C3) : G b (g^0) f = f := by
  apply Series.coeff_injective
  rw [← Series.toMatrix_mulVec,G,LinearEquiv.apply_symm_apply,M,pow_zero,map_one,map_one,
    Units.val_one,one_mulVec]

end Cyclotomic15.Nine

#print axioms Cyclotomic15.Nine.H_standard
#print axioms Cyclotomic15.Nine.G_standard
#print axioms Cyclotomic15.Nine.G_pow
