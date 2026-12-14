import Cover15
import OAI.NumberTheory.Transcendence.Curves.GM.Cover

/-! All first coefficients are fixed. We compute winding along the actual
basis, which need only be normalized in degree one. -/
noncomputable section
namespace Cyclotomic15.Nine
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
open Complex Series

local instance : CurveTopo := CurveTopo.assembled
local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled

attribute [local instance] analyticCurve

abbrev PathLoop := πpath x x

theorem loop_ind (b : Basis15) (P : PathLoop → Prop)
    (h0 : P (.refl x)) (step : ∀ p i, P p ↔ P (p.trans (b.gen x i))) (q : PathLoop) : P q := by
  have h (w : FreeGroup Bool) : ∀ p r : PathLoop, b.equiv r = w * b.equiv p → (P p ↔ P r) := by
    induction w using FreeGroup.induction_on with
    | one =>
      intro p r he
      rw [one_mul] at he
      rw [b.equiv.injective he]
    | of i =>
      intro p r he
      have e : r = p.trans (b.gen x i) := b.equiv.injective (by rw [he]; simp)
      rw [e]
      exact step p i
    | inv_of i ih =>
      intro p r he
      exact (ih r p (by rw [he, mul_inv_cancel_left])).symm
    | mul w z hw hz =>
      intro p r he
      let m : PathLoop := b.equiv.symm (z*b.equiv p)
      have hm : b.equiv m = z * b.equiv p := b.equiv.apply_symm_apply _
      exact (hz p m hm).trans (hw m r (by rw [hm,he,mul_assoc]))
  exact (h (b.equiv q) (.refl x) q (by simp)).mp h0

def Aligned (b : Basis15) : Prop := ∀ i l, regularWord (b.gen x l) [poleDlog poles i] =
    if i = l then tatePeriod else 0

theorem aligned_basis : ∃ b, Aligned b := by
  obtain ⟨b,h⟩ := poleLine_normal poles j
  exact ⟨b,h x⟩

theorem wind (b : Basis15) (hb : Aligned b) (i : Bool) (p : PathLoop) :
    regularWord p [poleDlog poles i] = tatePeriod * (b.betti ℤ 3 p [i] : ℂ) := by
  refine loop_ind b (fun q => regularWord q [poleDlog poles i] =
    tatePeriod * (b.betti ℤ 3 q [i] : ℂ)) ?_ ?_ p
  · simp [regularWord]
  intro r l
  have e : regularWord (r.trans (b.gen x l)) [poleDlog poles i] =
      regularWord r [poleDlog poles i] + regularWord (b.gen x l) [poleDlog poles i] :=
    single_trans _ _ _
  rw [e,hb,b.betti_trans,b.betti_gen,add_mul,one_mul,Series.add_apply,
    X_mul_apply_cons _ _ _ (by change 1 ≤ 3; decide),b.betti_nil,Int.cast_add,mul_add]
  by_cases hi : i = l
  · simp [hi]
  · simp [hi,Ne.symm hi]

def unitAt (i : Bool) : R := poleUnit poles i

theorem unit_false : unitAt false = t := by
  rw [unitAt,poleUnit_val,show poles false = 0 by rfl,map_zero,sub_zero]
theorem unit_true : unitAt true = t + iR := by
  rw [unitAt,poleUnit_val,show poles true = -ii by rfl,map_neg,sub_neg_eq_add]

theorem unit_ne (y : Sol j R) (i : Bool) : y (unitAt i) ≠ 0 :=
  ((poleUnit poles i).isUnit.map y).ne_zero

theorem root_wind (b : Basis15) (hb : Aligned b) (i : Bool) (γ : Path x x)
    (n : ℕ) [NeZero n] (f : J → ℂ) (hc : Continuous f)
    (hf : ∀ r, f r ^ n = γ r (unitAt i)) :
    f 1 = f 0 * (tateChar n (b.betti (ZMod n) 3 (.mk γ) [i]) : ℂ) := by
  have h (r) : f r ≠ 0 := by
    intro e
    exact unit_ne (γ r) i ((hf r).symm.trans (by rw [e,zero_pow (NeZero.ne n)]))
  obtain ⟨g,hg,-⟩ := isCoveringMap_exp.exists_path_lifts
    ⟨_,hc.subtype_mk h⟩ (log (f 0)) (Subtype.ext (exp_log (h 0)).symm)
  have e (r) : exp (g r) = f r := congrArg Subtype.val (congrFun hg r)
  have L := single_pole_log _ i (γ.map (poleEquiv poles j).continuous)
    (fun r => n * g r) (by fun_prop) (by
      intro r
      rw [exp_sub,exp_nat_mul,exp_nat_mul,e,e,hf,hf]
      simp only [unitAt,poleUnit_val,map_sub,Sol.commutes]
      rfl)
  have w : regularWord (.mk γ) [poleDlog poles i] = n*g 1 - n*g 0 := by
    have hreg (p : PathLoop) : regularWord p [poleDlog poles i] =
        iteratedIntegral (p.map (poleEquiv poles j)) [poleForm (poleMap poles j) i] := by
      rw [iteratedIntegral_map _ _ (hol_poleEquiv poles j)]
      simp only [regularWord,List.map_cons,List.map_nil,oneForm_poleDlog]
      rfl
    rw [hreg]
    exact L
  rw [← b.map_betti (Int.castRingHom (ZMod n)), Series.map_apply,Int.coe_castRingHom,
    coe_tateChar_intCast,← show tatePeriod = 2 * (Real.pi : ℂ) * I by rfl,
    ← wind b hb i, w,← mul_sub,mul_div_cancel_left₀ _ (NeZero.ne _),exp_sub,e,e,
    mul_div_cancel₀ _ (h _)]

def root (i : Bool) (n : ℕ) [NeZero n] : EtRoot R :=
  ⟨n,NeZero.ne _,unitAt i,(poleUnit poles i).isUnit,by
    rw [← map_natCast (algebraMap K R)]
    exact (NeZero.ne (n : K)).isUnit.map _⟩
abbrev cyclic (i : Bool) (n : ℕ) [NeZero n] : FinEt K R where
  carrier := (root i n).Alg

theorem transport_root (b : Basis15) (hb : Aligned b) (i : Bool)
    (n : ℕ) [NeZero n] (p : Loop) (u : (cyclic i n).Fiber x) :
    (cyclic i n).tr p u (root i n).root =
      u (root i n).root * (tateChar n (b.proBetti (ZMod n) 3 p [i]) : ℂ) := by
  induction p using ProPath.induction with
  | closed =>
    refine isClosed_eq ((((cyclic i n).lc x x u).comp (fun y => y (root i n).root)).continuous)
      (continuous_const.mul ?_)
    exact (continuous_of_discreteTopology (f := fun a => (tateChar n a : ℂ))).comp (by fun_prop)
  | of q =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk γ =>
      obtain ⟨w,hw⟩ := lifted (cyclic i n) γ u
      have H := root_wind b hb i γ n (fun r => w r (root i n).root)
        ((Sol.continuous_apply _).comp w.continuous) (fun r => by
          rw [← map_pow,show (root i n).root ^ n = algebraMap R (cyclic i n) (unitAt i)
            from (root i n).root_pow]
          exact DFunLike.congr_fun (hw r) _)
      rw [w.target,w.source] at H
      rw [b.proBetti_of]
      exact H

theorem fixed_mod (b : Basis15) (hb : Aligned b) {g : Kummer.Aut} (hg : Kummer.FixMu g)
    {p q : Loop} (h : ProPath.GalRel g p q) (i : Bool) (n : ℕ) [NeZero n] :
    b.proBetti (ZMod n) 3 q [i] = b.proBetti (ZMod n) 3 p [i] := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (x (unitAt i)) (NeZero.pos n)
  have h0 : r ≠ 0 := by intro e; exact unit_ne x i (hr.symm.trans (by rw [e,zero_pow (NeZero.ne _)]))
  let u : (cyclic i n).Fiber x := (root i n).lift x.toRingHom r hr
  have hu : u (root i n).root = r := (root i n).lift_root _ _ hr
  have e := h.tr (cyclic i n) (Sol.Conj.conj g h.source u) (root i n).root
  rw [transport_root b hb i, transport_root b hb i] at e
  change g (u (root i n).root * (tateChar n (b.proBetti (ZMod n) 3 p [i]) : ℂ)) =
    g (u (root i n).root) * (tateChar n (b.proBetti (ZMod n) 3 q [i]) : ℂ) at e
  have hmu (t : ZMod n) : g (tateChar n t : ℂ) = (tateChar n t : ℂ) :=
    hg n _ (congrArg (fun z : qbar => (z:ℂ)) (tateChar_pow t))
  rw [hu, map_mul, hmu] at e
  exact injective_tateChar _ (Subtype.ext (mul_left_cancel₀ ((map_ne_zero g).mpr h0) e.symm))

theorem fixed_hat (b : Basis15) (hb : Aligned b) {g : Kummer.Aut} (hg : Kummer.FixMu g)
    {p q : Loop} (h : ProPath.GalRel g p q) (i : Bool) :
    b.proBetti ZHat 3 q [i] = b.proBetti ZHat 3 p [i] := by
  apply ZHat.eq_of_mod
  intro m hm
  rw [← Series.map_apply,← Series.map_apply,b.map_proBetti (ZHat.continuous_mod m),
    b.map_proBetti (ZHat.continuous_mod m)]
  exact fixed_mod b hb hg h _ _

abbrev O := ℤ_[three.val]
theorem fixed_letter (b : Basis15) (hb : Aligned b) {g : Kummer.Aut} (hg : Kummer.FixMu g)
    {p q : Loop} (h : ProPath.GalRel g p q) (i : Bool) :
    b.proBetti O 3 q [i] = b.proBetti O 3 p [i] := by
  rw [← b.map_proBetti (ZHat.continuous_proj three),← b.map_proBetti (ZHat.continuous_proj three),
    Series.map_apply,Series.map_apply,fixed_hat b hb hg h]

theorem layer (b : Basis15) (hb : Aligned b) (p : Loop) (u : F) :
    D.tr p u a = χ (b.proBetti k 3 p [false]) * u a := by
  induction p using ProPath.induction with
  | closed =>
    refine isClosed_eq (((D.lc x x u).comp (fun y => y a)).continuous)
      (Continuous.mul ?_ continuous_const)
    exact (continuous_of_discreteTopology (f := χ)).comp (by fun_prop)
  | of q =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk γ =>
      obtain ⟨l⟩ := lifts γ u
      have h := root_wind b hb false γ 3 l.A l.ha (fun r => by rw [l.ha3,unit_false])
      rw [l.a0,l.a1,mul_comm] at h
      rw [b.proBetti_of]
      exact h

theorem unit_y (y : Sol j R) : y (unitAt true) = y t + I := by
  rw [unit_true,map_add,iR,y.commutes]
  rfl

/-- The product over the three first sheets detects the second winding.
No assumption about the path connecting the base point to the second pole. -/
theorem product (b : Basis15) (hb : Aligned b) (p : Loop) :
    D.tr p (label 0) v * D.tr p (label 1) v * D.tr p (label 2) v =
    (label 0 v * label 1 v * label 2 v) * χ (b.proBetti k 3 p [true]) := by
  induction p using ProPath.induction with
  | closed =>
    have hc (i) := ((D.lc x x (label i)).comp (fun y => y v)).continuous
    refine isClosed_eq (((hc 0).mul (hc 1)).mul (hc 2)) (continuous_const.mul ?_)
    exact (continuous_of_discreteTopology (f := χ)).comp (by fun_prop)
  | of q =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk γ =>
      obtain ⟨l⟩ := lifts γ (label 0)
      obtain ⟨m⟩ := lifts γ (label 1)
      obtain ⟨n⟩ := lifts γ (label 2)
      have hm := ratio_const m.ha l.ha (fun r => by rw [m.ha3,l.ha3]) l.ane Kummer.z
        (by rw [m.a0,l.a0,label_a,label_a,χ0,χ1,mul_one])
      have hn := ratio_const n.ha l.ha (fun r => by rw [n.ha3,l.ha3]) l.ane (Kummer.z^2)
        (by rw [n.a0,l.a0,label_a,label_a,χ0,mul_one,
          show (2:k) = 1+1 by decide,χadd,χ1,pow_two])
      have e := root_wind b hb true γ 3 (fun r => l.V r*m.V r*n.V r) ((l.hv.mul m.hv).mul n.hv)
        (fun r => by
          rw [mul_pow,mul_pow,l.hv3,m.hv3,n.hv3,hm,hn,unit_y,← l.ha3]
          generalize l.A r = t'
          linear_combination
            (t'^3 - I*t'^2)*Kummer.z3 + (I^2*t' - I*t'^2)*Kummer.zsum - I * I_sq)
      rw [l.v0,m.v0,n.v0,l.v1,m.v1,n.v1] at e
      rw [b.proBetti_of]
      exact e

end Cyclotomic15.Nine

#print axioms Cyclotomic15.Nine.fixed_letter
#print axioms Cyclotomic15.Nine.layer
#print axioms Cyclotomic15.Nine.product
