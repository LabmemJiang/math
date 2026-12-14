import Kummer15
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois
import OAI.NumberTheory.Transcendence.Curves.Paths.GalExists

/-! The actual two-stage finite étale cover used to detect the action. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
open Complex
namespace Cyclotomic15
namespace Nine

abbrev R := (poleLine poles).R
abbrev t : R := (poleLine poles).t
abbrev j := algebraMap K ℂ
abbrev x := base.extend j
abbrev Loop := ProPath x x
abbrev iR : R := algebraMap K R ii

theorem ht : IsUnit t := by
  have h := (poleUnit poles false).isUnit
  rw [poleUnit_val, show poles false = 0 by rfl, map_zero, sub_zero] at h
  exact h

theorem hti : IsUnit (t+iR) := by
  have h := (poleUnit poles true).isUnit
  rw [poleUnit_val, show poles true = -ii by rfl, map_neg, sub_neg_eq_add] at h
  exact h

theorem ii2 : ii^2 = -1 := Subtype.ext (by
  change (I:ℂ)^2 = -1
  exact I_sq)

theorem threeUnit : IsUnit (3 : R) := by
  simpa only [map_ofNat] using
    (show IsUnit (3 : K) from (by norm_num : (3:K) ≠ 0).isUnit).map (algebraMap K R)

def P : EtRoot R := ⟨3, by decide, t, ht, by simpa using threeUnit⟩

abbrev S := P.Alg
abbrev s : S := P.root
abbrev iS : S := algebraMap R S iR

theorem s3 : s^3 = algebraMap R S t := P.root_pow

theorem si : IsUnit (s-iS) := by
  have i2 : iS^2 = -1 := by
    unfold iS iR
    rw [← map_pow, ← map_pow, ii2, map_neg, map_one, map_neg, map_one]
  have h : (s-iS)*(s^2+iS*s-1) = algebraMap R S (t+iR) := by
    rw [map_add, ← s3]
    change _ = s^3 + iS
    linear_combination -s*i2
  apply isUnit_of_mul_isUnit_left (y := s^2+iS*s-1)
  rw [h]
  exact hti.map _

def Q : EtRoot S := ⟨3, by decide, s-iS, si, by
  simpa only [Nat.cast_ofNat, map_ofNat] using threeUnit.map (algebraMap R S)⟩

abbrev D : FinEt K R where
  carrier := Q.Alg
  etale := Algebra.Etale.comp R S Q.Alg
  finite := Module.Finite.trans S Q.Alg

abbrev a : D := algebraMap S D s
abbrev v : D := Q.root
abbrev F := D.Fiber x

theorem a3 : a^3 = algebraMap R D t := by
  rw [a, ← map_pow, s3]
  rfl

theorem v3 : v^3 = a - algebraMap R D iR := by
  change Q.root^Q.n = _
  rw [Q.root_pow]
  change algebraMap S D (s-iS) = _
  rw [map_sub]
  rfl

theorem xt : x t = 1 := by simp [x, base, t]
theorem xi : x iR = I := x.commutes ii

theorem fst (u : F) : u a ^ 3 = 1 := by rw [← map_pow, a3, Sol.commutes]; exact xt
theorem snd (u : F) : u v ^ 3 = u a - I := by
  rw [← map_pow, v3, map_sub, Sol.commutes]
  exact congrArg (u a - ·) xi

theorem point (r w : ℂ) (hr : r^3 = 1) (hw : w^3 = r-I) :
    ∃ u : F, u a = r ∧ u v = w := by
  have h : r^P.n = x.toRingHom P.t := hr.trans xt.symm
  let u := P.lift x.toRingHom r h
  have hu : u s = r := P.lift_root ..
  have h' : w^Q.n = u.toRingHom Q.t := by
    change w^3 = u (s-iS)
    rw [hw, map_sub, hu, iS, Sol.commutes]
    exact congrArg (r - ·) xi.symm
  let f := Q.lift u.toRingHom w h'
  refine ⟨⟨f.toRingHom, fun b => ?_⟩, (f.commutes s).trans hu, Q.lift_root _ _ h'⟩
  exact (f.commutes (algebraMap R S b)).trans (u.commutes b)

theorem ext {u w : F} (ha : u a = w a) (hv : u v = w v) : u = w := by
  have h : u.toRingHom.comp (algebraMap S D) = w.toRingHom.comp (algebraMap S D) :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun b => (u.commutes b).trans (w.commutes b).symm) ha
  have e : u.toRingHom = w.toRingHom :=
    AdjoinRoot.ringHom_ext h hv
  have h' := DFunLike.congr_fun e
  exact Sol.ext h'

abbrev J := unitInterval

theorem lifted (B : FinEt K R) (γ : Path x x) (u : B.Fiber x) :
    ∃ w : Path (B.point u) (B.point (B.tr (.of (.mk γ)) u)),
      ∀ r, B.proj j (w r) = γ r := by
  rw [FinEt.tr, PathAction.proAct_of]
  let f := (B.proj_finCovering j).covering
  have h := γ.source.trans (B.proj_point u).symm
  exact ⟨⟨f.liftPath γ.toContinuousMap (B.point u) h, f.liftPath_zero .., rfl⟩,
    fun r => congrFun (f.liftPath_lifts γ.toContinuousMap (B.point u) h) r⟩

/-- The two continuous root functions of an actual lift, with both endpoints. -/
structure Lift (γ : Path x x) (u w : F) where
  A : J → ℂ
  V : J → ℂ
  ha : Continuous A
  hv : Continuous V
  a0 : A 0 = u a
  v0 : V 0 = u v
  a1 : A 1 = w a
  v1 : V 1 = w v
  ha3 : ∀ r, A r ^ 3 = γ r t
  hv3 : ∀ r, V r ^ 3 = A r - I

theorem lifts (γ : Path x x) (u : F) : Nonempty (Lift γ u (D.tr (.of (.mk γ)) u)) := by
  obtain ⟨w,hw⟩ := lifted D γ u
  refine ⟨⟨fun r => w r a,fun r => w r v,(Sol.continuous_apply _).comp w.continuous,
    (Sol.continuous_apply _).comp w.continuous,by rw [w.source]; rfl,by rw [w.source]; rfl,
    by rw [w.target]; rfl,by rw [w.target]; rfl,?_,?_⟩⟩
  · intro r
    rw [← map_pow,a3]
    exact DFunLike.congr_fun (hw r) t
  · intro r
    rw [← map_pow,v3,map_sub]
    exact congrArg (w r a - ·) ((DFunLike.congr_fun (hw r) iR).trans ((γ r).commutes ii))

theorem nz (y : Sol j R) : y t ≠ 0 := (ht.map y).ne_zero
theorem nzi (y : Sol j R) : y t + I ≠ 0 := by
  have h := (hti.map y).ne_zero
  rw [map_add, iR, y.commutes] at h
  exact h

theorem Lift.ane {γ : Path x x} {u w : F} (l : Lift γ u w) (r) : l.A r ≠ 0 := by
  intro h
  apply nz (γ r)
  rw [← l.ha3,h]
  norm_num

theorem Lift.vne {γ : Path x x} {u w : F} (l : Lift γ u w) (r) : l.V r ≠ 0 := by
  intro h
  have he : l.A r = I := sub_eq_zero.mp (by rw [← l.hv3,h]; norm_num)
  apply nzi (γ r)
  rw [← l.ha3, he, pow_succ,I_sq]
  ring

theorem ratio_const {f g : J → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ r, f r ^ 3 = g r ^ 3) (hn : ∀ r, g r ≠ 0) (c : ℂ) (h0 : f 0 = c*g 0) :
    ∀ r, f r = c*g r := by
  let k := fun r => f r / g r
  have fin : (Set.range k).Finite := by
    refine (((Set.finite_singleton (Kummer.z^2)).insert Kummer.z).insert 1).subset ?_
    rintro _ ⟨r,rfl⟩
    exact Kummer.zcases (by dsimp [k]; rw [div_pow,h,div_self (pow_ne_zero _ (hn r))])
  have sub := (isPreconnected_range (show Continuous k from hf.div hg hn)).isDiscrete_iff_subsingleton.mp
    fin.isDiscrete
  intro r
  apply (div_eq_iff (hn r)).mp
  exact (sub (Set.mem_range_self r) (Set.mem_range_self 0)).trans ((div_eq_iff (hn 0)).mpr h0)

theorem equivariant (p : Loop) (u w : F) (c : ℂ) (ha : w a = u a) (hv : w v = c*u v) :
    D.tr p w a = D.tr p u a ∧ D.tr p w v = c*D.tr p u v := by
  obtain ⟨q,hq⟩ := ProPath.exists_of_eq ((D.lc x x u).prodMk (D.lc x x w)) p
  change (D.tr (.of q) u, D.tr (.of q) w) = (D.tr p u, D.tr p w) at hq
  rw [← (Prod.mk.inj hq).1, ← (Prod.mk.inj hq).2]
  induction q using Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨l⟩ := lifts γ u
    obtain ⟨m⟩ := lifts γ w
    have e (r) : m.A r = l.A r := by
      simpa only [one_mul] using ratio_const m.ha l.ha
        (fun r => (m.ha3 r).trans (l.ha3 r).symm) l.ane 1 (by rw [l.a0,m.a0,ha,one_mul]) r
    have e' := ratio_const m.hv l.hv (fun r => by rw [m.hv3,l.hv3,e])
      l.vne c (by rw [m.v0,l.v0,hv]) 1
    rw [← l.a1, ← m.a1, ← l.v1, ← m.v1]
    exact ⟨e 1,e'⟩

/-- Galois conjugation multiplies the terminal coordinate by the *relative*
first-layer multiplier. The unknown phase of transport cancels. -/
theorem compare {g : Kummer.Aut} (hg : Kummer.FixMu g) (hf : Kummer.FibreAction g)
    {p q : Loop} (h : ProPath.GalRel g p q) (u : F) (c : ℂ)
    (hp : D.tr p u a = c * u a) :
    D.tr q u a = D.tr p u a ∧ D.tr q u v = c * D.tr p u v := by
  let w : F := Sol.conj g h.source u
  have hr : Sol.Conj g (D.tr p u) (D.tr q w) := h.tr D (Sol.Conj.conj g h.source u)
  have e := equivariant q u w (u a) (hg 3 _ (fst u)) (hf _ _ (fst u) (snd u))
  constructor
  · rw [← e.1, ← hr a, hg 3 _ (fst _)]
  · apply mul_left_cancel₀ (show u a ≠ 0 by
      intro he
      have ht' := fst u
      simp [he] at ht')
    rw [← e.2, ← hr v, hf _ _ (fst _) (snd _), hp]
    ring

theorem detect {g : Kummer.Aut} (hg : Kummer.FixMu g) (hf : Kummer.FibreAction g)
    {p q : Loop} (h : ProPath.GalRel g p q) (u : F) (c : ℂ)
    (hp : D.tr p u a = c * u a) :
    D.tr (q.trans p.symm) u a = u a ∧ D.tr (q.trans p.symm) u v = c * u v := by
  obtain ⟨e,k⟩ := compare hg hf h u c hp
  have t' := equivariant p.symm (D.tr p u) (D.tr q u) c e k
  rw [D.tr_trans]
  simpa only [FinEt.tr_symm, Equiv.symm_apply_apply] using t'

abbrev k := ZMod 3
def χ (i : k) : ℂ := tateChar 3 i

theorem χ3 (i : k) : χ i ^3 = 1 := by
  exact congrArg (fun z : qbar => (z:ℂ)) (tateChar_pow i)
theorem χinj : Function.Injective χ := fun _ _ h => injective_tateChar 3 (Subtype.ext h)
theorem χ0 : χ 0 = 1 := by simp [χ]
theorem χ1 : χ 1 = Kummer.z := rfl
theorem χadd (i j : k) : χ (i+j) = χ i * χ j := by simp [χ, AddChar.map_add_eq_mul]
theorem χne (i : k) : χ i ≠ 0 := by intro h; have e := χ3 i; simp [h] at e

theorem χsurj {c : ℂ} (hc : c^3 = 1) : ∃ i, χ i = c := by
  obtain ⟨i,hi⟩ := exists_tateChar (n := 3)
    (z := ⟨c,mem_algebraicClosure_iff.mpr (Kummer.int_mu c hc).isAlgebraic⟩) (Subtype.ext hc)
  exact ⟨i,congrArg (fun z : qbar => (z:ℂ)) hi⟩

theorem exists_label (i : k) : ∃ u : F, u a = χ i := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (χ i - I) (by decide : 0 < 3)
  obtain ⟨u,hu,_⟩ := point _ _ (χ3 i) hw
  exact ⟨u,hu⟩

def label (i : k) : F := (exists_label i).choose
theorem label_a (i : k) : label i a = χ i := (exists_label i).choose_spec
theorem vne (u : F) : u v ≠ 0 := Kummer.cube_ne (fst u) (snd u)

theorem exists_index (i l : k) :
    ∃ u : F, u a = χ i ∧ u v = χ l * label i v := by
  apply point _ _ (χ3 i)
  rw [mul_pow,χ3,one_mul,snd,label_a]

def pos (il : k × k) := (exists_index il.1 il.2).choose
theorem pos_a (i l : k) : pos (i,l) a = χ i := (exists_index i l).choose_spec.1
theorem pos_v (i l : k) : pos (i,l) v = χ l * label i v := (exists_index i l).choose_spec.2

theorem same {u w : F} (h : u a = w a) : ∃ l, u v = χ l * w v := by
  obtain ⟨l,hl⟩ := χsurj (c := u v / w v) (by
    rw [div_pow,snd,snd,h,div_self (Kummer.zi _ (fst w))])
  exact ⟨l, ((div_eq_iff (vne w)).mp hl.symm)⟩

theorem chart : Function.Bijective pos := by
  constructor
  · rintro ⟨i,l⟩ ⟨i',l'⟩ h
    have e : i = i' := χinj (by rw [← pos_a i l,h,pos_a])
    subst i'
    have e' := congrArg (fun u : F => u v) h
    change pos (i,l) v = pos (i,l') v at e'
    rw [pos_v,pos_v] at e'
    rw [χinj (mul_right_cancel₀ (vne _) e')]
  · intro u
    obtain ⟨i,hi⟩ := χsurj (fst u)
    obtain ⟨l,hl⟩ := same (show u a = label i a by rw [label_a,hi])
    exact ⟨(i,l),ext ((pos_a i l).trans hi) ((pos_v i l).trans hl.symm)⟩

theorem nine : Nat.card F = 9 := by
  rw [← Nat.card_congr (Equiv.ofBijective pos chart), Nat.card_prod]
  norm_num [Nat.card_eq_fintype_card, k, ZMod.card]

local instance : ProGalois := ProGalois.assembled
/-- The commutator tested simultaneously at the three first-layer sheets. -/
theorem exists_detector :
    ∃ g : GK K, Kummer.FixMu (liftGQ g) ∧ ∀ (p : Loop) (u : F) (c : ℂ),
      D.tr p u a = c * u a →
      let w := (ProPath.galK base base g p).trans p.symm
      D.tr w u a = u a ∧ D.tr w u v = c * u v := by
  obtain ⟨g,hg,hf⟩ := Kummer.exists_element
  exact ⟨g,hg,fun p u c e => detect hg hf (ProPath.galK_rel base base g p
    (galRes_liftGQ _)) u c e⟩

end Nine
end Cyclotomic15

#print axioms Cyclotomic15.Nine.nine
#print axioms Cyclotomic15.Nine.exists_detector
