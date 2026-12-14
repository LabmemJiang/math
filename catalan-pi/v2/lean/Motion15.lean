import Tri15

/-! Motion of a rational column of the 15 by 15 matrix. -/
noncomputable section
namespace Cyclotomic15.Nine
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
open Series Matrix

local instance : CurveTopo := CurveTopo.assembled
local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled
local instance : Curves.Perfect := Curves.Perfect.assembled

variable {b : Basis15}

def column {R : Type} [Field R] (f : TWords R Bool 3) :=
  f - 1 - (1/2:R) • ((f-1)*(f-1))

theorem col_map {L : Op} {s : ℂ} (h : Standard L s) (f : C3) :
    L (column f) = column (L f) := by
  rw [column,column,map_sub,map_smul,h.mul,map_sub,h.one]

theorem col_x (f : C3) (h : f [] = 1) : fx (column f) = fx f := by
  simp [column,fx,Series.mul_singleton,aug_apply,h]

theorem col_y (f : C3) (h : f [] = 1) : fy (column f) = fy f := by
  simp [column,fy,Series.mul_singleton,aug_apply,h]

theorem col_xx (f : C3) (h : f [] = 1) :
    XX (column f) = XX f - fx f ^ 2 / 2 := by
  unfold XX fx column
  rw [Series.sub_apply,Series.smul_apply,mul2 (b := .fin 3) _ _ _ _ (by decide)]
  simp [h]
  ring

theorem col_xy (f : C3) (h : f [] = 1) (ht : fy f = 0) : XY (column f) = XY f := by
  unfold fy at ht
  unfold XY column
  rw [Series.sub_apply,Series.smul_apply,mul2 (b := .fin 3) _ _ _ _ (by decide)]
  simp [h,ht]

theorem col_xxy (f : C3) (h : f [] = 1) (ht : fy f = 0) :
    XXY (column f) = XXY f - fx f * XY f / 2 := by
  unfold fy at ht
  unfold XXY fx XY column
  rw [Series.sub_apply,Series.smul_apply,mul3 (b := .fin 3) _ _ _ _ _ (by decide)]
  simp [h,ht]
  ring

/-- Right multiplication by w in library order. -/
theorem displacement (f w : C3) (hf : f [] = 1) (hw : w [] = 1)
    (hx : fx f = 1) (hy : fy f = 0) (d : Deep w) :
    let u := column (f*w) - column f
    Deep u ∧ XY u = XY w ∧ XXY u = XXY w + XY w/2 := by
  have wx : w [false] = 0 := d.1
  have wy : w [true] = 0 := d.2.1
  have wxx : w [false,false] = 0 := d.2.2
  have f1 : f [false] = 1 := hx
  have f2 : f [true] = 0 := hy
  have h0 : (f*w : C3) [] = 1 := by rw [mul_apply_nil,hf,hw,one_mul]
  have h1 : fx (f*w) = 1 := by
    unfold fx
    rw [mul_singleton,aug_apply,aug_apply,hf,hw,wx,f1]
    ring
  have h2 : fy (f*w) = 0 := by
    unfold fy
    rw [mul_singleton,aug_apply,aug_apply,hf,hw,wy,f2]
    ring
  have h3 : XX (f*w) = XX f := by
    unfold XX
    rw [mul2 (b := .fin 3) _ _ _ _ (by decide),hw,wxx,wx]
    ring
  have h4 : XY (f*w) = XY w + XY f := by
    unfold XY
    rw [mul2 (b := .fin 3) _ _ _ _ (by decide),hf,hw,wy]
    ring
  have h5 : XXY (f*w) = XXY w + XY w + XXY f := by
    unfold XXY XY
    rw [mul3 (b := .fin 3) _ _ _ _ _ (by decide),hf,hw,f1,wy]
    ring
  dsimp only
  have ex (z q : C3) : fx (z-q) = fx z - fx q := Series.sub_apply ..
  have ey (z q : C3) : fy (z-q) = fy z - fy q := Series.sub_apply ..
  have exx (z q : C3) : XX (z-q) = XX z - XX q := Series.sub_apply ..
  have exy (z q : C3) : XY (z-q) = XY z - XY q := Series.sub_apply ..
  have exxy (z q : C3) : XXY (z-q) = XXY z - XXY q := Series.sub_apply ..
  rw [Deep,ex,ey,exx,exy,exxy,col_x _ h0,col_x _ hf,col_y _ h0,col_y _ hf,
    col_xx _ h0,col_xx _ hf,col_xy _ h0 h2,col_xy _ hf hy,col_xxy _ h0 h2,col_xxy _ hf hy,
    h1,h2,h3,h4,h5,hx,hy]
  exact ⟨⟨by ring,by ring,by ring⟩,by ring,by ring⟩

theorem residue_ne (u v : O) (hu : PadicInt.toZMod u = 0)
    (hv : PadicInt.toZMod v = 1) (m : ℤ) :
    E v + (5/4-(m:ℂ))*E u ≠ 0 := by
  intro h
  have e : (4:O)*v + (5-4*(m:O))*u = 0 := by
    apply Arith.Local.stdEmbInt_injective three.val
    change E _ = E _
    rw [map_add,map_mul,map_mul,map_sub,map_mul,map_intCast,map_ofNat,map_ofNat,map_zero]
    linear_combination 4*h
  have h' := congrArg PadicInt.toZMod e
  rw [map_add,map_mul,map_mul,hu,hv,map_zero,mul_zero,add_zero,mul_one,map_ofNat] at h'
  exact (by decide : (4:k) ≠ 0) h'

theorem changed (hb : Aligned b) {d w : C3} (hd : Deep d)
    (hxy : XY d = XY w) (hxxy : XXY d = XXY w + XY w / 2)
    {u v : O} (hu : PadicInt.toZMod u = 0) (hv : PadicInt.toZMod v = 1)
    (eu : XY w = E u) (ev : XXY w = E v) :
    XXY (H b d) ≠ 0 := by
  obtain ⟨ha,ht,m,hm⟩ := H_second hb
  rw [(deep_formula (H_standard b hb) ht hd).2.2,hm,ha,hxy,hxxy,eu,ev,
    show tatePeriod^3 * (E v + E u / 2) + tatePeriod *
      (tatePeriod^2 * (1/4-(m:ℂ)) + tatePeriod^2/2) * E u =
      tatePeriod^3 * (E v + (5/4-(m:ℂ))*E u) by ring]
  exact mul_ne_zero (pow_ne_zero _ tatePeriod_ne_zero) (residue_ne _ _ hu hv m)

theorem pro_delta (b : Basis15) (g : GK K) (p : Loop) :
    G b g (pro b p) = pro b p * pro b (delta g p) := by
  rw [G_pro,← pro_trans,delta,ProPath.trans_assoc,ProPath.symm_trans,ProPath.trans_refl]

theorem produces_motion (hb : Aligned b) :
    ∃ (p : PathLoop) (g : GK K), Kummer.FixMu (liftGQ g) ∧
      let f := column (bet b p)
      fx (H b f) = tatePeriod ∧
      XXY (H b f) = tatePeriod*(tatePeriod^2/192 + Complex.I*(catalan:ℂ)) ∧
      Deep (G b g f-f) ∧ XXY (H b (G b g f-f)) ≠ 0 := by
  obtain ⟨p,px,py,_,pxxy⟩ := loopA
  obtain ⟨g,hg,hl,hr⟩ := readout b hb
  have h := H_standard b hb
  have r := G_standard b hb g hg
  have e1 : fx (bet b p) = 1 := mul_left_cancel₀ tatePeriod_ne_zero
    (((bet_lin hb p false).symm.trans px).trans (mul_one _).symm)
  have e2 : fy (bet b p) = 0 := (mul_eq_zero.mp ((bet_lin hb p true).symm.trans py)).resolve_left
    tatePeriod_ne_zero
  have e0 : bet b p [] = 1 := b.betti_nil p
  have he0 : H b (bet b p) [] = 1 := (h.nil _).trans e0
  have he1 : fx (H b (bet b p)) = tatePeriod := (H_word b p _ (by decide)).trans px
  have he2 : fy (H b (bet b p)) = 0 := (H_word b p _ (by decide)).trans py
  refine ⟨p,g,hg,?_,?_,?_⟩
  · rw [col_map h,col_x _ he0,he1]
  · rw [col_map h,col_xxy _ he0 he2,he1,XXY,XY,H_word b p _ (by decide),H_word b p _ (by decide)]
    exact pxxy
  · let w := delta g (.of p)
    have lp (i : Bool) : pro b w [i] = 0 := by
      rw [pro,Series.map_apply,hl,map_zero]
    have wd : Deep (pro b w) := by
      refine ⟨lp _,lp _,?_⟩
      have eq := pure_pro b w
      unfold fx at eq
      rw [lp] at eq
      linear_combination eq/2
    have Hm : G b g (bet b p) = bet b p * pro b w := by
      rw [← pro_of,pro_delta]
    have hp : b.proBetti O 3 (.of p) [false] = 1 := by
      apply Arith.Local.stdEmbInt_injective three.val
      rw [← pro_of,fx,pro,Series.map_apply] at e1
      exact e1.trans (map_one E).symm
    obtain ⟨hu,hv⟩ := hr (.of p) hp
    rw [col_map r,Hm]
    obtain ⟨hd,hu',hv'⟩ := displacement _ _ e0 (pro_nil b w) e1 e2 wd
    exact ⟨hd,changed hb hd hu' hv' hu hv (Series.map_apply ..) (Series.map_apply ..)⟩

end Cyclotomic15.Nine

#print axioms Cyclotomic15.Nine.produces_motion
