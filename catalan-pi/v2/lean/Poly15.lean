import Motion15
/-! The Galois orbit of the selected column and its matrix-polynomial readings. -/
noncomputable section
namespace Cyclotomic15.Nine
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
open Series Matrix

local instance : CurveTopo := CurveTopo.assembled
local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled
local instance : Curves.Perfect := Curves.Perfect.assembled

variable {b : Basis15} {g : GK K}

theorem iter_difference (hb : Aligned b) (hg : Kummer.FixMu (liftGQ g))
    (d : C3) (hd : Deep d) (n : ℕ) :
    Deep (G b (g^n) d) ∧ XY (G b (g^n) d) = XY d ∧
    XXY (G b (g^n) d) = XXY d + n*(XY (G b g Y0)*XY d) := by
  induction n with
  | zero => rw [G_id]; simp [hd]
  | succ n ih =>
    rw [G_pow]
    obtain ⟨hd',h1,h2⟩ := deep_formula (G_standard b hb g hg) (G_second hb g hg true) ih.1
    have h0 : XX (G b g X0) = 0 := G_second hb g hg false
    rw [h0,ih.2.1,ih.2.2] at h2
    rw [ih.2.1] at h1
    exact ⟨hd',by simpa using h1,by rw [h2,Nat.cast_succ]; ring⟩

theorem increments (hb : Aligned b) (hg : Kummer.FixMu (liftGQ g))
    (d : C3) (hd : Deep d) (n : ℕ) :
    fx (H b (G b (g^n) d)) = 0 ∧
    XXY (H b (G b (g^n) d)) =
      XXY (H b d) + n*(tatePeriod^3*(XY (G b g Y0)*XY d)) := by
  obtain ⟨h0,h1,h2⟩ := iter_difference hb hg d hd n
  have h := H_standard b hb
  have ht := (H_second hb).2.1
  exact ⟨(deep_formula h ht h0).1.1,by
    rw [(deep_formula h ht h0).2.2,(deep_formula h ht hd).2.2,h1,h2]
    ring⟩

theorem diff_pow (b : Basis15) (g : GK K) (f : C3) (n : ℕ) :
    G b (g^(n+1)) f = G b (g^n) f + G b (g^n) (G b g f - f) := by
  induction n with
  | zero =>
    rw [G_id,G_id,pow_one]
    abel
  | succ n ih =>
    rw [G_pow,ih,map_add,← G_pow,← G_pow,ih]

def quad (a b c : ℂ) : Polynomial ℂ :=
  Polynomial.C a + Polynomial.X * Polynomial.C b +
    Polynomial.X * (Polynomial.X-1) * Polynomial.C (c/2)

theorem quad_eval (a b c z : ℂ) :
    (quad a b c).eval z = a + z*b + z*(z-1)*(c/2) := by
  simp [quad]
  ring

theorem orbit (hb : Aligned b) (hg : Kummer.FixMu (liftGQ g)) (f : C3)
    (hd : Deep (G b g f - f)) (hne : XXY (H b (G b g f - f)) ≠ 0) :
    ∃ q : Polynomial ℂ, q.eval 1 ≠ q.eval 0 ∧
      ∀ n : ℕ, fx (H b (G b (g^n) f)) = fx (H b f) ∧
        XXY (H b (G b (g^n) f)) = q.eval (n:ℂ) := by
  let d := G b g f-f
  let c := tatePeriod^3*(XY (G b g Y0)*XY d)
  refine ⟨quad (XXY (H b f)) (XXY (H b d)) c,?_,?_⟩
  · simpa only [quad_eval,one_mul,zero_mul,sub_self,mul_zero,add_zero,ne_eq,
      add_eq_left] using hne
  intro n
  induction n with
  | zero => rw [G_id,quad_eval];simp
  | succ n ih =>
    obtain ⟨hx,hy⟩ := increments hb hg d hd n
    rw [diff_pow,map_add]
    have ex (u v : C3) : fx (u+v) = fx u+fx v := Series.add_apply ..
    have ey (u v : C3) : XXY (u+v) = XXY u+XXY v := Series.add_apply ..
    change _ ∧ _ at ih
    rw [ex,ey,ih.1,ih.2]
    change fx (H b f) + fx (H b (G b (g^n) d)) = _ ∧
      _ + XXY (H b (G b (g^n) d)) = _
    rw [hx,hy,quad_eval,quad_eval,Nat.cast_succ,add_zero]
    exact ⟨rfl, by dsimp only [c];ring⟩

abbrev Col := TWords K Bool 3
abbrev MPs := MvPolynomial (W × W) K
def reading (u : Col) (i : W) : MPs :=
  ∑ l : W, MvPolynomial.X (i,l) * MvPolynomial.C (u.coeff l)

def liftCol (u : Col) : C3 := Series.map j u

theorem lifted_column (b : Basis15) (p : PathLoop) :
    liftCol (column (b.betti K 3 p)) = column (bet b p) := by
  have h (r : K) (f : Col) : Series.map j (r • f) = j r • Series.map j f := by
    apply Series.ext
    intro l _
    rw [Series.map_apply,Series.smul_apply,Series.smul_apply,Series.map_apply,smul_eq_mul,
      smul_eq_mul,map_mul]
  rw [liftCol,column,column,map_sub,h,map_mul,map_sub,map_one,b.map_betti]
  rw [map_div₀,map_one,map_ofNat]

theorem reading_matrix (u : Col) (i : W) (A : Matrix W W ℂ) :
    MvPolynomial.aeval (fun ij : W × W => A ij.1 ij.2) (reading u i) =
      (A *ᵥ (liftCol u).coeff) i := by
  rw [reading,map_sum,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
  simp only [liftCol,Series.coeff_eq,Series.map_apply]

theorem read_H (b : Basis15) (p : PathLoop) (i : W) :
    MvPolynomial.aeval (original b) (reading (column (b.betti K 3 p)) i) =
      H b (column (bet b p)) i.val := by
  change MvPolynomial.aeval (fun ij : W × W => (V b).P.val ij.1 ij.2) _ = _
  rw [reading_matrix,lifted_column,← Series.coeff_eq,
    ← Series.toMatrix_mulVec,H,LinearEquiv.apply_symm_apply]

theorem read_HG (b : Basis15) (p : PathLoop) (i : W) (g : GK K) :
    MvPolynomial.aeval (moved b E g) (reading (column (b.betti K 3 p)) i) =
      H b (G b g (column (bet b p))) i.val := by
  change MvPolynomial.aeval (fun ij : W × W => ((V b).P.val * M b g) ij.1 ij.2)
    _ = _
  rw [reading_matrix,lifted_column,← Series.coeff_eq,← Series.toMatrix_mulVec,
    ← Series.toMatrix_mulVec,H,G,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    mulVec_mulVec]

def yValue : ℂ := tatePeriod*(tatePeriod^2/192 + Complex.I*(catalan:ℂ))

theorem pi_K : Transcendental K (Real.pi:ℂ) := by
  have hp := MixedTate.Hoffman.PiOddIndependent.assembled
  unfold MixedTate.Hoffman.PiOddIndependent at hp
  have h : Transcendental ℚ (Real.pi:ℂ) := (hp.transcendental none).of_tower_top ℚ
  exact algebraicIndependent_iff_transcendental.mp
    ((algebraicIndependent_iff_transcendental.mpr h).extendScalars K)

def xWord : W := ⟨[false], by decide⟩
def yWord : W := ⟨[false,false,true], by decide⟩

theorem no_poly (f : Polynomial (Polynomial K))
    (he : (f.map (Polynomial.aeval (Real.pi:ℂ)).toRingHom).eval yValue = 0) : f = 0 := by
  obtain ⟨b,hb⟩ := aligned_basis
  obtain ⟨p,g,hg,hx,hy,hd,hm⟩ := produces_motion hb
  obtain ⟨q,hq,hor⟩ := orbit hb hg _ hd hm
  let u := column (b.betti K 3 p)
  let Xp : MPs := MvPolynomial.C (-ii/2) * reading u xWord
  let Yp : MPs := reading u yWord
  have hx0 : MvPolynomial.aeval (original b) Xp = (Real.pi:ℂ) := by
    unfold Xp
    rw [map_mul,MvPolynomial.aeval_C,map_div₀,map_neg,map_ofNat]
    change (-Complex.I/2)*MvPolynomial.aeval (original b) (reading (column (b.betti K 3 p)) xWord) = _
    rw [read_H]
    change (-Complex.I/2)*fx (H b (column (bet b p))) = _
    rw [hx,tatePeriod]
    linear_combination -(Real.pi:ℂ)*Complex.I_sq
  have hy0 : MvPolynomial.aeval (original b) Yp = yValue := (read_H b p yWord).trans hy
  refine orbitCriterion b E g Xp Yp (by rw [hx0]; exact pi_K) ?_ q ?_ hq f ?_
  · intro n
    unfold Xp u
    rw [map_mul,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_C,read_HG,read_H]
    exact congrArg (fun z => algebraMap K ℂ (-ii/2) * z) (hor n).1
  · intro n
    exact (read_HG b p yWord _).trans (hor n).2
  · rw [hx0,hy0]
    exact he

end Cyclotomic15.Nine

#print axioms Cyclotomic15.Nine.no_poly
#check Cyclotomic15.Nine.no_poly
