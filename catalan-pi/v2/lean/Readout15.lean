import Winding15

/-! Terminal-sheet readout in *any* basis normalized in degree one. -/
noncomputable section
namespace Cyclotomic15.Nine
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
open Complex Series

local instance : CurveTopo := CurveTopo.assembled
local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled

abbrev Vec := k → k
abbrev T := TWords k Bool 3
abbrev coeff (b : Basis15) (p : Loop) := b.proBetti k 3 p
abbrev gen (b : Basis15) (l : Bool) : Loop := .of (b.gen x l)

def shift (l : Bool) : k := if l then 0 else 1
def total (d : Vec) : k := d 0 + d 1 + d 2
def diff (d : Vec) : Vec := fun i => d (i-1) - d i

theorem diff2 (d : Vec) (i : k) : diff (diff d) i = total d := by
  have h : ∀ x y z : k, x - y - (y-z) = x+y+z := by decide
  unfold diff total
  rw [h]
  fin_cases i
  · change d 1 + d 2 + d 0 = _
    ring
  · change d 2 + d 0 + d 1 = _
    ring
  · rfl

theorem sum_shift (l : Bool) (d : Vec) :
    d (0+shift l) + d (1+shift l) + d (2+shift l) = total d := by
  cases l
  · change d 1 + d 2 + d 0 = d 0 + d 1 + d 2
    ring
  · rfl

theorem mul_shift (l : Bool) :
    label (0+shift l) v * label (1+shift l) v * label (2+shift l) v =
    label 0 v * label 1 v * label 2 v := by
  cases l
  · change label 1 v * label 2 v * label 0 v = _
    ring
  · rfl

theorem gen_coeff (b : Basis15) (l i : Bool) :
    coeff b (gen b l) [i] = if l = i then 1 else 0 := by
  rw [coeff,gen,b.proBetti_of,b.betti_gen,Series.add_apply,Series.one_apply]
  have e := X_mul_apply_cons (b := .fin 3) l i (1 : T) (l := []) (by change 1 ≤ 3; decide)
  simpa only [mul_one,Series.one_apply,ite_true,ite_false,List.cons_ne_nil,zero_add] using e

theorem gen_first (b : Basis15) (l : Bool) : coeff b (gen b l) [false] = shift l := by
  rw [gen_coeff]; cases l <;> rfl

structure Phases (b : Basis15) where
  d : Bool → Vec
  tr : ∀ l i, D.tr (gen b l) (label i) v =
    χ (d l (i + shift l)) * label (i + shift l) v
  sum : ∀ l, total (d l) = if l = true then 1 else 0

theorem gen_a (b : Basis15) (hb : Aligned b) (l : Bool) (i : k) :
    D.tr (gen b l) (label i) a = χ (i + shift l) := by
  rw [layer b hb,gen_first,label_a,χadd,mul_comm]

theorem phases (b : Basis15) (hb : Aligned b) : Nonempty (Phases b) := by
  have h (l : Bool) (i : k) := same (u := D.tr (gen b l) (label (i - shift l))) (w := label i)
    (by rw [gen_a b hb, sub_add_cancel, label_a])
  choose d hd using h
  have tr (l : Bool) (i : k) : D.tr (gen b l) (label i) v =
      χ (d l (i + shift l)) * label (i + shift l) v := by
    simpa only [add_sub_cancel_right] using hd l (i + shift l)
  refine ⟨⟨d,tr,?_⟩⟩
  intro l
  apply χinj
  have e := product b hb (gen b l)
  rw [tr,tr,tr,gen_coeff] at e
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (vne (label 0)) (vne (label 1))) (vne (label 2)))
  rw [← e]
  conv_lhs =>
    rw [← sum_shift l (d l),← mul_shift l,χadd,χadd]
  ring

variable {b : Basis15}

theorem Phases.act (h : Phases b) (hb : Aligned b) (l : Bool) (i r : k) :
    D.tr (gen b l) (pos (i,r)) = pos (i + shift l, r + h.d l (i + shift l)) := by
  have e := equivariant (gen b l) (label i) (pos (i,r)) (χ r)
    (by rw [pos_a,label_a]) (pos_v _ _)
  apply ext
  · rw [e.1,pos_a,gen_a b hb]
  · rw [e.2,pos_v,h.tr,χadd,mul_assoc]

/-- Dot product with all nonempty Magnus words of the form X^j L.
Words in the library are listed in reverse chronology. -/
def read (d : Bool → Vec) (f : T) (i : k) : k :=
  f [false] * d false i + f [false,false] * diff (d false) i +
  f [false,false,false] * total (d false) +
  f [true] * d true i + f [false,true] * diff (d true) i +
  f [false,false,true] * total (d true)

theorem prepend (f : T) (l m : Bool) (w : List Bool) (hw : w.length ≤ 2) :
    ((1 + X l) * f : T) (m :: w) = f (m :: w) + if l = m then f w else 0 := by
  rw [add_mul,one_mul,Series.add_apply,X_mul_apply_cons _ _ _ (by
    change (m::w).length ≤ 3
    simpa using Nat.succ_le_succ hw)]

theorem step_read (d : Bool → Vec) (f : T) (hf : f [] = 1) (l : Bool) (i : k) :
    read d ((1 + X l)*f) (i + shift l) = read d f i + d l (i + shift l) := by
  cases l
  · have e (u : Vec) : diff u (i+1) = u i - u (i+1) := by simp [diff]
    have e' (u : Vec) : total u = diff u i - diff u (i+1) := by
      rw [← diff2 u (i+1), e (diff u)]
    simp only [read, prepend _ _ _ [] (by decide), prepend _ _ _ [false] (by decide),
      prepend _ _ _ [true] (by decide), prepend _ _ _ [false,false] (by decide),
      prepend _ _ _ [false,true] (by decide), hf, ite_true, Bool.false_eq_true, ite_false,
      shift, e',e]
    ring
  · simp only [read, prepend _ _ _ [] (by decide), prepend _ _ _ [false] (by decide),
      prepend _ _ _ [true] (by decide), prepend _ _ _ [false,false] (by decide),
      prepend _ _ _ [false,true] (by decide), hf, ite_true, Bool.true_eq_false, ite_false,
      shift, add_zero]
    ring

def predict (d : Bool → Vec) (i : k) (f : T) : F :=
  pos (i + f [false], read d f (i + f [false]))

theorem predict_step (h : Phases b) (hb : Aligned b) (i : k)
    (f : T) (hf : f [] = 1) (l : Bool) :
    predict h.d i ((1+X l)*f) = D.tr (gen b l) (predict h.d i f) := by
  have e : ((1+X l)*f : T) [false] = f [false] + shift l := by
    rw [prepend _ _ _ _ (by decide),hf]
    cases l <;> rfl
  rw [predict,predict,h.act hb,e,← add_assoc,step_read _ _ hf]

theorem formula (h : Phases b) (hb : Aligned b) (i : k) (p : Loop) :
    D.tr p (label i) = predict h.d i (coeff b p) := by
  induction p using ProPath.induction with
  | closed =>
    let : TopologicalSpace F := ⊥
    have : DiscreteTopology F := ⟨rfl⟩
    exact isClosed_eq (D.lc x x _).continuous
      ((continuous_of_discreteTopology (f := predict h.d i)).comp b.continuous_proBetti)
  | of p =>
    rw [coeff,b.proBetti_of]
    refine loop_ind b (fun q => D.tr (.of q) (label i) = predict h.d i (b.betti k 3 q)) ?_ ?_ p
    · simp [predict,read]
      exact ext (by rw [pos_a,label_a]) (by rw [pos_v,χ0,one_mul])
    intro q l
    rw [ProPath.of_trans,D.tr_trans,b.betti_trans,b.betti_gen,predict_step h hb _ _
      (b.betti_nil q) l]
    exact (D.tr (gen b l)).injective.eq_iff.symm

theorem pure (b : Basis15) (R' : Type) [CommRing R'] [TopologicalSpace R']
    [IsTopologicalRing R'] [CompactSpace R'] [TotallyDisconnectedSpace R'] (p : Loop) :
    let f := b.proBetti R' 3 p
    2*f [false,false] = f [false]*(f [false]-1) := by
  dsimp only
  induction p using ProPath.induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | of p =>
    rw [b.proBetti_of]
    refine loop_ind b (fun q => 2*b.betti R' 3 q [false,false] =
      b.betti R' 3 q [false] * (b.betti R' 3 q [false]-1)) ?_ ?_ p
    · simp
    intro q l
    rw [b.betti_trans,b.betti_gen,add_mul,one_mul,Series.add_apply,Series.add_apply,
      X_mul_apply_cons _ _ _ (by change 2 ≤ 3; decide),
      X_mul_apply_cons _ _ _ (by change 1 ≤ 3; decide),b.betti_nil]
    cases l
    · simp only [ite_true]
      constructor <;> intro h <;> linear_combination h
    · simp

theorem extract (h : Phases b) (hb : Aligned b) (w : Loop)
    (hx : coeff b w [false] = 0) (hy : coeff b w [true] = 0)
    (hv : ∀ u : F, D.tr w u v = Kummer.z * u v) :
    coeff b w [false,true] = 0 ∧ coeff b w [false,false,true] = 1 := by
  have ha : coeff b w [false,false] = 0 := by
    apply mul_left_cancel₀ (show (2:k) ≠ 0 by decide)
    rw [pure b k w,hx,zero_mul,mul_zero]
  have e (i : k) : coeff b w [false,true] * diff (h.d true) i +
      coeff b w [false,false,true] = 1 := by
    have he := hv (label i)
    rw [formula h hb, predict, pos_v, hx, add_zero, ← χ1] at he
    have eq := χinj (mul_right_cancel₀ (vne _) he)
    simpa only [read,hx,hy,ha,h.sum,Bool.false_eq_true,ite_true,ite_false,zero_mul,
      mul_zero,zero_add,add_zero,mul_one] using eq
  have ht : diff (h.d true) ((0:k)-1) - diff (h.d true) 0 = 1 := by
    change diff (diff (h.d true)) 0 = _
    rw [diff2,h.sum]
    rfl
  have hxy : coeff b w [false,true] = 0 := by
    linear_combination e (0-1) - e 0 - coeff b w [false,true] * ht
  exact ⟨hxy, by simpa only [hxy,zero_mul,zero_add] using e 0⟩

theorem reduce (b : Basis15) (p : Loop) (l : List Bool) :
    PadicInt.toZMod (b.proBetti O 3 p l) = coeff b p l := by
  have e := ZHat.mod_prime three (b.proBetti ZHat 3 p l)
  rw [← b.map_proBetti (ZHat.continuous_proj three),Series.map_apply]
  change PadicInt.toZMod (b.proBetti ZHat 3 p l three) = b.proBetti (ZMod three.val) 3 p l
  rw [← e,← Series.map_apply, b.map_proBetti (ZHat.continuous_mod _)]

abbrev delta (g : GK K) (p : Loop) : Loop := (ProPath.galK base base g p).trans p.symm

theorem no_linear (b : Basis15) (hb : Aligned b) (g : GK K) (hg : Kummer.FixMu (liftGQ g))
    (p : Loop) (i : Bool) : b.proBetti O 3 (delta g p) [i] = 0 := by
  have e : b.proBetti O 3 (p.trans p.symm) [i] = 0 := by simp
  rw [b.proBetti_trans,Series.mul_singleton,b.aug_proBetti,b.aug_proBetti] at e
  rw [delta,b.proBetti_trans,Series.mul_singleton,b.aug_proBetti,b.aug_proBetti,
    fixed_letter b hb hg (ProPath.galK_rel base base g p (galRes_liftGQ _))]
  exact e

/-- A statement on the actual p-adic coefficients, with all geometric and
arithmetic witnesses discharged. It works for every lift of the first meridian. -/
theorem readout (b : Basis15) (hb : Aligned b) :
    ∃ g : GK K, Kummer.FixMu (liftGQ g) ∧
    (∀ (p : Loop) (i : Bool), b.proBetti O 3 (delta g p) [i] = 0) ∧
    ∀ p : Loop, b.proBetti O 3 p [false] = 1 →
      let f := b.proBetti O 3 (delta g p)
      PadicInt.toZMod (f [false,true]) = 0 ∧ PadicInt.toZMod (f [false,false,true]) = 1 := by
  obtain ⟨g,hg,hd⟩ := exists_detector
  obtain ⟨h⟩ := phases b hb
  refine ⟨g,hg,no_linear b hb g hg,?_⟩
  intro p hp
  have he (i) : coeff b (delta g p) [i] = 0 := by
    rw [← reduce,no_linear b hb g hg, map_zero]
    rfl
  have hp' : coeff b p [false] = 1 := by rw [← reduce,hp,map_one]; rfl
  dsimp only
  rw [reduce,reduce]
  apply extract h hb _ (he _) (he _)
  intro u
  exact (hd p u Kummer.z (by rw [layer b hb,hp',χ1])).2

theorem exists_readout :
    ∃ (b : Basis15) (g : GK K), Aligned b ∧ Kummer.FixMu (liftGQ g) ∧
    ∀ p : Loop, b.proBetti O 3 p [false] = 1 →
      let f := b.proBetti O 3 (delta g p)
      (∀ i, f [i] = 0) ∧ PadicInt.toZMod (f [false,true]) = 0 ∧
        PadicInt.toZMod (f [false,false,true]) = 1 := by
  obtain ⟨b,hb⟩ := aligned_basis
  obtain ⟨g,hg,hl,hr⟩ := readout b hb
  exact ⟨b,g,hb,hg,fun p hp => ⟨hl p,hr p hp⟩⟩

end Cyclotomic15.Nine

#print axioms Cyclotomic15.Nine.formula
#print axioms Cyclotomic15.Nine.readout
#print axioms Cyclotomic15.Nine.exists_readout
