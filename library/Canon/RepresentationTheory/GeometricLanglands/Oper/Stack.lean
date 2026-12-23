import Canon.AlgebraicGeometry.RanSpace.HorizontalSection
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps


noncomputable section

universe u

open TensorProduct

namespace AlgebraicGeometry

@[ext]
structure SlTwoOperForm (A : Type u) [CommRing A] where
  form : Matrix (Fin 2) (Fin 2) A
  trace_form : form.trace = 0
  isUnit_form : IsUnit (form 1 0)

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

structure SlTwoOperForm.Gauge (c : CurveCoordinate k A) (F F' : SlTwoOperForm A) where
  mat : Matrix (Fin 2) (Fin 2) A
  mat_one_zero : mat 1 0 = 0
  det_mat : mat.det = 1
  conj : F'.form * mat = mat * F.form - mat.map c.deriv

namespace SlTwoOperForm

variable {B : Type u} [CommRing B]

variable {c : CurveCoordinate k A} {F F' F'' : SlTwoOperForm A}

def Gauge.id (c : CurveCoordinate k A) (F : SlTwoOperForm A) : Gauge c F F where
  mat := 1
  mat_one_zero := Matrix.one_apply_ne (by decide)
  det_mat := Matrix.det_one
  conj := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) A).map c.deriv = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs
      exacts [c.deriv.map_one_eq_zero, map_zero c.deriv]
    rw [h1, Matrix.mul_one, Matrix.one_mul, sub_zero]

def Gauge.comp (g : Gauge c F F') (g' : Gauge c F' F'') : Gauge c F F'' where
  mat := g'.mat * g.mat
  mat_one_zero := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, g'.mat_one_zero, g.mat_one_zero, zero_mul, mul_zero,
      add_zero]
  det_mat := by rw [Matrix.det_mul, g'.det_mat, g.det_mat, mul_one]
  conj := by
    have hL : (g'.mat * g.mat).map c.deriv =
        g'.mat.map c.deriv * g.mat + g'.mat * g.mat.map c.deriv := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        map_add, Derivation.leibniz, smul_eq_mul]
      ring
    rw [hL, ← Matrix.mul_assoc, g'.conj, Matrix.sub_mul, Matrix.mul_assoc g'.mat _ g.mat, g.conj]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel

def Gauge.symm (g : Gauge c F F') : Gauge c F' F where
  mat := g.mat⁻¹
  mat_one_zero := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero, g.mat_one_zero, neg_zero,
      smul_zero]
  det_mat := by rw [Matrix.det_nonsing_inv, g.det_mat, Ring.inverse_one]
  conj := by
    have hu : IsUnit g.mat.det := by rw [g.det_mat]; exact isUnit_one
    have h1 : (1 : Matrix (Fin 2) (Fin 2) A).map c.deriv = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs
      exacts [c.deriv.map_one_eq_zero, map_zero c.deriv]
    have hL : (g.mat * g.mat⁻¹).map c.deriv =
        g.mat.map c.deriv * g.mat⁻¹ + g.mat * g.mat⁻¹.map c.deriv := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        map_add, Derivation.leibniz, smul_eq_mul]
      ring
    have hl : g.mat⁻¹ * g.mat = 1 := Matrix.nonsing_inv_mul g.mat hu
    have hr : g.mat * g.mat⁻¹ = 1 := Matrix.mul_nonsing_inv g.mat hu
    rw [hr, h1] at hL
    have hD : g.mat⁻¹.map c.deriv = -(g.mat⁻¹ * g.mat.map c.deriv * g.mat⁻¹) := by
      have h2 := congrArg (g.mat⁻¹ * ·) hL
      simp only [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, hl, Matrix.one_mul] at h2
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h2]
    have hgM : g.mat * F.form = F'.form * g.mat + g.mat.map c.deriv := by
      rw [g.conj]; abel
    calc F.form * g.mat⁻¹ = g.mat⁻¹ * (g.mat * F.form) * g.mat⁻¹ := by
          rw [← Matrix.mul_assoc g.mat⁻¹ g.mat F.form, hl, Matrix.one_mul]
      _ = _ := by
          rw [hgM, hD]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hr, Matrix.mul_one,
            sub_neg_eq_add]

def map (φ : A →+* B) (F : SlTwoOperForm A) : SlTwoOperForm B where
  form := F.form.map φ
  trace_form := by
    rw [Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply, ← map_add,
      ← Matrix.trace_fin_two, F.trace_form, map_zero]
  isUnit_form := F.isUnit_form.map φ

variable {D D' : DAlgCat c} {G G' G'' : SlTwoOperForm D.ring}

structure RelGauge (D : DAlgCat c) (G G' : SlTwoOperForm D.ring) where
  mat : Matrix (Fin 2) (Fin 2) D.ring
  mat_one_zero : mat 1 0 = 0
  det_mat : mat.det = 1
  conj : G'.form * mat = mat * G.form - mat.map D.deriv

def RelGauge.id (D : DAlgCat c) (G : SlTwoOperForm D.ring) : RelGauge D G G where
  mat := 1
  mat_one_zero := Matrix.one_apply_ne (by decide)
  det_mat := Matrix.det_one
  conj := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) D.ring).map D.deriv = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs
      exacts [by simpa only [one_mul, mul_one, left_eq_add, add_self_eq_zero] using
        D.deriv_mul 1 1, map_zero D.deriv]
    rw [h1, Matrix.mul_one, Matrix.one_mul, sub_zero]

def RelGauge.comp (g : RelGauge D G G') (g' : RelGauge D G' G'') : RelGauge D G G'' where
  mat := g'.mat * g.mat
  mat_one_zero := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, g'.mat_one_zero, g.mat_one_zero, zero_mul, mul_zero,
      add_zero]
  det_mat := by rw [Matrix.det_mul, g'.det_mat, g.det_mat, mul_one]
  conj := by
    have hL : (g'.mat * g.mat).map D.deriv =
        g'.mat.map D.deriv * g.mat + g'.mat * g.mat.map D.deriv := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        map_add, D.deriv_mul]
      ring
    rw [hL, ← Matrix.mul_assoc, g'.conj, Matrix.sub_mul, Matrix.mul_assoc g'.mat _ g.mat, g.conj]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel

def RelGauge.symm (g : RelGauge D G G') : RelGauge D G' G where
  mat := g.mat⁻¹
  mat_one_zero := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero, g.mat_one_zero, neg_zero,
      smul_zero]
  det_mat := by rw [Matrix.det_nonsing_inv, g.det_mat, Ring.inverse_one]
  conj := by
    have hu : IsUnit g.mat.det := by rw [g.det_mat]; exact isUnit_one
    have h1 : (1 : Matrix (Fin 2) (Fin 2) D.ring).map D.deriv = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs
      exacts [by simpa only [one_mul, mul_one, left_eq_add, add_self_eq_zero] using
        D.deriv_mul 1 1, map_zero D.deriv]
    have hL : (g.mat * g.mat⁻¹).map D.deriv =
        g.mat.map D.deriv * g.mat⁻¹ + g.mat * g.mat⁻¹.map D.deriv := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        map_add, D.deriv_mul]
      ring
    have hl : g.mat⁻¹ * g.mat = 1 := Matrix.nonsing_inv_mul g.mat hu
    have hr : g.mat * g.mat⁻¹ = 1 := Matrix.mul_nonsing_inv g.mat hu
    rw [hr, h1] at hL
    have hD : g.mat⁻¹.map D.deriv = -(g.mat⁻¹ * g.mat.map D.deriv * g.mat⁻¹) := by
      have h2 := congrArg (g.mat⁻¹ * ·) hL
      simp only [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, hl, Matrix.one_mul] at h2
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h2]
    have hgM : g.mat * G.form = G'.form * g.mat + g.mat.map D.deriv := by
      rw [g.conj]; abel
    calc G.form * g.mat⁻¹ = g.mat⁻¹ * (g.mat * G.form) * g.mat⁻¹ := by
          rw [← Matrix.mul_assoc g.mat⁻¹ g.mat G.form, hl, Matrix.one_mul]
      _ = _ := by
          rw [hgM, hD]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hr, Matrix.mul_one,
            sub_neg_eq_add]

def RelGauge.map (φ : D ⟶ D') (g : RelGauge D G G') :
    RelGauge D' (G.map φ.toRingHom) (G'.map φ.toRingHom) where
  mat := g.mat.map φ.toRingHom
  mat_one_zero := by rw [Matrix.map_apply, g.mat_one_zero, map_zero]
  det_mat := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, g.det_mat, map_one]
  conj := by
    have hD : (g.mat.map φ.toRingHom).map D'.deriv = (g.mat.map D.deriv).map φ.toRingHom := by
      ext i j
      exact (φ.map_deriv _).symm
    simp only [SlTwoOperForm.map]
    rw [hD, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub φ.toRingHom), g.conj]

structure AdGauge (c : CurveCoordinate k A) (F F' : SlTwoOperForm A) where
  mat : Matrix (Fin 2) (Fin 2) A
  mat_one_zero : mat 1 0 = 0
  isUnit_det : IsUnit mat.det
  scal : A
  conj : F'.form * mat = mat * F.form - mat.map c.deriv - scal • mat

def AdGauge.id (c : CurveCoordinate k A) (F : SlTwoOperForm A) : AdGauge c F F where
  mat := 1
  mat_one_zero := Matrix.one_apply_ne (by decide)
  isUnit_det := by rw [Matrix.det_one]; exact isUnit_one
  scal := 0
  conj := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) A).map c.deriv = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs
      exacts [c.deriv.map_one_eq_zero, map_zero c.deriv]
    rw [h1, Matrix.mul_one, Matrix.one_mul, sub_zero, zero_smul, sub_zero]

def AdGauge.comp (g : AdGauge c F F') (g' : AdGauge c F' F'') : AdGauge c F F'' where
  mat := g'.mat * g.mat
  mat_one_zero := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, g'.mat_one_zero, g.mat_one_zero, zero_mul, mul_zero,
      add_zero]
  isUnit_det := by rw [Matrix.det_mul]; exact g'.isUnit_det.mul g.isUnit_det
  scal := g.scal + g'.scal
  conj := by
    have hL : (g'.mat * g.mat).map c.deriv =
        g'.mat.map c.deriv * g.mat + g'.mat * g.mat.map c.deriv := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        map_add, Derivation.leibniz, smul_eq_mul]
      ring
    rw [hL, ← Matrix.mul_assoc, g'.conj, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc g'.mat _ g.mat, g.conj]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, add_smul, Matrix.mul_assoc]
    abel

def AdGauge.symm (g : AdGauge c F F') : AdGauge c F' F where
  mat := g.mat⁻¹
  mat_one_zero := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero, g.mat_one_zero, neg_zero,
      smul_zero]
  isUnit_det := Matrix.isUnit_nonsing_inv_det g.mat g.isUnit_det
  scal := -g.scal
  conj := by
    have hu := g.isUnit_det
    have h1 : (1 : Matrix (Fin 2) (Fin 2) A).map c.deriv = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs
      exacts [c.deriv.map_one_eq_zero, map_zero c.deriv]
    have hL : (g.mat * g.mat⁻¹).map c.deriv =
        g.mat.map c.deriv * g.mat⁻¹ + g.mat * g.mat⁻¹.map c.deriv := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        map_add, Derivation.leibniz, smul_eq_mul]
      ring
    have hl : g.mat⁻¹ * g.mat = 1 := Matrix.nonsing_inv_mul g.mat hu
    have hr : g.mat * g.mat⁻¹ = 1 := Matrix.mul_nonsing_inv g.mat hu
    rw [hr, h1] at hL
    have hD : g.mat⁻¹.map c.deriv = -(g.mat⁻¹ * g.mat.map c.deriv * g.mat⁻¹) := by
      have h2 := congrArg (g.mat⁻¹ * ·) hL
      simp only [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, hl, Matrix.one_mul] at h2
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h2]
    have hgM : g.mat * F.form = F'.form * g.mat + g.mat.map c.deriv + g.scal • g.mat := by
      rw [g.conj]; abel
    calc F.form * g.mat⁻¹ = g.mat⁻¹ * (g.mat * F.form) * g.mat⁻¹ := by
          rw [← Matrix.mul_assoc g.mat⁻¹ g.mat F.form, hl, Matrix.one_mul]
      _ = _ := by
          rw [hgM, hD]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc, hr, Matrix.mul_one, neg_smul, sub_neg_eq_add]

end SlTwoOperForm

def SlTwoOperForm.translate (F : SlTwoOperForm A) (μ : A) : SlTwoOperForm A where
  form := F.form + Matrix.single 0 1 (μ * Ring.inverse (F.form 1 0))
  trace_form := by
    rw [Matrix.trace_add, F.trace_form, Matrix.trace_single_eq_of_ne _ _ _ (by decide), add_zero]
  isUnit_form := by
    rw [Matrix.add_apply, Matrix.single_apply_of_row_ne (by decide), add_zero]
    exact F.isUnit_form

instance SlTwoOperForm.instAddAction : AddAction A (SlTwoOperForm A) where
  vadd μ F := F.translate μ
  zero_vadd F := SlTwoOperForm.ext <| by
    change F.form + Matrix.single 0 1 (0 * Ring.inverse (F.form 1 0)) = F.form
    rw [zero_mul, Matrix.single_zero, add_zero]
  add_vadd μ μ' F := SlTwoOperForm.ext <| by
    change F.form + Matrix.single 0 1 ((μ + μ') * Ring.inverse (F.form 1 0)) =
      F.form + Matrix.single 0 1 (μ' * Ring.inverse (F.form 1 0)) + Matrix.single 0 1
        (μ * Ring.inverse ((F.form + Matrix.single 0 1 (μ' * Ring.inverse (F.form 1 0)) :
          Matrix (Fin 2) (Fin 2) A) 1 0))
    rw [Matrix.add_apply, Matrix.single_apply_of_row_ne (by decide), add_zero, add_mul,
      Matrix.single_add, add_assoc, add_comm (Matrix.single 0 1 (μ' * _))]

end AlgebraicGeometry

namespace AddAction

variable {W V : Type*} [AddCommGroup W] [AddCommGroup V] (j : W →+ V) (P : Type*) [AddAction W P]

def inducedSetoid : Setoid (P × V) where
  r a b := ∃ w : W, a = (w +ᵥ b.1, b.2 - j w)
  iseqv :=
    { refl := fun a => ⟨0, by simp only [zero_vadd, map_zero, sub_zero]⟩
      symm := by
        rintro _ ⟨p, v⟩ ⟨w, rfl⟩
        exact ⟨-w, by simp only [neg_vadd_vadd, map_neg, sub_neg_eq_add, sub_add_cancel]⟩
      trans := by
        rintro _ _ ⟨p, v⟩ ⟨w, rfl⟩ ⟨w', rfl⟩
        exact ⟨w + w', by simp only [add_vadd, map_add, sub_sub, add_comm]⟩ }

def Induced : Type _ := Quotient (inducedSetoid j P)

variable {P} in
def Induced.mk (p : P) (v : V) : Induced j P := Quotient.mk _ (p, v)

instance Induced.instAddAction : AddAction V (Induced j P) where
  vadd v' := Quotient.map (fun x => (x.1, x.2 + v')) <| by
    rintro _ ⟨p, v⟩ ⟨w, rfl⟩
    exact ⟨w, by simp only [sub_add_eq_add_sub]⟩
  zero_vadd := Quotient.ind fun x => congrArg (Quotient.mk _) (Prod.ext rfl (add_zero x.2))
  add_vadd v v' := Quotient.ind fun x => congrArg (Quotient.mk _)
    (Prod.ext rfl (show x.2 + (v + v') = x.2 + v' + v by rw [add_comm v v', add_assoc]))

variable {j P}

def Induced.operMap {V' Y : Type*} [AddGroup V'] [AddAction V' Y] (φ : V →+ V') (push : P → Y)
    (hpush : ∀ w p, push (w +ᵥ p) = φ (j w) +ᵥ push p) : Induced j P → Y :=
  Quotient.lift (fun x => φ x.2 +ᵥ push x.1) <| by
    rintro _ ⟨p, v⟩ ⟨w, rfl⟩
    simp only [hpush, vadd_vadd, map_sub, sub_add_cancel]

def Induced.operImage {V' Y : Type*} [AddGroup V'] [AddAction V' Y] (φ : V →+ V')
    (push : P → Y) (hpush : ∀ w p, push (w +ᵥ p) = φ (j w) +ᵥ push p) : Set Y :=
  Set.range (Induced.operMap φ push hpush)

end AddAction

namespace AlgebraicGeometry

open PowerSeries

abbrev closedPointRestriction (R Z : Type*) [CommRing R] [CommRing Z] [Algebra R⟦X⟧ Z] :
    Type _ :=
  Z ⧸ Ideal.span {algebraMap R⟦X⟧ Z X}

def closedPointCoaction {k R Z H : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing Z]
    [Algebra R⟦X⟧ Z] [Algebra k Z] [IsScalarTower k R⟦X⟧ Z] [CommRing H] [Algebra k H]
    (ρ : Z →ₐ[R⟦X⟧] Z ⊗[k] H) :
    closedPointRestriction R Z →ₐ[R⟦X⟧] closedPointRestriction R Z ⊗[k] H :=
  Ideal.Quotient.liftₐ (Ideal.span {algebraMap R⟦X⟧ Z X}) ((Algebra.TensorProduct.map
    (Ideal.Quotient.mkₐ R⟦X⟧ (Ideal.span {algebraMap R⟦X⟧ Z X})) (AlgHom.id k H)).comp ρ) <| by
    have hX : algebraMap R⟦X⟧ (closedPointRestriction R Z) X = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hle : Ideal.span {algebraMap R⟦X⟧ Z X} ≤ RingHom.ker
        ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R⟦X⟧ (Ideal.span {algebraMap R⟦X⟧ Z X}))
          (AlgHom.id k H)).comp ρ) := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
        AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, hX, TensorProduct.zero_tmul]
    exact fun a ha => hle ha

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

def DAlgCat.horizontalImage {Z : DAlgCat c} {C : Type u} [CommRing C] [Algebra k C]
    (h : Z.sections (DAlgCat.curve c C)) : Subalgebra k C :=
  Algebra.adjoin k {x | ∃ (l : Module.Dual k A) (z : Z.ring),
    x = TensorProduct.lid k C (l.rTensor C (h.1 z))}

end AlgebraicGeometry
