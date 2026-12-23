import Canon.Other.Proofs.QuantumGroup.NegativeHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Serre
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.RingTheory.LaurentSeries

/-!
# Lusztig's bilinear form on `f`

The symmetric form with `(1, 1) = 1` and `(θ_i * x, y) = (1 - q_i ^ 2)⁻¹ * (x, e'_i y)`. It
descends to `f` because the operators `e'_i` satisfy the quantum Serre relations.
-/

noncomputable section

open MulOpposite

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

section Operators

open scoped Classical

/-- The representation of the free algebra by upper triangular matrices over itself that encodes
the skew derivation at `m`. -/
def freeSkewHom (D : CartanDatum I) (m : I) :
    FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (FreeAlgebra (RatFunc ℚ) I) :=
  FreeAlgebra.lift (RatFunc ℚ) fun l =>
    skewMatrix ((qVar ^ (-D.dot m l) : (RatFunc ℚ)ˣ) : RatFunc ℚ) (if l = m then 1 else 0)
      (FreeAlgebra.ι (RatFunc ℚ) l)

lemma freeSkewHom_lower (m : I) (a : FreeAlgebra (RatFunc ℚ) I) :
    freeSkewHom D m a 1 0 = 0 ∧ freeSkewHom D m a 1 1 = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 i => simp [freeSkewHom, skewMatrix]
  | mul a b ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The free algebra acts on `f` on the right by the operators `e'_i`. -/
def freePeel (D : CartanDatum I) :
    FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] (Module.End (RatFunc ℚ) (NegativeHalf D))ᵐᵒᵖ :=
  FreeAlgebra.lift (RatFunc ℚ) fun i => op (skewDerivation i)

lemma freePeel_mul_apply (a b : FreeAlgebra (RatFunc ℚ) I) (z : NegativeHalf D) :
    (freePeel D (a * b)).unop z = (freePeel D b).unop ((freePeel D a).unop z) := by
  simp

/-- The commutation of the operators with left multiplication by a generator. -/
lemma freePeel_theta_mul (a : FreeAlgebra (RatFunc ℚ) I) (m : I) (z : NegativeHalf D) :
    (freePeel D a).unop (theta m * z) =
      theta m * (freePeel D (freeSkewHom D m a 0 0)).unop z +
        (freePeel D (freeSkewHom D m a 0 1)).unop z := by
  induction a using FreeAlgebra.induction generalizing z with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 l =>
    by_cases h : l = m
    · subst h
      simp [freePeel, freeSkewHom, skewMatrix, skewDerivation_mul, add_comm]
    · simp [freePeel, freeSkewHom, skewMatrix, skewDerivation_mul, h, Ne.symm h, D.dot_comm m l]
  | mul a b ha hb =>
    rw [freePeel_mul_apply, ha, map_add, hb, map_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_two, (freeSkewHom_lower m b).1,
      (freeSkewHom_lower m b).2]
    abel
  | add a b ha hb =>
    simp only [map_add, unop_add, LinearMap.add_apply, ha, hb, Matrix.add_apply, mul_add]
    abel

lemma freePeel_one_eq (a : FreeAlgebra (RatFunc ℚ) I) :
    (freePeel D a).unop 1 = FreeAlgebra.algebraMapInv a • (1 : NegativeHalf D) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i => simp [freePeel, FreeAlgebra.algebraMapInv]
  | mul a b ha hb =>
    rw [freePeel_mul_apply, ha, map_smul, hb, map_mul, smul_smul]
  | add a b ha hb => simp [ha, hb, add_smul]

lemma quantumSerre_freePeel {i j : I} (h : i ≠ j) :
    freePeel D (D.quantumSerre qVar (FreeAlgebra.ι (RatFunc ℚ)) i j) = 0 := by
  set S := D.quantumSerre qVar (FreeAlgebra.ι (RatFunc ℚ)) i j with hS
  have hskew (m : I) : ∃ c : RatFunc ℚ,
      freeSkewHom D m S 0 0 = c • S ∧ freeSkewHom D m S 0 1 = 0 := by
    rw [hS, CartanDatum.map_quantumSerre]
    simp only [freeSkewHom, FreeAlgebra.lift_ι_apply]
    rw [D.quantumSerre_skewMatrix qVar m _ h]
    exact ⟨_, rfl, rfl⟩
  have hzero : FreeAlgebra.algebraMapInv (R := RatFunc ℚ) S = 0 := by
    rw [hS, CartanDatum.map_quantumSerre]
    simp [FreeAlgebra.algebraMapInv, CartanDatum.quantumSerre]
  suffices key : ∀ y z : NegativeHalf D, (freePeel D S).unop z = 0 →
      (freePeel D S).unop (y * z) = 0 by
    apply unop_injective
    ext x
    simpa using key x 1 (by rw [freePeel_one_eq, hzero, zero_smul])
  intro y
  induction y using induction with
  | algebraMap r => intro z hz; simp [← Algebra.smul_def, hz]
  | theta m =>
    intro z hz
    obtain ⟨c, h1, h2⟩ := hskew m
    simp [freePeel_theta_mul, h1, h2, hz]
  | mul a b ha hb => intro z hz; rw [mul_assoc]; exact ha _ (hb _ hz)
  | add a b ha hb => intro z hz; simp [add_mul, ha _ hz, hb _ hz]

end Operators

/-- The constant `(θ_i, θ_i) = (1 - q_i ^ 2)⁻¹`. -/
def formWeight (D : CartanDatum I) (i : I) : RatFunc ℚ :=
  (1 - ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2)⁻¹

/-- The right action of `f` on itself by the rescaled operators `(θ_i, θ_i) • e'_i`. -/
def peel (D : CartanDatum I) :
    NegativeHalf D →ₐ[RatFunc ℚ] (Module.End (RatFunc ℚ) (NegativeHalf D))ᵐᵒᵖ :=
  lift (fun i => formWeight D i • op (skewDerivation i)) fun i j h => by
    rw [D.quantumSerre_smul_family]
    have e := quantumSerre_freePeel (D := D) h
    rw [CartanDatum.map_quantumSerre] at e
    simp only [freePeel, FreeAlgebra.lift_ι_apply] at e
    rw [e, smul_zero]

@[simp] lemma peel_theta (i : I) :
    peel D (theta i) = formWeight D i • op (skewDerivation i) := lift_theta _ _ i

/-- The augmentation of `f`, the coefficient of weight zero: every `θ_i` goes to `0`. -/
def augmentation (D : CartanDatum I) : NegativeHalf D →ₐ[RatFunc ℚ] RatFunc ℚ :=
  lift 0 fun i j _ => by simp [CartanDatum.quantumSerre]

@[simp] lemma augmentation_theta (i : I) : augmentation D (theta i) = 0 := lift_theta _ _ i

lemma peel_one (x : NegativeHalf D) : (peel D x).unop 1 = augmentation D x • 1 := by
  induction x using induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | theta i => simp
  | mul a b ha hb =>
    rw [map_mul, map_mul, unop_mul, Module.End.mul_apply, ha, map_smul, hb, smul_smul]
  | add a b ha hb => simp [ha, hb, add_smul]

/-- Lusztig's bilinear form on `f`: the symmetric form with `(1, 1) = 1`,
`(θ_i, θ_j) = δ_ij (1 - q_i ^ 2)⁻¹` and `(θ_i * x, y) = (1 - q_i ^ 2)⁻¹ * (x, e'_i y)`, which is
the form that makes multiplication adjoint to the comultiplication.




-/
def form (D : CartanDatum I) : LinearMap.BilinForm (RatFunc ℚ) (NegativeHalf D) :=
  LinearMap.mk₂ (RatFunc ℚ) (fun x y => augmentation D ((peel D x).unop y))
    (fun x x' y => by simp) (fun c x y => by simp) (fun x y y' => by simp)
    (fun c x y => by simp)

lemma form_apply (x y : NegativeHalf D) :
    form D x y = augmentation D ((peel D x).unop y) := rfl

lemma form_one_left (y : NegativeHalf D) : form D 1 y = augmentation D y := by simp [form_apply]

lemma form_one_right (x : NegativeHalf D) : form D x 1 = augmentation D x := by
  simp [form_apply, peel_one]

@[simp] lemma form_one_one : form D 1 1 = 1 := by simp [form_apply]

lemma form_theta_mul (i : I) (x y : NegativeHalf D) :
    form D (theta i * x) y = formWeight D i * form D x (skewDerivation i y) := by
  simp [form_apply]

/-- The defining adjunction on the right: `(x, θ_m * z) = (θ_m, θ_m) * (e'_m x, z)`. -/
lemma form_mul_theta (x z : NegativeHalf D) (m : I) :
    form D x (theta m * z) = formWeight D m * form D (skewDerivation m x) z := by
  classical
  suffices key : ∀ y w : NegativeHalf D,
      (∀ m z, form D w (theta m * z) = formWeight D m * form D (skewDerivation m w) z) →
      ∀ m z, form D (y * w) (theta m * z) = formWeight D m * form D (skewDerivation m (y * w)) z by
    simpa using key x 1 (fun m z => by simp [form_one_left]) m z
  intro y
  induction y using induction with
  | algebraMap r =>
    intro w hw m z
    simp [← Algebra.smul_def, hw]
    ring
  | theta n =>
    intro w hw m z
    rw [form_theta_mul, skewDerivation_mul, skewDerivation_mul, map_add, map_add,
      LinearMap.add_apply, twist_theta, twist_theta, smul_mul_assoc, smul_mul_assoc, map_smul,
      map_smul, LinearMap.smul_apply, hw, form_theta_mul, D.dot_comm m n]
    rcases eq_or_ne m n with rfl | h
    · simp
    · simp [h, Ne.symm h]
      ring
  | mul a b ha hb => intro w hw; rw [mul_assoc]; exact ha _ (hb _ hw)
  | add a b ha hb =>
    intro w hw m z
    simp [add_mul, ha _ hw, hb _ hw]
    ring

/-- The form is symmetric. -/
lemma form_comm (x y : NegativeHalf D) : form D x y = form D y x := by
  suffices key : ∀ a w : NegativeHalf D, (∀ y, form D w y = form D y w) →
      ∀ y, form D (a * w) y = form D y (a * w) by
    simpa using key x 1 (fun y => by rw [form_one_left, form_one_right]) y
  intro a
  induction a using induction with
  | algebraMap r => intro w hw y; simp [← Algebra.smul_def, hw]
  | theta i =>
    intro w hw y
    rw [form_theta_mul, form_mul_theta, hw]
  | mul a b ha hb => intro w hw; rw [mul_assoc]; exact ha _ (hb _ hw)
  | add a b ha hb => intro w hw y; simp [add_mul, ha _ hw, hb _ hw]

/-- A rational function lies in `e + q ℤ[[q]]` when its expansion at `q = 0` is a power series
with integer coefficients and constant term `e`. The expansion is the unique field map from
`ℚ(q)` to the Laurent series in a variable `t` that sends `q = qVar` to `t`.


-/
def IsCongrModQ (x : RatFunc ℚ) (e : ℤ) : Prop :=
  ∃ (φ : RatFunc ℚ →+* LaurentSeries ℚ) (f : PowerSeries ℤ),
    φ qVar = HahnSeries.single 1 1 ∧ PowerSeries.constantCoeff f = e ∧
      φ x = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) f)

/-- A subset of `f` is almost orthonormal when `(b, b') ∈ δ_{b,b'} + q ℤ[[q]]` for all its
members `b` and `b'`.


-/
def IsAlmostOrthonormal (B : Set (NegativeHalf D)) : Prop :=
  ∀ b ∈ B, IsCongrModQ (form D b b) 1 ∧ ∀ b' ∈ B, b' ≠ b → IsCongrModQ (form D b b') 0

end Canon.NegativeHalf
