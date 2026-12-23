/-
Tests for the fibre algebra at a point.
-/
import Canon.RingTheory.FibreAlgebra
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Tests for `Algebra.FibreAlgebra`

* The class of `z ∈ Z` is the scalar `χ z`, every element is a class, and a map out of `U` that
  takes each `z` to `χ z` factors in exactly one way.
* Over a field it is Mathlib's fibre at the kernel of the character.
* The fibre of `ℂ[X]` over itself at `X = a` is `ℂ` by evaluation, the fibre of the two by two
  matrices over `ℂ[X]` at `X = 0` is not commutative, and the fibre of `ℂ[X] / (X)` at `X = 1`
  is zero.
-/

noncomputable section

open Polynomial

namespace Algebra.FibreAlgebraSanity

variable {k Z : Type*} [CommRing k] [CommRing Z] [Algebra k Z] {U : Type*} [Ring U] [Algebra Z U]
  [Algebra k U] [IsScalarTower k Z U]

/-- The class of `z` is the scalar `χ z`. -/
theorem mk_algebraMap (χ : Z →ₐ[k] k) (z : Z) :
    FibreAlgebra.mk U χ (algebraMap Z U z) = algebraMap k (FibreAlgebra U χ) (χ z) := by
  refine ((TwoSidedIdeal.span (algebraMap Z U '' {z | χ z = 0})).ringCon.eq).2
    ((TwoSidedIdeal.rel_iff _ _ _).2 (TwoSidedIdeal.subset_span
      ⟨z - algebraMap k Z (χ z), by simp, ?_⟩))
  rw [map_sub, ← IsScalarTower.algebraMap_apply]

omit [Algebra k U] [IsScalarTower k Z U] in
/-- Every element is a class. -/
theorem mk_surjective (χ : Z →ₐ[k] k) : Function.Surjective (FibreAlgebra.mk U χ) :=
  RingCon.mk'_surjective _

omit [IsScalarTower k Z U] in
/-- A map out of `U` that takes each `z` to `χ z` factors in exactly one way. -/
theorem existsUnique_lift (χ : Z →ₐ[k] k) {B : Type*} [Ring B] [Algebra k B] (f : U →ₐ[k] B)
    (hf : ∀ z, f (algebraMap Z U z) = algebraMap k B (χ z)) :
    ∃! g : FibreAlgebra U χ →ₐ[k] B, ∀ u, g (FibreAlgebra.mk U χ u) = f u := by
  have hle : TwoSidedIdeal.span (algebraMap Z U '' {z | χ z = 0}) ≤ TwoSidedIdeal.ker f :=
    TwoSidedIdeal.span_le.2 (by
    rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, hf, show χ z = 0 from hz, map_zero])
  have hcon : (TwoSidedIdeal.span (algebraMap Z U '' {z | χ z = 0})).ringCon ≤ 
      RingCon.ker f.toRingHom := fun a b hab =>
    (TwoSidedIdeal.ringCon_le_iff.1 hle) hab
  let g : FibreAlgebra U χ →ₐ[k] B :=
    { (TwoSidedIdeal.span (algebraMap Z U '' {z | χ z = 0})).ringCon.lift f.toRingHom hcon with
      commutes' := fun c => f.commutes c }
  exact ⟨g, fun u => rfl, fun g' hg' => AlgHom.ext fun q => by
    obtain ⟨u, rfl⟩ := mk_surjective χ q
    exact hg' u⟩

/-- The fibre of `ℂ[X]` over itself at `X = a` is `ℂ`, by evaluation at `a`. -/
theorem polynomial_fibre (a : ℂ) :
    ∃ e : FibreAlgebra ℂ[X] (aeval a : ℂ[X] →ₐ[ℂ] ℂ) ≃ₐ[ℂ] ℂ,
      ∀ p, e (FibreAlgebra.mk ℂ[X] (aeval a : ℂ[X] →ₐ[ℂ] ℂ) p) = p.eval a := by
  obtain ⟨g, hg, -⟩ := existsUnique_lift (U := ℂ[X]) (aeval a : ℂ[X] →ₐ[ℂ] ℂ) (aeval a)
    fun _ => rfl
  refine ⟨AlgEquiv.ofBijective g ⟨fun x y h => ?_, fun c => ⟨FibreAlgebra.mk _ _ (C c), ?_⟩⟩,
    fun p => (hg p).trans (by simp)⟩
  · obtain ⟨p, rfl⟩ := mk_surjective _ x
    obtain ⟨q, rfl⟩ := mk_surjective _ y
    rw [hg, hg] at h
    exact (mk_algebraMap (U := ℂ[X]) _ p).trans ((congrArg _ h).trans
      (mk_algebraMap (U := ℂ[X]) _ q).symm)
  · exact (hg _).trans (by simp)

/-- The fibre of the two by two matrices over `ℂ[X]` at `X = 0` is not commutative. -/
theorem matrix_fibre_noncommutative :
    ∃ u v : Matrix (Fin 2) (Fin 2) ℂ[X],
      FibreAlgebra.mk _ (aeval (0 : ℂ) : ℂ[X] →ₐ[ℂ] ℂ) (u * v) ≠
        FibreAlgebra.mk _ (aeval (0 : ℂ) : ℂ[X] →ₐ[ℂ] ℂ) (v * u) := by
  obtain ⟨g, hg, -⟩ := existsUnique_lift (U := Matrix (Fin 2) (Fin 2) ℂ[X])
    (aeval (0 : ℂ) : ℂ[X] →ₐ[ℂ] ℂ) (aeval (0 : ℂ) : ℂ[X] →ₐ[ℂ] ℂ).mapMatrix fun p => by
      ext i j
      rcases eq_or_ne i j with rfl | h
      · simp [Matrix.algebraMap_matrix_apply]
      · simp [Matrix.algebraMap_matrix_apply, h]
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h => ?_⟩
  have h' := congrArg g h
  rw [hg, hg] at h'
  simpa using congrFun (congrFun h' 0) 0

/-- The fibre of `ℂ[X] / (X)` at `X = 1` is zero: the point is outside the support. -/
theorem quotient_fibre_subsingleton :
    Subsingleton (FibreAlgebra (ℂ[X] ⧸ Ideal.span {(X : ℂ[X])})
      (aeval (1 : ℂ) : ℂ[X] →ₐ[ℂ] ℂ)) := by
  set U := ℂ[X] ⧸ Ideal.span {(X : ℂ[X])}
  have h := mk_algebraMap (U := U) (aeval (1 : ℂ) : ℂ[X] →ₐ[ℂ] ℂ) X
  have h0 : algebraMap ℂ[X] U X = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  rw [h0, map_zero, aeval_X, map_one] at h
  exact subsingleton_of_zero_eq_one h

open scoped TensorProduct in
/-- Over a field the fibre algebra is Mathlib's fibre at the kernel of the character. -/
theorem exists_equiv_fiber {k Z U : Type*} [Field k] [CommRing Z] [Algebra k Z] [Ring U]
    [Algebra Z U] (χ : Z →ₐ[k] k) :
    ∃ (_ : (RingHom.ker χ).IsPrime) (e : FibreAlgebra U χ ≃+* (RingHom.ker χ).Fiber U),
      ∀ u, e (FibreAlgebra.mk U χ u) = 1 ⊗ₜ u := by
  have hm : (RingHom.ker χ).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k Z c, by simp⟩
  let f : U →+* (RingHom.ker χ).Fiber U := (TensorProduct.includeRight : U →ₐ[Z] _).toRingHom
  have hz : ∀ z u, f (z • u) = algebraMap Z (RingHom.ker χ).ResidueField z ⊗ₜ u := fun z u => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (_root_.TensorProduct.smul_tmul z 1 u).symm
  have hf : Function.Surjective f := fun t => by
    induction t using _root_.TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero f⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add f x y⟩
    | tmul c u =>
      obtain ⟨z, rfl⟩ := (RingHom.ker χ).bijective_algebraMap_quotient_residueField.2 c
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨z • u, hz z u⟩
  have hk : TwoSidedIdeal.span (algebraMap Z U '' {z | χ z = 0}) = TwoSidedIdeal.ker f := by
    refine le_antisymm (TwoSidedIdeal.span_le.2 ?_) fun u hu => ?_
    · rintro _ ⟨z, hz0, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, Algebra.algebraMap_eq_smul_one, hz,
        Ideal.algebraMap_residueField_eq_zero.2 hz0, _root_.TensorProduct.zero_tmul]
    · let g := LinearEquiv.ofBijective (IsScalarTower.toAlgHom Z (Z ⧸ RingHom.ker χ)
        (RingHom.ker χ).ResidueField).toLinearMap
        (RingHom.ker χ).bijective_algebraMap_quotient_residueField
      have h0 : (1 : Z ⧸ RingHom.ker χ) ⊗ₜ[Z] u = 0 :=
        (_root_.TensorProduct.congr g (.refl Z U)).injective <| (congrArg (· ⊗ₜ[Z] u) (map_one
          (algebraMap (Z ⧸ RingHom.ker χ) (RingHom.ker χ).ResidueField))).trans <|
            ((TwoSidedIdeal.mem_ker f).1 hu).trans (map_zero _).symm
      have h1 := (_root_.TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ u).symm.trans
        ((congrArg (_root_.TensorProduct.quotTensorEquivQuotSMul U (RingHom.ker χ)) h0).trans
          (map_zero _))
      refine Submodule.smul_induction_on ((Submodule.Quotient.mk_eq_zero _).1 h1)
        (fun z hz0 x _ => ?_) fun x y hx hy => TwoSidedIdeal.add_mem _ hx hy
      rw [Algebra.smul_def]
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span ⟨z, hz0, rfl⟩)
  exact ⟨hm.isPrime, (RingCon.congr (.refl U) (congrArg TwoSidedIdeal.ringCon hk)).trans
    (RingCon.quotientKerEquivOfSurjective f hf), fun u => rfl⟩

end Algebra.FibreAlgebraSanity

end
