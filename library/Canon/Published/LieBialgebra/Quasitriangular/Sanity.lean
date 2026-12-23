/-
Tests of the Drinfeld–Yetter modules of a quasitriangular Lie bialgebra.
-/
import Canon.Lemmas.Algebra.Lie.Bialgebra.Affine
import Canon.Lemmas.Algebra.Lie.Bialgebra.OfAbelian
import Canon.Published.LieBialgebra.Quasitriangular
import Canon.Published.LieBialgebra.TensorProduct
import Mathlib

/-!
# Tests of the Drinfeld–Yetter modules of a quasitriangular Lie bialgebra

The coaction is computed, in general and in two examples, one of which is not triangular. The
Drinfeld double acts through a homomorphism to the Lie algebra, the operator `Ω` is `r + rᵒᵖ`, and
the morphisms and tensor products are those of the modules of the Lie algebra.
-/

namespace Published.LieBialgebra.QuasitriangularSanity

open DrinfeldYetterModule TensorProduct

variable {R L V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {B : LieBialgebra R L}
  {r : L ⊗[R] L} [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]

/-- Value. For `r = ∑ i, a i ⊗ b i` the coaction sends `v` to `∑ i, a i ⊗ b i · v`. -/
theorem coaction_sum {ι : Type*} [Fintype ι] {a b : ι → L}
    (h : B.IsQuasitriangular (∑ i, a i ⊗ₜ[R] b i)) (v : V) :
    (ofQuasitriangular h V).coaction v = ∑ i, a i ⊗ₜ ⁅b i, v⁆ := by
  simp [ofQuasitriangular, actionMap]

/-- Property. A linear form `φ` acts through the coaction as `(φ ⊗ 1) r`. So the Drinfeld double
acts through the homomorphism `x + φ ↦ x + (φ ⊗ 1) r` to the Lie algebra. -/
theorem contract_coaction (h : B.IsQuasitriangular r) (φ : Module.Dual R L) (v : V) :
    TensorProduct.lid R V (φ.rTensor V ((ofQuasitriangular h V).coaction v)) =
      ⁅TensorProduct.lid R L (φ.rTensor L r), v⁆ := by
  obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq r
  simp [coaction_sum, sum_lie]

/-- Property. The operator `Ω` is `r + rᵒᵖ`. -/
theorem casimir_sum {ι : Type*} [Fintype ι] {a b : ι → L}
    (h : B.IsQuasitriangular (∑ i, a i ⊗ₜ[R] b i)) (v : V) (w : W) :
    (ofQuasitriangular h V).casimir (ofQuasitriangular h W) (v ⊗ₜ w) =
      ∑ i, (⁅a i, v⁆ ⊗ₜ ⁅b i, w⁆ + ⁅b i, v⁆ ⊗ₜ ⁅a i, w⁆) := by
  simp [casimir, coaction_sum, actionMap, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    Finset.sum_add_distrib, add_comm]

/-- Property. The morphisms are the homomorphisms of modules of the Lie algebra. -/
theorem isHom_iff (h : B.IsQuasitriangular r) (f : V →ₗ[R] W) :
    IsHom LieHom.id (ofQuasitriangular h V) (ofQuasitriangular h W) f ↔
      ∀ (x : L) (v : V), f ⁅x, v⁆ = ⁅x, f v⁆ := by
  refine ⟨fun hf => hf.map_lie, fun hf => ⟨hf, LinearMap.ext fun v => ?_⟩⟩
  obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq r
  simp [coaction_sum, hf]

/-- Property. A tensor product of modules of the Lie algebra is the tensor product of the
Drinfeld–Yetter modules. -/
theorem coaction_tensor (h : B.IsQuasitriangular r) :
    (ofQuasitriangular h (V ⊗[R] W)).coaction =
      ((ofQuasitriangular h V).tensor (ofQuasitriangular h W)).coaction := by
  obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq r
  refine TensorProduct.ext' fun v w => ?_
  simp [coaction_sum, tensor, tensorCoaction_tmul, TensorProduct.LieModule.lie_tmul_right,
    tmul_add, tmul_sum, sum_tmul, Finset.sum_add_distrib]

/-- Property. On a trivial module the coaction is zero. -/
theorem coaction_eq_zero [LieModule.IsTrivial L V] (h : B.IsQuasitriangular r) :
    (ofQuasitriangular h V).coaction = 0 := by
  obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq r
  exact LinearMap.ext fun v => by simp [coaction_sum, trivial_lie_zero]

open AffineDerivationExample AffineDerivationExample.AffineLie

/-- The coboundary structure of `x ∧ y` on the affine Lie algebra is triangular. -/
theorem isQuasitriangular_jordanian : jordanian.IsQuasitriangular wedge := by
  refine ⟨jordanian_isCoboundary.2, ?_⟩
  simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter, wedge, lie_x_y, lie_y_x,
    TensorProduct.tmul_sub, TensorProduct.sub_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

/-- Example. The adjoint module of this Lie bialgebra. -/
theorem coaction_jordanian :
    (ofQuasitriangular isQuasitriangular_jordanian AffineLie).coaction x = -(x ⊗ₜ y) ∧
      (ofQuasitriangular isQuasitriangular_jordanian AffineLie).coaction y = -(y ⊗ₜ y) := by
  simp [ofQuasitriangular, actionMap, wedge, lie_x_y, lie_y_x, TensorProduct.tmul_neg]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On the endomorphisms of the line, with the zero cobracket, the symmetric tensor `1 ⊗ 1` is a
quasitriangular structure. -/
theorem isQuasitriangular_one :
    (LieBialgebra.zero ℚ (Module.End ℚ ℚ)).IsQuasitriangular (1 ⊗ₜ 1) := by
  refine ⟨LinearMap.ext fun x => ?_, ?_⟩
  · simp [TensorProduct.LieModule.lie_tmul_right, LieRing.of_associative_ring_bracket]
  · simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter]

/-- Example. Here the coaction on the line is `v ↦ 1 ⊗ v`. The structure `-1 ⊗ 1` on the same Lie
bialgebra gives the opposite coaction, so the Drinfeld–Yetter module depends on `r`. -/
theorem coaction_one (h : (LieBialgebra.zero ℚ (Module.End ℚ ℚ)).IsQuasitriangular (1 ⊗ₜ 1))
    (v : ℚ) : (ofQuasitriangular h ℚ).coaction v = 1 ⊗ₜ v := by
  simp [ofQuasitriangular, actionMap]

end Published.LieBialgebra.QuasitriangularSanity
