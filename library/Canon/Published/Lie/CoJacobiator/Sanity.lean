/-
Tests for the co-Jacobi expression of a cobracket.
-/
import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Published.Lie.CoJacobiator
import Mathlib.Tactic

/-!
# Tests for the co-Jacobi expression of a cobracket

* The expression of a map with values in the multiples of one tensor `a ⊗ b`.
* Duality: three linear forms take on the co-Jacobi expression the value of the Jacobi sum of the
  dual bracket, which sends two linear forms `f` and `g` to `(f ⊗ g) ∘ δ`.
* For an antisymmetric map the expression vanishes if and only if the map satisfies the co-Jacobi
  identity in its Leibniz form, so that the cobracket of a Lie bialgebra has the expression `0`.
* The antisymmetric map of a three-dimensional space with `e₂ ↦ e₀ ∧ e₁`, `e₀ ↦ e₂ ∧ e₀` and
  `e₁ ↦ 0` has a co-Jacobi expression that is not `0`.
-/

namespace Published.Lie.CoJacobiatorSanity

open TensorProduct

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The cyclic permutation of the three factors of a tensor. -/
theorem cyclicPerm_tmul (a b c : L) :
    cyclicPerm (a ⊗ₜ[R] b ⊗ₜ[R] c) = c ⊗ₜ[R] a ⊗ₜ[R] b := by
  simp [cyclicPerm]

/-- The co-Jacobi expression of a map whose values are multiples of one tensor. -/
theorem coJacobiator_smulRight (f : Module.Dual R L) (a b x : L) :
    coJacobiator (f.smulRight (a ⊗ₜ[R] b)) x =
      (f x * f a) • (a ⊗ₜ[R] b ⊗ₜ[R] b + b ⊗ₜ[R] a ⊗ₜ[R] b + b ⊗ₜ[R] b ⊗ₜ[R] a) := by
  simp only [coJacobiator, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, map_smul, LinearMap.rTensor_tmul, ← TensorProduct.smul_tmul',
    cyclicPerm_tmul, smul_smul, smul_add]

/-- The bracket of two linear forms that is dual to a linear map from `L` to `L ⊗ L`. -/
def dualBracket (δ : L →ₗ[R] L ⊗[R] L) (f g : Module.Dual R L) : Module.Dual R L :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map f g ∘ₗ δ

/-- **Duality**: three linear forms take on the co-Jacobi expression the value of the Jacobi sum of
the dual bracket. -/
theorem dual_jacobi (δ : L →ₗ[R] L ⊗[R] L) (f g h : Module.Dual R L) (x : L) :
    LinearMap.mul' R R (TensorProduct.map (LinearMap.mul' R R ∘ₗ TensorProduct.map f g) h
        (coJacobiator δ x)) =
      (dualBracket δ (dualBracket δ f g) h + dualBracket δ (dualBracket δ g h) f +
        dualBracket δ (dualBracket δ h f) g) x := by
  have hr : ∀ (f g h : Module.Dual R L) (t : L ⊗[R] L ⊗[R] L),
      LinearMap.mul' R R (TensorProduct.map (LinearMap.mul' R R ∘ₗ TensorProduct.map f g) h
        (cyclicPerm t)) =
      LinearMap.mul' R R (TensorProduct.map (LinearMap.mul' R R ∘ₗ TensorProduct.map g h) f t) := by
    intro f g h t
    have h1 : LinearMap.mul' R R ∘ₗ TensorProduct.map (LinearMap.mul' R R ∘ₗ
        TensorProduct.map f g) h ∘ₗ cyclicPerm =
        LinearMap.mul' R R ∘ₗ TensorProduct.map (LinearMap.mul' R R ∘ₗ TensorProduct.map g h) f := by
      ext a b c
      simp [cyclicPerm_tmul]
      ring
    exact LinearMap.congr_fun h1 t
  have hd : ∀ (f g h : Module.Dual R L), 
      LinearMap.mul' R R (TensorProduct.map (LinearMap.mul' R R ∘ₗ TensorProduct.map f g) h
        (δ.rTensor L (δ x))) = dualBracket δ (dualBracket δ f g) h x := by
    intro f g h
    have h1 : TensorProduct.map (LinearMap.mul' R R ∘ₗ TensorProduct.map f g) h ∘ₗ δ.rTensor L =
        TensorProduct.map (dualBracket δ f g) h := by
      ext a b
      simp [dualBracket]
    exact congrArg (LinearMap.mul' R R) (LinearMap.congr_fun h1 (δ x))
  simp only [coJacobiator, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add,
    hr, hd]

/-- For an antisymmetric map the co-Jacobi expression vanishes if and only if the map satisfies the
co-Jacobi identity in its Leibniz form. -/
theorem coJacobiator_eq_zero_iff (δ : L →ₗ[R] L ⊗[R] L)
    (hδ : (TensorProduct.comm R L L).toLinearMap ∘ₗ δ = -δ) :
    coJacobiator δ = 0 ↔
      δ.lTensor L ∘ₗ δ = (TensorProduct.assoc R L L L).toLinearMap ∘ₗ δ.rTensor L ∘ₗ δ +
        (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
          (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ
            (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ δ.lTensor L ∘ₗ δ := by
  have h1 : ∀ x, (TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x)) =
      -cyclicPerm (δ.rTensor L (δ x)) := by
    intro x
    have h2 : (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ δ.lTensor L ∘ₗ
        (TensorProduct.comm R L L).toLinearMap = cyclicPerm ∘ₗ δ.rTensor L := by
      ext a b
      simp [cyclicPerm]
    have h3 := LinearMap.congr_fun h2 (δ x)
    have h4 := LinearMap.congr_fun hδ x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.neg_apply] at h3 h4
    rw [h4, map_neg, map_neg] at h3
    rw [← h3, neg_neg]
  have h5 : ∀ x, (TensorProduct.comm R L L).toLinearMap.rTensor L
      (cyclicPerm (δ.rTensor L (δ x))) = -cyclicPerm (cyclicPerm (δ.rTensor L (δ x))) := by
    intro x
    have h6 : (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ cyclicPerm =
        cyclicPerm ∘ₗ cyclicPerm ∘ₗ (TensorProduct.comm R L L).toLinearMap.rTensor L := by
      ext a b c
      simp [cyclicPerm]
    have h7 := LinearMap.congr_fun h6 (δ.rTensor L (δ x))
    have h8 : (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ δ.rTensor L = -δ.rTensor L := by
      rw [← LinearMap.rTensor_comp, hδ, LinearMap.rTensor_neg]
    have h9 := LinearMap.congr_fun h8 (δ x)
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h7 h9
    rw [h7, h9, map_neg, map_neg]
  simp only [LinearMap.ext_iff]
  refine forall_congr' fun x => ?_
  rw [← (TensorProduct.assoc R L L L).symm.injective.eq_iff]
  simp only [coJacobiator, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, map_add, LinearEquiv.symm_apply_apply, h1, h5, map_neg, neg_neg,
    LinearMap.zero_apply]
  constructor
  · intro h
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  · intro h
    rw [add_right_comm, ← h, neg_add_cancel]

/-- The cobracket of a Lie bialgebra has the co-Jacobi expression `0`. -/
theorem lieBialgebra {L : Type*} [LieRing L] [LieAlgebra R L] (B : LieBialgebra R L) :
    coJacobiator B.cobracket = 0 := by
  refine (coJacobiator_eq_zero_iff _ (LinearMap.ext fun x => ?_)).2 B.coJacobi
  refine Submodule.span_induction (p := fun t _ => TensorProduct.comm R L L t = -t) ?_ ?_ ?_ ?_
    (B.cobracket_mem_span x)
  · rintro _ ⟨a, b, rfl⟩
    simp
  · simp
  · intro s t _ _ hs ht
    rw [map_add, hs, ht, neg_add]
  · intro r t _ ht
    rw [map_smul, ht, smul_neg]

/-- The antisymmetric map on `ℚ³` with `e₂ ↦ e₀ ∧ e₁`, `e₀ ↦ e₂ ∧ e₀` and `e₁ ↦ 0`. -/
def exampleMap : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) :=
  (LinearMap.proj 2).smulRight
      (Pi.single 0 1 ⊗ₜ Pi.single 1 1 - Pi.single 1 1 ⊗ₜ Pi.single 0 1) +
    (LinearMap.proj 0).smulRight
      (Pi.single 2 1 ⊗ₜ Pi.single 0 1 - Pi.single 0 1 ⊗ₜ Pi.single 2 1)

/-- The example is antisymmetric. -/
theorem comm_exampleMap :
    (TensorProduct.comm ℚ (Fin 3 → ℚ) (Fin 3 → ℚ)).toLinearMap ∘ₗ exampleMap = -exampleMap := by
  refine LinearMap.ext fun x => ?_
  simp [exampleMap, smul_sub]
  abel

/-- The co-Jacobi expression of the example has a value with the coordinate `1` at
`e₀ ⊗ e₁ ⊗ e₂`, so that the example is not a cobracket. -/
theorem coJacobiator_exampleMap :
    LinearMap.mul' ℚ ℚ (TensorProduct.map (LinearMap.mul' ℚ ℚ ∘ₗ
      TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 1)) (LinearMap.proj 2)
        (coJacobiator exampleMap (Pi.single 2 1))) = 1 := by
  simp [coJacobiator, exampleMap, cyclicPerm, TensorProduct.sub_tmul]

end Published.Lie.CoJacobiatorSanity
