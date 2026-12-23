/-
Tests for the comparison of tensor products along a twist of the coproduct.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Ring.Action.ConjAct
import Canon.Published2.DrinfeldCategory.TwistComparison
import Canon.Published2.DrinfeldDeformation.TensorComparison

/-!
# Tests for `tensorComparison`

* `tensorComparison_one`: if the isomorphism respects the coproducts, so that the twist is `1`, then
  the comparison is the identity of `(V ⊗ W)[[h]]`.
* `rTensorHom_tensorComparison`, `lTensorHom_tensorComparison`: it is natural in both modules.
* `tensorComparison_eq_twistTensorIso`: for modules of a Lie algebra it is the comparison of
  `Published2.DrinfeldCategory.twistTensorIso`.
* `exists_conj_twist`, `tensorComparison_comp_conj`: the conjugation with an invertible element `u`
  carries the coproduct to its twist by `J = Δ(u) (u ⊗ u)⁻¹`.  The action of `u` is an isomorphism
  from every module to its deformation, and the comparison carries `u ⊗ u` to the action of `u` on
  the tensor product.
-/

namespace Published2.DrinfeldDeformation.TensorComparisonSanity

universe u v w

open CategoryTheory PowerSeries Hadic TopologicallyFreeModule

open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {B : Type w} [Ring B]
  [Algebra k⟦X⟧ B] (ψ : A ≃ₐ[k⟦X⟧] B) {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B}

private theorem ofSeries_tensorAction_one (X Y : TopologicallyFreeModule k B) :
    FormalHom.ofSeries (FormalSeries.toPowerSeries
      (tensorAction X Y ↑(1 : (completedTensor k B B)ˣ))) = FormalHom.const LinearMap.id := by
  rw [Units.val_one, map_one, map_one, FormalHom.ofSeries_one]

/-- If the isomorphism respects the coproducts, the comparison is the identity of `(V ⊗ W)[[h]]`. -/
theorem tensorComparison_one
    (h : ∀ a, completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ a) = ↑(1 : (completedTensor k B B)ˣ)⁻¹ *
      Δ' (ψ a) * ↑(1 : (completedTensor k B B)ˣ))
    (h' : ∀ a, completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ a) = Δ' (ψ a))
    (X Y : TopologicallyFreeModule k B) :
    tensorComparison ψ 1 h X Y = restrictTensorIso ψ.toAlgHom h' X Y :=
  Iso.ext (Subtype.ext (ofSeries_tensorAction_one X Y))

variable (J : (completedTensor k B B)ˣ)
  (h : ∀ a, completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ a) = ↑J⁻¹ * Δ' (ψ a) * ↑J)

/-- The comparison is natural in the first module. -/
theorem rTensorHom_tensorComparison {X X' : TopologicallyFreeModule k B} (f : X ⟶ X')
    (Y : TopologicallyFreeModule k B) :
    rTensorHom Δ ((deformEquivalence ψ).functor.map f) (deform ψ Y) ≫
        (tensorComparison ψ J h X' Y).hom =
      (tensorComparison ψ J h X Y).hom ≫
        (deformEquivalence ψ).functor.map (rTensorHom Δ' f Y) := by
  apply Subtype.ext
  exact (intertwines_rTensor Y f.2 ↑J).symm

/-- The comparison is natural in the second module. -/
theorem lTensorHom_tensorComparison (X : TopologicallyFreeModule k B)
    {Y Y' : TopologicallyFreeModule k B} (f : Y ⟶ Y') :
    lTensorHom Δ (deform ψ X) ((deformEquivalence ψ).functor.map f) ≫
        (tensorComparison ψ J h X Y').hom =
      (tensorComparison ψ J h X Y).hom ≫
        (deformEquivalence ψ).functor.map (lTensorHom Δ' X f) := by
  apply Subtype.ext
  exact (intertwines_lTensor X f.2 ↑J).symm

/-- For modules of a Lie algebra `g` the comparison along a twisted coproduct of `U(g)[[h]]` is that
of `twistTensorIso`, whose twist `F` is the inverse of `J`. -/
theorem tensorComparison_eq_twistTensorIso {k g : Type u} [CommRing k] [LieRing g] [LieAlgebra k g]
    {Δ Δ₀ : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
        (FormalSeries (UniversalEnvelopingAlgebra k g))}
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    (hΔ : ∀ x : FormalSeries (UniversalEnvelopingAlgebra k g),
      FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        F.1 * PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom x * F⁻¹.1)
    (J : (completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
      (FormalSeries (UniversalEnvelopingAlgebra k g)))ˣ)
    (hJ : FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) J = F⁻¹.1)
    (h : ∀ x, completedTensorMap k AlgEquiv.refl.toAlgHom AlgEquiv.refl.toAlgHom (Δ x) =
      ↑J⁻¹ * Δ₀ x * ↑J)
    (X Y : TopologicallyFreeLieModule k g) :
    (tensorComparison AlgEquiv.refl J h (DrinfeldCategory.envelopingModule.obj X)
        (DrinfeldCategory.envelopingModule.obj Y)).hom.1 =
      (DrinfeldCategory.twistTensorIso hΔ X Y).hom.1 := by
  have e : tensorAction (DrinfeldCategory.envelopingModule.obj X)
      (DrinfeldCategory.envelopingModule.obj Y) J.1 =
        DrinfeldCategory.extendSeries (TopologicallyFreeLieModule.act₂ X Y)
          (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) J.1) :=
    DrinfeldCategory.tensorLift_completedTensorMap X Y J.1
  change FormalHom.ofSeries (FormalSeries.toPowerSeries
    (tensorAction (DrinfeldCategory.envelopingModule.obj X)
      (DrinfeldCategory.envelopingModule.obj Y) J.1)) = _
  rw [e, hJ]
  rfl

/-! ### Conjugation with an invertible element -/

variable (u : Bˣ)

/-- The conjugation with an invertible element `u`. -/
noncomputable def conj : B ≃ₐ[k⟦X⟧] B :=
  MulSemiringAction.toAlgEquiv k⟦X⟧ B (ConjAct.toConjAct u)

theorem conj_apply (b : B) : conj (k := k) u b = ↑u * b * ↑u⁻¹ :=
  rfl

/-- The invertible element `u ⊗ u`. -/
noncomputable def pair : (completedTensor k B B)ˣ where
  val := tmul k ↑u ↑u
  inv := tmul k ↑u⁻¹ ↑u⁻¹
  val_inv := by rw [tmul_mul_tmul, Units.mul_inv, tmul_one_one]
  inv_val := by rw [tmul_mul_tmul, Units.inv_mul, tmul_one_one]

/-- The tensor square of the conjugation with `u` is the conjugation with `u ⊗ u`. -/
theorem completedTensorMap_conj (z : completedTensor k B B) :
    completedTensorMap k (conj u).toAlgHom (conj u).toAlgHom z =
      conj (k := k) (pair (k := k) u) z := by
  have h : completedTensorMap k (conj u).toAlgHom (conj u).toAlgHom =
      (conj (k := k) (pair (k := k) u)).toAlgHom := by
    apply completedTensor_algHom_ext
    · intro a
      have h₁ : (conj (k := k) (pair (k := k) u)).toAlgHom (tmul k a (1 : B)) =
          tmul k u.val u.val * tmul k a (1 : B) * tmul k (u⁻¹).val (u⁻¹).val := rfl
      rw [inl_apply, completedTensorMap_tmul, h₁, tmul_mul_tmul, tmul_mul_tmul, mul_one,
        Units.mul_inv, map_one]
      rfl
    · intro b
      have h₁ : (conj (k := k) (pair (k := k) u)).toAlgHom (tmul k (1 : B) b) =
          tmul k u.val u.val * tmul k (1 : B) b * tmul k (u⁻¹).val (u⁻¹).val := rfl
      rw [inr_apply, completedTensorMap_tmul, h₁, tmul_mul_tmul, tmul_mul_tmul, mul_one,
        Units.mul_inv, map_one]
      rfl
  exact DFunLike.congr_fun h z

/-- The twist `J = Δ(u) (u ⊗ u)⁻¹`. -/
noncomputable def conjTwist (Δ' : B →ₐ[k⟦X⟧] completedTensor k B B) : (completedTensor k B B)ˣ :=
  Units.map (Δ' : B →* completedTensor k B B) u * (pair u)⁻¹

private theorem conj_eq_conj_conj {R : Type*} [Ring R] (p d : Rˣ) (x : R) :
    ↑p * x * ↑p⁻¹ = ↑(d * p⁻¹)⁻¹ * (↑d * x * ↑d⁻¹) * ↑(d * p⁻¹) := by
  simp [mul_assoc]

/-- The conjugation with `u` carries the coproduct to its twist by `J`. -/
theorem completedTensorMap_conj_comul (Δ' : B →ₐ[k⟦X⟧] completedTensor k B B) (b : B) :
    completedTensorMap k (conj u).toAlgHom (conj u).toAlgHom (Δ' b) =
      ↑(conjTwist u Δ')⁻¹ * Δ' (conj (k := k) u b) * ↑(conjTwist u Δ') := by
  rw [completedTensorMap_conj, conj_apply, conj_apply, map_mul, map_mul]
  exact conj_eq_conj_conj (pair u) (Units.map (Δ' : B →* completedTensor k B B) u) (Δ' b)

/-- The action of `u`, from a module to its deformation along the conjugation with `u`. -/
noncomputable def actionHom (X : TopologicallyFreeModule k B) : X ⟶ deform (conj u) X :=
  ⟨FormalHom.ofSeries (FormalSeries.toPowerSeries (X.ρ u)), fun b =>
    intertwines_ofSeries (a' := X.ρ (conj (k := k) u b)) (by
      rw [← map_mul, ← map_mul, conj_apply, mul_assoc _ _ (u : B), Units.inv_mul, mul_one])⟩

private theorem comp_tensorAction_conjTwist (Δ' : B →ₐ[k⟦X⟧] completedTensor k B B)
    (X Y : TopologicallyFreeModule k B) :
    FormalHom.comp (FormalHom.comp
        (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction X Y ↑(conjTwist u Δ'))))
        (FormalHom.lTensor X.V (FormalHom.ofSeries (FormalSeries.toPowerSeries (Y.ρ ↑u)))))
      (FormalHom.rTensor Y.V (FormalHom.ofSeries (FormalSeries.toPowerSeries (X.ρ ↑u)))) =
    FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction X Y (Δ' ↑u))) := by
  have h : Δ' ↑u = ↑(conjTwist u Δ') * tmul k u.val u.val := by
    have h' : conjTwist u Δ' * pair u = Units.map (Δ' : B →* completedTensor k B B) u :=
      inv_mul_cancel_right _ _
    exact (congrArg Units.val h').symm
  rw [h, map_mul, tensorAction_tmul, (commute_map_rTensor_map_lTensor (X.ρ ↑u) (Y.ρ ↑u)).eq,
    ← mul_assoc, map_mul, map_mul, toPowerSeries_map_rTensor, toPowerSeries_map_lTensor,
    FormalHom.ofSeries_mul, FormalHom.ofSeries_mul, FormalHom.rTensor_ofSeries,
    FormalHom.lTensor_ofSeries]

/-- The comparison carries the action of `u` on both factors to the action of `u` on the tensor
product. -/
theorem actionHom_comp_tensorComparison (Δ' : B →ₐ[k⟦X⟧] completedTensor k B B)
    (X Y : TopologicallyFreeModule k B) :
    rTensorHom Δ' (actionHom u X) Y ≫ lTensorHom Δ' (deform (conj u) X) (actionHom u Y) ≫
        (tensorComparison (conj u) (conjTwist u Δ') (completedTensorMap_conj_comul u Δ') X Y).hom =
      actionHom u (tensorObj Δ' X Y) :=
  Subtype.ext (comp_tensorAction_conjTwist u Δ' X Y)

end Published2.DrinfeldDeformation.TensorComparisonSanity
