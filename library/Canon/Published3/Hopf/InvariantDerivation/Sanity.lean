import Canon.Published3.Hopf.InvariantDerivation
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.ClassicalLanglands.Representation.Weight
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup

/-!
# Tests for left-invariant derivations

The derivation of a tangent vector is computed from the comultiplication, its value at the unit is
the tangent vector, it commutes with left translations, and every left-invariant derivation is of
this kind. On `SL_n` it multiplies the generic matrix on the right, and on the coefficients of a
representation it is the action of the Lie algebra.
-/

namespace Published3.InvariantDerivationSanity

open Coalgebra TensorProduct HopfAlgebra

universe u

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The value at a function whose comultiplication is known. -/
theorem invariantDerivation_apply (ξ : PointDerivation k H) {a : H} {ι : Type*} (s : Finset ι)
    (x y : ι → H) (h : comul (R := k) a = ∑ i ∈ s, x i ⊗ₜ y i) :
    invariantDerivation k H ξ a = ∑ i ∈ s, PointDerivation.toForm k H ξ (y i) • x i := by
  change TensorProduct.rid k H (LinearMap.lTensor H _ (comul a)) = _
  rw [h, map_sum, map_sum]
  simp

/-- If the functions form a projective module, this is the derivation that the library has for
translations by linear forms. -/
theorem invariantDerivation_eq [Module.Projective k H] (ξ : PointDerivation k H) :
    invariantDerivation k H ξ = HopfAlgebra.invariantDerivation k H ξ :=
  rfl

/-- On the affine group scheme `G` these are the left-invariant fields that the library has for
Poisson groups. -/
theorem invariantDerivation_eq_leftInvariantField {R : Type u} [CommRing R]
    (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ) (X : TangentLieAlgebra R G)
    (ξ : PointDerivation R (FunctionAlgebra R G))
    (h : PointDerivation.toForm R _ ξ = TangentLieAlgebra.toDual R G X) (f : FunctionAlgebra R G) :
    invariantDerivation R _ ξ f = leftInvariantField G X f := by
  have key : ∀ z : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G,
      TensorProduct.rid R _ ((PointDerivation.toForm R _ ξ).lTensor _ z) =
        TensorProduct.lid R _ ((PointDerivation.toForm R _ ξ).rTensor _
          (TensorProduct.comm R _ _ z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  refine (key (comul f)).trans ?_
  rw [h]
  rfl

/-- **The value at the unit** is the tangent vector, so the derivation determines it. -/
theorem counit_invariantDerivation (ξ : PointDerivation k H) (a : H) :
    counit (R := k) (invariantDerivation k H ξ a) = PointDerivation.toForm k H ξ a := by
  have key : ∀ z : H ⊗[k] H, counit (R := k) (TensorProduct.rid k H
      ((PointDerivation.toForm k H ξ).lTensor H z)) = PointDerivation.toForm k H ξ
        (TensorProduct.lid k H ((counit (R := k)).rTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [mul_comm]
  refine (key _).trans ?_
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- **Left invariance**, in terms of the comultiplication. -/
theorem comul_invariantDerivation (ξ : PointDerivation k H) (a : H) :
    comul (R := k) (invariantDerivation k H ξ a) =
      (invariantDerivation k H ξ).toLinearMap.lTensor H (comul a) := by
  let T : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ (PointDerivation.toForm k H ξ).lTensor H
  have key : ∀ z : H ⊗[k] H, T.lTensor H (TensorProduct.assoc k H H H (comul.rTensor H z)) =
      comul (T z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      have h : T (x ⊗ₜ y) = PointDerivation.toForm k H ξ y • x := by simp [T]
      rw [h, map_smul, LinearMap.rTensor_tmul]
      induction comul (R := k) x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv, smul_add]
      | tmul u v => simp [T]
  refine (key (comul a)).symm.trans ?_
  rw [Coalgebra.coassoc_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

/-- **Left invariance**: the derivation commutes with the left translations. -/
theorem invariantDerivation_leftShift (ξ : PointDerivation k H) (g : H →ₐ[k] k) (a : H) :
    invariantDerivation k H ξ (leftShift g a) = leftShift g (invariantDerivation k H ξ a) := by
  let S : H ⊗[k] H → H := fun z => TensorProduct.lid k H (g.toLinearMap.rTensor H z)
  have hS : ∀ b, leftShift g b = S (comul b) := fun b => by
    simp only [leftShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, S]
    induction comul (R := k) b using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp
  rw [hS, hS, comul_invariantDerivation]
  simp only [S]
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp

/-- **Every left-invariant derivation** comes from a tangent vector. -/
theorem exists_invariantDerivation_eq (D : Derivation k H H)
    (hD : ∀ a, comul (R := k) (D a) = D.toLinearMap.lTensor H (comul a)) :
    ∃ ξ, invariantDerivation k H ξ = D := by
  refine ⟨PointDerivation.mk (counit ∘ₗ D.toLinearMap) fun a b => ?_, Derivation.ext fun a => ?_⟩
  · simp [mul_comm]
  · change TensorProduct.rid k H (LinearMap.lTensor H (counit ∘ₗ D.toLinearMap) (comul a)) = D a
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← hD, Coalgebra.lTensor_counit_comul,
      TensorProduct.rid_tmul, one_smul]

/-- **The special linear group**: the generic matrix is multiplied on the right. -/
theorem invariantDerivation_entry {n : ℕ} (ξ : PointDerivation k (SpecialLinearFunctions k n))
    (i j : Fin n) :
    invariantDerivation k _ ξ (SpecialLinearFunctions.entry k n i j) =
      ∑ l, PointDerivation.toForm k _ ξ (SpecialLinearFunctions.entry k n l j) •
        SpecialLinearFunctions.entry k n i l :=
  invariantDerivation_apply ξ Finset.univ _ _ (SpecialLinearFunctions.comulAlg_entry k n i j)

/-- **Representations**: on the coefficients `g ↦ f (g v)` of a representation the derivation is the
action of the Lie algebra on `v`. -/
theorem invariantDerivation_coefficient {F A : Type*} [Field F] [CommRing A] [HopfAlgebra F A]
    (M : FDComod F A) (f : M →ₗ[F] F) (v : M) (ξ : PointDerivation F A) :
    invariantDerivation F A ξ (TensorProduct.lid F A (f.rTensor A (M.coact v))) =
      TensorProduct.lid F A (f.rTensor A (M.coact (PointDerivation.differential M ξ v))) := by
  let T : A ⊗[F] A →ₗ[F] A :=
    (TensorProduct.rid F A).toLinearMap ∘ₗ (PointDerivation.toForm F A ξ).lTensor A
  let S : M ⊗[F] A ⊗[F] A → A := fun z =>
    TensorProduct.lid F A (f.rTensor A (T.lTensor M (TensorProduct.assoc F M A A z)))
  have h1 : ∀ z : M ⊗[F] A, invariantDerivation F A ξ (TensorProduct.lid F A (f.rTensor A z)) =
      TensorProduct.lid F A (f.rTensor A (T.lTensor M (comul.lTensor M z))) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m x =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.lTensor_tmul,
        Derivation.map_smul]
      rfl
  have h2 : ∀ z : M ⊗[F] A, S (M.coact.rTensor A z) = TensorProduct.lid F A (f.rTensor A (M.coact
      (TensorProduct.rid F M ((PointDerivation.toForm F A ξ).lTensor M z)))) := by
    intro z
    simp only [S]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m y =>
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
        map_smul, map_smul]
      induction M.coact m using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv, smul_add]
      | tmul u v => simp [T, smul_smul, mul_comm]
  rw [h1, ← M.coassoc_apply]
  exact h2 (M.coact v)

end Published3.InvariantDerivationSanity
