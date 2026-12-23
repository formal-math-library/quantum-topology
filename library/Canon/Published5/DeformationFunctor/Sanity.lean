/-
Tests for the tensor structure of the deformation functor.
-/
import Canon.DrinfeldCategory.Basic.Sanity
import Canon.Lemmas.DrinfeldCategory.Regular
import Canon.Lemmas.DrinfeldCategory.UhCoproductModH
import Canon.Lemmas.Hadic.CoproductTwist
import Canon.Lemmas.Hadic.CounitSeries
import Canon.Lemmas.Hadic.Transport
import Canon.Lemmas.PowerSeries.Sqrt
import Canon.Lemmas.Published5.TwistedCoproduct
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalIso
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lie.EnvelopingTensorPower.Sanity
import Canon.Published5.DeformationFunctor

/-!
# Tests for the tensor structure of the deformation functor

## Twisted coproducts

* `existsUnique_isTwistedBy`: for every invertible series `J`, the algebra `A` has exactly one
  coproduct that `ψ` carries to the twist by `J`.
* `exists_deformationTensorIso_trans_ne_id`: for the Lie algebra of `2 × 2` matrices, a twisted
  coproduct for which the identity is no isomorphism from the tensor product of two deformations to
  the deformation of the tensor product.

## The tensor structure

* `deformationTensorIso_one`: without a twist the isomorphism is the identity.
* `deformationTensorIso_apply_one`: for `J = 1 + ℏ x ⊗ y + ⋯` its term of first order is the
  action of `x` on the first factor and of `y` on the second.
* `exists_deformationTensorIso_apply_one`: for all `x` and `y` such a twist and its coproduct exist.
* `exists_deformationTensorIso_quantumGroup`: the tensor structure for the quantum group `U_ℏ(g)` of
  a semisimple Lie algebra.
* `exists_monoidal_deformation`: when `J` twists the associator `Φ` of Drinfeld's category to `1`,
  the isomorphisms make the deformation functor a monoidal functor from Drinfeld's category to the
  modules over `A`.
* `deformationTensorIso_braided`: they carry the braiding of Drinfeld's category to the action of
  the universal R-matrix.
-/

namespace Published5

universe u v

open CategoryTheory PowerSeries TopologicallyFreeLieModule UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {ψ : A ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)}
  {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A}
  {J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}

variable (ψ J) in
/-- Property. For every invertible series `J`, the algebra `A` has exactly one coproduct that `ψ`
carries to the twist by `J` of the coproduct of `U(g)[[ℏ]]`.  Then the isomorphism from the tensor
product of two deformations to the deformation of the tensor product is the action of `J`. -/
theorem existsUnique_isTwistedBy :
    ∃! Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A, ∃ h : IsTwistedBy ψ Δ J,
      ∀ X Y : TopologicallyFreeLieModule k g,
        (deformationTensorIso h X Y).hom.1 = FormalHom.ofSeries (actSeries₂ X Y ↑J) := by
  obtain ⟨Δ, hΔ, h⟩ := existsUnique_twistedCoproduct ψ J
  exact ⟨Δ, ⟨hΔ, fun X Y => rfl⟩, fun Δ' h' => h Δ' h'.1⟩

/-- A twist by `J = 1 + ℏ x ⊗ 1 + ⋯` is not the coproduct of `U(g)[[ℏ]]`, when `x` does not commute
with every element of the Lie algebra. -/
theorem IsTwistedBy.not_isTwistedBy_one (h : IsTwistedBy ψ Δ J) {x z : g}
    (h₁ : PowerSeries.coeff 1
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = legι k g 2 0 x)
    (Y : TopologicallyFreeLieModule k g) (hY : Y.ρ ⁅x, z⁆ ≠ 0) : ¬ IsTwistedBy ψ Δ 1 := by
  intro h'
  have h2 := (h (ψ.symm (Hadic.FormalSeries.toPowerSeries.symm
    (PowerSeries.C (ι k z))))).symm.trans
      (h' (ψ.symm (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k z)))))
  rw [AlgEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, inv_one, Units.val_one, one_mul,
    mul_one, PowerSeries.map_C, mul_assoc, Units.inv_mul_eq_iff_eq_mul] at h2
  have h3 := congrArg (fun F => act₁ Y (counitAt k g 1 (PowerSeries.coeff 1 F))) h2
  change act₁ Y (counitAt k g 1 (PowerSeries.coeff 1 (PowerSeries.C (comul k g (ι k z)) * ↑J))) =
    act₁ Y (counitAt k g 1 (PowerSeries.coeff 1 (↑J * PowerSeries.C (comul k g (ι k z))))) at h3
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, h₁, comul_ι, map_mul, map_mul, map_mul,
    map_mul, map_add, counitAt_last_legι_zero, counitAt_last_legι_zero, counitAt_last_legι_one,
    add_zero, act₁_legι, act₁_legι] at h3
  apply hY
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, h3, sub_self]

/-- When the deformation of the tensor square of `U(g)`, as a representation of `g`, is the tensor
square of its deformation, the coproduct of `A` is not twisted. -/
theorem IsTwistedBy.isTwistedBy_one [Module.Free k (UniversalEnvelopingAlgebra k g)]
    (h : IsTwistedBy ψ Δ J)
    (hρ : ∀ a : A, Hadic.FormalSeries.toPowerSeries ((Hadic.TopologicallyFreeModule.tensorObj Δ
        ((deformation ψ).obj (regular k g)) ((deformation ψ).obj (regular k g))).ρ a) =
      Hadic.FormalSeries.toPowerSeries
        (((deformation ψ).obj (tensorObj (regular k g) (regular k g))).ρ a)) :
    IsTwistedBy ψ Δ 1 := fun a => by
  have h1 := (h.tensorObj_ρ (regular k g) (regular k g) a).symm.trans
    ((hρ a).trans (deformation_tensorObj_ρ (regular k g) (regular k g) a))
  rw [← map_mul, ← map_mul] at h1
  rw [inv_one, Units.val_one, one_mul, mul_one, h a]
  exact actSeries₂_regular_injective k g h1

/-- Non-example. For the Lie algebra of the `2 × 2` matrices over `ℚ`, the algebra `U(g)[[ℏ]]` has a
twisted coproduct for which no isomorphism from the tensor product of two deformations to the
deformation of the tensor product is the identity. -/
theorem exists_deformationTensorIso_trans_ne_id :
    ∃ (Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)) →ₐ[ℚ⟦X⟧]
        Hadic.completedTensor ℚ
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))))
      (J : (PowerSeries (⨂[ℚ] (_ : Fin 2),
        UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)))ˣ)
      (h : IsTwistedBy AlgEquiv.refl Δ J)
      (X Y : TopologicallyFreeLieModule ℚ (Matrix (Fin 2) (Fin 2) ℚ)),
      ∀ φ : Aut ((deformation AlgEquiv.refl).obj (tensorObj X Y)),
        (deformationTensorIso h X Y ≪≫ φ).hom.1 ≠
          FormalHom.const (LinearMap.id : X.V ⊗[ℚ] Y.V →ₗ[ℚ] X.V ⊗[ℚ] Y.V) := by
  obtain ⟨J, hJ⟩ := PowerSeries.isUnit_of_constantCoeff_eq_one (x := 1 + PowerSeries.X *
    PowerSeries.C (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 (Matrix.single 0 1 1))) (by simp)
  obtain ⟨Δ, ⟨hΔ, -⟩, -⟩ := existsUnique_isTwistedBy AlgEquiv.refl J
  refine ⟨Δ, J, hΔ, regular ℚ _, regular ℚ _, fun φ hφ => ?_⟩
  refine hΔ.not_isTwistedBy_one (x := Matrix.single 0 1 1) (z := Matrix.single 1 0 1) ?_
    (regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ?_ (hΔ.isTwistedBy_one fun a => ?_)
  · rw [hJ, map_add, PowerSeries.coeff_one, if_neg one_ne_zero, zero_add]
    exact (PowerSeries.coeff_succ_X_mul 0 _).trans (PowerSeries.coeff_zero_C _)
  · rw [regular_ρ]
    intro h
    have h1 : ι ℚ ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ),
        (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ)⁆ = 0 := by
      have h2 := LinearMap.congr_fun (PowerSeries.C_injective (h.trans (map_zero _).symm)) 1
      rwa [LinearMap.mulLeft_apply, mul_one, LinearMap.zero_apply] at h2
    have h3 := congrArg (UniversalEnvelopingAlgebra.lift ℚ
      (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ)) h1
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, map_zero] at h3
    have h4 := congrFun (congrFun h3 0) 0
    simp [LieRing.of_associative_ring_bracket] at h4
  · have h := (deformationTensorIso hΔ _ _ ≪≫ φ).hom.2 a
    rw [hφ] at h
    exact FormalHom.ofSeries_injective
      ((FormalHom.const_id_comp _).symm.trans (h.trans (FormalHom.comp_const_id _)))

/-- Value. Without a twist, the isomorphism from the tensor product of two deformations to the
deformation of the tensor product is the identity. -/
theorem deformationTensorIso_one (h : IsTwistedBy ψ Δ 1) (X Y : TopologicallyFreeLieModule k g) :
    (deformationTensorIso h X Y).hom.1 =
      FormalHom.const (LinearMap.id : X.V ⊗[k] Y.V →ₗ[k] X.V ⊗[k] Y.V) := by
  change FormalHom.ofSeries (actSeries₂ X Y
    ((1 : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) = _
  rw [Units.val_one, map_one, FormalHom.ofSeries_one]

/-- Value. For `J = 1 + ℏ x ⊗ y + ⋯`, and representations that do not involve `ℏ`, the term of
first order of the isomorphism is the action of `x` on the first factor and of `y` on the
second. -/
theorem deformationTensorIso_apply_one (h : IsTwistedBy ψ Δ J)
    {X Y : TopologicallyFreeLieModule k g} {a : g →ₗ[k] Module.End k X.V}
    {b : g →ₗ[k] Module.End k Y.V} (hX : ∀ x, X.ρ x = PowerSeries.C (a x))
    (hY : ∀ y, Y.ρ y = PowerSeries.C (b y)) (x y : g)
    (h₀ : PowerSeries.coeff 0
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (h₁ : PowerSeries.coeff 1
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        legι k g 2 0 x * legι k g 2 1 y) :
    (deformationTensorIso h X Y).hom.1 1 = TensorProduct.map (a x) (b y) :=
  coeff_one_actSeries₂ hX hY h₀ h₁

variable (ψ) in
/-- Example. For all elements `x` and `y` of the Lie algebra, the algebra `A` has a coproduct for
which the isomorphism from the tensor product of the deformations of two representations `M` and `N`
to the deformation of `M ⊗ N` has the term of first order `m ⊗ n ↦ x m ⊗ y n`. -/
theorem exists_deformationTensorIso_apply_one (x y : g) :
    ∃ (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A)
      (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
      (h : IsTwistedBy ψ Δ J), ∀ (M N : Type u) [AddCommGroup M] [Module k M] [Module.Free k M]
        [LieRingModule g M] [LieModule k g M] [AddCommGroup N] [Module k N] [Module.Free k N]
        [LieRingModule g N] [LieModule k g N],
        (deformationTensorIso h (ofLieModule k g M) (ofLieModule k g N)).hom.1 1 =
          TensorProduct.map (LieModule.toEnd k g M x) (LieModule.toEnd k g N y) := by
  obtain ⟨J, hJ⟩ := PowerSeries.isUnit_of_constantCoeff_eq_one (x := 1 + PowerSeries.X *
    PowerSeries.C (legι k g 2 0 x * legι k g 2 1 y)) (by simp)
  obtain ⟨Δ, ⟨hΔ, -⟩, -⟩ := existsUnique_isTwistedBy ψ J
  have h₀ : PowerSeries.coeff 0 J.1 = 1 := by
    rw [hJ, map_add, PowerSeries.coeff_zero_one, PowerSeries.coeff_zero_X_mul, add_zero]
  have h₁ : PowerSeries.coeff 1 J.1 = legι k g 2 0 x * legι k g 2 1 y := by
    rw [hJ, map_add, PowerSeries.coeff_one, if_neg one_ne_zero, zero_add]
    exact (PowerSeries.coeff_succ_X_mul 0 _).trans (PowerSeries.coeff_zero_C _)
  refine ⟨Δ, J, hΔ, fun M N _ _ _ _ _ _ _ _ _ _ => ?_⟩
  have hM : ∀ x, (ofLieModule k g M).ρ x =
      PowerSeries.C ((LieModule.toEnd k g M).toLinearMap x) := ofLieModule_ρ k g M
  have hN : ∀ x, (ofLieModule k g N).ρ x =
      PowerSeries.C ((LieModule.toEnd k g N).toLinearMap x) := ofLieModule_ρ k g N
  exact deformationTensorIso_apply_one hΔ hM hN x y h₀ h₁

/-- A coproduct of `U(g)[[ℏ]]` restricts to a homomorphism of algebras over the ground ring on the
constant series. -/
theorem exists_algHom_eq_comul_C
    (Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    ∃ D : UniversalEnvelopingAlgebra k g →ₐ[k]
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      ∀ a, D a = Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k _
        (Δ (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C a)))) := by
  refine ⟨{
    toRingHom := (Hadic.FormalSeries.toPowerSeries.toRingHom.comp
      ((Hadic.FormalSeries.tensorSquare k _).comp Δ).toRingHom).comp
        (Hadic.FormalSeries.toPowerSeries.symm.toRingHom.comp PowerSeries.C)
    commutes' := fun r => ?_ }, fun a => rfl⟩
  have h : Hadic.FormalSeries.toPowerSeries.symm
      (PowerSeries.C (algebraMap k (UniversalEnvelopingAlgebra k g) r)) =
      algebraMap k⟦X⟧ (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) (PowerSeries.C r) := by
    rw [RingEquiv.symm_apply_eq, Hadic.FormalSeries.algebraMap_apply, PowerSeries.map_C]
  refine (congrArg (fun a => Hadic.FormalSeries.toPowerSeries
    (((Hadic.FormalSeries.tensorSquare k _).comp Δ) a)) h).trans ?_
  rw [AlgHom.commutes, Hadic.FormalSeries.algebraMap_apply, PowerSeries.map_C]
  exact PowerSeries.algebraMap_apply.symm

open QuantumGroup in
/-- Example. Let `g` be a split semisimple Lie algebra.  The quantum group `U_ℏ(g)` with
`q = exp(ℏ/2)` has an isomorphism `ψ` onto `U(g)[[ℏ]]` that carries its coproduct to a twist.  The
isomorphism from the tensor product of two deformations to the deformation of the tensor product is
then the identity modulo `ℏ`. -/
theorem exists_deformationTensorIso_quantumGroup {K : Type u} [Field K] [CharZero K]
    {g : Type u} [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] {𝔥 : LieSubalgebra K g}
    {I : Type} [Fintype I] [DecidableEq I] (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I)
    (hC : C.IsFiniteType) (hb : ∀ i j, b.A i j = C.cartan j i) :
    ∃ (ψ : UhB K C (PowerSeries.C (1 / 2)) ≃ₐ[K⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra K g))
      (J : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ)
      (h : IsTwistedBy ψ (UhB.comul K C (PowerSeries.C (1 / 2))) J),
      ∀ X Y : TopologicallyFreeLieModule K g,
        (deformationTensorIso h X Y).hom.1 0 = LinearMap.id := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨ψ, hE, hF, -⟩ := UhB.exists_algEquiv_formalSeries K C (PowerSeries.C (1 / 2)) b hC
    (by simp) w hw hb
  have hKill : LieAlgebra.IsKilling K g := b.isKilling C hb hC
  obtain ⟨D, hD⟩ := exists_algHom_eq_comul_C
    (Hadic.transportComul K ψ (UhB.comul K C (PowerSeries.C (1 / 2))))
  have hbi := (UhB.isBialgebra K C (PowerSeries.C (1 / 2))).transport K ψ
  obtain ⟨F, hF0, -, hF⟩ := exists_unit_comul_twist
    (fun δ hδ => LieAlgebra.IsKilling.exists_commutator_eq_of_derivation (diag K g 2)
      (exists_fg_stable_diag 2) δ hδ) D
    (fun x => (congrArg (PowerSeries.coeff 0) (hD _)).trans
      (UhB.coeff_zero_tensorSquare_comul_ι C (PowerSeries.C (1 / 2)) b ψ hE hF _
        (fun u => (Hadic.transportComul_apply K ψ _ u).symm) x))
    (fun i x => (congrArg _ (hD _)).trans (map_counitAt_tensorSquare_comul _ _
      (fun x => Hadic.Rigidity.algHom_eq_map_counit
        (LieAlgebra.IsKilling.derivedSeries_one_eq_top K g) _ x) hbi i x))
  have hΔ := tensorSquare_comul_eq _ F fun a => (congrArg (· * F.1) (hD a)).symm.trans (hF a)
  refine ⟨ψ, F⁻¹, fun a => ?_, fun X Y => ?_⟩
  · rw [inv_inv, ← hΔ (ψ a), Hadic.transportComul_apply]
  · have h₀ : PowerSeries.coeff 0 F⁻¹.1 = 1 := by
      have h := congrArg PowerSeries.constantCoeff F.mul_inv
      rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, one_mul, map_one] at h
      exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans h
    exact coeff_zero_actSeries₂ h₀

/-- Property. The isomorphism is natural in the first representation. -/
theorem deformationTensorIso_natural_left (h : IsTwistedBy ψ Δ J)
    {X X' : TopologicallyFreeLieModule k g} (f : X ⟶ X') (Y : TopologicallyFreeLieModule k g) :
    Hadic.TopologicallyFreeModule.rTensorHom Δ ((deformation ψ).map f) ((deformation ψ).obj Y) ≫
        (deformationTensorIso h X' Y).hom =
      (deformationTensorIso h X Y).hom ≫ (deformation ψ).map (rTensorHom f Y) :=
  Subtype.ext (comp_rTensor_actSeries₂ f.2 Y _).symm

/-- Property. The isomorphism is natural in the second representation. -/
theorem deformationTensorIso_natural_right (h : IsTwistedBy ψ Δ J)
    (X : TopologicallyFreeLieModule k g) {Y Y' : TopologicallyFreeLieModule k g} (f : Y ⟶ Y') :
    Hadic.TopologicallyFreeModule.lTensorHom Δ ((deformation ψ).obj X) ((deformation ψ).map f) ≫
        (deformationTensorIso h X Y').hom =
      (deformationTensorIso h X Y).hom ≫ (deformation ψ).map (lTensorHom X f) :=
  Subtype.ext (comp_lTensor_actSeries₂ X f.2 _).symm

variable {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}

/-- Property. When `J` twists the invariant series `Φ` to `1`, the isomorphism carries the
associativity constraint of the tensor product of vector spaces to the action of `Φ`. -/
theorem deformationTensorIso_associativity (h : IsTwistedBy ψ Δ J)
    (hΦ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hJ : twistedAssociator k g J Φ = 1) (X Y Z : TopologicallyFreeLieModule k g)
    (α : Hadic.TopologicallyFreeModule.tensorObj Δ
        (Hadic.TopologicallyFreeModule.tensorObj Δ ((deformation ψ).obj X)
          ((deformation ψ).obj Y)) ((deformation ψ).obj Z) ⟶
      Hadic.TopologicallyFreeModule.tensorObj Δ ((deformation ψ).obj X)
        (Hadic.TopologicallyFreeModule.tensorObj Δ ((deformation ψ).obj Y)
          ((deformation ψ).obj Z)))
    (hα : α.1 = FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) :
    Hadic.TopologicallyFreeModule.rTensorHom Δ (deformationTensorIso h X Y).hom
          ((deformation ψ).obj Z) ≫
        (deformationTensorIso h (tensorObj X Y) Z).hom ≫
          (deformation ψ).map (associator Φ X Y Z).hom =
      α ≫ Hadic.TopologicallyFreeModule.lTensorHom Δ ((deformation ψ).obj X)
          (deformationTensorIso h Y Z).hom ≫ (deformationTensorIso h X (tensorObj Y Z)).hom := by
  have key := assocSeries_comp_actSeries₂_inv (F := J⁻¹) hΦ (by rwa [inv_inv]) X Y Z
  rw [inv_inv] at key
  exact Subtype.ext (key.trans
    (congrArg (FormalHom.comp (FormalHom.comp
      (FormalHom.ofSeries (actSeries₂ X (tensorObj Y Z) ↑J))
      (FormalHom.lTensor X.V (FormalHom.ofSeries (actSeries₂ Y Z ↑J))))) hα.symm))

variable {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- For a counit `ε` of `A` that corresponds to that of `U(g)[[ℏ]]`, an element of `A` acts on the
unit module as it does on the deformation of the trivial representation. -/
theorem toPowerSeries_unit_ρ (hε : ∀ a : A, ε a = PowerSeries.map (counit k g).toRingHom
      (Hadic.FormalSeries.toPowerSeries (ψ a))) (a : A) :
    Hadic.FormalSeries.toPowerSeries ((Hadic.TopologicallyFreeModule.unit ε).ρ a) =
      Hadic.FormalSeries.toPowerSeries (((deformation ψ).obj (unit k g)).ρ a) := by
  refine Eq.trans ?_ ((toPowerSeries_seriesAction_unit (ψ a)).symm.trans
    (toPowerSeries_seriesAction _ (ψ a)))
  change Hadic.FormalSeries.toPowerSeries
    (algebraMap k⟦X⟧ (Hadic.FormalSeries (Module.End k k)) (ε a)) = _
  rw [Hadic.FormalSeries.algebraMap_apply, hε]

/-- Property. When `J` twists the associator `Φ` to `1` and is `1` after the counit on either
factor, the isomorphisms make the deformation functor a monoidal functor from Drinfeld's category,
whose associativity constraint is the action of `Φ`, to the modules over the bialgebra `A`. -/
theorem exists_monoidal_deformation (h : IsTwistedBy ψ Δ J)
    (hJ₀ : PowerSeries.map (counitAt k g 0).toRingHom
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hJ₁ : PowerSeries.map (counitAt k g 1).toRingHom
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hΦ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hJ : twistedAssociator k g J Φ = 1)
    (hε : ∀ a : A, ε a = PowerSeries.map (counit k g).toRingHom
      (Hadic.FormalSeries.toPowerSeries (ψ a)))
    (hΔ : Hadic.IsBialgebra k Δ ε)
    (M₁ : MonoidalCategory (TopologicallyFreeLieModule k g))
    (hM₁ : M₁.toMonoidalCategoryStruct = drinfeldStruct k g Φ)
    (M₂ : MonoidalCategory (Hadic.TopologicallyFreeModule k A))
    (hM₂ : M₂.toMonoidalCategoryStruct = Hadic.TopologicallyFreeModule.monoidalStruct hΔ) :
    ∃ _ : (deformation ψ).Monoidal, ∀ X Y : TopologicallyFreeLieModule k g,
      HEq (Functor.LaxMonoidal.μ (deformation ψ) X Y) (deformationTensorIso h X Y).hom := by
  obtain @⟨S₁, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀⟩ := M₁
  obtain @⟨S₂, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := M₂
  change S₁ = _ at hM₁
  change S₂ = _ at hM₂
  subst hM₁
  subst hM₂
  let inst₁ : MonoidalCategory (TopologicallyFreeLieModule k g) :=
    @MonoidalCategory.mk _ _ (drinfeldStruct k g Φ) a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀
  let inst₂ : MonoidalCategory (Hadic.TopologicallyFreeModule k A) :=
    @MonoidalCategory.mk _ _ (Hadic.TopologicallyFreeModule.monoidalStruct hΔ)
      b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀
  let η : Hadic.TopologicallyFreeModule.unit ε ≅ (deformation ψ).obj (unit k g) :=
    { hom := ⟨FormalHom.const LinearMap.id, fun a =>
        Hadic.intertwines_of_toPowerSeries (toPowerSeries_unit_ρ hε a) rfl
          (FormalHom.const_id_comp_eq _)⟩
      inv := ⟨FormalHom.const LinearMap.id, fun a =>
        Hadic.intertwines_of_toPowerSeries rfl (toPowerSeries_unit_ρ hε a)
          (FormalHom.const_id_comp_eq _)⟩
      hom_inv_id := Subtype.ext (FormalHom.const_id_comp _)
      inv_hom_id := Subtype.ext (FormalHom.const_id_comp _) }
  let m : (deformation ψ).CoreMonoidal :=
    { εIso := η
      μIso := deformationTensorIso h
      μIso_hom_natural_left := fun f X' => deformationTensorIso_natural_left h f X'
      μIso_hom_natural_right := fun X' f => deformationTensorIso_natural_right h X' f
      associativity := fun X Y Z => deformationTensorIso_associativity h hΦ hJ X Y Z _ rfl
      left_unitality := fun X => Subtype.ext
        (lid_comp_actSeries₂_unit_comp_rTensor X hJ₀).symm
      right_unitality := fun X => Subtype.ext
        (rid_comp_actSeries₂_unit_comp_lTensor X hJ₁).symm }
  exact ⟨m.toMonoidal, fun X Y => HEq.rfl⟩

/-- Property. When `ψ` carries the universal R-matrix of `A` to `J₂₁⁻¹ exp(ℏ t / 2) J`, the
isomorphism carries the braiding of Drinfeld's category to the braiding of the modules over `A`. -/
theorem deformationTensorIso_braided [Algebra ℚ k] {t : g ⊗[k] g}
    {R : Hadic.completedTensor k A A} (h : IsTwistedBy ψ Δ J) (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (hR : Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom R)) =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom ↑J⁻¹ *
        expHalf k g t * ↑J)
    (hRΔ : ∀ a : A, R * Δ a = Hadic.completedTensorComm k A A (Δ a) * R)
    (X Y : TopologicallyFreeLieModule k g) :
    (deformationTensorIso h X Y).hom ≫ (deformation ψ).map (braidHom k g t X Y) =
      Hadic.TopologicallyFreeModule.braidHom Δ R ((deformation ψ).obj X) ((deformation ψ).obj Y) ≫
        (deformationTensorIso h Y X).hom := by
  have e := tensorAction_deformation (ψ := ψ) X Y R
  rw [hR] at e
  have key := braidSeries_comp_actSeries₂_inv ht X Y J⁻¹
  rw [inv_inv] at key
  refine Subtype.ext (key.trans (congrArg (fun s => FormalHom.comp
    (FormalHom.ofSeries (actSeries₂ Y X ↑J))
      (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries s))) ?_))
  rw [← e, Hadic.TopologicallyFreeModule.braidElement_of_forall Δ hRΔ]
  rfl

end Published5
