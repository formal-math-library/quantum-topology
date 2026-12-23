import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Balancing
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Operator
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixHighest
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Dual
import Canon.Other.Proofs.Lemmas.QuantumGroup.TrivialTilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylExtension

/-!
# The twist of an R-matrix braiding at every parameter

Let a class of finite-dimensional modules of type one, closed under tensor products and duals, be
braided by the R-matrix. The Drinfeld morphism is evaluation after the Drinfeld element, so the
balancing of `K_{2ρ}` is the action of the inverse ribbon element; on a highest weight vector of
weight `μ` it is multiplication by `q ^ (μ | μ + 2ρ)`.

## Main definitions

* `Canon.LusztigSpecialisation.typeOneModules`: the modules of type one as a property of objects.
* `Canon.LusztigSpecialisation.pivotalTwist`: the balancing of `K_{2ρ}`.

## Main statements

* `Canon.LusztigSpecialisation.drinfeldMorphism_apply`
* `Canon.LusztigSpecialisation.isInverseRibbonAction_pivotalTwist`
* `Canon.LusztigSpecialisation.pivotalTwist_of_highest`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finsupp TensorProduct
open scoped TensorProduct

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace LusztigSpecialisation

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

/-- The antipode of a homogeneous element is homogeneous of the same degree. -/
lemma IsHomogeneous.antipode {u : lusztigForm D} {δ : I →₀ ℤ} (hu : IsHomogeneous D u δ) :
    IsHomogeneous D (HopfAlgebra.antipode (LaurentPolynomial ℚ) u) δ := by
  intro j
  rw [lusztigForm.coe_antipode]
  have h := congrArg (fun a => QuantumGroup.K (single j 1) *
    HopfAlgebra.antipode (RatFunc ℚ) a * QuantumGroup.K (single j 1)) (hu j)
  simp only [map_smul, HopfAlgebra.antipode_mul_antidistrib, QuantumGroup.antipode_K] at h
  rw [mul_assoc, mul_assoc (HopfAlgebra.antipode (RatFunc ℚ) (u : GenericQuantumGroup D)),
    QuantumGroup.K_neg_mul_K, mul_one, mul_smul_comm, smul_mul_assoc,
    ← mul_assoc (QuantumGroup.K (single j 1)) (QuantumGroup.K (-single j 1)),
    QuantumGroup.K_mul_K_neg, one_mul] at h
  exact h

variable (D ζ) in
/-- The finite-dimensional modules of type one, as a property of objects. -/
def typeOneModules : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ)) :=
  fun X => IsTypeOne D ζ X

/-- The unit and tensor products of modules of type one are of type one. -/
instance isMonoidal_typeOneModules : (typeOneModules D ζ).IsMonoidal where
  prop_unit := (tiltingModules_unit (D := D) (ζ := ζ)).1
  prop_tensor _ _ hX hY := isTypeOne_tensor hX hY

/-- Duals of modules of type one are of type one. -/
instance isClosedUnderRightDuals_typeOneModules :
    IsClosedUnderRightDuals (typeOneModules D ζ) :=
  ⟨fun _ hX => isTypeOne_rightDual hX⟩

end LusztigSpecialisation

namespace CartanDatum

variable [Fintype I]

/-- The exponent against the negative of a weight. -/
lemma weightExponent_neg_right (μ ν : I → ℤ) :
    D.weightExponent μ (-ν) = -D.weightExponent μ ν :=
  map_neg (AddMonoidHom.mk' (D.weightExponent μ) (D.weightExponent_add_right μ)) ν

end CartanDatum

namespace LusztigSpecialisation

universe u

variable {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

variable (P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))) [P.IsMonoidal]
  [IsClosedUnderRightDuals P]

/-- The linear map of a morphism in a class of modules. -/
abbrev subMap {P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))}
    {X Y : P.FullSubcategory} (f : X ⟶ Y) : X.obj →ₗ[k] Y.obj :=
  f.hom.hom.hom.hom

variable [BraidedCategory P.FullSubcategory] (hD : D.IsFiniteType)

/-- The balancing of the pivotal element `K_{2ρ}`. -/
def pivotalTwist (X : P.FullSubcategory) : X ≅ X :=
  letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  letI := DualClosed.rightRigidCategory P
  letI := DualClosed.pivotalCategory P
  pivotalBalancing X

/-- The balancing of the pivotal element is natural. -/
lemma pivotalTwist_naturality {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    f ≫ (pivotalTwist P hD Y).hom = (pivotalTwist P hD X).hom ≫ f := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory P
  let := DualClosed.pivotalCategory P
  exact pivotalBalancing_naturality f

/-- The balancing of a tensor product is the monodromy followed by the balancings of the factors. -/
lemma pivotalTwist_tensor (X Y : P.FullSubcategory) :
    (pivotalTwist P hD (X ⊗ Y)).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫
      ((pivotalTwist P hD X).hom ⊗ₘ (pivotalTwist P hD Y).hom) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory P
  let := DualClosed.pivotalCategory P
  exact pivotalBalancing_tensor X Y

variable [Fintype I] {s : kˣ} {word : List I}

variable {P} in
/-- Only finitely many terms of the Drinfeld element act on a vector. -/
lemma finite_support_drinfeldTerm (hword : D.IsLongestWord word)
    {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
    [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
    (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V) (μ : I → ℤ) (v : V) :
    (Function.support fun m => drinfeldTerm D ζ s word V m μ v).Finite :=
  (finite_setOf_formMonomialE_smul_ne_zero hD hword hV).subset fun m hm => ⟨v, fun h0 => hm (by
    simp only [drinfeldTerm]
    rw [mul_smul (HopfAlgebra.antipode k _), h0, smul_zero, smul_zero])⟩

variable (hword : D.IsLongestWord word) (hP : ∀ X, P X → IsTypeOne D ζ X)
  (hβ : ∀ X Y : P.FullSubcategory, IsRMatrixCommutor D ζ s word X.obj Y.obj (subMap (β_ X Y).hom))

include hD hword hP hβ

/-- The Drinfeld morphism is evaluation after the action of the Drinfeld element. -/
theorem drinfeldMorphism_apply (X : P.FullSubcategory) {μ : I → ℤ} {x : X.obj}
    (hx : x ∈ weightSpace D ζ X.obj μ) (φ : Module.Dual k X.obj) :
    letI := DualClosed.rightRigidCategory P
    DFunLike.coe (F := Module.Dual k (Module.Dual k X.obj))
        (subMap (drinfeldMorphism X) x) φ =
      φ (∑ᶠ m, drinfeldTerm D ζ s word X.obj m μ x) := by
  let := DualClosed.rightRigidCategory P
  let W : P.FullSubcategory := DualClosed.dualObj P X
  revert φ
  suffices h : (subMap (drinfeldMorphism X) x : Module.Dual k (Module.Dual k X.obj)) =
      Module.Dual.eval k X.obj (∑ᶠ m, drinfeldTerm D ζ s word X.obj m μ x) from
    fun φ => LinearMap.congr_fun h φ
  refine ext_weight (V := W.obj) (hP _ W.property) fun ν φ hφ => ?_
  refine (congrArg (fun f => subMap f (x ⊗ₜ[k] φ))
    (drinfeldMorphism_whiskerRight_comp_evaluation X)).trans ?_
  show subMap (ε_ X (HasRightDual.rightDual X)) (subMap (β_ X W).hom (x ⊗ₜ[k] φ)) = _
  obtain ⟨R, hR, hc⟩ := hβ X W
  obtain ⟨-, -, hX, -, hsum⟩ := hR
  obtain ⟨hfin, hRx⟩ := hsum μ ν x hx φ hφ
  rw [hc, LinearMap.comp_apply, hRx]
  let L : X.obj ⊗[k] W.obj →ₗ[k] k := (subMap (ε_ X (HasRightDual.rightDual X))) ∘ₗ
    (TensorProduct.comm k X.obj W.obj).toLinearMap
  show L (∑ᶠ m, rMatrixTerm D ζ s word X.obj W.obj m μ ν x φ) =
    DFunLike.coe (F := Module.Dual k X.obj) φ _
  have hfin' := finite_support_drinfeldTerm (s := s) hword hD hX μ x
  rw [map_finsum L hfin]
  refine Eq.trans ?_ (map_finsum (show Module.Dual k X.obj from φ) hfin').symm
  refine finsum_congr fun m => ?_
  rw [rMatrixTerm, drinfeldTerm]
  refine (LinearMap.map_smul L _ _).trans ?_
  refine Eq.trans ?_ (LinearMap.map_smul (show Module.Dual k X.obj from φ) _ _).symm
  show _ * DFunLike.coe (F := Module.Dual k X.obj) φ
      (HopfAlgebra.antipode k (ofForm D ζ (formMonomialF D word m)) •
        ofForm D ζ (formMonomialE D word m) • x) = _
  rw [smul_eq_mul, mul_smul (HopfAlgebra.antipode k _)]
  have hw : HopfAlgebra.antipode k (ofForm D ζ (formMonomialF D word m)) •
      ofForm D ζ (formMonomialE D word m) • x ∈ weightSpace D ζ X.obj μ := by
    rw [antipode_ofForm]
    have h := ofForm_smul_mem_weightSpace_add (isHomogeneous_formMonomialF hD hword.1 m).antipode
      (ofForm_smul_mem_weightSpace_add (isHomogeneous_formMonomialE hD hword.1 m) hx)
    rwa [map_neg, ← sub_eq_add_neg, add_sub_cancel_right] at h
  rcases eq_or_ne (ν + μ) 0 with h | h
  · rw [eq_neg_of_add_eq_zero_left h, ← neg_add', D.weightExponent_neg_right, mul_neg]
  · rw [dual_apply_eq_zero hφ hw h, mul_zero, mul_zero]

omit hword hP hβ [Fintype I] in
/-- The balancing preserves weight spaces. -/
lemma pivotalTwist_mem_weightSpace {X : P.FullSubcategory} {μ : I → ℤ} {x : X.obj}
    (hx : x ∈ weightSpace D ζ X.obj μ) :
    subMap (pivotalTwist P hD X).hom x ∈ weightSpace D ζ X.obj μ :=
  hom_mem_weightSpace (pivotalTwist P hD X).hom.hom hx

/-- The Drinfeld element undoes the twist up to `K_{2ρ}`. -/
theorem finsum_drinfeldTerm_pivotalTwist (X : P.FullSubcategory) {μ : I → ℤ} {x : X.obj}
    (hx : x ∈ weightSpace D ζ X.obj μ) :
    ∑ᶠ m, drinfeldTerm D ζ s word X.obj m μ (subMap (pivotalTwist P hD X).hom x) =
      pivotalElement D ζ • x := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory P
  let := DualClosed.pivotalCategory P
  refine Module.eval_apply_injective k (LinearMap.ext fun φ => ?_)
  refine (drinfeldMorphism_apply P hD hword hP hβ X
    (pivotalTwist_mem_weightSpace P hD hx) φ).symm.trans ?_
  exact congrArg (fun g : X ⟶ (Xᘁ)ᘁ =>
    DFunLike.coe (F := Module.Dual k (Module.Dual k X.obj)) (subMap g x) φ)
    (pivotalBalancing_comp_drinfeldMorphism X)

/-- The balancing of `K_{2ρ}` is the action of the inverse ribbon element. -/
theorem isInverseRibbonAction_pivotalTwist (hs : s ^ D.weightDenominator = ζ)
    (X : P.FullSubcategory) :
    IsInverseRibbonAction D ζ s word X.obj (subMap (pivotalTwist P hD X).hom) :=
  ⟨hs, hword, inferInstance, hP _ X.property, fun μ _ hv =>
    ⟨pivotalTwist_mem_weightSpace P hD hv,
      finite_support_drinfeldTerm hword hD (hP _ X.property) μ _,
      finsum_drinfeldTerm_pivotalTwist P hD hword hP hβ X hv⟩⟩

end LusztigSpecialisation

end Canon

end
