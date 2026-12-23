/-
Tests for right module categories, their equivalences and indecomposability.
-/
import Canon.TensorCat.RightModuleCategory
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.VecG.ConjugateCochain
import Canon.Lemmas.CategoryTheory.PolynomialUnitAction
import Canon.Lemmas.CategoryTheory.PolynomialUnitRightAction
import Canon.Lemmas.Checks.RightModuleEquivalence
import Canon.Lemmas.TensorCat.DualNumberOpposite
import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateEquivalence
import Canon.Lemmas.TensorCat.GroupTheoretical.GroupAlgebraModuleCategory
import Canon.Lemmas.TensorCat.GroupTheoretical.RightGenerator
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedGroupAlgebraLink
import Canon.Lemmas.TensorCat.IndecomposableModule
import Canon.Lemmas.TensorCat.NonadditiveEquivalence
import Canon.Lemmas.TensorCat.RightModuleCategory
import Canon.Lemmas.TensorCat.SignTwistedAction
import Canon.Lemmas.TensorCat.TraceCasimir
import Canon.TensorCat.Witnesses.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tests for right module categories

* Right module categories: they are the module categories over the monoidal opposite; a
  multitensor category over itself and the modules `M(L, ψ)`; not all vector spaces, not the
  modules over the dual numbers over themselves, not rational polynomials acting through their
  values at `0`, not the trivial action, not the complex vector spaces with conjugate scalars
  over the complex vector spaces, and not the opposite of the modules over the dual numbers over
  itself, whose action is only left exact.
* Equivalence: that of module categories over the monoidal opposite; reflexive and transitive;
  `M(L, ψ)` is equivalent to `M(g⁻¹ L g, ψ_g)`; the zero
  category is not equivalent to the vector spaces; the regular and the trivial action on vector spaces
  are not equivalent, and neither are the complex vector spaces with the usual and with the
  conjugate scalars; coherence counts: the group of order two acts on a rational line in two ways
  that differ by a cocycle that is no coboundary, and they are not equivalent; additivity counts:
  the polynomials in one and in two variables over the field with two elements have the same
  products, and as categories with one object and the trivial action they are not equivalent.
* Indecomposability: the regular one and `M(L, ψ)`; not the zero category, which is equivalent to
  no `M(L, ψ)`, and not a direct sum; for a nonzero module category it is the absence of a direct
  sum decomposition, for linear actions that of a linear one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ u

namespace TensorCat

namespace RightModuleCategorySanity

section General

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]

attribute [local instance] mopPreadditiveStructure mopLinearStructure
  MonoidalLeftAction.monoidalOppositeLeftAction

/-- A right module category over `C` is a module category over the monoidal opposite of `C`. -/
theorem isRightModuleCategory_iff_mop :
    IsRightModuleCategory k C M ↔ IsModuleCategory k Cᴹᵒᵖ M := by
  have hu := unmopFunctor_additive C
  have hm := mopFunctor_additive C
  have : (unmopFunctor C).IsEquivalence := (MonoidalOpposite.unmopEquiv C).isEquivalence_functor
  have : (mopFunctor C).IsEquivalence := (MonoidalOpposite.mopEquiv C).isEquivalence_functor
  constructor
  · intro h
    exact
      { toIsLocallyFinite := h.toIsLocallyFinite
        toActionLinear := RightAction.actionLinear_mop k
        preservesFiniteLimits_actionRight := fun m => by
          have := h.preservesFiniteLimits_actionLeft m
          exact (comp_preservesFiniteLimits (unmopFunctor C) (actionLeft C m) :
            PreservesFiniteLimits (unmopFunctor C ⋙ actionLeft C m))
        preservesFiniteColimits_actionRight := fun m => by
          have := h.preservesFiniteColimits_actionLeft m
          exact (comp_preservesFiniteColimits (unmopFunctor C) (actionLeft C m) :
            PreservesFiniteColimits (unmopFunctor C ⋙ actionLeft C m)) }
  · intro h
    have hml := mopFunctor_linear C k
    exact
      { toIsLocallyFinite := h.toIsLocallyFinite
        add_actionHomLeft := fun f g a => h.actionHomRight_add (MonoidalOpposite.mop a) f g
        smul_actionHomLeft := fun r _ _ f a =>
          h.actionHomRight_smul r (MonoidalOpposite.mop a) f
        actionHomRight_add := fun m a a' f g => by
          have h' := h.add_actionHomLeft ((mopFunctor C).map f) ((mopFunctor C).map g) m
          rw [← Functor.map_add] at h'
          exact h'
        actionHomRight_smul := fun r m a a' f => by
          have h' := h.smul_actionHomLeft r ((mopFunctor C).map f) m
          rw [← Functor.map_smul] at h'
          exact h'
        preservesFiniteLimits_actionLeft := fun m => by
          have := h.preservesFiniteLimits_actionRight m
          exact (comp_preservesFiniteLimits (mopFunctor C)
              (MonoidalLeftAction.actionRight Cᴹᵒᵖ m) :
            PreservesFiniteLimits (mopFunctor C ⋙ MonoidalLeftAction.actionRight Cᴹᵒᵖ m))
        preservesFiniteColimits_actionLeft := fun m => by
          have := h.preservesFiniteColimits_actionRight m
          exact (comp_preservesFiniteColimits (mopFunctor C)
              (MonoidalLeftAction.actionRight Cᴹᵒᵖ m) :
            PreservesFiniteColimits (mopFunctor C ⋙ MonoidalLeftAction.actionRight Cᴹᵒᵖ m)) }

/-- The product with a fixed object of `M` keeps monomorphisms and epimorphisms. -/
theorem mono_epi_actionHomRight [h : IsRightModuleCategory k C M] {c c' : C} (f : c ⟶ c')
    (m : M) : (Mono f → Mono (m ⊴ᵣ f)) ∧ (Epi f → Epi (m ⊴ᵣ f)) := by
  have := h.preservesFiniteLimits_actionLeft m
  have := h.preservesFiniteColimits_actionLeft m
  exact ⟨fun _ => inferInstanceAs (Mono ((actionLeft C m).map f)),
    fun _ => inferInstanceAs (Epi ((actionLeft C m).map f))⟩

/-- The product is linear in each of its two arguments. -/
theorem isLinearRightAction_of_isRightModuleCategory [h : IsRightModuleCategory k C M] :
    IsLinearRightAction k C M :=
  h.toIsLinearRightAction

end General

section Examples

/-- A multitensor category is a right module category over itself. -/
theorem isRightModuleCategory_regular (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsMultitensor k C] : IsRightModuleCategory k C C :=
  isRightModuleCategory_self k C

/-- The rational vector spaces over themselves: an indecomposable right module category. -/
theorem fgModuleCat_rat :
    IsRightModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) ∧
      IsIndecomposableRightModuleCategory (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  have := fgModuleCat_isMultitensor (k := ℚ)
  have := fgModuleCat_isTensor (k := ℚ)
  ⟨isRightModuleCategory_self ℚ _, isIndecomposableRightModuleCategory_self ℚ _⟩

open VecG

variable {k : Type u} [Field k] {G : Type} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) (L : Subgroup G) (ψ : L → L → kˣ)
  (hψ : IsTwistedCochain ω L ψ)

/-- The categories `M(L, ψ)` are right module categories over `Vec_G^ω`. -/
theorem isRightModuleCategory_twistedModuleCat :
    IsRightModuleCategory k (VecG k ω) (TwistedModuleCat ω L ψ hψ) :=
  have hA := isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ hψ
  { toIsLocallyFinite := hA.isLocallyFinite
    toIsLinearRightAction := RightAction.isLinearRightAction (k := k) _
    preservesFiniteLimits_actionLeft := hA.preservesFiniteLimits_actionLeft
    preservesFiniteColimits_actionLeft := hA.preservesFiniteColimits_actionLeft }

/-- The categories `M(L, ψ)` are indecomposable. -/
theorem isIndecomposableRightModuleCategory_twistedModuleCat :
    IsIndecomposableRightModuleCategory (VecG k ω) (TwistedModuleCat ω L ψ hψ) :=
  (isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ hψ).isIndecomposable

end Examples

section NonExamples

/-- All vector spaces are not a right module category over themselves. -/
theorem not_isRightModuleCategory_moduleCat (k : Type u) [Field k] :
    ¬ IsRightModuleCategory k (ModuleCat.{u} k) (ModuleCat.{u} k) :=
  fun h => moduleCat_not_isLocallyFinite k h.toIsLocallyFinite

/-- The modules over the dual numbers are not a right module category over themselves: the
tensor product is not exact. -/
theorem not_isRightModuleCategory_dualNumber_rat :
    haveI := fgModuleCat_monoidalLinear_of_commRing ℚ (DualNumber ℚ)
    ¬ IsRightModuleCategory ℚ (FGModuleCat.{0} (DualNumber ℚ))
      (FGModuleCat.{0} (DualNumber ℚ)) :=
  not_isRightModuleCategory_dualNumber ℚ

attribute [local instance] opLinear BoxOp.monoidalPreadditive_op BoxOp.monoidalLinear_op in
/-- The opposite of the modules over the dual numbers is not a right module category over itself,
although the product is left exact in the acting object: it is not right exact. -/
theorem not_isRightModuleCategory_dualNumber_op_rat :
    haveI := fgModuleCat_monoidalLinear_of_commRing ℚ (DualNumber ℚ)
    (∀ m : (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ,
      PreservesFiniteLimits (actionLeft (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ m
        (D := (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ))) ∧
    ¬ IsRightModuleCategory ℚ (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ
      (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ := by
  have := fgModuleCat_monoidalLinear_of_commRing ℚ (DualNumber ℚ)
  refine ⟨fun m => ?_, fun h => ?_⟩
  · have := isNoetherianRing_dualNumber ℚ
    have := preservesFiniteColimits_tensorRight_fgModuleCat m.unop
    have : PreservesFiniteColimits (tensorLeft m.unop) :=
      preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight m.unop).symm
    have : PreservesFiniteLimits (tensorLeft m.unop).op := preservesFiniteLimits_op _
    exact preservesFiniteLimits_of_natIso
      (NatIso.ofComponents (fun c => Iso.refl _) :
        (tensorLeft m.unop).op ≅ actionLeft (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ m)
  · have := mono_epsIncl ℚ
    have := h.preservesFiniteColimits_actionLeft (Opposite.op (epsObj ℚ))
    have he : Epi ((actionLeft (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ (Opposite.op (epsObj ℚ))
      (D := (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ)).map (epsIncl ℚ).op) := inferInstance
    exact not_mono_epsIncl_whiskerRight ℚ
      (mono_whiskerRight_of_mono_whiskerLeft (epsObj ℚ) (epsIncl ℚ)
        (@unop_mono_of_epi _ _ _ _ _ he))

/-- Polynomials acting through their values at `0`: a bilinear action on a locally finite
category that is not exact, so not a right module category. -/
theorem not_isRightModuleCategory_polyUnit :
    IsLocallyFinite ℚ (FGModuleCat.{0} ℚ) ∧ IsLinearRightAction ℚ PolyUnit (FGModuleCat.{0} ℚ) ∧
      ¬ IsRightModuleCategory ℚ PolyUnit (FGModuleCat.{0} ℚ) := by
  refine ⟨fgModuleCat_isLocallyFinite, inferInstance, fun h => ?_⟩
  have hX : Epi PolyUnit.varX :=
    ⟨fun g g' e => mul_left_cancel₀ (M₀ := Polynomial ℚ) Polynomial.X_ne_zero
      (show Polynomial.X * PolyUnit.toPoly g = Polynomial.X * PolyUnit.toPoly g' from e)⟩
  have hepi := (mono_epi_actionHomRight ℚ PolyUnit (FGModuleCat.{0} ℚ) (h := h) PolyUnit.varX
    (𝟙_ (FGModuleCat.{0} ℚ))).2 hX
  rw [PolyUnit.actionHomRight_varX] at hepi
  have hepi' : Epi (0 : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) := hepi
  exact id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end
    ((IsZero.of_epi_zero (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))).eq_of_src _ _)

/-- The trivial action on vector spaces is not a right module category. -/
theorem not_isRightModuleCategory_trivialRightAction :
    letI := trivialRightAction (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    ¬ IsRightModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) := by
  intro h
  exact not_isLinearRightAction_trivialRightAction ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    (𝟙_ (FGModuleCat.{0} ℚ))
    (id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end)
    h.toIsLinearRightAction

/-- The complex vector spaces, in which a scalar is to act as its conjugate. -/
def StarVec : Type 1 := FGModuleCat.{0} ℂ

/-- The category structure of the copy. -/
instance StarVec.category : Category.{0} StarVec :=
  inferInstanceAs (Category.{0} (FGModuleCat.{0} ℂ))

/-- The additive structure of the copy. -/
instance StarVec.preadditive : Preadditive StarVec :=
  inferInstanceAs (Preadditive (FGModuleCat.{0} ℂ))

/-- The underlying vector space. -/
def StarVec.toVec (X : StarVec) : FGModuleCat.{0} ℂ := X

/-- The conjugate scalars. -/
instance StarVec.linear : Linear ℂ StarVec where
  homModule X Y := Module.compHom (X.toVec ⟶ Y.toVec) (starRingEnd ℂ)
  smul_comp X Y Z r f g :=
    Linear.smul_comp (C := FGModuleCat.{0} ℂ) X.toVec Y.toVec Z.toVec (starRingEnd ℂ r) f g
  comp_smul X Y Z f r g :=
    Linear.comp_smul (C := FGModuleCat.{0} ℂ) X.toVec Y.toVec Z.toVec f (starRingEnd ℂ r) g

/-- The tensor product as a right action on the copy. -/
instance StarVec.action : MonoidalRightAction (FGModuleCat.{0} ℂ) StarVec :=
  inferInstanceAs (MonoidalRightAction (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ))

/-- Multiplication by `i` is not multiplication by its conjugate. -/
theorem I_sub_conj_ne_zero : Complex.I - starRingEnd ℂ Complex.I ≠ 0 := by
  simp [Complex.ext_iff]

/-- With conjugate scalars the complex vector spaces are not a right module category: the action
is exact and additive and is not linear. -/
theorem not_isRightModuleCategory_starVec :
    ¬ IsRightModuleCategory ℂ (FGModuleCat.{0} ℂ) StarVec := by
  intro h
  let u : FGModuleCat.{0} ℂ := 𝟙_ (FGModuleCat.{0} ℂ)
  have h0 : u ◁ (Complex.I • 𝟙 u) = starRingEnd ℂ Complex.I • (u ◁ 𝟙 u) :=
    h.toIsLinearRightAction.actionHomRight_smul Complex.I (m := (u : StarVec)) (𝟙 u)
  rw [MonoidalLinear.whiskerLeft_smul] at h0
  have h1 : (Complex.I - starRingEnd ℂ Complex.I) • 𝟙 (u ⊗ u) = 0 := by
    rw [sub_smul, ← whiskerLeft_id, h0, sub_self]
  refine id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℂ)).unit_end ?_
  have h2 := (smul_eq_zero.1 h1).resolve_left I_sub_conj_ne_zero
  rw [← (λ_ u).inv_hom_id, ← Category.id_comp (λ_ u).hom]
  exact (congrArg (fun f => (λ_ u).inv ≫ f ≫ (λ_ u).hom) h2).trans (by simp)

end NonExamples

section Equivalence

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction in
/-- Two right module categories over `C` are equivalent exactly when they are equivalent module
categories over the monoidal opposite of `C`. -/
theorem isRightModuleEquivalent_iff_mop (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
    [MonoidalRightAction C N] :
    IsRightModuleEquivalent k C M N ↔ IsModuleEquivalent k Cᴹᵒᵖ M N :=
  Checks.RightModuleEquivalence.isRightModuleEquivalent_iff_isModuleEquivalent k C M N

/-- Every right module category is equivalent to itself and equivalence is transitive. -/
theorem isRightModuleEquivalent_refl_trans (k : Type w) [Semiring k] (C : Type u₁)
    [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction C M] (N : Type u₃) [Category.{v₃} N] [Preadditive N]
    [Linear k N] [MonoidalRightAction C N] (P : Type u₄) [Category.{v₄} P] [Preadditive P]
    [Linear k P] [MonoidalRightAction C P] :
    IsRightModuleEquivalent k C M M ∧
      (IsRightModuleEquivalent k C M N → IsRightModuleEquivalent k C N P →
        IsRightModuleEquivalent k C M P) :=
  ⟨isRightModuleEquivalent_refl k C M, fun h h' => h.trans h'⟩

/-- A copy of the rational vector spaces, to carry the trivial action. -/
def TrivialVec : Type 1 := FGModuleCat.{0} ℚ

/-- The category structure of the copy. -/
instance TrivialVec.category : Category.{0} TrivialVec :=
  inferInstanceAs (Category.{0} (FGModuleCat.{0} ℚ))

/-- The additive structure of the copy. -/
instance TrivialVec.preadditive : Preadditive TrivialVec :=
  inferInstanceAs (Preadditive (FGModuleCat.{0} ℚ))

/-- The linear structure of the copy. -/
instance TrivialVec.linear : Linear ℚ TrivialVec :=
  inferInstanceAs (Linear ℚ (FGModuleCat.{0} ℚ))

/-- The trivial action on the copy. -/
instance TrivialVec.action : MonoidalRightAction (FGModuleCat.{0} ℚ) TrivialVec :=
  trivialRightAction _ _

/-- The vector spaces with the regular and with the trivial action are not equivalent, although
they are the same category. -/
theorem not_isRightModuleEquivalent_trivial :
    ¬ IsRightModuleEquivalent ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) TrivialVec :=
  not_isRightModuleEquivalent_trivialRightAction ℚ (FGModuleCat.{0} ℚ) TrivialVec
    (𝟙_ (FGModuleCat.{0} ℚ)) fun h =>
      id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end
        (h.eq_of_src _ _)

/-- The complex vector spaces with the usual and with the conjugate scalars are not equivalent as
right module categories, although their categories and actions agree. -/
theorem not_isRightModuleEquivalent_starVec :
    ¬ IsRightModuleEquivalent ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) StarVec := by
  rintro ⟨F, hF, hadd, hlin, heq⟩
  let u : FGModuleCat.{0} ℂ := 𝟙_ (FGModuleCat.{0} ℂ)
  let n : FGModuleCat.{0} ℂ := (F.obj u).toVec
  let p : FGModuleCat.{0} ℂ := (F.obj (u ⊗ u)).toVec
  let μ : n ⊗ u ⟶ p := Functor.LaxRightLinear.μᵣ F u u
  have h : n ◁ (Complex.I • 𝟙 u) ≫ μ = μ ≫ F.map (u ◁ (Complex.I • 𝟙 u)) :=
    Functor.LaxRightLinear.μᵣ_naturality_right F u (Complex.I • 𝟙 u)
  have hmap : F.map (u ◁ (Complex.I • 𝟙 u)) = Complex.I • 𝟙 (F.obj (u ⊗ u)) := by
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
    exact (F.map_smul Complex.I (𝟙 (u ⊗ u))).trans (congrArg _ (F.map_id _))
  have hmap' : (F.map (u ◁ (Complex.I • 𝟙 u)) : p ⟶ p) = starRingEnd ℂ Complex.I • 𝟙 p := hmap
  have h' : n ◁ (Complex.I • 𝟙 u) ≫ μ = μ ≫ (starRingEnd ℂ Complex.I • 𝟙 p) :=
    h.trans (congrArg (μ ≫ ·) hmap')
  rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id] at h'
  have h1 : (Complex.I - starRingEnd ℂ Complex.I) • μ = 0 := by rw [sub_smul, h', sub_self]
  have h2 : μ = 0 := (smul_eq_zero.1 h1).resolve_left I_sub_conj_ne_zero
  have h3 : F.map (𝟙 (u ⊗ u)) = F.map 0 := by
    rw [F.map_id, F.map_zero]
    exact (Functor.RightLinear.μᵣIso F u u).inv_hom_id.symm.trans
      ((congrArg (_ ≫ ·) h2).trans comp_zero)
  refine id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℂ)).unit_end ?_
  rw [← (λ_ u).inv_hom_id, ← Category.id_comp (λ_ u).hom]
  exact (congrArg (fun f => (λ_ u).inv ≫ f ≫ (λ_ u).hom) (F.map_injective h3)).trans (by simp)

/-- A category with one object and one morphism, to be the zero module category. -/
def ZeroVec : Type := Discrete PUnit.{1}

/-- The category structure. -/
instance ZeroVec.category : Category.{0} ZeroVec := inferInstanceAs (Category (Discrete PUnit.{1}))

/-- Any two morphisms are equal. -/
instance ZeroVec.subsingleton (a b : ZeroVec) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (ULift.{0} (PLift ((a : Discrete PUnit.{1}).as = (b : Discrete PUnit.{1}).as))))

/-- The only morphism. -/
def ZeroVec.hom (a b : ZeroVec) : a ⟶ b :=
  (Discrete.eqToHom (Subsingleton.elim _ _) : (a : Discrete PUnit.{1}) ⟶ b)

/-- The additive structure. -/
instance ZeroVec.preadditive : Preadditive ZeroVec where
  homGroup a b :=
    { zero := hom a b
      add := fun _ _ => hom a b
      neg := fun _ => hom a b
      nsmul := fun _ _ => hom a b
      nsmul_zero := fun _ => Subsingleton.elim _ _
      nsmul_succ := fun _ _ => Subsingleton.elim _ _
      zsmul := fun _ _ => hom a b
      zsmul_zero' := fun _ => Subsingleton.elim _ _
      zsmul_succ' := fun _ _ => Subsingleton.elim _ _
      zsmul_neg' := fun _ _ => Subsingleton.elim _ _
      add_assoc := fun _ _ _ => Subsingleton.elim _ _
      zero_add := fun _ => Subsingleton.elim _ _
      add_zero := fun _ => Subsingleton.elim _ _
      add_comm := fun _ _ => Subsingleton.elim _ _
      neg_add_cancel := fun _ => Subsingleton.elim _ _ }
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The linear structure. -/
instance ZeroVec.linear : Linear ℚ ZeroVec where
  homModule a b :=
    { smul := fun _ _ => hom a b
      one_smul := fun _ => Subsingleton.elim _ _
      mul_smul := fun _ _ _ => Subsingleton.elim _ _
      smul_zero := fun _ => Subsingleton.elim _ _
      smul_add := fun _ _ _ => Subsingleton.elim _ _
      add_smul := fun _ _ _ => Subsingleton.elim _ _
      zero_smul := fun _ => Subsingleton.elim _ _ }
  smul_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_smul _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The action on the zero category. -/
instance ZeroVec.action : MonoidalRightAction (FGModuleCat.{0} ℚ) ZeroVec :=
  trivialRightAction _ _

/-- The zero module category is not equivalent to the vector spaces, although it maps fully
faithfully into them. -/
theorem not_isRightModuleEquivalent_zero :
    ¬ IsRightModuleEquivalent ℚ (FGModuleCat.{0} ℚ) ZeroVec (FGModuleCat.{0} ℚ) := by
  rintro ⟨F, _, _, _, _⟩
  let u : FGModuleCat.{0} ℚ := 𝟙_ _
  refine id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end ?_
  have h : IsZero (F.objPreimage u) :=
    (IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _)
  exact ((F.map_isZero h).of_iso (F.objObjPreimageIso u).symm).eq_of_src _ _

open SignTwistedAction MonoidalOpposite in
/-- Coherence counts: the action of the group of order two on a rational line and its twist by the
sign cocycle agree on objects and morphisms and are not equivalent, as `-1` is no square. -/
theorem not_isRightModuleEquivalent_signTwisted :
    letI := fun t => MonoidalRightAction.monoidalOppositeRightAction GroupTwo (Line t)
    ¬ IsRightModuleEquivalent ℚ GroupTwoᴹᵒᵖ (Line false) (Line true) := by
  let _ := fun t => MonoidalRightAction.monoidalOppositeRightAction GroupTwo (Line t)
  rintro ⟨F, hF, -, -, -⟩
  let d : Line false := ⟨⟩
  let μ : GroupTwo → ℚ := fun c => Functor.LaxRightLinear.μᵣ F d (mop c)
  have hid : F.map (𝟙 d) = (1 : ℚ) := F.map_id d
  have hunit : (1 : ℚ) = μ (𝟙_ GroupTwo) * F.map (𝟙 d) :=
    Functor.LaxRightLinear.μᵣ_unitality (C := GroupTwoᴹᵒᵖ) F d
  have hassoc : μ (gen ⊗ gen) * F.map (signIso false gen.as gen.as d).hom =
      sign true gen.as gen.as * (μ gen * μ gen) :=
    Functor.LaxRightLinear.μᵣ_associativity F d (mop gen) (mop gen)
  have h1 : (signIso false gen.as gen.as d).hom = 𝟙 d := by
    show sign false gen.as gen.as = (1 : ℚ)
    simp [sign]
  have hg : gen ⊗ gen = 𝟙_ GroupTwo := rfl
  have hs : sign true gen.as gen.as = -1 := if_pos ⟨rfl, by decide, by decide⟩
  rw [hid, mul_one] at hunit
  rw [h1, hid, mul_one, hg, ← hunit, hs] at hassoc
  nlinarith [mul_self_nonneg (μ gen)]

open Polynomial in
attribute [local instance] linearSingleObj in
/-- Additivity counts: over the field with two elements the polynomials in one and in two variables
have the same products, so that a functor between these linear categories with one object can respect
composition and scalars and be an equivalence, but none is additive. -/
theorem not_isRightModuleEquivalent_polynomial :
    letI := trivialRightAction (Discrete PUnit.{1}) (SingleObj (ZMod 2)[X])
    letI := trivialRightAction (Discrete PUnit.{1}) (SingleObj (ZMod 2)[X][X])
    ¬ IsRightModuleEquivalent (ZMod 2) (Discrete PUnit.{1}) (SingleObj (ZMod 2)[X])
      (SingleObj (ZMod 2)[X][X]) := by
  rintro ⟨F, -, hF, -, hF'⟩
  exact not_exists_additive_equivalence_polynomial ⟨F, hF, hF'⟩

end Equivalence

section Conjugate

open VecG RightAction

variable {k : Type u} [Field k] {G : Type} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) (L : Subgroup G) (ψ : L → L → kˣ)
  (hψ : IsTwistedCochain ω L ψ)

/-- `M(L, ψ)` is equivalent to `M(L', ψ_g)` for `L' = g⁻¹ L g`. -/
theorem isRightModuleEquivalent_conjugate (hω : groupCohomology.IsNormalizedMulCocycle₃ ω.1)
    (g : G) (L' : Subgroup G) (hL : L' = L.comap (MulAut.conj g : G →* G))
    (hL' : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom)
    (hψ' : IsTwistedCochain ω L' (conjugateCochain ω g ψ hL')) :
    IsRightModuleEquivalent k (VecG k ω) (TwistedModuleCat ω L ψ hψ)
      (TwistedModuleCat ω L' (conjugateCochain ω g ψ hL') hψ') := by
  obtain ⟨F, hF, hadd, hlin, heq⟩ :=
    (isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ hψ).exists_equivalence_of_conjugate hω
      (isTwistedGroupAlgebra_twistedGroupAlgebra ω L' _ hψ') g hL (fun _ => 1) fun x y => by
      simp only [conjugateCochain, IsTwistedGroupAlgebra.conjCochain,
        IsTwistedGroupAlgebra.conjElem, mul_one, one_mul]
      rw [mul_comm (ψ _ _)]
      exact mul_right_comm _ _ _
  exact ⟨F, hF, hadd, hlin, heq⟩

end Conjugate


section Indecomposable

/-- The zero category is not an indecomposable right module category. -/
theorem not_isIndecomposableRightModuleCategory_zero :
    ¬ IsIndecomposableRightModuleCategory (Discrete PUnit.{1}) (Discrete PUnit.{1}) := fun h =>
  h.1 fun _ => ⟨fun _ => ⟨⟨⟨eqToHom (Subsingleton.elim _ _)⟩, fun _ => Subsingleton.elim _ _⟩⟩,
    fun _ => ⟨⟨⟨eqToHom (Subsingleton.elim _ _)⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩

/-- Two copies of the vector spaces, acted on componentwise, are not indecomposable. -/
theorem not_isIndecomposableRightModuleCategory_vec_prod :
    letI := MonoidalLeftAction.monoidalOppositeLeftAction (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    letI := rightActionOfMonoidalOppositeLeftAction (FGModuleCat.{0} ℚ)
      (FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ)
    ¬ IsIndecomposableRightModuleCategory (FGModuleCat.{0} ℚ)
      (FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ) :=
  have h : ∃ m : FGModuleCat.{0} ℚ, ¬ IsZero m := ⟨𝟙_ (FGModuleCat.{0} ℚ), fun h =>
    id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end (h.eq_of_src _ _)⟩
  not_isIndecomposableRightModuleCategory_prod _ _ _ h h

open MonoidalOpposite Functor.LaxRightLinear Functor.LaxLeftLinear in
/-- A right module category `M` that is not zero is indecomposable exactly when no direct sum of two
nonzero right module categories is equivalent to `M`: there is no equivalence of `M` with a product
`M₁ × M₂` of two such whose components are module functors. -/
theorem isIndecomposableRightModuleCategory_iff_of_exists_not_isZero (C : Type u₁)
    [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
    [MonoidalRightAction C M] (hM : ∃ m : M, ¬ IsZero m) :
    IsIndecomposableRightModuleCategory C M ↔
      ¬ ∃ (M₁ M₂ : Type u₂) (_ : Category.{v₂} M₁) (_ : Category.{v₂} M₂)
        (_ : MonoidalRightAction C M₁) (_ : MonoidalRightAction C M₂) (F : M ⥤ M₁ × M₂)
        (_ : (F ⋙ CategoryTheory.Prod.fst M₁ M₂).RightLinear C)
        (_ : (F ⋙ CategoryTheory.Prod.snd M₁ M₂).RightLinear C),
        F.IsEquivalence ∧ (∃ m : M₁, ¬ IsZero m) ∧ ∃ m : M₂, ¬ IsZero m := by
  let := MonoidalLeftAction.monoidalOppositeLeftAction C M
  constructor
  · rintro h ⟨M₁, M₂, _, _, _, _, F, hF₁, hF₂, _, ⟨m₁, h₁⟩, m₂, h₂⟩
    let := MonoidalLeftAction.monoidalOppositeLeftAction C M₁
    let := MonoidalLeftAction.monoidalOppositeLeftAction C M₂
    let : F.LeftLinear Cᴹᵒᵖ := leftLinearOfLaxLineator F
      (fun c m => Iso.prod (Functor.RightLinear.μᵣIso (F ⋙ CategoryTheory.Prod.fst M₁ M₂) m c.unmop)
        (Functor.RightLinear.μᵣIso (F ⋙ CategoryTheory.Prod.snd M₁ M₂) m c.unmop))
      (fun f m => Prod.hom_ext (μᵣ_naturality_right (F ⋙ CategoryTheory.Prod.fst M₁ M₂) m f.unmop)
        (μᵣ_naturality_right (F ⋙ CategoryTheory.Prod.snd M₁ M₂) m f.unmop))
      (fun c _ _ f => Prod.hom_ext
        (μᵣ_naturality_left (F ⋙ CategoryTheory.Prod.fst M₁ M₂) f c.unmop)
        (μᵣ_naturality_left (F ⋙ CategoryTheory.Prod.snd M₁ M₂) f c.unmop))
      (fun c c' m => Prod.hom_ext
        (μᵣ_associativity (F ⋙ CategoryTheory.Prod.fst M₁ M₂) m c'.unmop c.unmop)
        (μᵣ_associativity (F ⋙ CategoryTheory.Prod.snd M₁ M₂) m c'.unmop c.unmop))
      (fun m => Prod.hom_ext (μᵣ_unitality (F ⋙ CategoryTheory.Prod.fst M₁ M₂) m)
        (μᵣ_unitality (F ⋙ CategoryTheory.Prod.snd M₁ M₂) m))
    exact (h.2 M₁ M₂ F).elim (fun h' => h₁ (h' m₁)) fun h' => h₂ (h' m₂)
  · refine fun h => ⟨fun h0 => hM.elim fun m hm => hm (h0 m), fun M₁ M₂ _ _ _ _ F _ _ => ?_⟩
    by_contra hne
    push Not at hne
    let i₁ := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction C M₁
    let i₂ := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction C M₂
    let p₁ := CategoryTheory.Prod.fst M₁ M₂
    let p₂ := CategoryTheory.Prod.snd M₁ M₂
    exact h ⟨M₁, M₂, _, _, i₁, i₂, F,
      rightLinearOfLaxLineator (F ⋙ p₁)
        (fun m c => p₁.mapIso (Functor.LeftLinear.μₗIso F (mop c) m))
        (fun m _ _ f => congrArg p₁.map (μₗ_naturality_left F ((mopFunctor C).map f) m))
        (fun f c => congrArg p₁.map (μₗ_naturality_right F (mop c) f))
        (fun m c c' => congrArg p₁.map (μₗ_associativity F (mop c') (mop c) m))
        (fun m => congrArg p₁.map (μₗ_unitality (C := Cᴹᵒᵖ) F m)),
      rightLinearOfLaxLineator (F ⋙ p₂)
        (fun m c => p₂.mapIso (Functor.LeftLinear.μₗIso F (mop c) m))
        (fun m _ _ f => congrArg p₂.map (μₗ_naturality_left F ((mopFunctor C).map f) m))
        (fun f c => congrArg p₂.map (μₗ_naturality_right F (mop c) f))
        (fun m c c' => congrArg p₂.map (μₗ_associativity F (mop c') (mop c) m))
        (fun m => congrArg p₂.map (μₗ_unitality (C := Cᴹᵒᵖ) F m)), ‹_›, hne⟩

open VecG in
/-- The classification of the indecomposable right module categories over `Vec_G^ω` needs the
clause that the category is not zero: a module category all of whose objects are zero objects is
not equivalent to any `M(L, ψ)`. -/
theorem not_isRightModuleEquivalent_twistedModuleCat_of_forall_isZero {k : Type u} [Field k]
    {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) (M : Type u₂)
    [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction (VecG k ω) M]
    (hM : ∀ m : M, IsZero m) (L : Subgroup G) (ψ : L → L → kˣ) (hψ : IsTwistedCochain ω L ψ) :
    ¬ IsRightModuleEquivalent k (VecG k ω) M (TwistedModuleCat ω L ψ hψ) := by
  rintro ⟨F, _, _, _, _⟩
  exact (isIndecomposableRightModuleCategory_twistedModuleCat ω L ψ hψ).1 fun m =>
    (F.map_isZero (hM (F.objPreimage m))).of_iso (F.objObjPreimageIso m).symm

end Indecomposable

section Decomposition

attribute [local instance] mopPreadditiveStructure mopLinearStructure
  MonoidalLeftAction.monoidalOppositeLeftAction

/-- For a bilinear right action on a linear category with a zero object and binary biproducts,
indecomposability is the source's one by linear direct sums: the category is not zero, and of
two classes of objects stable under the product, without nonzero morphisms between them, whose
sums give every object, one consists of zero objects. -/
theorem isIndecomposableRightModuleCategory_iff_splitting (k : Type w) [Field k] {C : Type u₁}
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] [IsLinearRightAction k C M] [HasZeroObject M]
    [HasBinaryBiproducts M] :
    IsIndecomposableRightModuleCategory C M ↔ (∃ m : M, ¬ IsZero m) ∧
      ∀ P Q : ObjectProperty M, (∀ (m : M) (c : C), P m → P (m ⊙ᵣ c)) →
        (∀ (m : M) (c : C), Q m → Q (m ⊙ᵣ c)) →
        (∀ m : M, ∃ (p q : M) (b : BinaryBicone p q),
          P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (m ≅ b.pt)) →
        (∀ p q : M, P p → Q q → ∀ f : p ⟶ q, f = 0) →
        (∀ p q : M, P p → Q q → ∀ f : q ⟶ p, f = 0) →
        (∀ m : M, P m → IsZero m) ∨ ∀ m : M, Q m → IsZero m := by
  have := RightAction.actionLinear_mop k (C := C) (D := M)
  refine (isIndecomposableModuleCategory_iff_isIndecomposableAction k).trans
    ⟨fun h => ⟨h.1, fun P Q hP hQ => h.2 P Q (fun X m => hP m X.unmop) fun X m => hQ m X.unmop⟩,
      fun h => ⟨h.1, fun P Q hP hQ =>
        h.2 P Q (fun m c => hP (MonoidalOpposite.mop c) m)
          fun m c => hQ (MonoidalOpposite.mop c) m⟩⟩

end Decomposition

end RightModuleCategorySanity

end TensorCat

end
