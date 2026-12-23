import Canon.TensorCat.CStarModule
import Canon.TensorCat.UnitaryModule.Sanity
import Canon.TensorCat.Witnesses.SignTwist
import Canon.Lemmas.FurtherNotions.SignedCopies
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.ScaledRegularAction
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.Lemmas.TensorCat.UnitaryModuleDagger
import Canon.Lemmas.TensorCat.VecG.ModuleNonExamples
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Tests for C*-module categories

Examples: every C*-fusion category acting on itself, in particular finite-dimensional Hilbert
spaces with the adjoint.
Non-example: two copies of every finite-dimensional Hilbert space, with the adjoint multiplied by
`-1` on the maps from one copy to the other. Hilbert spaces act on both copies alike and all the
other laws hold, but the forms on the maps from a line to a line of the other copy are negative
definite. Nor is a C*-fusion category acting on itself with the associativity constraint halved and
the unit constraint doubled one: the dagger is C*-positive, but the constraints are not unitary.
Graded vector spaces with weighted inner products fail only the `∗`-functor law, signed vector
spaces with constraints moved along the scalars `1`, `2` fail only the unitarity of the
associativity constraint, and graded vector spaces over an infinite group have infinitely many
simple objects. Properness of the dagger and unitarity of the unit constraint follow from the other
laws.
Properties: the notion is that of `TensorCat.IsUnitaryModuleCategory`; the forms on the morphisms
out of a simple object are positive definite; isomorphic objects are unitarily isomorphic.
-/

noncomputable section

namespace TensorCat.CStarModuleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction DaggerCategory

universe v₁ u₁ v₂ u₂

section General

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- A C*-fusion category acting on itself by the tensor product is a C*-module category. -/
theorem isCStarModuleCategory_self : IsCStarModuleCategory C C :=
  { toIsModuleCategory := (isExactModuleCategory_self ℂ C).toIsModuleCategory
    finite_semisimple := ⟨inferInstance, inferInstance⟩
    eq_zero_of_dagger_comp_self := fun f hf =>
      IsUnitaryFusion.eq_zero_of_dagger_comp_self f hf
    dagger_actionHom := fun f g => IsUnitaryFusion.dagger_tensorHom f g
    dagger_actionAssocIso := fun X Y Z => IsUnitaryFusion.dagger_associator X Y Z
    dagger_actionUnitIso := fun X => IsUnitaryFusion.dagger_leftUnitor X
    cstarPositive := IsCStarFusion.cstarPositive }

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M]

/-- Over a C*-fusion category the C*-module categories are the unitary module categories. -/
theorem isCStarModuleCategory_iff : IsCStarModuleCategory C M ↔ IsUnitaryModuleCategory C M :=
  ⟨fun _ => IsCStarModuleCategory.toIsUnitaryModuleCategory, fun h => { h with }⟩

/-- In a C*-module category the Hermitian form on the morphisms out of a simple object is
positive definite: `f† ∘ f = r • 𝟙` with `r > 0` for every `f ≠ 0`. -/
theorem exists_pos_comp_dagger_self [IsCStarModuleCategory C M] {S X : M} [Simple S]
    {f : S ⟶ X} (hf : f ≠ 0) : ∃ r : ℝ, 0 < r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 S := by
  have hm : IsUnitaryModuleCategory C M := IsCStarModuleCategory.toIsUnitaryModuleCategory
  have : IsLocallyFinite ℂ M := hm.toIsModuleCategory.toIsLocallyFinite
  have hker : HasKernels M := IsLocallyFinite.hasKernels ℂ M
  have hfin : FiniteDimensional ℂ (S ⟶ S) := IsLocallyFinite.finite_hom (k := ℂ) S S
  obtain ⟨g, hg⟩ := IsCStarModuleCategory.cstarPositive (C := C) f
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ g
  have h1 : f ≫ dagger f = ((Complex.normSq c : ℝ) : ℂ) • 𝟙 S := by
    rw [hg, ← hc, DaggerCategory.dagger_smul, DaggerCategory.dagger_id, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, smul_smul, Complex.normSq_eq_conj_mul_self, mul_comm]
  refine ⟨Complex.normSq c, lt_of_le_of_ne (Complex.normSq_nonneg c) fun h0 => hf ?_, h1⟩
  have h2 : f ≫ dagger f = 0 := by rw [h1, ← h0, Complex.ofReal_zero, zero_smul]
  have h3 : dagger f = 0 := hm.eq_zero_of_dagger_comp_self (dagger f) (by rwa [dagger_dagger])
  rw [← dagger_dagger f, h3, map_zero]

/-- In a C*-module category isomorphic objects are unitarily isomorphic. -/
theorem exists_unitary_iso [IsCStarModuleCategory C M] {X Y : M} (e : X ≅ Y) :
    ∃ u : X ≅ Y, dagger u.hom = u.inv :=
  have : IsLocallyFinite ℂ M :=
    (IsCStarModuleCategory.toIsUnitaryModuleCategory (C := C) (M := M)).toIsLocallyFinite
  exists_unitary_iso_of_isCStarPositive (IsCStarModuleCategory.cstarPositive (C := C)) e

section Scaled

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] ScaledRegular.monoidal

/-- A C*-fusion category acting on itself with the associator divided by `2` and the left unitor
multiplied by `2` is not a C*-module category, although its dagger is C*-positive: the
constraints of the action are not unitary. -/
theorem not_isCStarModuleCategory_scaled :
    ¬ IsCStarModuleCategory C
      (RestrictAlong (ScaledRegular.functor C (Units.mk0 2 two_ne_zero)) C) := by
  intro h
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun e => by
    have h1 : algebraMap ℂ (End (𝟙_ C)) 1 = algebraMap ℂ (End (𝟙_ C)) 0 := by
      rw [map_one, map_zero]
      exact e
    exact one_ne_zero ((IsFusion.unit_end (k := ℂ) (C := C)).1 h1)
  exact ScaledRegular.dagger_unitConstraint_ne C (IsUnitaryFusion.dagger_leftUnitor _) h0
    fun m => h.dagger_actionUnitIso m

end Scaled

end General

/-! ### Hilbert spaces and their signed copies -/

section Hilbert

attribute [local instance] FdHilb.adjointDagger

/-- Finite-dimensional Hilbert spaces with the adjoint form a C*-fusion category. -/
theorem isCStarFusion_fdHilb : IsCStarFusion FdHilb :=
  have h := FurtherNotions.isUnitaryFusion_adjointDagger
  { h with cstarPositive := fun _ _ f => h.exists_comp_dagger_eq f }

attribute [local instance] isCStarFusion_fdHilb

/-- Finite-dimensional Hilbert spaces with the adjoint, acting on themselves, form a C*-module
category. -/
theorem isCStarModuleCategory_fdHilb : IsCStarModuleCategory FdHilb FdHilb :=
  isCStarModuleCategory_self

/-- Two copies of every Hilbert space, with the adjoint multiplied by `-1` on the maps from one copy
to the other, satisfy all laws but C*-positivity: `-1` is no `g† ∘ g` on a line. -/
theorem not_isCStarModuleCategory_signedCopies :
    FurtherNotions.IsProperModuleCategory FdHilb (FurtherNotions.SignedCopies FdHilb) ∧
      ¬ IsCStarModuleCategory FdHilb (FurtherNotions.SignedCopies FdHilb) :=
  ⟨FurtherNotions.SignedCopies.isProperModuleCategory FdHilb,
    fun h => FurtherNotions.SignedCopies.not_isCStarPositive FdHilb h.cstarPositive⟩

end Hilbert

/-! ### The other laws -/

section OtherLaws

open VecG groupCohomology
open UnitaryModuleSanity (not_isUnitaryModuleCategory_weighted not_isUnitaryModuleCategory_cobId
  not_isUnitaryModuleCategory_pushforward_of_infinite)

variable {G : Type} [Group G] {ω : mulCocycles₃ G ℂˣ}

/-- Non-example. With the inner product of every object `X` multiplied by `dim X + 1` the action
of graded vector spaces on themselves does not commute with the daggers. -/
theorem not_isCStarModuleCategory_weighted [Finite G] [IsUnitaryCocycle ω]
    [IsCStarFusion (VecG ℂ ω)] :
    ¬ @IsCStarModuleCategory (VecG ℂ ω) _ _ (VecG ℂ ω) _ _ _ _ _ _ _ _ _ (weightedDagger ω) :=
  fun h => not_isUnitaryModuleCategory_weighted (ω := ω)
    (@IsCStarModuleCategory.toIsUnitaryModuleCategory (VecG ℂ ω) _ _ (VecG ℂ ω) _ _ _ _ _ _ _ _ _
      (weightedDagger ω) h)

/-- Non-example. Graded vector spaces acting on two copies of themselves, with the adjoint multiplied
by `-1` on the maps from one copy to the other, fail C*-positivity alone. -/
theorem not_isCStarModuleCategory_signedCopies_vecG [Finite G] [IsUnitaryCocycle ω]
    [IsCStarFusion (VecG ℂ ω)] :
    ¬ IsCStarModuleCategory (VecG ℂ ω) (FurtherNotions.SignedCopies (VecG ℂ ω)) :=
  fun h => FurtherNotions.SignedCopies.not_isCStarPositive (VecG ℂ ω) h.cstarPositive

attribute [local instance] SignedShift.monoidal

/-- Non-example. Signed vector spaces acting on themselves with the structure maps moved along the
scalars `1`, `2` have a unitary unit constraint and an associativity constraint that is not
unitary. -/
theorem not_isCStarModuleCategory_signedShift [IsCStarFusion SignedShift.Signs] :
    ¬ IsCStarModuleCategory SignedShift.Signs
      (RestrictAlong SignedShift.functor SignedShift.Signs) :=
  fun h => not_isUnitaryModuleCategory_cobId
    (@IsCStarModuleCategory.toIsUnitaryModuleCategory SignedShift.Signs _ _
      (RestrictAlong SignedShift.functor SignedShift.Signs) _ _ _ _ _ _ _ _ _ _ h)

/-- Non-example. Graded vector spaces over an infinite group, acted on through a change of group,
are semisimple, with infinitely many simple objects. -/
theorem not_isCStarModuleCategory_pushforward_of_infinite {H : Type} [Group H]
    {ωH : mulCocycles₃ H ℂˣ} [Infinite G] [Finite H] [IsUnitaryCocycle ωH]
    [IsCStarFusion (VecG ℂ ωH)] (φ : CocycleHom ωH ω) :
    ¬ IsCStarModuleCategory (VecG ℂ ωH) (RestrictAlong (pushforward φ) (VecG ℂ ω)) :=
  fun _ => not_isUnitaryModuleCategory_pushforward_of_infinite φ
    IsCStarModuleCategory.toIsUnitaryModuleCategory

end OtherLaws

end TensorCat.CStarModuleSanity

end
