import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Fibonacci
import Canon.Lemmas.StringNet.UnitaryDimension
import Canon.Lemmas.TensorCat.VecG.UnitarySpherical
import Canon.TensorCat.UnitaryEquivalence.Sanity
import Canon.TensorCat.UnitaryPivotal.Sanity
import Canon.TensorCat.UnitarySpherical
import Canon.TensorCat.VecG.Pivotal.Sanity

/-!
# Tests for unitary fusion categories with their canonical spherical structure

Graded vector spaces over a finite group with the conjugate transpose are an example, with all
simple objects of dimension `1`. So is the Fibonacci category, with a simple object whose
dimension is the golden ratio. The spherical structures twisted by a character with values
`±1` are none, although their pivotal isomorphisms are unitary. The dimensions of the simple
objects are positive.
-/

namespace TensorCat.UnitarySphericalSanity

universe v u

open CategoryTheory MonoidalCategory DaggerCategory
open scoped ComplexOrder

/-- The dimensions of the simple objects are positive. -/
theorem scalarDim_pos {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
    (i : SimpleClass C) : 0 < PivotalCategoryB.scalarDim ℂ i.out :=
  StringNet.scalarDim_pos IsUnitarySphericalFusion.isUnitaryPivotal i

variable {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}

/-- Example: graded vector spaces with the conjugate transpose. -/
theorem isUnitarySphericalFusion_vecG [Finite G] [VecG.IsUnitaryCocycle ω] :
    IsUnitarySphericalFusion (VecG ℂ ω) :=
  VecG.isUnitarySphericalFusion

open FSymbol.Fibonacci in
/-- Example: the complex Fibonacci category with suitable duals. Every simple object that is not
the unit has the golden ratio as its dimension. -/
theorem exists_isUnitarySphericalFusion_fib :
    ∃ (_ : IsFusion ℂ (Fib complexDatum))
      (_ : RigidCategory (Fib complexDatum))
      (_ : PivotalCategoryB (Fib complexDatum)),
      IsUnitarySphericalFusion (Fib complexDatum) ∧
        ∃ τ, τ ≠ SimpleClass.unit ℂ (Fib complexDatum) ∧
          ∀ i : SimpleClass (Fib complexDatum),
            i ≠ SimpleClass.unit ℂ (Fib complexDatum) →
              i = τ ∧ PivotalCategoryB.scalarDim ℂ i.out = (Real.goldenRatio : ℂ) :=
  ⟨Fib.isFusion _, FurtherTheory.StringNet.exists_isUnitarySphericalFusion_fib⟩

/-- The twist of the pivotal structure of graded vector spaces by a character with values `±1`
is spherical. -/
theorem isSpherical_charPivotal {χ : G →* ℂˣ} (hχ : ∀ g, χ g * χ g = 1) :
    @IsSpherical (VecG ℂ ω) _ _ _ (VecGPivotalSanity.charPivotal χ) := by
  refine @IsSpherical.mk _ _ _ _ (VecGPivotalSanity.charPivotal χ) fun {X} f => ?_
  let a := VecGPivotalSanity.charIso χ X
  have h : a.inv = a.hom := by
    simp only [a, VecGPivotalSanity.charIso, VecG.monoIso_inv, VecG.monoIso_hom]
    refine VecG.mono_congr (fun _ => rfl) fun i => ?_
    exact congrArg Units.val (inv_eq_of_mul_eq_one_right (hχ (X.deg i)))
  change η_ _ _ ≫ _ ◁ (((PivotalCategoryB.pivotalIso X).inv ≫ a.inv) ≫ f) ≫ ε_ _ _ =
    η_ _ _ ≫ (f ≫ a.hom ≫ (PivotalCategoryB.pivotalIso X).hom) ▷ _ ≫ ε_ _ _
  rw [Category.assoc, h, ← Category.assoc f,
    show f ≫ a.hom = a.hom ≫ f from VecGPivotalSanity.charIso_naturality χ f]
  exact (VecGPivotalSanity.isSpherical (k := ℂ) (ω := ω)).1 (a.hom ≫ f)

/-- Non-example: the twist by a non-trivial character is not the canonical spherical
structure, although it is spherical when the values are `±1`. -/
theorem exists_isSpherical_not_isUnitarySphericalFusion :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (ω : groupCohomology.mulCocycles₃ G ℂˣ)
      (_ : IsCStarFusion (VecG ℂ ω)) (P : PivotalCategoryB (VecG ℂ ω)),
      @IsSpherical (VecG ℂ ω) _ _ _ P ∧
      (∀ X : VecG ℂ ω, dagger (@PivotalCategoryB.pivotalIso _ _ _ _ P X).hom =
        (@PivotalCategoryB.pivotalIso _ _ _ _ P X).inv) ∧
      ¬ @IsUnitarySphericalFusion (VecG ℂ ω) _ _ _ _ _ P _ _ := by
  refine ⟨ℤˣ, inferInstance, inferInstance, 1, UnitaryEquivalenceSanity.isCStarFusion_vecG 1,
    VecGPivotalSanity.charPivotal (Units.map (Int.castRingHom ℂ).toMonoidHom),
    isSpherical_charPivotal fun g => ?_,
    UnitaryPivotalSanity.dagger_charPivotal_pivotalIso fun g => ?_, fun h => ?_⟩
  · rw [← map_mul, Int.units_mul_self, map_one]
  · rcases Int.units_eq_one_or g with hu | hu <;> simp [hu]
  · refine UnitaryPivotalSanity.not_isUnitaryPivotal_charPivotal (fun e => ?_) h.dagger_coevaluation
    have h' := congrArg Units.val (DFunLike.congr_fun e (-1 : ℤˣ))
    norm_num at h'

end TensorCat.UnitarySphericalSanity
