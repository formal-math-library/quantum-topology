/-
Tests of the ribbon structure on the Drinfeld centre of a spherical category.
-/
import Canon.Published3.Category.CentreRibbon
import Canon.Lemmas.TensorCat.SphericalExamples

/-!
# The ribbon structure on the Drinfeld centre of a spherical category, tested

The twist is the half-braiding of an object with itself, closed on the right; the traces of the
ribbon category are those of the spherical category. For a pointed category the twists are computed.
-/

namespace Published3.CentreRibbonSanity

open CategoryTheory MonoidalCategory TensorCat TensorCat.DrinfeldCenter Published3.DrinfeldCenter

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [Preadditive C] [MonoidalPreadditive C] (hC : IsNonDegenerate C)

/-- The twist followed by the Drinfeld isomorphism is the pivotal isomorphism. -/
theorem twist_comp_drinfeldMorphism (X : TensorCat.DrinfeldCenter C) :
    (ribbonStructure C hC).twist.hom.app X ≫ drinfeldMorphism X =
      (PivotalCategoryB.pivotalIso X).hom :=
  pivotalTwist_hom_app_comp_drinfeldMorphism _ X

/-- The twist of `X` lies over the half-braiding of `X` with its own underlying object, closed on
the right. -/
theorem forget_map_twist (X : TensorCat.DrinfeldCenter C) :
    (forget C).map ((ribbonStructure C hC).twist.hom.app X) =
      @Pivotal.rightPartialTrace C _ _ ((forget C).obj X) _ _ (PivotalCategoryB.leftDualPairing _)
        _ _ (halfBraiding X ((forget C).obj X)).hom :=
  forget_map_pivotalTwist_hom_app X

/-- The traces of the ribbon category lie over those of the spherical category. -/
theorem forget_map_ribbonTrace {X : TensorCat.DrinfeldCenter C} (f : X ⟶ X) :
    (forget C).map (ribbonTrace (ribbonStructure C hC).twist f) =
      PivotalCategoryB.leftTrace ((forget C).map f) := by
  rw [IsSpherical.leftTrace_eq_rightTrace, ← forget_map_rightTrace,
    ← rightTrace_twistedPairing_pivotalTwist, ← ribbonTrace_eq_rightTrace]
  rfl

end General

section Pointed

attribute [local instance] Pointed.rigidCategory

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}
  [PivotalCategoryB (Pointed b)] [IsSpherical (Pointed b)]

/-- In the centre of a pointed category the twist of the object of degree `g` with half-braidings
`χ u` is the scalar of the pivotal isomorphism times `χ g`. -/
theorem scalar_twist_charObj (hC : IsNonDegenerate (Pointed b)) (g : G) (χ : G → kˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    Pointed.scalar ((forget (Pointed b)).map
        ((ribbonStructure (Pointed b) hC).twist.hom.app (Pointed.charObj g χ hχ))) =
      χ g * Pointed.scalar (PivotalCategoryB.pivotalIso (⟨g⟩ : Pointed b)).hom :=
  scalar_pivotalTwist_charObj g χ hχ

/-- The toric code: the centre of the pointed category of `ℤ/2` over `ℚ`, for the pivotal structure
with all dimensions one, has an object with twist minus the identity. -/
theorem exists_twist_eq_neg_id :
    ∃ (_ : PivotalCategoryB (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))
      (_ : IsSpherical (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))
      (hC : IsNonDegenerate (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))))
      (X : TensorCat.DrinfeldCenter (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))),
      (∀ x : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)), PivotalCategoryB.dim x = 𝟙 _) ∧
        (ribbonStructure _ hC).twist.hom.app X = -𝟙 X := by
  have h1 (u v : ZMod 2) : (1 : ℚˣ) = 1 * 1 := (mul_one 1).symm
  let p : PivotalCategoryB (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) :=
    Pointed.pivotalOfCharacter 1 h1
  have s : IsSpherical (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) :=
    Pointed.isSpherical_pivotalOfCharacter 1 h1 fun _ => mul_one 1
  have hC : IsNonDegenerate (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) := fun _ _ =>
    ⟨Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero 1 h1,
      Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero' 1 h1⟩
  refine ⟨p, s, hC, Pointed.charObj 1 Pointed.signCharacter Pointed.signCharacter_add,
    fun x => ?_, ?_⟩
  · refine Pointed.hom_ext ((Pointed.scalar_leftTrace 1 h1 (𝟙 x)).trans ?_)
    simp
  · refine (forget (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))).map_injective
      (Pointed.hom_ext ((scalar_twist_charObj hC 1 Pointed.signCharacter
        Pointed.signCharacter_add).trans ?_))
    rw [Pointed.signCharacter_one]
    exact mul_one (-1 : ℚ)

end Pointed

end Published3.CentreRibbonSanity
