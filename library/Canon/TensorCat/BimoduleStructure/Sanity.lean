/-
Tests for bimodule category structures.
-/
import Canon.TensorCat.BimoduleStructure
import Canon.TensorCat.Bimodule.Sanity
import Canon.Lemmas.TensorCat.PointedAction
import Canon.Lemmas.TensorCat.PointedFunctor

/-!
# Tests for bimodule category structures

* Link with the class `TensorCat.BimoduleCategory`: a bimodule category structure is the same
  as a left action, a right action and an instance of the class for them, with the same
  middle associativity constraint; the passage to the class uses that the two triangles
  follow from the pentagons, and the two passages are inverse to each other.
* Properties: the triangles with the unit isomorphisms of the two actions hold, so that the
  middle constraint at a unit object is determined by the unit isomorphisms.
* Examples: a monoidal category over itself, with the associator as middle constraint; the
  rational vector spaces over themselves, where it sends `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`;
  functors from `M` to `N`, with the endofunctors of `M` and of `N` acting by composition.
* The pointed category of a bicharacter, acted on by itself: the bimodule category structures
  with these actions and with given scalars `ω c m d` of the middle constraint are classified
  by two cocycle conditions, one for each pentagon.  Bicharacters give examples with a
  non-trivial middle constraint.  A constant other than `1`, and two families of signs on the
  integers each of which satisfies only one of the two conditions, are not middle constraints.
-/

namespace TensorCat

namespace BimoduleStructureSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

universe v u

/-! ### Link with the class -/

section Link

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M]

/-- The bimodule category structure of a left action, a right action and an instance of the
class `BimoduleCategory` for them: the same actions and middle associator. -/
def ofBimoduleCategory (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
    [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleCategory C D M] : BimoduleStructure C D M where
  middle := BimoduleCategory.middleAssocIso
  middle_hom_naturality := BimoduleCategory.middleAssocIso_hom_naturality
  pentagon_left := BimoduleCategory.pentagon_left
  pentagon_right := BimoduleCategory.pentagon_right

/-- The instance of the class `BimoduleCategory` given by a bimodule category structure, for
the two actions of the structure: the triangles follow from the pentagons. -/
@[instance_reducible]
def toBimoduleCategory (B : BimoduleStructure C D M) :
    @BimoduleCategory C _ _ D _ _ M _ B.leftAction B.rightAction :=
  @BimoduleCategory.ofPentagons C D M _ _ _ _ _ B.leftAction B.rightAction B.middle
    B.middle_hom_naturality B.pentagon_left B.pentagon_right

/-- The middle associator of the instance of the class is the middle constraint of the
structure. -/
theorem toBimoduleCategory_middleAssocIso (B : BimoduleStructure C D M) (X : C) (m : M)
    (Z : D) : (toBimoduleCategory B).middleAssocIso X m Z = B.middle X m Z :=
  rfl

/-- The middle constraint of the structure of an instance of the class is its middle
associator, and the actions are the given ones. -/
theorem ofBimoduleCategory_middle [L : MonoidalLeftAction C M] [R : MonoidalRightAction D M]
    [BimoduleCategory C D M] (X : C) (m : M) (Z : D) :
    (ofBimoduleCategory C D M).leftAction = L ∧ (ofBimoduleCategory C D M).rightAction = R ∧
      (ofBimoduleCategory C D M).middle X m Z = BimoduleCategory.middleAssocIso X m Z :=
  ⟨rfl, rfl, rfl⟩

/-- From a structure to the class and back gives the structure again. -/
theorem ofBimoduleCategory_toBimoduleCategory (B : BimoduleStructure C D M) :
    @ofBimoduleCategory C D M _ _ _ _ _ B.leftAction B.rightAction (toBimoduleCategory B) = B :=
  rfl

/-- From an instance of the class to a structure and back gives the instance again. -/
theorem toBimoduleCategory_ofBimoduleCategory [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [I : BimoduleCategory C D M] :
    toBimoduleCategory (ofBimoduleCategory C D M) = I :=
  rfl

/-- The triangle with the unit isomorphism of the left action follows from the pentagons. -/
theorem middle_unit_left (B : BimoduleStructure C D M) (m : M) (Z : D) :
    (B.middle (𝟙_ C) m Z).hom ≫ (B.leftAction.actionUnitIso (B.rightAction.actionObj m Z)).hom =
      B.rightAction.actionHomLeft (B.leftAction.actionUnitIso m).hom Z :=
  (toBimoduleCategory B).triangle_left m Z

/-- The triangle with the unit isomorphism of the right action follows from the pentagons. -/
theorem middle_unit_right (B : BimoduleStructure C D M) (X : C) (m : M) :
    (B.middle X m (𝟙_ D)).hom ≫ B.leftAction.actionHomRight X (B.rightAction.actionUnitIso m).hom =
      (B.rightAction.actionUnitIso (B.leftAction.actionObj X m)).hom :=
  (toBimoduleCategory B).triangle_right X m

end Link

/-! ### A monoidal category over itself -/

section Regular

/-- A monoidal category is a bimodule category over itself: both actions are the tensor
product and the middle constraint is the associator. -/
def regular (C : Type u) [Category.{v} C] [MonoidalCategory C] : BimoduleStructure C C C where
  middle X m Z := α_ X m Z
  middle_hom_naturality f g h := by simp
  pentagon_left X Y m Z := by simp
  pentagon_right X m W Z := by simp

/-- The middle constraint of a monoidal category over itself is the associator, and the
actions are the tensor product. -/
theorem regular_middle (C : Type u) [Category.{v} C] [MonoidalCategory C] (X m Z : C) :
    (regular C).leftAction = selfLeftAction _ ∧ (regular C).rightAction = selRightfAction _ ∧
      (regular C).middle X m Z = α_ X m Z :=
  ⟨rfl, rfl, rfl⟩

open TensorProduct in
/-- The example of the source: the rational vector spaces are a bimodule category over
themselves, and the middle constraint sends `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. -/
theorem regular_moduleCat_middle_hom_tmul (X Y Z : ModuleCat.{0} ℚ) (x : X) (y : Y) (z : Z) :
    ((regular (ModuleCat.{0} ℚ)).middle X Y Z).hom ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z) =
      x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z) :=
  rfl

end Regular

/-! ### Functors, with endofunctors acting by composition -/

section FunctorCategory

variable (M N : Type u) [Category.{v} M] [Category.{v} N]

attribute [local instance] endofunctorMonoidalCategory precompLeftAction postcompRightAction
  functorBimoduleCategory

/-- The functors from `M` to `N` carry a bimodule category structure over the endofunctors of
`M`, acting by composition before, and the endofunctors of `N`, acting by composition after;
the middle constraint has identity components. -/
theorem functor_middle_hom_app (φ : M ⥤ M) (F : M ⥤ N) (ψ : N ⥤ N) (m : M) :
    ((ofBimoduleCategory (M ⥤ M) (N ⥤ N) (M ⥤ N)).middle φ F ψ).hom.app m =
      𝟙 (ψ.obj (F.obj (φ.obj m))) :=
  rfl

end FunctorCategory

/-! ### The pointed category of a bicharacter over itself -/

section Pointed

open Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- Bimodule category structures on the pointed category over itself, with both actions the
tensor product and with prescribed scalars of the middle constraint, exist exactly for the
families of scalars that satisfy the two cocycle conditions coming from the two pentagons. -/
theorem exists_bimoduleStructure_pointed_iff (ω : G → G → G → Rˣ) :
    (∃ B : BimoduleStructure (Pointed b) (Pointed b) (Pointed b),
        B.leftAction = selfLeftAction _ ∧ B.rightAction = selRightfAction _ ∧
          ∀ c m d : Pointed b, scalar (B.middle c m d).hom = ω c.deg m.deg d.deg) ↔
      (∀ c c' m d, ω (c + c') m d = ω c (c' + m) d * ω c' m d) ∧
        ∀ c m d d', ω c m (d + d') = ω c m d * ω c (m + d) d' := by
  rw [← Pointed.exists_bimoduleCategory_iff (b := b)]
  constructor
  · rintro ⟨⟨mid, nat, pl, pr⟩, rfl, rfl, hB⟩
    exact ⟨BimoduleCategory.ofPentagons mid nat pl pr, hB⟩
  · rintro ⟨I, hI⟩
    exact ⟨ofBimoduleCategory _ _ _, rfl, rfl, hI⟩

/-- Every bicharacter `β` gives a bimodule category structure on the pointed category over
itself, with middle constraint `β c d` at `(c, m, d)`. -/
theorem exists_bimoduleStructure_pointed_bicharacter (β : Bicharacter G R) :
    ∃ B : BimoduleStructure (Pointed b) (Pointed b) (Pointed b),
      B.leftAction = selfLeftAction _ ∧ B.rightAction = selRightfAction _ ∧
        ∀ c m d : Pointed b, scalar (B.middle c m d).hom = β.toFun c.deg d.deg :=
  (exists_bimoduleStructure_pointed_iff fun c _ d => β.toFun c d).mpr
    ⟨fun c c' _ d => β.map_add_left c c' d, fun c _ d d' => β.map_add_right c d d'⟩

/-- A constant family of scalars other than `1` is not the middle constraint of a bimodule
category structure on the pointed category over itself. -/
theorem not_exists_bimoduleStructure_pointed_const (t : Rˣ) (ht : t ≠ 1) :
    ¬ ∃ B : BimoduleStructure (Pointed b) (Pointed b) (Pointed b),
      B.leftAction = selfLeftAction _ ∧ B.rightAction = selRightfAction _ ∧
        ∀ c m d : Pointed b, scalar (B.middle c m d).hom = t := by
  intro h
  obtain ⟨hl, -⟩ := (exists_bimoduleStructure_pointed_iff (b := b) fun _ _ _ => t).mp h
  exact ht (mul_eq_left.mp (hl 0 0 0 0).symm)

/-- On the integers, the family of signs `(-1) ^ d` for `c = 1` and `1` otherwise satisfies
the cocycle condition of the right pentagon, but not that of the left pentagon: it is not the
middle constraint of a bimodule category structure. -/
theorem not_exists_bimoduleStructure_pointed_leftDefect :
    ¬ ∃ B : BimoduleStructure (Pointed (trivialBicharacter ℤ ℤ))
        (Pointed (trivialBicharacter ℤ ℤ)) (Pointed (trivialBicharacter ℤ ℤ)),
      B.leftAction = selfLeftAction _ ∧ B.rightAction = selRightfAction _ ∧
        ∀ c m d : Pointed (trivialBicharacter ℤ ℤ), scalar (B.middle c m d).hom =
          ((if c.deg = 1 then (-1 : ℤˣ) ^ d.deg else 1 : ℤˣ) : ℤ) := by
  intro h
  obtain ⟨hl, -⟩ := (exists_bimoduleStructure_pointed_iff
    (fun c _ d => if c = 1 then (-1 : ℤˣ) ^ d else 1)).mp h
  have := hl 1 2 0 1
  revert this
  decide

/-- On the integers, the family of signs `(-1) ^ c` for `d = 1` and `1` otherwise satisfies
the cocycle condition of the left pentagon, but not that of the right pentagon: it is not the
middle constraint of a bimodule category structure. -/
theorem not_exists_bimoduleStructure_pointed_rightDefect :
    ¬ ∃ B : BimoduleStructure (Pointed (trivialBicharacter ℤ ℤ))
        (Pointed (trivialBicharacter ℤ ℤ)) (Pointed (trivialBicharacter ℤ ℤ)),
      B.leftAction = selfLeftAction _ ∧ B.rightAction = selRightfAction _ ∧
        ∀ c m d : Pointed (trivialBicharacter ℤ ℤ), scalar (B.middle c m d).hom =
          ((if d.deg = 1 then (-1 : ℤˣ) ^ c.deg else 1 : ℤˣ) : ℤ) := by
  intro h
  obtain ⟨-, hr⟩ := (exists_bimoduleStructure_pointed_iff
    (fun c _ d => if d = 1 then (-1 : ℤˣ) ^ c else 1)).mp h
  have := hr 1 0 1 2
  revert this
  decide

end Pointed

end BimoduleStructureSanity

end TensorCat
