/-
Modular categories refined by a group of invertible objects.
-/
import Canon.TensorCat.Modular
import Canon.TensorCat.SpinRefinable.BraidingCoefficient

/-!
# Refinable and spin modular categories

Let `G` be a group of invertible objects of a modular category.  The braiding coefficients of a
simple object with the elements of `G` are a character of `G`, and these characters grade the
category.  A subgroup `H` of `G` refines the category when its objects have trivial degree, and the
category is spin for `H` when in addition the twists on `H` are not all `1`.

## Main definitions

* `TensorCat.IsCharacterObject k χ b`: the simple objects in the class `b` have the character `χ`.
* `TensorCat.IsRefinable k θ H G`: the modular category is `H`-refinable, for the grading by the
  characters of the group `G` of invertible objects.
* `TensorCat.IsSpinRefinable k θ H G`: the modular category is `H`-spin.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory FurtherTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The class `b` of simple objects **has the character** `χ` of the group `G` of invertible
objects: the value `χ (g)` is the braiding coefficient `χ_b(g)` of `b` with `g`, for every `g` in
`G`.  In the grading of the category by the characters of `G`, these are the simple objects of
degree `χ`.

See more: bbc-spin-modular-categories p.3
See more: bbc-spin-modular-categories p.16; dgno-braided-fusion-i p.28
Convention: stated for every braided linear category over a field; in a modular category over `ℂ`, as in the source, every simple class has exactly one character. -/
def IsCharacterObject (χ : InvertibleClasses C →* kˣ) (b : SimpleClass C) : Prop :=
  ∀ g : InvertibleClasses C, braidingCoefficient k b g = χ g

variable [RightRigidCategory C]

/-- Let `G` be a group of invertible objects of the category `C` with twist `θ`, and `H` a subgroup
of `G`.  The category is **`H`-refinable** when it is modular and the objects in `H` have trivial
degree in the grading by the characters of `G`, that is, their braiding coefficients with all
objects in `G` are `1`.  For the group `G = ⊤` of all invertible objects this is the condition of
the source; for `G = H` it says that the objects in `H` braid trivially with one another.

See more: bbc-spin-modular-categories p.3
See more: bbc-spin-modular-categories p.17
Convention: the group `G` is any group of invertible objects; in the source it is the group of all of them, which is `⊤` here. Stated over every field; the source has the complex numbers. -/
def IsRefinable (θ : 𝟭 C ≅ 𝟭 C) (H G : Subgroup (InvertibleClasses C)) : Prop :=
  IsModular k θ ∧ H ≤ G ∧ ∀ h ∈ H, ∀ a : SimpleClass C, toSkeleton a.out = (h : Skeleton C) →
    ∀ g ∈ G, braidingCoefficient k a g = 1

/-- Let `G` be a group of invertible objects of the category `C` with twist `θ`, and `H` a subgroup
of `G`.  The category is **`H`-spin** when it is `H`-refinable and the quadratic form given by the
twists is not trivial on `H`: some element of `H` has a twist other than `1`, which over the complex
numbers is then `-1`.

See more: bbc-spin-modular-categories p.3
See more: bbc-spin-modular-categories p.17; bbc-spin-modular-categories p.21
Convention: the group `G` is any group of invertible objects; in the source it is the group of all of them, which is `⊤` here. Stated over every field; the source has the complex numbers. -/
def IsSpinRefinable (θ : 𝟭 C ≅ 𝟭 C) (H G : Subgroup (InvertibleClasses C)) : Prop :=
  IsRefinable k θ H G ∧ ∃ h ∈ H, twistScalar k θ ((fromSkeleton C).obj (h : Skeleton C)) ≠ 1

end TensorCat
