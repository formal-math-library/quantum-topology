/-
The duality pairing of the multiplicity spaces of a pivotal category.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.GraphicalCalculus
import Canon.TensorCat.Pivotal
import Canon.TensorCat.Shadow.TetrahedralSymbol

/-!
# The duality pairing of multiplicity spaces

In a pivotal category the morphisms from the unit object to a tensor product `V₁ ⊗ ⋯ ⊗ Vₙ` are
paired with those to `Vₙ* ⊗ ⋯ ⊗ V₁*`: the two morphisms side by side are closed by `n` nested
evaluations.  The factors are legs, objects with a direction, so that a factor may itself be a
dual object and its partner the object.

## Main definitions

* `TensorCat.legRow`, `TensorCat.oppositeRow`: the objects of a row of legs, and those of the legs
  turned round in the opposite order.
* `TensorCat.nestedCap`: the nested evaluations.
* `TensorCat.dualityPairing`: the pairing.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory PivotalCategoryB StringDiagram

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type*}

/-- The objects of a row of legs. -/
abbrev legRow (V : ι → C) (l : List (ι × Bool)) : List C :=
  l.map (legObj V)

/-- The objects of the row opposite to a row of legs: the legs turned round, in the opposite
order. -/
def oppositeRow (V : ι → C) : List (ι × Bool) → List C
  | [] => []
  | x :: l => oppositeRow V l ++ [legObj V (negLeg x)]

variable [PivotalCategoryB C]

/-- The evaluation of a leg and the same leg turned round on its right: that of the dual object
for a leg pointing backwards, and the one given by the pivotal structure for a leg pointing
forwards. -/
def legCap (V : ι → C) : ∀ x : ι × Bool, legObj V x ⊗ legObj V (negLeg x) ⟶ 𝟙_ C
  | (i, true) =>
    (pivotalIso (V i)).hom ▷ ((V i)ᘁ : C) ≫ ε_ ((V i)ᘁ : C) (((V i)ᘁ : C)ᘁ : C)
  | (i, false) => ε_ (V i) ((V i)ᘁ : C)

/-- The nested evaluations of a row of legs and the opposite row on its right: the first leg
with the last one around all the others. -/
def nestedCap (V : ι → C) :
    ∀ l : List (ι × Bool), rowObj (legRow V l) ⊗ rowObj (oppositeRow V l) ⟶ 𝟙_ C
  | [] => (λ_ (𝟙_ C)).hom
  | x :: l =>
    ((rowAppend [legObj V x] (legRow V l)).hom ⊗ₘ
        (rowAppend (oppositeRow V l) [legObj V (negLeg x)]).hom) ≫
      (α_ _ _ _).hom ≫
      legObj V x ◁ ((α_ _ _ _).inv ≫ nestedCap V l ▷ legObj V (negLeg x) ≫ (λ_ _).hom) ≫
      legCap V x

/-- The pairing `⟨V₁, …, Vₙ⟩ ⊗ ⟨Vₙ*, …, V₁*⟩ → k` of the multiplicity spaces of a pivotal category,
where `⟨V₁, …, Vₙ⟩` is the space of morphisms from the unit object to `V₁ ⊗ ⋯ ⊗ Vₙ`: two such
morphisms side by side are followed by the `n` nested evaluations `Vᵢ ⊗ Vᵢ* ⟶ 𝟙`, and the
resulting endomorphism of the unit object is read as a scalar.

See more: kirillov-balsam-turaev-viro-extended-tqft p.3
Convention: the factors are legs, an object `Vᵢ` for a leg pointing forwards and a dual object for one pointing backwards, whose partner is then the object itself; in any `k`-linear pivotal category, the value `0` where the composite is no unique multiple of the identity of `𝟙`. -/
def dualityPairing (k : Type w) [Field k] [Preadditive C] [Linear k C] (V : ι → C)
    (l : List (ι × Bool)) (f : 𝟙_ C ⟶ rowObj (legRow V l))
    (g : 𝟙_ C ⟶ rowObj (oppositeRow V l)) : k :=
  endScalar k ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ nestedCap V l)

end TensorCat
