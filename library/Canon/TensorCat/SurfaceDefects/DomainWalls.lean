/-
Isomorphic domain walls.
-/
import Canon.DefectTQFT.Walls.SphereStates

/-!
# Isomorphic domain walls

The domain walls between two regions of a defect theory are the objects of a bicategory.  Its
morphisms are the lines between two walls, and its 2-morphisms are the points at which one line
becomes another, labelled by the states that the theory gives to the sphere around the point.  Two
walls are isomorphic if they are equivalent in this bicategory.

* `RefinedNotions.AreIsomorphicLines points X Y`: isomorphic lines, for given labels of points.
* `RefinedNotions.AreIsomorphicBy points F G`: isomorphic walls, for given labels of points.
* `RefinedNotions.AreIsomorphicWalls Z F G`: isomorphic walls in the defect theory made of `Z`.
-/

universe v u

namespace RefinedNotions

open CategoryTheory Limits MonoidalCategory DefectTQFT TensorCat

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B]

/-- Let `points X Y` be the labels of the points at which the line `X` becomes the line `Y`.  Two
lines between the same walls are isomorphic if there are a point from the first to the second and
one from the second to the first that cancel in both orders. -/
def AreIsomorphicLines {F G : WallLabel A B}
    (points : ∀ X Y : Bimod F.mon G.mon, Set (X.X ⟶ Y.X)) (X Y : Bimod F.mon G.mon) : Prop :=
  ∃ p : X.X ≅ Y.X, p.hom ∈ points X Y ∧ p.inv ∈ points Y X

variable [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The walls `F` and `G` are isomorphic, for given labels of points, if there are a line from `F`
to `G` and one from `G` to `F` whose two composites are isomorphic to the identity lines. -/
def AreIsomorphicBy (points : ∀ {F G : WallLabel A B} (X Y : Bimod F.mon G.mon), Set (X.X ⟶ Y.X))
    (F G : WallLabel A B) : Prop :=
  ∃ (X : F ⟶ G) (Y : G ⟶ F), AreIsomorphicLines points (X ≫ Y).obj (𝟙 F : F ⟶ F).obj ∧
    AreIsomorphicLines points (Y ≫ X).obj (𝟙 G : G ⟶ G).obj

variable {k : Type v} [Field k] [Preadditive E] [Linear k E] {θ : 𝟭 E ≅ 𝟭 E} {r : k}

/-- The domain walls labelled `F` and `G` are **isomorphic** in the defect theory made of the
Reshetikhin–Turaev theory `Z` of `E`: they are equivalent objects of the bicategory of walls that
belongs to this theory.  So there are a line from `F` to `G` and one from `G` to `F`, and points
that cancel join their composites to the identity lines.  The points at which one line becomes
another are the states that `Z` gives to the sphere around such a point.

By `TensorCat.domainWalls_classified`, walls between two phases over `ℂ` are isomorphic exactly if
their labels are Morita equivalent.

See more: kmrs-domain-walls-between p.19; kmrs-domain-walls-between p.18; kmrs-domain-walls-between p.20
Convention: walls and lines are given by their labels, as in the source; lines compose by the tensor product over the algebra between them, and points as the morphisms that stand for them; over a field that is not algebraically closed the sphere may lack states, and then fewer walls are isomorphic. -/
def AreIsomorphicWalls (Z : RTTheory k θ r) (F G : WallLabel A B) : Prop :=
  AreIsomorphicBy (fun X Y => (WallLabel.sphereStates Z X Y : Set (X.X ⟶ Y.X))) F G

end RefinedNotions
