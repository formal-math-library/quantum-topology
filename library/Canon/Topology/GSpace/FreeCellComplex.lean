/-
Free `G`-cell complexes over a topological group `G`.
-/
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Category.TopCat.Sphere

/-!
# Free `G`-cell complexes

For a topological group `G`, a `G`-space is a topological space with a continuous left action of
`G`, and a map of `G`-spaces is a continuous equivariant map.  The free cells are the inclusions
`G × ∂Dⁿ ⟶ G × Dⁿ`, where `G` acts by left multiplication on the first factor, and a free
`G`-cell complex is a `G`-space built from the empty `G`-space by attaching free cells,
transfinitely often.

## Main definitions

* `TopGSpace G`: the category of `G`-spaces.
* `TopGSpace.translation G`: the functor `X ↦ G × X` from spaces to `G`-spaces.
* `TopGSpace.freeCell G n`: the inclusion `G × Sⁿ⁻¹ ⟶ G × Dⁿ`.
* `TopGSpace.IsFreeCellComplex G X`: the `G`-space `X` is a free `G`-cell complex.
-/

universe u

open CategoryTheory HomotopicalAlgebra TopCat

/-- The action map `G × X → X`, `(g, x) ↦ g x`, of a space `X` on which every element of `G`
acts by a continuous map is continuous for the product topology. -/
def Action.actionMapContinuous (G : Type u) [Group G] [TopologicalSpace G] :
    ObjectProperty (Action TopCat.{u} G) :=
  fun X => Continuous fun p : G × X.V => (X.ρ p.1).hom p.2

/-- The category of `G`-spaces for a topological group `G`: topological spaces with a continuous
left action `G × X → X`, and continuous `G`-equivariant maps. -/
abbrev TopGSpace (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) :=
  (Action.actionMapContinuous G).FullSubcategory

namespace TopGSpace

/-- The `G`-space `G × X` of a space `X`, with the product topology, on which `g` acts by
`(h, x) ↦ (g h, x)`; a map `f` of spaces induces the map `(h, x) ↦ (h, f x)`. -/
def translation (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    TopCat.{u} ⥤ TopGSpace G where
  obj X :=
    ⟨{  V := TopCat.of (G × X)
        ρ :=
          { toFun g := TopCat.ofHom ⟨fun p => (g * p.1, p.2), by fun_prop⟩
            map_one' := TopCat.ext fun p => Prod.ext (one_mul p.1) rfl
            map_mul' g h := TopCat.ext fun p => Prod.ext (mul_assoc g h p.1) rfl } },
      show Continuous fun p : G × (G × X) => (p.1 * p.2.1, p.2.2) by fun_prop⟩
  map f := ObjectProperty.homMk
    ⟨TopCat.ofHom ⟨fun p => (p.1, f p.2), by fun_prop⟩, fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The empty `G`-space. -/
def empty (G : Type u) [Group G] [TopologicalSpace G] : TopGSpace G :=
  ⟨Action.trivial G (TopCat.of PEmpty), continuous_snd⟩

/-- The map from the empty `G`-space to a `G`-space. -/
def emptyHom (G : Type u) [Group G] [TopologicalSpace G] (X : TopGSpace G) : empty G ⟶ X :=
  ObjectProperty.homMk
    ⟨TopCat.ofHom ⟨fun x => x.elim, continuous_of_discreteTopology⟩,
      fun _ => by ext x; exact x.elim⟩

/-- The free cell `G × ∂Dⁿ ⟶ G × Dⁿ`, `(g, x) ↦ (g, x)`, for the inclusion of the unit sphere
`∂Dⁿ = Sⁿ⁻¹` of `ℝⁿ`, empty for `n = 0`, into the closed unit ball `Dⁿ`. -/
def freeCell (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    (translation G).obj (TopCat.of (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) ⟶
      (translation G).obj
        (TopCat.of (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
  (translation G).map (TopCat.ofHom
    ⟨fun x => ⟨⟨x.down.1, Metric.sphere_subset_closedBall x.down.2⟩⟩, by fun_prop⟩)

/-- A free `G`-cell complex, for a topological group `G`: a `G`-space `X` such that the map
`∅ ⟶ X` is a relative cell complex for the free cells `G × ∂Dⁿ ⟶ G × Dⁿ`, `n ≥ 0`.  That is,
there are a well-ordered set `J` and `G`-spaces `X_j`, beginning with the empty one and with
colimit `X`, such that the space after `X_j` is a pushout, in `G`-spaces, of a coproduct of free
cells of any dimensions along a map into `X_j`, and `X_j` is the colimit of the earlier spaces
when `j` is a limit.

See more: dugger-hocolim-primer p.63
See more: dugger-hocolim-primer p.62
Convention: `G`-spaces are the spaces with a jointly continuous left action and equivariant continuous maps (`TopGSpace G`); `G × Dⁿ` carries the product topology and `G` acts on the factor `G` by left multiplication; `∂Dⁿ` is the sphere `Sⁿ⁻¹`, empty for `n = 0`; the ordinal of the source is a well-ordered type `J` with least element. -/
def IsFreeCellComplex (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopGSpace G) : Prop :=
  ∃ (J : Type u) (_ : LinearOrder J) (_ : OrderBot J) (_ : SuccOrder J) (_ : WellFoundedLT J),
    Nonempty (RelativeCellComplex.{u}
      (fun (_ : J) (n : ℕ) => freeCell G n) (emptyHom G X))

end TopGSpace
