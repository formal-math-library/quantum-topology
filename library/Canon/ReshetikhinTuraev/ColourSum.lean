/-
The sum over colourings of the Reshetikhin–Turaev scalars of a framed link.
-/
import Canon.ReshetikhinTuraev.Invariant

/-!
# Sums of Reshetikhin–Turaev scalars over colourings

A ribbon category gives an invariant of framed links in the 3-sphere whose components are
coloured by objects.  For a finite family of objects its sum over all the colourings of the
components by members of the family, each colouring weighted by the product of the dimensions of
its colours, is the sum `{L}` of the surgery formula.

## Main definition

* `ReshetikhinTuraev.IsColourSum k θ V L z`: `z` is this sum for the framed link `L`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped Manifold

namespace ReshetikhinTuraev

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The scalar `z` is the colour sum of the framed link `L` in the 3-sphere for the finite
family `V` of objects of the ribbon category `C` with twist `θ`: the sum, over all colourings `λ`
of the components of `L` by members of `V`, of `(∏_c dim V_(λ c)) * F(L, λ)`, where `F(L, λ)` is
the scalar that the Reshetikhin–Turaev functor assigns to the coloured link.  The functor is read
on a braid word `w` whose closure with the blackboard framing is `L`, so `z` is
`braidClosureValue.kirbySum k θ V w`.  If all members have dimension `1`, it is the plain sum of
the scalars.

See more: ohtsuki-problems-invariants p.139
See more: muger-subfactors-categories-ii p.50
See more: ohtsuki-problems-invariants p.139
Convention: a relation, false unless `θ` is a ribbon structure; any finite family; that every word presenting `L` gives the same sum is the theorem of Reshetikhin and Turaev. A positive crossing is the braiding. A trace or dimension that is not a scalar counts as `0`, which does not happen when `End 𝟙 = k`. -/
def IsColourSum (θ : 𝟭 C ≅ 𝟭 C) {J : Type*} [Fintype J] (V : J → C) [HasBiproduct V] {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (z : k) :
    Prop :=
  TensorCat.IsRibbon θ ∧
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → Component w),
      Braid.IsFramedClosure w L e ∧ z = braidClosureValue.kirbySum k θ V w

end ReshetikhinTuraev
