import Canon.Published2.Induction.LaxMonoidal
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Bimodules over the algebra of functions on the group

Let a finite group `G` act on an additive monoidal category `C`.  The bimodules over the algebra of
functions on `G` in the equivariantization `C^G` are graded by `G`.

## Main definitions

* `Published2.Equivariantization.bimoduleComponent T d`: the bimodules of degree `d`.
-/

namespace Published2.Equivariantization

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Functor.LaxMonoidal

universe w v u

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasFiniteBiproducts C] (T : GroupAction G C)

/-- The **bimodules of degree `d`** over the algebra of functions on `G` in the equivariantization
`C^G`, for an element `d` of `G`: those on which the function that is `1` at `g` and `0` elsewhere
acts from the left as the function that is `1` at `g * d` and `0` elsewhere acts from the right, for
every `g` in `G`.

See more: standard textbooks -/
def bimoduleComponent (d : G) :
    ObjectProperty (Bimod (Induction.functionAlgebra T) (Induction.functionAlgebra T)) := fun M =>
  ∀ g : G,
    (λ_ M.X.obj).inv ≫ (ε (T.F g) ≫ biproduct.ι (fun g => (T.F g).obj (𝟙_ C)) g) ▷ M.X.obj ≫
        M.actLeft.1 =
      (ρ_ M.X.obj).inv ≫
        M.X.obj ◁ (ε (T.F (g * d)) ≫ biproduct.ι (fun g => (T.F g).obj (𝟙_ C)) (g * d)) ≫ M.actRight.1

end Published2.Equivariantization
