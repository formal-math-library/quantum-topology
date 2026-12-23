/-
Nondegenerate braidings.
-/
import Canon.TensorCat.Centralizer
import Mathlib.CategoryTheory.Simple

/-!
# Nondegenerate braidings

In a theory of anyons the labels are the simple objects of a braided monoidal category, up to
isomorphism, and the vacuum label is the unit object.  Moving a test particle `a` around a
particle `x` is the double braiding of `x` and `a`.  The braiding is nondegenerate when every
label other than the vacuum is detected in this way by some label: the double braiding of the
two is not an identity morphism.

`TensorCat.IsNondegenerateBraiding C` says this of a braided monoidal category `C` with zero
morphisms.  That the double braiding of `x` and `a` is an identity is
`TensorCat.Centralize x a`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

/-- The braiding of a braided monoidal category `C` is nondegenerate when for every simple
object `x` that is not isomorphic to the unit object there is a simple object `a` whose double
braiding with `x`, the composite `R_{ax} ∘ R_{xa}` of the braidings `R_{xa} : x ⊗ a ⟶ a ⊗ x`
and `R_{ax} : a ⊗ x ⟶ x ⊗ a`, is not the identity of `x ⊗ a`.

Convention: the labels of the theory are the simple objects of `C`, the vacuum label `1` is the unit object, and a label different from `1` is a simple object not isomorphic to the unit object; `C` may be any braided monoidal category with zero morphisms.

See more: kitaev-anyons p.86
See more: kitaev-anyons p.86 -/
def IsNondegenerateBraiding (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [MonoidalCategory C] [BraidedCategory C] : Prop :=
  ∀ x : C, Simple x → IsEmpty (x ≅ 𝟙_ C) → ∃ a : C, Simple a ∧ ¬ Centralize x a

end TensorCat
