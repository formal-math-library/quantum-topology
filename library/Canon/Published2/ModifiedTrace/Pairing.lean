/-
The pairing of the morphisms into an object with the morphisms out of it by a modified trace.
-/
import Canon.ModifiedTrace
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The pairing of a modified trace

The trace of a semisimple ribbon category pairs the morphisms from `V` to `P` with those from `P`
to `V`.  On the projective objects of a category that is not semisimple this trace vanishes, and a
modified trace takes its place.

## Main definitions

* `Published2.ModifiedTrace.pairing t P V`: the pairing of the modified trace `t`.
-/

namespace Published2.ModifiedTrace

open CategoryTheory

universe w v u

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The pairing `Hom(V, P) × Hom(P, V) → k` of a modified trace `t`, for an object `P` of its ideal
and an object `V` of the category: it sends `(g, h)` to `t_P (g ∘ h)`, the trace of the
endomorphism of `P` that factors through `V`.

See more: bcgp-non-semisimple-tqft p.58
Convention: `t` is any family of linear forms on the endomorphisms of the objects of a class `I`, meant for a trace on an ideal; the source has projective weight modules over quantum `sl(2)`. -/
def pairing {I : ObjectProperty C} (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (P : I.FullSubcategory) (V : C) : (V ⟶ P.obj) →ₗ[k] (P.obj ⟶ V) →ₗ[k] k :=
  ((Linear.comp P.obj V P.obj).compr₂ (t P)).flip

end Published2.ModifiedTrace
