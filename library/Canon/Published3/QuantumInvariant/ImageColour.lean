/-
The image of a colour under a functor.
-/
import Canon.TensorCat.Simples
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The image of a colour under a functor

A colour of a fusion category is a formal linear combination of its simple objects.  A functor to
another fusion category sends simple objects to objects that need not be simple; a sum of simple
objects counts as the sum of their colours, and so every colour has an image, again a combination of
simple objects.

## Main definitions

* `Published3.imageColour F c`: the coefficients of the image of the colour with the coefficients
  `c`.
-/

universe w v v' u u'

namespace Published3

open CategoryTheory TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'}
  [Category.{v'} D] [Preadditive D] [Linear k D]

/-- The image `F X = ∑ b, c b • F b` of the colour `X = ∑ b, c b • b` of `C`, a formal linear
combination of simple objects, one from each class, under the functor `F`, written in the simple
objects of `D`: the coefficient of a simple object `a` is the sum over the simple objects `b` of
`c b` times the multiplicity of `a` in `F b`.

When `c b` is the dimension of `b`, this is the image `F Ω` of the Kirby colour `Ω` of `C`.

See more: barenz-barrett-dichromatic-state-sum p.22
See more: barenz-barrett-dichromatic-state-sum p.13
Convention: the multiplicity of a simple object is the dimension of the space of morphisms from it, as in a semisimple category whose simple objects have scalar endomorphisms; outside fusion categories a sum with infinitely many non-zero terms is `0`, and so is an infinite dimension. -/
noncomputable def imageColour (F : C ⥤ D) (c : SimpleClass C → k) (a : SimpleClass D) : k :=
  ∑ᶠ b : SimpleClass C, c b * (Module.finrank k (a.out ⟶ F.obj b.out) : k)

end Published3
