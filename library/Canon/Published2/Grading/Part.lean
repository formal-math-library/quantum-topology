/-
The homogeneous parts of an object of a graded tensor category.
-/
import Canon.Lemmas.TensorCat.GradedProjection
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# The homogeneous parts of an object

Let the tensor category `C` be graded by a group `G`. Every object `X` of `C` is the direct sum of
its homogeneous parts, one in the component of each degree `g`.

## Main definitions

* `Published2.Grading.part γ g X`: the homogeneous part of degree `g` of `X`.
* `Published2.Grading.part.ι γ g X`: its inclusion into `X`.
* `Published2.Grading.part.π γ g X`: the projection of `X` onto it.
-/

noncomputable section

namespace Published2.Grading

open CategoryTheory Limits

universe w v u

variable {G : Type w} [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasKernels C] (γ : TensorCat.Grading G C) (g : G) (X : C)

/-- The **homogeneous part** of degree `g` of an object `X` of a graded tensor category: the
greatest subobject of `X` that is homogeneous of degree `g`. It is the image of the projection `p`
of `X` onto its part of degree `g`, taken here as the kernel of `1 - p`.

See more: standard notion (S. Gelaki and D. Nikshych, Nilpotent fusion categories) -/
def part : C :=
  kernel (𝟙 X - γ.proj g X)

/-- The **inclusion of the homogeneous part** of degree `g` of an object `X` into `X`.

See more: standard notion (S. Gelaki and D. Nikshych, Nilpotent fusion categories) -/
def part.ι : part γ g X ⟶ X :=
  kernel.ι _

/-- The **projection onto the homogeneous part** of degree `g` of an object `X`, which is zero on
the parts of `X` of all other degrees.

See more: standard notion (S. Gelaki and D. Nikshych, Nilpotent fusion categories) -/
def part.π : X ⟶ part γ g X :=
  kernel.lift (𝟙 X - γ.proj g X) (γ.proj g X) (by
    rw [Preadditive.comp_sub, Category.comp_id, γ.proj_comp_proj, if_pos rfl, sub_self])

end Published2.Grading

end
