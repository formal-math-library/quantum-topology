/-
The Seifert matrix of a Seifert surface in the 3-sphere for a given basis of its homology.
-/
import Canon.StandardForms.Blanchfield
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The Seifert matrix in a basis

`Knot.IsSphereSeifertMatrix` says that an integer matrix is the matrix of some Seifert surface in
some basis.  Here the surface, its positive push-off and the basis are given.

## Main definitions

* `StandardForms.Blanchfield.IsSeifertMatrixInBasis K F f d A`: `A` is the Seifert matrix of the
  Seifert surface `F` of the oriented knot `K` in the basis `d` of `H₁(F; ℤ)`, read with the
  positive push-off `f`.
-/

open CategoryTheory AlgebraicTopology Metric
open scoped Manifold

noncomputable section

namespace StandardForms.Blanchfield

/-- The integer matrix `A` is the **Seifert matrix** of the Seifert surface `F` of the oriented
knot `K` of the 3-sphere in the basis `d` of `H₁(F; ℤ)`: `f` is a positive push-off of `F`, and
the entry `A i j` is the linking number of `d i` with the image of `d j` under `f`.

See more: friedl-powell-calculation-blanchfield-pairings p.13
Convention: the first index is that of the class that stays, the second that of the one pushed off, as on the page; the push-off is given with the surface, and all positive push-offs of a surface give the same matrix. -/
def IsSeifertMatrixInBasis (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : C(F, ↥Fᶜ)) {r : ℕ}
    (d : Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of F)))
    (A : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  IsPositivePushOff K F f ∧ ∀ i j, IsLinkingNumber (d i)
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom f)).hom (d j)) (A i j)

end StandardForms.Blanchfield
