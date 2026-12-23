/-
The stacking product on the Kauffman bracket skein module of a thickened surface at `A = -1`.
-/
import Canon.Lemmas.Skein.BilinearOfLinks

/-!
# The stacking product on the skein module at `A = -1`

For an oriented surface `F`, the Kauffman bracket skein module of the thickened surface over the
complex numbers at `A = -1` carries the product in which the class of a link `γ` times the class
of a link `δ` is the class of `γ` put on top of `δ`: the link made of a copy of `γ` in the upper
half of the thickened surface and of a copy of `δ` in the lower half.  The classes of the links
span the skein module, and exactly one bilinear map has these values; it makes the skein module
a complex algebra.

## Main definitions

* `Skein.SkeinAlgebra.stackingProductNegOne o`: the stacking product of the skein module of the
  thickened surface at `A = -1`, as a complex bilinear map.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- The **stacking product** on the Kauffman bracket skein module at `A = -1` of the thickening
`F × ℝ` of the oriented surface `F`, over the complex numbers: the bilinear map which sends the
classes of two framed links `γ` and `δ` to the class of the link made of `γ` on top of `δ`.  This
is the framed link whose underlying set is the union of a copy of `γ` in the upper half, the
image of `γ` under the change of heights `(x, h) ↦ (x, exp h)`, and of a copy of `δ` in the lower
half, the image of `δ` under the change of heights `(x, h) ↦ (x, -exp (-h))`.  The two changes of
heights are increasing, so that each copy is isotopic to the link it comes from; the copies lie
at positive and at negative heights, so that they are disjoint and their union is a framed link.

There is exactly one bilinear map with these values
(`Skein.SkeinAlgebra.existsUnique_bilinear_ofSet_stack`): the classes of the framed links span
the skein module, isotopic links have isotopic copies, and the skein relations are stable under
putting a link on top or below.  It is the multiplication of an algebra structure on the skein
module, for which the class of the empty link is the unit.

See more: charles-marche-multicurves p.5
Convention: the thickened surface is `F × ℝ`, with the positive and the negative heights as upper and lower halves, in place of the product with the unit interval; `F` is any oriented manifold. -/
def SkeinAlgebra.stackingProductNegOne [T2Space F] (o : Manifold.Orientation I F) :
    SkeinAlgebra o ℂ (-1) →ₗ[ℂ] SkeinAlgebra o ℂ (-1) →ₗ[ℂ] SkeinAlgebra o ℂ (-1) :=
  Exists.choose (ExistsUnique.exists
    (show ∃! μ : SkeinAlgebra o ℂ (-1) →ₗ[ℂ] SkeinAlgebra o ℂ (-1) →ₗ[ℂ] SkeinAlgebra o ℂ (-1),
      ∀ γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        μ (SkeinModule.mk (thickenedOrientation o) ℂ (-1) γ)
            (SkeinModule.mk (thickenedOrientation o) ℂ (-1) δ) =
          SkeinModule.mk (thickenedOrientation o) ℂ (-1)
            (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
              ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
                (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ))))
    from SkeinAlgebra.existsUnique_bilinear_ofSet_stack o ℂ (-1)))

end Skein
