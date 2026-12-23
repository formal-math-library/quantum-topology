/-
The evaluation map from the skein module of the twice-punctured disc at a nonzero complex number
to the complex numbers.
-/
import Canon.Skein.Algebra
import Canon.Skein.Functoriality
import Canon.Skein.SkeinModuleAt
import Canon.Skein.TwicePuncturedDisc.Orientation
import Canon.Lemmas.Skein.SkeinModuleAtEuclidean

/-!
# The evaluation map of the twice-punctured disc

The thickened twice-punctured disc sits in Euclidean 3-space, and a framed link in it is a
framed link of `ℝ³`.  On Kauffman bracket skein modules at a nonzero complex number `ξ` this
gives a linear map `S_ξ(D) → S_ξ(ℝ³)`.  The skein module of `ℝ³` at `ξ` is a complex line on the
class of the empty link, so the map attaches a complex number to every element of the skein
module of the disc at `ξ`: for the class of a framed link, the value at `t = ξ` of the Laurent
polynomial which the link represents in the skein module of `ℝ³`.

## Main definitions

* `Skein.TwicePuncturedDisc.evaluation ξ`: the linear map `ι : S_ξ(D) → ℂ`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The **evaluation map** `ι : S_ξ(D) → S_ξ(ℝ³) = ℂ` of the twice-punctured disc `D` at a
nonzero complex number `ξ`.  The thickened disc lies in `ℝ³`: the point at the height `h` over
the point `(x, y)` of the disc is the point `(x, y, h)`, and this inclusion preserves orientation.
Regarding a framed link of the thickened disc as a framed link of `ℝ³` respects isotopy and the
skein relations, so it induces a homomorphism of Kauffman bracket skein modules over
`ℂ[t, t⁻¹]`, which maps `(t - ξ) S(D)` into `(t - ξ) S(ℝ³)` and so induces a `ℂ`-linear map
`S_ξ(D) → S_ξ(ℝ³)` of the quotients.  The skein module `S_ξ(ℝ³)` is a complex line: every
element is `c [∅]` for exactly one complex number `c`, where `[∅]` is the class of the empty
link.  The value `ι(x)` is the complex number `c` for which `x` is sent to `c [∅]`.

See more: le-roots-of-unity p.17
Convention: the skein module of `ℝ³` at `ξ` is identified with `ℂ` by sending the class of the empty link to `1`; the thickened disc is the product of the interior of the disc with the whole real line, as for the skein algebra of a surface, in place of a handlebody of heights between -1 and 1; `ξ` is any nonzero complex number. -/
def evaluation (ξ : ℂˣ) : SkeinModuleAt (thickenedOrientation orientation) ξ →ₗ[ℂ] ℂ :=
  ((LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton ℂ (SkeinModuleAt (Manifold.Orientation.euclidean 3) ξ)
        (SkeinModuleAt.mkQ (Manifold.Orientation.euclidean 3) ξ
          (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅)))
      (SkeinModuleAt.bijective_toSpanSingleton_mkQ_empty ξ)).symm :
    SkeinModuleAt (Manifold.Orientation.euclidean 3) ξ →ₗ[ℂ] ℂ) ∘ₗ
  LinearMap.restrictScalars ℂ
    (show SkeinModuleAt (thickenedOrientation orientation) ξ →ₗ[ℂ[T;T⁻¹]]
        SkeinModuleAt (Manifold.Orientation.euclidean 3) ξ from
      (specializationSubmodule (thickenedOrientation orientation) ξ).mapQ
        (specializationSubmodule (Manifold.Orientation.euclidean 3) ξ)
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          ℂ[T;T⁻¹] laurentVariable
          fun p : Opens.interior twicePuncturedDisc × ℝ =>
            (!₂[(p.1 : EuclideanSpace ℝ (Fin 2)) 0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, p.2] :
              EuclideanSpace ℝ (Fin 3)))
        (by
          rintro _ ⟨y, rfl⟩
          exact ⟨_, (map_smul _ _ y).symm⟩))

end Skein.TwicePuncturedDisc
