/-
The core of the solid torus, and the skein module of the solid torus as a polynomial ring.
-/
import Canon.Lemmas.Skein.SolidTorusCopies

/-!
# The core of the solid torus and its skein module as a polynomial ring

In the solid torus, a disc times a circle, the core is the framed knot given by the annulus
`[0, ε] × S¹`, where `[0, ε]` is a short segment of the real axis of the disc.  For every
`i ≥ 0` there is the framed link of `i` parallel copies of the core, empty for `i = 0`, and
Detcherry, Kalfagianni and Yang identify the Kauffman bracket skein module of the solid torus
with the polynomials in one variable `z` over the ground ring, as a module, by the linear map
which takes the class of `i` parallel copies of the core to `z ^ i`.

Here the solid torus is the thickened annulus `(S¹ × ℝ) × ℝ`, a circle times a plane, and the
segment `[0, ε]` lies on the last coordinate axis.

## Main definitions

* `Skein.solidTorusCoreCopies hε i`: the framed link of `i` parallel copies of the core.
* `Skein.solidTorusPolynomialEquiv R A hε`: the linear equivalence from the skein module of the
  solid torus onto `R[X]` which takes the class of `i` parallel copies of the core to `X ^ i`.
-/

open Polynomial
open scoped Manifold

noncomputable section

namespace Skein

/-- The framed link of `i` parallel copies of the core of the solid torus `(S¹ × ℝ) × ℝ`, for
`ε > 0`.  The core is the framed knot whose band is the annulus `(S¹ × 0) × [0, ε]`: the circle
times the segment from `0` to `ε` of the last coordinate axis.  Its `i` parallel copies are `i`
disjoint annuli inside this band: the segment `[0, ε]` is cut into `2 i - 1` segments of the same
length and the first, the third, and so on up to the last of them are kept, which is
`Skein.parallelStrip i` carried from `[-1, 1]` to `[0, ε]` by `t ↦ ε (t + 1) / 2`.  The
underlying set of the framed link is the union of these annuli, which is swept out by a family
of bands (`Skein.exists_bands_annulus_core_heightChange`).  One copy is the core itself, and no
copies are the empty link. -/
def solidTorusCoreCopies {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ) :=
  ⟨(Set.range fun a : Circle => (a, (0 : ℝ))) ×ˢ
      ((fun t : ℝ => ε * (t + 1) / 2) '' parallelStrip i),
    exists_bands_annulus_core_heightChange (contDiff_heightScale ε) (deriv_heightScale_pos hε) i⟩

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The **identification of the Kauffman bracket skein module of the solid torus with the
polynomial ring** in one variable over the ground ring `R`, as modules: the one `R`-linear
equivalence from the skein module of the solid torus `(S¹ × ℝ) × ℝ` onto `R[X]` which takes the
class of `i` parallel copies of the core to the monomial `X ^ i`, for every `i ≥ 0`, and so the
class of the empty link to `1`.  The core is the framed knot with band `(S¹ × 0) × [0, ε]`,
where `ε > 0`, and its parallel copies are the framed links `Skein.solidTorusCoreCopies hε i`.
There is exactly one such equivalence, the classes of the parallel copies being a basis of the
skein module: this is `Skein.existsUnique_linearEquiv_mk_solidTorus_copies`, which the
definition carries.

See more: detcherry-kalfagianni-yang-tv-volume p.5
Convention: the solid torus is the open one `(S¹ × ℝ) × ℝ`, circle times plane, the segment from `0` to `ε` on the last axis; any `ε > 0`, commutative ring `R` and unit `A` stand for `0 < ε < 1` and the Laurent polynomials over `ℤ` in `A`; `X` is the variable `z`. -/
def solidTorusPolynomialEquiv {ε : ℝ} (hε : 0 < ε) :
    SkeinModule (thickenedOrientation annulusOrientation) R A ≃ₗ[R] R[X] :=
  Exists.choose (ExistsUnique.exists
    (show ∃! Φ : SkeinModule (thickenedOrientation annulusOrientation) R A ≃ₗ[R] R[X],
        ∀ i : ℕ, Φ (SkeinModule.mk (thickenedOrientation annulusOrientation) R A
          (solidTorusCoreCopies hε i)) = X ^ i from
      existsUnique_linearEquiv_mk_solidTorus_copies R A hε fun _ => rfl))

end Skein
