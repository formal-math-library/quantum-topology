/-
The Kauffman skein module of the 3-sphere and the Kauffman polynomial.
-/
import Canon.Skein.Kauffman
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The Kauffman skein module of the 3-sphere

Statement of Kauffman's theorem in the form of the handbook of skein modules: over the Laurent
polynomials in `a` and `x`, a trivial component can be removed from every framed link in the
Kauffman skein module of the 3-sphere, the module is free of rank one on the class of the empty
link, and the class of a nonempty framed link is its Kauffman polynomial times the class of the
trivial framed knot.
-/

open scoped Manifold

namespace Skein

/-- Catalogue: qt-thm-kauffman-polynomial

Kauffman's theorem on the Kauffman skein module of the 3-sphere (Theorem IX.10.2(i) of the
handbook).  The ground ring is the ring of Laurent polynomials in `x` whose coefficients are
Laurent polynomials in `a` over the integers, and the 3-sphere is the unit sphere of `ℝ⁴` with any
orientation.  In the Kauffman skein module of the 3-sphere the relations removing a trivial
component hold: `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` for every framed link `L`, the empty link
included.  The module is free of rank one with basis the class of the empty link; the class of a
trivial framed knot is `(a + a⁻¹ - x) x⁻¹` times that of the empty link; and there is a Kauffman
polynomial `F` of framed links such that the class of every nonempty framed link `L` is `F L`
times the class of a trivial framed knot.

Convention: the module has the skein and framing relations of Definition IX.10.1 and the empty-link relation `x T₁ = (a + a⁻¹ - x) ∅`, without which `T₁ = ((a + a⁻¹ - x)/x) ∅` fails (rank two); the relations `L ⊔ T₁ = ((a + a⁻¹)/x - 1) L` for every framed link `L` are the first clause, claimed and not imposed.
First proved or stated (we believe): Kauffman (1990), An invariant of regular isotopy. -/
theorem kauffmanSkeinModule_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1) :
    KauffmanSkeinModule.trivialComponentRelations o
        (LaurentPolynomial (LaurentPolynomial ℤ)) a x = ⊥ ∧
    (∃ b : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (KauffmanSkeinModule o (LaurentPolynomial (LaurentPolynomial ℤ)) a x),
      b 0 = kauffmanSkeinModule.toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x ∅) ∧
    (∀ T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsTrivialKnot o T →
        kauffmanSkeinModule.toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x T =
          (((a : LaurentPolynomial (LaurentPolynomial ℤ)) + ((a⁻¹ : _ˣ) : _) - (x : _)) *
              ((x⁻¹ : _ˣ) : LaurentPolynomial (LaurentPolynomial ℤ))) •
            kauffmanSkeinModule.toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x ∅) ∧
    ∃ F : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        LaurentPolynomial (LaurentPolynomial ℤ),
      IsKauffmanPolynomial o a x F ∧
        ∀ L T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          L ≠ ∅ → IsTrivialKnot o T →
            kauffmanSkeinModule.toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x L =
              F L •
                kauffmanSkeinModule.toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x T :=
  sorry

end Skein
