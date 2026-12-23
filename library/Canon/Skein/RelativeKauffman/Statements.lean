/-
The Birman–Murakami–Wenzl algebra: the relative Kauffman skein module of the cylinder over a disc.
-/
import Canon.Skein.RelativeKauffman
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The relative Kauffman skein module of `D² × I` as an algebra

Statement of the theorem of Birman–Wenzl, Murakami and Morton–Traczyk in the form of the handbook
of skein modules.  The module of the theorem is the relative Kauffman skein module of the cylinder
`D² × I` with `2n` framed points on `∂D² × I`.  It is free of rank
`(2n - 1)!! = (2n - 1)(2n - 3) ⋯ 3 · 1` over the Laurent polynomials in `a` and `x`.  When the
cylinder is seen as a cube with `n` of the framed points on its top and `n` on its bottom, it is
an algebra, the product of two tangles being the first stacked on the second.
-/

open scoped Manifold

namespace Skein

/-- Catalogue: qt-thm-birman-wenzl-murakami-algebra

The Birman–Murakami–Wenzl algebra as a relative Kauffman skein module (Theorem IX.10.3(i) of the
handbook).  The cylinder `D² × I` is the region `x² + y² ≤ 1`, `0 ≤ z ≤ 1` of `ℝ³`, with any
orientation of `ℝ³`, and the ground ring is the ring of Laurent polynomials in `x` whose
coefficients are Laurent polynomials in `a` over the integers.  Take any `2n` framed points with
directions on the lateral surface `∂D² × I`, and let `S` be the relative Kauffman skein module of
the cylinder with these framed points (`Skein.RelKauffmanSkeinModule`): the isotopy classes of the
relative framed links which respect the directions of the framed points
(`Skein.IsDirectedRelLink`), here called tangles, modulo the Kauffman skein relation
`L₊ + L₋ = x (L₀ + L∞)` and the framing relation `L⁽¹⁾ = a L`.

* A trivial component is removed in `S` at the cost of the factor `(a + a⁻¹) x⁻¹ - 1`: if the tangle
  `L'` is the union of the tangle `L` and a trivial framed knot (`Skein.IsRelTrivialUnion`), then
  `[L'] = ((a + a⁻¹) x⁻¹ - 1) [L]`.
* `S` has a basis with `(2n - 1)!!` elements; for `n = 0` this number is `1`.
* See the cylinder along the first coordinate axis as a cube, with top side the line `x = 0`,
  `y = 1` of the lateral surface and bottom side the line `x = 0`, `y = -1`.  Suppose that the
  framed points lie on these two lines and that the mirror in the plane `y = 0` carries each of
  them to one of them, with the direction reversed; so `n` of them are on the top and the `n`
  on the bottom lie below them.  Then `S` is an algebra over the ground ring in which the product
  of the classes of two tangles is the class of the first stacked on the second
  (`Skein.IsStacking`): there are an algebra `A` and a linear isomorphism `e` of `S` onto `A`
  such that `e [L₁] * e [L₂] = e [L]` whenever `L` is `L₁` stacked on `L₂`.  Moreover any two
  tangles are isotopic to tangles that can be stacked, so that the products of classes of
  tangles determine the multiplication.

Convention: tangles respect directions of the framed points, which fixes the parity of the half twists of their bands; with both parities the theorem is false.
First proved or stated (we believe): Morton–Traczyk (1990), Knots and algebras [freeness of the module]; Birman–Wenzl (1989), Braids, link polynomials and a new algebra [algebra introduced]; Murakami (1987), The Kauffman polynomial of links and representation theory [algebra introduced]. -/
theorem relKauffmanSkeinModule_cylinder_algebra
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1)
    (N : Set (EuclideanSpace ℝ (Fin 3)))
    (hN : N = {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1})
    (n : ℕ) (ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ)
    (hside : ∀ i, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    (∀ (L L' : Set (EuclideanSpace ℝ (Fin 3)))
        (h : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L)
        (h' : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L'),
      IsRelTrivialUnion o N ξ L L' →
      RelKauffmanSkeinModule.mk o N ξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x
          (directed := True) ⟨L', h'.isRelLink, fun _ => h'⟩ =
        ((a + a⁻¹ : LaurentPolynomial (LaurentPolynomial ℤ)) * x⁻¹ - 1) •
          RelKauffmanSkeinModule.mk o N ξ _ a x ⟨L, h.isRelLink, fun _ => h⟩) ∧
    Nonempty (Module.Basis (Fin (Nat.doubleFactorial (2 * n - 1)))
      (LaurentPolynomial (LaurentPolynomial ℤ))
      (RelKauffmanSkeinModule o N ξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x
        (directed := True))) ∧
    ((∀ i, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1) →
      (∀ i, ∃ i', ∀ t ∈ Set.Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2]) →
      ∃ (A : Type) (_ : Ring A) (_ : Algebra (LaurentPolynomial (LaurentPolynomial ℤ)) A)
        (e : RelKauffmanSkeinModule o N ξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x
            (directed := True) ≃ₗ[LaurentPolynomial (LaurentPolynomial ℤ)] A),
        (∀ (L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3)))
            (h₁ : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₁)
            (h₂ : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₂)
            (h : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L),
          IsStacking ξ ξ L₁ L₂ L →
          e (RelKauffmanSkeinModule.mk o N ξ _ a x ⟨L₁, h₁.isRelLink, fun _ => h₁⟩) *
              e (RelKauffmanSkeinModule.mk o N ξ _ a x ⟨L₂, h₂.isRelLink, fun _ => h₂⟩) =
            e (RelKauffmanSkeinModule.mk o N ξ _ a x ⟨L, h.isRelLink, fun _ => h⟩)) ∧
        ∀ L₁ L₂ : Set (EuclideanSpace ℝ (Fin 3)),
          IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₁ →
          IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₂ →
          ∃ L₁' L₂' L : Set (EuclideanSpace ℝ (Fin 3)),
            IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₁' ∧
            IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₂' ∧
            IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L ∧
            (∃ h h', RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ ⟨L₁, h⟩ ⟨L₁', h'⟩) ∧
            (∃ h h', RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ ⟨L₂, h⟩ ⟨L₂', h'⟩) ∧
            IsStacking ξ ξ L₁' L₂' L) := sorry

end Skein
