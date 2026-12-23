/-
The theorems of Frohman and Gelca on the skein algebra of the torus.
-/
import Canon.Skein.TorusThreaded
import Canon.Skein.QuantumTorus

/-!
# The skein algebra of the torus and the noncommutative torus

The product-to-sum formula for the threaded curves of the torus, and the identification of the
skein algebra of the torus with the elements of the quantum torus fixed by its involution.
-/

namespace Skein

/-- The product-to-sum formula of Frohman and Gelca: in the skein algebra of the torus, for all
integers `p`, `q`, `r`, `s`,
`(p, q)_T * (r, s)_T = A ^ (p s - q r) (p + r, q + s)_T + A ^ (-(p s - q r)) (p - r, q - s)_T`.

Catalogue: qt-thm-frohman-gelca-product-to-sum-formula
First proved or stated (we believe): Frohman, Gelca (2000), Skein modules and the noncommutative torus. -/
theorem torusThreaded_mul_torusThreaded (R : Type*) [CommRing R] (A : Rˣ) (p q r s : ℤ) :
    torusThreaded R A (p, q) * torusThreaded R A (r, s) =
      ((A ^ (p * s - q * r) : Rˣ) : R) • torusThreaded R A (p + r, q + s) +
        ((A ^ (-(p * s - q * r)) : Rˣ) : R) • torusThreaded R A (p - r, q - s) :=
  sorry

/-- The theorem of Frohman and Gelca: exactly one isomorphism of algebras from the skein algebra
of the torus onto the subalgebra of the quantum torus fixed by the involution `σ` sends the
curve of slope `(p, q)`, for all coprime `p` and `q`, and the threaded element `(p, q)_T`, for
all integers `p` and `q`, to `e (p, q) + e (-p, -q)`; and these symmetric elements of the quantum
torus multiply by the product-to-sum formula.

Catalogue: qt-thm-skein-algebra-of-the-torus-embeds-in-the-noncommutative-toru
First proved or stated (we believe): Frohman, Gelca (2000), Skein modules and the noncommutative torus; Sallenave (1999), Structure of the Kauffman bracket skein algebra of T²×I. -/
theorem exists_algEquiv_symmetricSubalgebra_detForm (R : Type*) [CommRing R] (A : Rˣ) :
    (∃! Υ : SkeinModule (thickenedOrientation Surface.torusOrientation) R A ≃ₐ[R]
        QuantumTorus.symmetricSubalgebra (R := R) A detForm,
      (∀ (p q : ℤ) (h : IsCoprime p q),
        Υ (curveClass Surface.torusOrientation R A (Set.range (torusSlopeCurve p q h))) =
          QuantumTorus.threaded A detForm (p, q)) ∧
      ∀ p q : ℤ, Υ (torusThreaded R A (p, q)) = QuantumTorus.threaded A detForm (p, q)) ∧
    ∀ a b c d : ℤ,
      QuantumTorus.threaded (R := R) A detForm (a, b) * QuantumTorus.threaded A detForm (c, d) =
        ((A ^ (a * d - b * c) : Rˣ) : R) • QuantumTorus.threaded A detForm (a + c, b + d) +
          ((A ^ (b * c - a * d) : Rˣ) : R) • QuantumTorus.threaded A detForm (a - c, b - d) :=
  sorry

end Skein
