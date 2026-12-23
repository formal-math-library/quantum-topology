import Canon.Skein.LensSpace.Statements
import Canon.Lemmas.Skein.LensSpace

/-!
# The Hoste–Przytycki spanning theorem for lens spaces (proof)

The proof follows Frohman and Gelca, Section 6.
-/

namespace Skein

/-- **Hoste–Przytycki spanning theorem**, in the tensor product presentation of Frohman and Gelca.

Route: Frohman–Gelca, Section 6.  Their Theorem 1 (product-to-sum formula) is used inside the
quantum torus, where it is a direct computation (`QuantumTorus.threaded_mul_threaded`); their
Theorem 3 is `solidTorusKernel_eq`; Corollary 1 is
`solidTorusClass_mem_coreSpan` (only the bound on the degree in `α` is needed); Lemma 4 is
`lensClass_shift`; Lemma 5 is `lensClass_mem_of_small`.  Departure: since the matrix `(a p; b q)`
is invertible over `ℤ`, every `(r, s)_T` is of the form treated in Lemma 5, so the last step of
the published proof (leading coefficients of the polynomials `x_{p,q}`) is not needed.  The
hypothesis `q ≠ 0` is not used. -/
theorem LensSkein.span_corePow_proved (ζ : ℂˣ) (a b q : ℤ) (p : ℕ) (hp : 0 < p) (_hq : q ≠ 0)
    (hdet : a * q - b * p = -1) :
    Submodule.span ℂ (Set.range fun k : Fin (p / 2 + 1) => LensSkein.corePow ℂ ζ a b p q k)
      = ⊤ :=
  lens_span_corePow ℂ ζ a b q p hp hdet

end Skein
