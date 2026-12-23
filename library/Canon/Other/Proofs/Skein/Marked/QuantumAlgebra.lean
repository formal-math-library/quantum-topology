import Canon.Other.Proofs.Skein.Marked.Lamination
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The quantum skein algebra over `ℤ[q^(±1)]`

Links whose ends at each marked point are linearly ordered need no square root of `q`. They span a
form over `ℤ[q^(±1)]` of the Muller algebra, on which `q` can be specialised to `1`.

## Main definitions

* `Canon.MarkedSurface.qCoefficientRing`, `Canon.MarkedSurface.QuantumSkeinAlgebra`;
* `Canon.MarkedSurface.nonnegLaurent`;
* `Canon.MarkedSurface.IntegerLamination.orderedBracelet`;
* `Canon.MarkedSurface.IsSkeinSpecialization`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.MarkedSurface

/-- The unit `v = q^(1/2)` of `ℤ[q^(±1/2)]`, the Laurent variable.
-/
def halfVariable : ℤ[T;T⁻¹]ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

/-- The ring `ℤ[q^(±1)]` inside `ℤ[q^(±1/2)]`, the Laurent polynomials in `v` with `q = v²`.
-/
def qCoefficientRing : Subring ℤ[T;T⁻¹] :=
  Subring.closure {LaurentPolynomial.T 2, LaurentPolynomial.T (-2)}

/-- The Laurent polynomials in `q` with non-negative integer coefficients.
-/
def nonnegLaurent : Set qCoefficientRing :=
  {c | ∀ n, 0 ≤ (c : ℤ[T;T⁻¹]).coeff n}

/-- Thurston's skein algebra `Sk_q(Σ)` of a marked surface, with base ring `ℤ[q^(±1)]`: the
subalgebra of `MullerAlgebra` over `ℤ[q^(±1/2)]` generated over `ℤ[q^(±1)]` by the links whose
ends over each marked point lie at pairwise different heights in the thickened surface.

-/
def QuantumSkeinAlgebra (S : MarkedSurface) :
    Subalgebra qCoefficientRing (MullerAlgebra S ℤ[T;T⁻¹] halfVariable) :=
  Algebra.adjoin qCoefficientRing
    {x | ∃ L : Link S, (∀ a ∈ L.ends, ∀ b ∈ L.ends, a ≠ b →
        L.curve a.1 (endParam a.2) = L.curve b.1 (endParam b.2) →
        L.height a.1 (endParam a.2) ≠ L.height b.1 (endParam b.2)) ∧
      x = MullerAlgebra.mk _ _ L}

/-- A specialisation of the quantum skein algebra at `q = 1`: a ring homomorphism to the classical
skein algebra that sends `q` to `1` and forgets the crossing data of each link.
-/
def IsSkeinSpecialization {S : MarkedSurface}
    (φ : QuantumSkeinAlgebra S →+* ClassicalSkeinAlgebra S) : Prop :=
  (∀ c : qCoefficientRing, (c : ℤ[T;T⁻¹]) = LaurentPolynomial.T 2 →
    φ (algebraMap _ _ c) = 1) ∧
  ∀ (x : QuantumSkeinAlgebra S) (L : Link S),
    (x : MullerAlgebra S ℤ[T;T⁻¹] halfVariable) = MullerAlgebra.mk _ _ L →
    φ x = ClassicalSkeinAlgebra.mk L.toCurveDiagram

namespace IntegerLamination

open Polynomial

/-- One curve of a lamination as a link without crossings, an arc with its end at parameter `1`
over its end at parameter `0`. -/
def orderedLink {S : MarkedSurface} (μ : IntegerLamination S) (i : Fin μ.numCurves) : Link S where
  toCurveDiagram := μ.single i
  height _ t := bif μ.isArc i then t else 0
  continuous_height _ := by
    cases μ.isArc i
    exacts [continuous_const, continuous_id]
  periodic_height _ h t := by simp [show μ.isArc i = false from h]
  height_ne _ _ s hs t ht hst hne :=
    absurd ⟨Subsingleton.elim (α := Fin 1) _ _, (μ.isIrreducible.1 i i s hs t ht hst).2⟩ hne

/-- The quantum bracelet over `ℤ[q^(±1)]`: the product of the bracelets of the curves, an arc of
weight `k` giving its `k`th power and a loop of weight `k` the Chebyshev polynomial `T_k` of it.

-/
def orderedBracelet {S : MarkedSurface} (μ : IntegerLamination S) :
    MullerAlgebra S ℤ[T;T⁻¹] halfVariable :=
  (List.ofFn fun i => aeval (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable (μ.orderedLink i))
    (bif μ.isArc i then X ^ μ.weight i else Chebyshev.C ℤ[T;T⁻¹] (μ.weight i))).prod

end IntegerLamination

end Canon.MarkedSurface
