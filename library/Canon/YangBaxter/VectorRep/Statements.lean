/-
The Kauffman polynomial and the quantum invariants of the orthogonal series: statement.
-/
import Canon.Braid.Closure
import Canon.Diagram.Presents
import Canon.LinkPoly.Kauffman
import Canon.YangBaxter.VectorRep
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic

/-!
# The Kauffman polynomial and the quantum invariants of `so_N`: statement

The quantum invariants of links given by the vector representations of the quantum groups of
the orthogonal Lie algebras are values of the Kauffman polynomial: the invariant of `so_N` is the
Dubrovnik form of the polynomial at `a = q ^ (N - 1)`, `z = q - q⁻¹`, up to the quantum dimension.
The symplectic series is in `Canon.YangBaxter.VectorRep.Statements.Symplectic.Statements`.

Links are links in `ℝ³`; a link is presented both by a diagram, on which the Kauffman polynomial
is computed, and by a braid word whose closure it is, on which the quantum invariant is computed.
The Kauffman polynomial is a Laurent polynomial in `a` whose coefficients are Laurent polynomials
in `z`; the parameter `q` of the quantum groups is any non-zero complex number for which
`q - q⁻¹` is not zero.
-/

open scoped Manifold

open LaurentPolynomial

namespace YangBaxter

/-- The Kauffman polynomial and the quantum invariants of the orthogonal Lie algebras carry the
same information.

The two-variable Kauffman polynomial in `a` and `z` exists: there is a function on oriented link
diagrams with its defining properties.  For every such function `F` the following hold.

1. Let `N ≥ 3` and let `q` be a complex number with `q ≠ 0` and `q - q⁻¹ ≠ 0`.  Let `L` be an
   oriented link in `ℝ³` with `m ≥ 1` components, `(P, o)` a diagram of `L` and `w` a braid word
   whose closure is `L`.  Then the quantum invariant `Q_N (L)` of `so_N` and its vector
   representation, computed on `w`, is the quantum dimension
   `1 + (q ^ (N - 1) - q ^ (1 - N)) / (q - q⁻¹)` times the Dubrovnik form
   `(-1) ^ (m + 1) F (i a, -i z)` of the Kauffman polynomial of `L`, computed on `(P, o)`, at
   `a = q ^ (N - 1)` and `z = q - q⁻¹`.
2. Let `L` and `L'` be oriented links in `ℝ³`, each with at least one component, with diagrams
   `(P, o)` and `(P', o')`.  The Kauffman polynomials of `L` and `L'` are equal if and only if
   `Q_N (L) = Q_N (L')` for all `N ≥ 3` and all complex `q ≠ 0`, the invariants being computed on
   any braid words whose closures are `L` and `L'`.

Catalogue: qt-thm-kauffman-polynomial-from-the-quantum-son-invariants
Convention: `q` is read as a complex number, the invariants being Laurent polynomials in it; in part 1 the units `a`, `z` of `ℂ` are `i q ^ (N - 1)`, `-i (q - q⁻¹)`, put for the variables of `F`, so `q - q⁻¹ ≠ 0`; a link is given with a diagram and with a braid word that closes to it.
First proved or stated (we believe): Turaev (1988), The Yang–Baxter equation and invariants of links [link with so_N invariants]; Kauffman (1990), An invariant of regular isotopy [existence of the polynomial]. -/
theorem orthogonalInvariant_eq_kauffman :
    (∃ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F) ∧
    ∀ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F →
      (∀ (N : ℕ) (q a z : ℂˣ), 3 ≤ N → (a : ℂ) = Complex.I * (q : ℂ) ^ (N - 1) →
        (z : ℂ) = -Complex.I * ((q : ℂ) - (q : ℂ)⁻¹) →
        ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
          (P : Diagram.PD) (o : P.Orientation) (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          1 ≤ m → P.IsDiagramOf o L →
          Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L →
          orthogonalInvariant N (q : ℂ) n w =
            (1 + ((q : ℂ) ^ (N - 1) - ((q : ℂ) ^ (N - 1))⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹)) *
              ((-1) ^ (m + 1) * eval₂ (eval₂ (Int.castRingHom ℂ) z) a (F ⟨P, o⟩))) ∧
      ∀ (m m' : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m')
        (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
        1 ≤ m → 1 ≤ m' → P.IsDiagramOf o L → P'.IsDiagramOf o' L' →
        (F ⟨P, o⟩ = F ⟨P', o'⟩ ↔
          ∀ (N : ℕ) (q : ℂˣ) (n n' : ℕ) (w : List (Fin (n - 1) × Bool))
            (w' : List (Fin (n' - 1) × Bool)), 3 ≤ N →
            Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L →
            Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L' →
            orthogonalInvariant N (q : ℂ) n w = orthogonalInvariant N (q : ℂ) n' w') :=
  sorry

end YangBaxter
