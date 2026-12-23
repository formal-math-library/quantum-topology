/-
The coefficients of the expansion of a quantum knot invariant at `q = e ^ h` are Vassiliev
invariants.
-/
import Canon.QuantumInvariant.Knot
import Canon.RootSystem.Alcove
import Canon.Knot.FiniteType
import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Quantum invariants give Vassiliev invariants

The theorem of Birman–Lin and Bar-Natan on the quantum invariants of knots: after the
substitution `q = e ^ h`, the coefficient of `h ^ n` of the quantum invariant of a knot, for the
quantum group of a semisimple Lie algebra and one of its irreducible representations of finite
dimension, is a Vassiliev invariant of order at most `n`.

The Lie algebra is given by a Cartan datum of finite type and the representation by its highest
weight, a dominant weight.  The statement includes what the source takes from the construction
of the invariant: every knot has exactly one value, the value of a Laurent polynomial with
integer coefficients.

The quantum group is taken over the field `ℚ(X)` of rational functions, as for the integrality
theorem of `Canon.QuantumInvariant.LinkValue.Statements`: its parameter is `v = X ^ D`, where `D`
is the determinant of the Cartan matrix, and `q = v ^ 2`, so that `X = q ^ (1 / (2 D))`.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

/-- **Coefficients of quantum invariants are Vassiliev invariants** (Birman–Lin, Bar-Natan).
Let `C` be a Cartan datum of finite type, the Cartan datum of a semisimple Lie algebra `g`, and
let `wt` be a dominant weight, the highest weight of an irreducible representation `V` of finite
dimension of the quantum group of `g`.  The quantum invariant of knots in `ℝ³` for this
representation, over the field `ℚ(X)` with the parameter `v = X ^ D`, where `D` is the
determinant of the Cartan matrix, assigns to every knot `K` exactly one value, and this value is
`θ(K)(X)` for a Laurent polynomial `θ(K)` with integer coefficients.  For every `n`, the
coefficient `θ_n(K)` of `h ^ n` in the expansion of `θ(K)` at `X = e ^ (h / (2 D))`, that is, at
`q = e ^ h` for `q = v ^ 2`, is a Vassiliev invariant of knots of order at most `n`.  The
Laurent polynomial `θ(K)` is determined by its value `θ(K)(X)`.  The representation is
irreducible because the deframing `θ(K) = q ^ (-c w(K) / 2) θ^fr(K)` of the source needs its
quadratic Casimir number `c`.

Catalogue: qt-thm-quantum-invariants-give-vassiliev-invariants
Convention: the representation is the irreducible one of the dominant highest weight wt, as the Casimir number c of the deframing needs; θ(K) is a Laurent polynomial in X = q ^ (1 / (2 D)), as θ(unknot) = q ^ (1 / 2) + q ^ (-1 / 2) needs; that each knot has exactly one value is part of the claim.
First proved or stated (we believe): Birman–Lin (1993), Knot polynomials and Vassiliev's invariants; Lin (1991), Vertex models, quantum groups and Vassiliev's knot invariants. -/
theorem exists_isVassilievOfOrderLE_coeff_isKnotValue {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) (wt : I → ℤ) (hwt : C.IsDominant wt) :
    ∃ θ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → LaurentPolynomial ℤ,
      (∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : RatFunc ℚ),
        IsKnotValue C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) wt K x ↔
          x = LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (θ K)) ∧
        ∀ n : ℕ, Knot.Link.IsVassilievOfOrderLE n fun K =>
          PowerSeries.coeff n
            (PowerSeries.rescale (1 / (2 * (C.index : ℚ))) (LaurentPolynomial.expSubstB (θ K))) :=
  sorry

end QuantumInvariant
