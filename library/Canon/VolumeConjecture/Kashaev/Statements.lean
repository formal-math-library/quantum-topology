/-
Statement: Kashaev's conjecture implies the volume conjecture for hyperbolic knots and their
connected sums.
-/
import Canon.ColoredJones.OfLink
import Canon.Hyperbolic.Volume
import Canon.Kashaev.OfLink
import Canon.Knot.Complement
import Canon.Knot.ConnectedSum
import Canon.Knot.Hyperbolic
import Canon.Knot.Sphere
import Canon.Manifold3.GeometricVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.EReal.Basic

/-!
# Kashaev's conjecture implies the volume conjecture: statement

Kashaev's conjecture says that for a hyperbolic knot the growth rate of the Kashaev invariants
`⟨K⟩_N` is the hyperbolic volume of the complement.  Since the Kashaev invariant is the value of
the coloured Jones polynomial at a root of unity, since that polynomial is multiplicative and the
simplicial volume additive under connected sum, Kashaev's conjecture gives the volume conjecture
for the hyperbolic knots and for their connected sums.

A knot is a smooth knot `K` in the 3-sphere, the unit sphere of `ℝ⁴`.  Its coloured Jones
polynomial is `ColoredJones.ofLink K N`, and its Kashaev invariant is `Kashaev.ofLink K N`.
Connected sums are formed in `ℝ³` (`Knot.IsIteratedConnectedSum`) and placed in the 3-sphere by
`Knot.Link.toSphere`.  The simplicial volume `‖K‖` enters through the number `v₃ ‖K‖`, the sum of
the hyperbolic volumes of the hyperbolic pieces of the torus decomposition of the complement of
`K`, which is `Manifold3.jsjVolume`.

* `VolumeConjecture.volumeConjecture_of_kashaev`: the implication.
-/

open scoped Manifold

namespace VolumeConjecture

/-- **Kashaev's conjecture implies the volume conjecture for hyperbolic knots and their connected
sums.** Assume Kashaev's conjecture: for every hyperbolic knot `K` in the 3-sphere, with Kashaev
invariants `⟨K⟩_N`, the sequence `log |⟨K⟩_N| / N` converges and `2π` times its limit is the
hyperbolic volume of the complement of `K`.  Let `K` be a knot in the 3-sphere that is hyperbolic
or a connected sum of finitely many hyperbolic knots, and let `J_N(K)` be the value at
`exp (2πi/N)` of its coloured Jones polynomial for the `N`-dimensional representation, with value
`1` on the unknot.  Then `log |J_N(K)| / N` converges, and `2π` times the limit is `v₃ ‖K‖`,
the volume `v₃` of the regular ideal tetrahedron times the simplicial volume of `K`: the sum of
the hyperbolic volumes of the hyperbolic pieces of the torus decomposition of the complement of
`K`.  In detail: the values `J_N(K)` are nonzero for all large `N`, and the limit exists and has
the stated value, an equality of extended reals.  For every knot in the 3-sphere the sum of the
volumes is `v₃` times the simplicial volume of the complement, by
`Manifold3.jsjVolume_complement_eq_v3_mul_openSimplicialVolume`.

For every knot that sum is `v₃` times Gromov's simplicial volume of the complement:
`RefinedNotions.jsjVolume_complement_eq_openSimplicialVolume`, and
`RefinedNotions.jsjVolume_complement_eq` for the compact exterior.

Catalogue: qt-cor-kashaev-s-conjecture-implies-the-volume-conjecture-for-hyper
Convention: knots are smooth knots in S³, the unit sphere of ℝ⁴; sums are formed in ℝ³ ⊂ S³, a sum of no knots being the unknot; ⟨K⟩_N is Kashaev.ofLink K N; J_N(K) is ColoredJones.ofLink K N at T = exp(2πi/(4N)), T the fourth root of the source's variable; v₃ ‖K‖ is the source's sum of the hyperbolic volumes of the hyperbolic pieces of the torus decomposition, Manifold3.jsjVolume of the complement; Vol(K) and v₃ ‖K‖ are extended reals.
First proved or stated (we believe): Murakami, Murakami (2001), The colored Jones polynomials and the simplicial volume of a knot. -/
theorem volumeConjecture_of_kashaev
    (hKashaev : ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.IsHyperbolic →
      ∃ L : ℝ,
        Filter.Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink K N‖ / N)
          Filter.atTop (nhds L) ∧
        ((Hyperbolic.volume ↥K.complement : ENNReal) : EReal) =
          ((2 * Real.pi * L : ℝ) : EReal))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic ∨
      ∃ (Ks : List (Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        (∀ P ∈ Ks, P.toSphere.IsHyperbolic) ∧ Knot.IsIteratedConnectedSum Ks K₀ ∧
          K₀.toSphere.IsotopicB K) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N) ≠ 0) ∧
      ∃ L : ℝ,
        Filter.Tendsto
          (fun N : ℕ =>
            Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
                (Complex.exp_ne_zero _))
              (ColoredJones.ofLink K N)‖ / N)
          Filter.atTop (nhds L) ∧
        ((2 * Real.pi * L : ℝ) : EReal) =
          ((Manifold3.jsjVolume ↥K.complement : ENNReal) : EReal) := sorry

end VolumeConjecture
