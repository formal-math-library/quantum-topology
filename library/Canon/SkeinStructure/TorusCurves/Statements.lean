/-
Two elementary properties of the slope elements in the skein algebra of the torus.
-/
import Canon.Homfly.TorusSkein
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Curves on the torus meeting once, and mapping classes

The field `K` is `ℚ(s, v)`, given as a field of fractions of `ℚ[X₀, X₁]` with `s = X₀`, `v = X₁`.

## Main statements

* `SkeinStructure.slopeCurve_commutator_of_det_eq_one`: the commutator of two curves that meet once.
* `SkeinStructure.exists_algEquiv_map_slopePowerSum`: mapping classes permute the elements `P_x`.
-/

noncomputable section

namespace SkeinStructure

open Matrix Homfly Homfly.TorusAlgebra

/-- For vectors `x`, `y` of `ℤ²` with `det[x y] = 1`, all three of `x`, `y`, `x + y` are
primitive, to each of them belongs exactly one element `P`, the curve of that class on the middle
torus framed by the torus, and `P_x P_y - P_y P_x = (s - s⁻¹) P_(x+y)` in the skein algebra of the
thickened torus.

Catalogue: qt-thm-w-step-unimodular-torus-curve-commutator -/
theorem slopeCurve_commutator_of_det_eq_one {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    (x y : ℤ × ℤ) (hxy : x.1 * y.2 - x.2 * y.1 = 1) :
    (Int.gcd x.1 x.2 = 1 ∧ Int.gcd y.1 y.2 = 1 ∧ Int.gcd (x + y).1 (x + y).2 = 1) ∧
      ((∃! P, IsSlopePowerSum v s x P) ∧ (∃! Q, IsSlopePowerSum v s y Q) ∧
        ∃! S, IsSlopePowerSum v s (x + y) S) ∧
      ∀ P Q S : TorusAlgebra v s, IsSlopePowerSum v s x P → IsSlopePowerSum v s y Q →
        IsSlopePowerSum v s (x + y) S → P * Q - Q * P = ((s : K) - (↑s⁻¹ : K)) • S :=
  sorry

/-- The map of skeins induced by `γ ∈ SL₂(ℤ)` is an automorphism of the algebra of the thickened
torus, and for every vector `x ≠ 0` it takes the element `P_x`, of which there is exactly one,
to `P_(γ x)`.

Catalogue: qt-thm-w-step-slope-power-sums-sl2-equivariant
Convention: P_d is given by Aiston's closed braids (Morton–Samuelson p.10), which are p_d when the closed row idempotents are the h_m. -/
theorem exists_algEquiv_map_slopePowerSum {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    (γ : SpecialLinearGroup (Fin 2) ℤ) :
    ∃ Φ : TorusAlgebra v s ≃ₐ[K] TorusAlgebra v s,
      Φ.toLinearMap = mappingClassMap _ _ _ γ ∧
      ∀ x : ℤ × ℤ, x ≠ 0 →
        (∃! P, IsSlopePowerSum v s x P) ∧
        ∀ P, IsSlopePowerSum v s x P →
          IsSlopePowerSum v s (γ 0 0 * x.1 + γ 0 1 * x.2, γ 1 0 * x.1 + γ 1 1 * x.2) (Φ P) :=
  sorry

end SkeinStructure

end
