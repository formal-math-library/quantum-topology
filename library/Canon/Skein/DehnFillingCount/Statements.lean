/-
Skein modules of the Dehn fillings of the figure-eight knot and of the torus knots T(2,2n+1).
-/
import Canon.Skein.DehnFillingCount
import Canon.Skein.Module
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.Knot.Torus
import Canon.Knot.Framing
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.CharacterVariety.Character
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Dimension of skein modules of fillings and number of characters

The theorem of Detcherry, Kalfagianni and Sikora for the fillings `E_K(p/q)`, `K` the figure-eight
knot or `T(2,2n+1)`, `n` any integer.
-/

open scoped Manifold ContDiff

universe u

namespace Skein

/-- **Skein dimension and character count for fillings of `4₁` and `T(2,2n+1)`**
(Detcherry–Kalfagianni–Sikora, Theorem 1.5).  The filled manifold `E_K(p/q)` is any oriented
manifold obtained from the standard 3-sphere by surgery `p/q` along a tube of `K` that is
zero-framed and preserves orientation, so that `p m + q l` bounds in the new solid torus.

* For the figure-eight knot there is a finite set `F` of slopes, none of the form `1/q`, off which
  the characters of `π₁` are finite in number, the skein module over `ℚ(A)` has this number as
  its dimension, and the number is `d(p/q) + 1 + ⌊|p|/2⌋`.  A slope is a coprime pair up to a
  common sign, so a pair is off `F` when neither it nor its negative lies in `F`.
* For `T(2,2n+1)`, every integer `n`, the same holds at every slope `p/q` with `p ≠ 0`, different
  from `4n+2`, such that `4` does not divide `p` or `p` is prime to `2n+1`.

The hypothesis `h` holds for every `n`; it is only there to form the knot.

Catalogue: qt-thm-w-skein-dimension-equals-character-count-for-dehn
First proved or stated (we believe): Boden, Curtis (2006), The SL2(C) Casson invariant for Seifert fibered homology spheres and surgeries on twist knots (irreducible character count for 4_1); Detcherry, Kalfagianni, Sikora (2023), Kauffman bracket skein modules of small 3-manifolds. -/
theorem rank_skeinModule_fillings_eq_characterCount :
    (∃ F : Set (ℤ × ℤ), F.Finite ∧ (∀ q : ℤ, (1, q) ∉ F ∧ (-1, q) ∉ F) ∧
      ∀ p q : ℤ, IsCoprime p q → p ≠ 0 → (p, q) ∉ F → (-p, -q) ∉ F →
        ∀ (T : Knot.Tube Knot.figureEight.toSphere), T.IsZeroFramed →
        ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          (oM : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM →
          ∀ x : M,
            (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
              FiniteDimensional (RatFunc ℚ)
                (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
              Module.finrank (RatFunc ℚ)
                  (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
                (CharacterVariety.characterSet (FundamentalGroup M x)).ncard ∧
              ((CharacterVariety.characterSet (FundamentalGroup M x)).ncard : ℚ) =
                figureEightFillingCount p q + 1 + ⌊(|p| : ℚ) / 2⌋) ∧
    (∀ n p q : ℤ, IsCoprime p q → p ≠ 0 → p ≠ (4 * n + 2) * q →
      (¬ (4 : ℤ) ∣ p ∨ Int.gcd p (2 * n + 1) = 1) →
        ∀ (h : Int.gcd 2 (2 * n + 1) = 1) (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h)),
          T.IsZeroFramed →
        ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          (oM : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM →
          ∀ x : M,
            (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
              FiniteDimensional (RatFunc ℚ)
                (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
              Module.finrank (RatFunc ℚ)
                  (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
                (CharacterVariety.characterSet (FundamentalGroup M x)).ncard ∧
              ((CharacterVariety.characterSet (FundamentalGroup M x)).ncard : ℚ) =
                torusKnotFillingCount n p q + 1 + ⌊(|p| : ℚ) / 2⌋) :=
  sorry

end Skein
