import Canon.PlanarAlgebra.RightTrace
import Canon.PlanarAlgebra.Star
import Canon.Subfactor.Index
import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.TraceExpectation

/-!
# Statement: planar algebras give subfactors
-/

open scoped ENNReal
open Subfactor

universe u v

namespace PlanarAlgebraB

/-- **Planar algebras give subfactors** (Jones, Planar algebras I, Theorem 4.3.1). Let `Φ` present
the algebras `P i` as a spherical C*-planar algebra with loop parameter `δ > 0` and normalised
trace `Φ.normalizedTrace`. Then there are an inclusion `N ≤ M` of factors of type II₁ with a
Jones tower `T`, `e`, `tr` (`T 0` and `T 1` being the copies of `N` and `M`, and `e i` the Jones
projection in `T (i + 1)`) and algebra isomorphisms `Ω i` of `(T 0)' ∩ T i` onto `P i` such that

* (i) `Ω` is compatible with the inclusions;
* (ii) `Φ.normalizedTrace i (Ω i x) = tr x`;
* (iii) `Ω i` carries `(T 1)' ∩ T i` onto the span `P₁,ᵢ` of the tangles with straight first
  string, for `1 ≤ i`;
* (iv) `Ω (i + 1)` sends `e i` to `δ⁻¹` times the image of the tangle `E i`, for `1 ≤ i`;
* (v) `[M : N] = δ ^ 2`;
* (vi) the conditional expectation `E` of `(T 0)' ∩ T (i + 1)` onto `(T 1)' ∩ T (i + 1)`
  preserving `tr` exists, and if the combination of tangles `y` presents `Ω x`, then `Ω (E x)` is
  `δ⁻¹` times the image of `y` with the first string closed around the left behind a new first
  string;
* (vii) the conditional expectation `E` of `T (i + 1)` onto `T i` preserving `tr` exists, and if
  `y` presents `Ω x`, then `Ω (E x)` is `δ⁻¹` times the image of `y` with the last string closed
  around the right.

Catalogue: qt-thm-jones-reconstruction-theorem-for-subfactor-planar-algebras
First proved or stated (we believe): Popa (1995), An axiomatization of the lattice of higher relative commutants of a subfactor; Jones (1999), Planar algebras, I. -/
theorem exists_jonesTower_of_isCStar {L : ℕ → Type u} {P : ℕ → Type v}
    [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
    [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} (Φ : Presentation ℂ L P incl)
    (hs : Φ.IsSpherical) (hc : Φ.IsCStar) (δ : ℝ) (hδ : 0 < δ)
    (hloop : Φ.loopParameter false = (δ : ℂ)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (Ω : ∀ i, relativeCommutant (T 0) (T i) ≃ₐ[ℂ] P i),
      IsJonesTower N M T e tr ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)) (x' : relativeCommutant (T 0) (T (i + 1))),
        (x' : B) = x → Ω (i + 1) x' = incl i (Ω i x)) ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)), Φ.normalizedTrace i (Ω i x) = tr x) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ x : relativeCommutant (T 0) (T i),
        (x : B) ∈ relativeCommutant (T 1) (T i) ↔ Ω i x ∈ Φ.straight 1 i) ∧
      (∀ i : ℕ, 1 ≤ i → ∃ x : relativeCommutant (T 0) (T (i + 1)), (x : B) = e i ∧
        Ω (i + 1) x =
          (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i))) ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2) ∧
      (∀ i : ℕ,
        (∃ E : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
          (relativeCommutant (T 0) (T (i + 1))) E) ∧
        ∀ E : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
            (relativeCommutant (T 0) (T (i + 1))) E →
          ∀ (x : relativeCommutant (T 0) (T (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : relativeCommutant (T 0) (T (i + 1)), (x' : B) = E x ∧
              Ω (i + 1) x' =
                (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y)) ∧
      ∀ i : ℕ,
        (∃ E : B → B, IsTraceExpectation tr (T i) (T (i + 1)) E) ∧
        ∀ E : B → B, IsTraceExpectation tr (T i) (T (i + 1)) E →
          ∀ (x : relativeCommutant (T 0) (T (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : relativeCommutant (T 0) (T i), (x' : B) = E x ∧
              Ω i x' = (δ : ℂ)⁻¹ • Φ.toFun i (MonoidAlgebra.mapDomain TangleB.closeRight y) := sorry

end PlanarAlgebraB
