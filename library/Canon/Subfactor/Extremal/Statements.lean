import Canon.Subfactor.Extremal
import Canon.Subfactor.Index
import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.TraceExpectation
import Canon.PlanarAlgebra.Star
import Canon.PlanarAlgebra.RightTrace

/-!
# Statement: subfactors give planar algebras
-/

open scoped ENNReal
open PlanarAlgebraB

universe u v

namespace Subfactor

/-- **Subfactors give planar algebras** (Jones, Planar algebras I, Theorem 4.2.1). Let `N ≤ M` be
an extremal inclusion of factors of type II₁ with `[M : N] = δ ^ 2` finite. It has a Jones
tower `T`, `e`, `tr`: `T 0` and `T 1` are copies of `N` and `M`, and `T (k + 1)` is `M_k` in the
numbering of the source. For every Jones tower of the inclusion put `P k = (T 0)' ∩ T k`, with
the inclusions `incl` of `P k` into `P (k + 1)`, and let `E' k` and `E k` be the conditional
expectations preserving `tr` of `P k` onto `(T 1)' ∩ T k` and of `T (k + 1)` onto `T k`. Then
the algebras `P k` have a presentation `Φ` on the labels `P k` themselves that is a spherical
C*-planar algebra, sends the tangle made of one box labelled `x` to `x`, and satisfies:

* (i) the tangle `E i` on `k` strings goes to `δ • e i`, for `1 ≤ i < k`;
* (ii) for `x` in `P (k + 1)`, the box of `x` with its first string closed around the left behind
  a new first string goes to `δ • E' (k + 1) x`, and the box of `x` with its last string closed
  around the right goes to `δ • E k x`;
* (iii) the box of `x` in `P k` with one more string on its right goes to `x`, seen in
  `P (k + 1)`;
* (iv) the right trace of `x` in `P k`, which is the partition function of the closure of the
  box of `x`, all strings being closed around the right, is `δ ^ k * tr x`.

Moreover `Φ` is the only one: any presentation `Φ'` of the algebras `P k`, for any inclusion maps,
that is a spherical planar algebra, sends the box of `x` to `x` and satisfies (i), (ii) and (iv),
has the same values as `Φ`; (iii) is not asked of `Φ'`.

Catalogue: qt-thm-the-standard-invariant-of-a-subfactor-is-a-spherical-c-plana
First proved or stated (we believe): Jones (1999), Planar algebras, I. -/
theorem exists_presentation_relativeCommutant {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hext : IsExtremal N M) (δ : ℝ) (hδ : 0 < δ)
    (hindex : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2)) :
    (∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
        (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr) ∧
    ∀ (B : Type v) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr →
      ∃ (incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
        (E' E : ℕ → B → B)
        (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
          (fun k => relativeCommutant (T 0) (T k)) incl),
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)), (incl k x : B) = x) ∧
        (∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
          (relativeCommutant (T 0) (T k)) (E' k)) ∧
        (∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k)) ∧
        Φ.IsPlanar ∧ Φ.IsSpherical ∧ Φ.IsCStar ∧
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
          Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) ∧
        (∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
          (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i) ∧
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
          (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
              (δ : ℂ) • E' (k + 1) x ∧
            (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
              (δ : ℂ) • E k x) ∧
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
          (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.addStrand (TangleB.box x))) : B) = x) ∧
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)), Φ.rightTrace k x = (δ : ℂ) ^ k * tr x) ∧
        ∀ (incl' : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
          (Φ' : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
            (fun k => relativeCommutant (T 0) (T k)) incl'),
          Φ'.IsPlanar → Φ'.IsSpherical →
          (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
            Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) →
          (∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
            (Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i) →
          (∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
            (Φ'.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
                (δ : ℂ) • E' (k + 1) x ∧
              (Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
                (δ : ℂ) • E k x) →
          (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
            Φ'.rightTrace k x = (δ : ℂ) ^ k * tr x) →
          ∀ (k : ℕ)
            (y : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) false k k)),
            Φ'.toFun k y = Φ.toFun k y := sorry

end Subfactor
