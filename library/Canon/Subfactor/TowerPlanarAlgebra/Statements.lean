import Canon.PlanarAlgebra.RightTrace
import Canon.PlanarAlgebra.SphericalPlanar
import Canon.PlanarAlgebra.SubfactorPlanarAlgebra
import Canon.PlanarAlgebra.Traces
import Canon.Subfactor.Extremal
import Canon.Subfactor.Index
import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.TraceExpectation

/-!
# Statement: the planar algebra of an extremal subfactor is a subfactor planar algebra
-/

open scoped ENNReal
open PlanarAlgebraB

universe u v

namespace Subfactor

/-- **The standard invariant as a subfactor planar algebra** (Jones, Planar algebras I,
Theorem 4.2.1). Let `N ≤ M` be an extremal inclusion of factors of type II₁ with
`[M : N] = δ ^ 2`. It has a Jones tower `T`, `e`, `tr`, with `T 0`, `T 1` the copies of `N`, `M`.
For every such tower put `P k = (T 0)' ∩ T k`; the space `(T 1)' ∩ T 1` is the one without marked
points in a shaded region. The algebras `P k` carry exactly one spherical planar algebra
structure `Φ` with the following four properties:

* (1) the box labelled `x` acts as `x`;
* (2) the tangle `E i` on `k` strings gives `δ • e i`, for `1 ≤ i < k`;
* (3) the first string of `x` closed on the left gives `δ • E' x` and the last one closed on the
  right gives `δ • E x`, for `E'`, `E` the trace-preserving conditional expectations onto
  `(T 1)' ∩ T k` and onto the level below;
* (4) all strings of `x` closed give `δ ^ k * tr x`.

This `Φ` is itself a spherical planar algebra, and a subfactor planar algebra with loop
parameter `δ`: (a) every `P k` is
finite-dimensional; (b) the two spaces without marked points are the scalars; (c) the closures
around the two sides agree; (d) the closure of `star y * x` is `δ ^ k * tr (star y * x)`, a
positive definite inner product; (e) a closed loop of either shading may be removed from any
tangle at the cost of a factor `δ`, whose square is the index.

Catalogue: qt-thm-w-the-planar-algebra-of-an-extremal-finite-index-s
First proved or stated (we believe): Jones (1999), Planar algebras, I. -/
theorem exists_isSubfactorPlanarAlgebra_relativeCommutant {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) (hext : IsExtremal N M) (δ : ℝ) (hδ : 0 < δ)
    (hindex : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2)) :
    (∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
        (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr) ∧
    ∀ (B : Type v) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr →
      ∃ E' E : ℕ → B → B,
        (∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
          (relativeCommutant (T 0) (T k)) (E' k)) ∧
        (∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k)) ∧
        let P := fun k => relativeCommutant (T 0) (T k)
        -- the four properties
        let HasTowerValues := fun (incl : ∀ k, P k →ₐ[ℂ] P (k + 1))
            (Φ : Presentation ℂ (fun k => P k) (fun k => P k) incl) =>
          (∀ (k : ℕ) (x : P k), Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) ∧
          (∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
            (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i) ∧
          (∀ (k : ℕ) (x : P (k + 1)),
            (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
                (δ : ℂ) • E' (k + 1) x ∧
              (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
                (δ : ℂ) • E k x) ∧
          ∀ (k : ℕ) (x : P k), Φ.rightTrace k x = (δ : ℂ) ^ k * tr x
        ∃ (incl : ∀ k, P k →ₐ[ℂ] P (k + 1))
          (Φ : Presentation ℂ (fun k => P k) (fun k => P k) incl),
        (∀ (k : ℕ) (x : P k), (incl k x : B) = x) ∧
        HasTowerValues incl Φ ∧
        -- no other spherical planar algebra structure has them
        (∀ (incl' : ∀ k, P k →ₐ[ℂ] P (k + 1))
          (Φ' : Presentation ℂ (fun k => P k) (fun k => P k) incl'),
          Φ'.IsSphericalPlanar → HasTowerValues incl' Φ' →
          ∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB (fun k => P k) false k k)),
            Φ'.toFun k y = Φ.toFun k y) ∧
        Φ.IsSphericalPlanar ∧
        Φ.IsSubfactorPlanarAlgebra ∧
        -- (a)
        (∀ k, FiniteDimensional ℂ (P k)) ∧
        -- (b)
        ((Module.finrank ℂ (relativeCommutant (T 0) (T 0)) = 1 ∧
            ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B)) ∧
          Module.finrank ℂ (relativeCommutant (T 1) (T 1)) = 1 ∧
            ∀ x ∈ relativeCommutant (T 1) (T 1), ∃ c : ℂ, x = c • (1 : B)) ∧
        -- (c)
        (∀ (k : ℕ) (x : P k),
          (Φ.traces k x).1 = Φ.rightTrace k x) ∧
        -- (d)
        (∀ (k : ℕ) (x y : P k),
          Φ.rightTrace k (star y * x) = (δ : ℂ) ^ k * tr (star (y : B) * x) ∧
            starRingEnd ℂ (Φ.rightTrace k (star y * x)) = Φ.rightTrace k (star x * y)) ∧
        (∀ (k : ℕ) (x : P k), x ≠ 0 →
          ∃ r : ℝ, 0 < r ∧ Φ.rightTrace k (star x * x) = r) ∧
        -- (e)
        (∀ (k : ℕ) (S : TangleB (fun j => P j) false k k),
          Φ.toFun k (MonoidAlgebra.of ℂ _ S.addStrand.closeRight) =
            (δ : ℂ) • Φ.toFun k (MonoidAlgebra.of ℂ _ S)) ∧
        ∀ s : Bool, Φ.loopParameter s = (δ : ℂ) ∧
          Φ.loopParameter s ^ 2 = ((VonNeumannAlgebra.jonesIndex N M).toReal : ℂ) := sorry

end Subfactor
