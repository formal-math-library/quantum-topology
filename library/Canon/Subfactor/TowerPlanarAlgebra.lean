import Canon.PlanarAlgebra.SubfactorPlanarAlgebra
import Canon.PlanarAlgebra.RightTrace
import Canon.Subfactor.Extremal
import Canon.Subfactor.Index
import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.TraceExpectation

/-!
# The planar algebra of a Jones tower

The planar algebra of an extremal subfactor lives on the higher relative commutants
`(T 0)' ∩ T k` of its Jones tower: the Jones projections, the inclusions, the trace and the
trace-preserving conditional expectations are given there by the usual tangles.

## Main definitions

* `Subfactor.IsTowerPlanarAlgebra`: a presentation is that planar algebra.
-/

open PlanarAlgebraB

universe v

namespace Subfactor

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- `Φ` is the planar algebra `P^{N⊂M}` of the extremal subfactor `N ⊆ M`, read in a Jones tower
`T` of it with Jones projections `e` and trace `tr`, where `δ > 0` is the square root of the index.
It is the planar algebra structure on the higher relative commutants `P k = (T 0)' ∩ T k`,
labelled by themselves, whose defining values are:
* the box labelled `x` is `x`, and a string added on the right is the inclusion in `P (k + 1)`;
* the tangle `E i` is `δ • e i`;
* closing the first string of a box gives `δ` times the trace-preserving conditional expectation
  onto `(T 1)' ∩ T (k + 1)`, closing the last one `δ` times that onto the level below;
* closing all strings around the right gives `δ ^ k * tr`.
The structure is a subfactor planar algebra, and the values leave no choice: two such `Φ` agree on
every tangle.

See more: jones-planar-algebras-i p.92
See more: bisch-subfactors-planar-algebras p.5
See more: gjs-random-matrices-free p.41
Convention: `P_n = N' ∩ M_{n-1}` is the space at `n`, Jones's `M_{n-1}` being the level `T n` of the tower; `δ` is the positive root of the index `[M : N]`; the notion is that of extremal inclusions, the tower and the extremality being part of the relation. -/
def IsTowerPlanarAlgebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (δ : ℝ) (T : ℕ → StarSubalgebra ℂ B)
    (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
    {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
    (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl) : Prop :=
  (IsJonesTower N M T e tr ∧ IsExtremal N M ∧ 0 < δ ∧
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2)) ∧
  Φ.IsSubfactorPlanarAlgebra ∧
  (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
    Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x ∧ (incl k x : B) = x ∧
      Φ.rightTrace k x = (δ : ℂ) ^ k * tr x) ∧
  (∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
    (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i) ∧
  ∃ E' E : ℕ → B → B,
    (∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k)) ∧
    (∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k)) ∧
    ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
          (δ : ℂ) • E' (k + 1) x ∧
        (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
          (δ : ℂ) • E k x

end Subfactor
