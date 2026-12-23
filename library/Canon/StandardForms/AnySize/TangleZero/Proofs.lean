import Canon.StandardForms.AnySize.TangleZero.Statements
import Canon.Tangle.Higher.Monoidal.Proofs

/-!
# The tangle hypothesis for framed tangles of dimension zero, any size: proof

The proof of `tangle_hypothesis_dimension_zero`. The library proves the `E_k`-monoidal tangle
hypothesis in every dimension and for targets in every universe, and this is its case of
dimension zero.

## Main results

* `StandardForms.AnySize.tangle_hypothesis_dimension_zero_proved`: the theorem.
-/

universe w

open CategoryTheory Opposite Simplicial HigherCat HigherTangle

namespace StandardForms.AnySize

/-- **The tangle hypothesis for tangles of dimension zero, for targets of any size.**

Route: departs from the source. Lurie deduces Theorem 4.4.4 through Remark 4.4.6 from
Theorem 4.4.7, and that from the cobordism hypothesis with singularities (Theorem 4.3.11) in a
category of correspondences. Remark 4.4.6 is built into the statement, whose monoidal functors are
pointed maps of deloopings, and neither Theorem 4.3.11 nor correspondences are used. In their
place stands the general monoidal theorem of the library,
`HigherTangle.isWeakEquivalence_evalAt_point_proved`, taken at dimension zero for the iterated
monoid `X` (`FurtherNotions.Deloopings.isIteratedMonoid_of_isHybrid`). In dimension zero its induction
is a direct proof that configurations of points are free on one point
(`TangleGeneral.evOriginEquivalence_dimensionZero`), for targets in the universe of the tangles.
The source says nothing of sizes: a target in another universe is exhausted by small diagrams that
are lifts of such targets (`TangleGeneral.isWeakEquivalence_evalAt_point_ulift_of_le`). -/
theorem tangle_hypothesis_dimension_zero_proved (k : ℕ) (hk : 1 ≤ k)
    (X : NUpleSimplicialSpace.{w} (k + 0)) (hX : IsKMonoidal k 0 X)
    (hd : AdmitsAdjoints k X)
    (ha : ∀ j : ℕ, k < j → j < k + 0 → AdmitsAdjoints j X) (x : X.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt
      (Functor.whiskerRight (Tang.empty 0 k 0) SSet.uliftFunctor.{w, 0}) X x
      (op fun i : Fin (k + 0) => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌)
      (ULift.up (Tang.point 0 k 0))) :=
  isWeakEquivalence_evalAt_point_proved 0 k hk
    ⟨X, FurtherNotions.Deloopings.isIteratedMonoid_of_isHybrid hX.1 hX.2, fun _ => x⟩ hd ha x

end StandardForms.AnySize
