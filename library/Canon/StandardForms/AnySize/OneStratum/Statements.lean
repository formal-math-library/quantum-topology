import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.StructuredSingularities
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# One singular stratum with tangential structures, for targets of any size

The cobordism hypothesis with singularities for a datum whose only singular stratum is the deepest
one, over the definitions of the general case.  The target may lie in any universe, to which the
bordisms, the orthogonal group and the frames are lifted.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie CobordismSingularities

namespace StandardForms.AnySize

/-- **The cobordism hypothesis with one singular stratum and tangential structures, for targets of
any size.**  Let `X` be a singularity datum of length `k + 1 ≤ n` with CW complexes of labels,
those of the codimensions strictly between `0` and `k + 1` empty, so that its links are closed
manifolds with a structure in the bundle of the stratum of codimension `0`.  Let `C` be a
symmetric monoidal `(∞, n)`-category with duals, of whatever universe.  Evaluation at the point
and at the half-interval are weak homotopy equivalences from the theories of dimension `n - k`
with values in the `k`-fold looping, without and with free boundary, onto its objects and its
arrows out of the unit; the symmetric monoidal functors from the lifted bordisms of `X`-manifolds
to `C` form an `∞`-groupoid; and the zigzag that sends such a functor to its restriction and its
equivariant family of theories with free boundary, over the frames of the deepest bundle, is one
of weak homotopy equivalences.

Catalogue: qt-thm-w-std-anysize-structured-singularities-one-stratum

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.97
Convention: no strata in between; k is k + 1; D = Ω^k C: F, F∂ are its theories written adjointly; maps to equivariant families are zigzags through smoothed frames, backward maps weak equivalences; bordisms and frames lifted to C's universe; C symmetric monoidal complete; bordisms not completed. -/
theorem structured_singularities_one_stratum {n k : ℕ}
    (X : StructuredSingularityDatum n (k + 1)) [∀ j, T2Space (X.bundle j).Base]
    (hX : ∀ j, Nonempty (Topology.CWComplex (Set.univ : Set (X.bundle j).Base)))
    (hk : ∀ j : Fin (k + 2), j ≠ 0 → j ≠ Fin.last (k + 1) → IsEmpty (X.bundle j).Base)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    (IsWeakEquivalence (liftedEvalLoopPoint k (n - (k + 1)) X.length_eq C) ∧
      IsWeakEquivalence (liftedEvalLoopHalfInterval k (n - (k + 1)) X.length_eq C)) ∧
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} X.bord) C) ∧
    IsWeakEquivalence X.forgetSmoothing ∧
    IsWeakEquivalence (liftedForgetFramed X C) ∧
    IsWeakEquivalence (liftedForgetBoundary X C) ∧
    IsWeakEquivalence (liftedForgetPairs X C) ∧
    IsWeakEquivalence (liftedEvalStructuredPairs X C) :=
  sorry

end StandardForms.AnySize
