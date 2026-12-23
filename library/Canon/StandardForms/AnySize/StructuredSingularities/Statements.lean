import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.StructuredSingularities
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis with singularities, for targets of any size

The bordisms of manifolds with singularities are small, while the target of a field theory may lie
in any universe.  Lifted to the universe of the target, the field theories are the pairs of one on
the bordisms of the shorter datum and an equivariant family of theories with free boundary.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie CobordismSingularities

namespace StandardForms.AnySize

/-- **The cobordism hypothesis with singularities, for targets of any size.**  Let `X` be a
singularity datum of length `k + 1 ≤ n` whose spaces of labels are CW complexes and `C` a symmetric
monoidal `(∞, n)`-category with duals in any universe, to which the bordisms, the frames and the
orthogonal groups are lifted.  Evaluation at the point and at the half-interval are weak homotopy
equivalences from the theories of dimension `n - k` with values in the `k`-fold looping, without and
with free boundary, onto its objects and its arrows out of the unit; the symmetric monoidal functors
from the bordisms of `X`-manifolds to `C` form an `∞`-groupoid; and the zigzag that sends such a
functor to its restriction and its equivariant family of theories with free boundary, over the
frames of the deepest bundle, is one of weak homotopy equivalences: forgetting the smoothings of
frames, restriction along it on both spaces of equivariant maps, the induced map of pairs, and
evaluation into the pairs over smoothed frames.

Catalogue: qt-thm-w-std-anysize-structured-singularities

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.98
Convention: k is k + 1; D = Ω^k C; F, F∂: its theories written adjointly, evaluated to objects and arrows; maps to families are zigzags through smoothed frames, backward maps weak equivalences; bordisms, frames lifted to C's universe; C symmetric monoidal complete; bordisms not completed; CW spaces Hausdorff. -/
theorem structured_singularities {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
    [∀ j, T2Space (X.bundle j).Base]
    (hX : ∀ j, Nonempty (Topology.CWComplex (Set.univ : Set (X.bundle j).Base)))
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
