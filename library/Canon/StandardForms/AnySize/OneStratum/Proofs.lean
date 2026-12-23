import Canon.StandardForms.AnySize.OneStratum.Statements
import Canon.StandardForms.AnySize.StructuredSingularities.Proofs

/-!
# The cobordism hypothesis with one singular stratum, for targets of any size: proof

The case with no strata strictly between the regular and the deepest one.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord CobordismLurie
open CobordismSingularities

noncomputable section

namespace StandardForms.AnySize

/-- **The cobordism hypothesis with one singular stratum, for targets of any size.**

Route: the source gives Proposition 4.3.1 as a case of Theorem 4.3.11. Likewise this is the theorem
for any datum, `structured_singularities_proved`, which does not need the strata in between to be
empty. -/
theorem structured_singularities_one_stratum_proved {n k : ℕ}
    (X : StructuredSingularityDatum n (k + 1)) [∀ j, T2Space (X.bundle j).Base]
    (hX : ∀ j, Nonempty (Topology.CWComplex (Set.univ : Set (X.bundle j).Base)))
    (_hk : ∀ j : Fin (k + 2), j ≠ 0 → j ≠ Fin.last (k + 1) → IsEmpty (X.bundle j).Base)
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
  structured_singularities_proved X hX C hC hD

end StandardForms.AnySize
