/-
The prefactorization algebra of classical observables.
-/
import Canon.FieldTheory.BV.Observables
import Canon.FieldTheory.WeissDescent

/-!
# The algebra of classical observables

The classical observables of a theory on the open sets of a manifold form a prefactorization
algebra: observables extend to larger open sets, and those on disjoint open sets are multiplied.

## Main definitions

* `StatementNotions.IsClassicalObservablesAlgebra`: the algebra of classical observables.
-/

open BVTheory TopologicalSpace

noncomputable section

universe u

namespace StatementNotions

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

/-- `e` identifies `F` with the **prefactorization algebra of classical observables** of the theory
`T`, the functions on its solutions: the elements of `F` over an open set are the classical
observables on it, in each degree, with the differential `d = Q + {I, -}`; an observable extends to
a larger open set as it is, those on disjoint open sets are multiplied as functions, and the unit is
the constant `1`.

See more: costello-gwilliam-factorization-algebra p.11
See more: costello-gwilliam-factorization-algebra p.12
Convention: functions on the derived space of solutions near a fixed one are power series in the fields with the differential Q + {I, -}; F is given up to isomorphism, e being the identification. -/
structure IsClassicalObservablesAlgebra (T : ClassicalTheory n M)
    (F : PrefactorizationAlgebra.{u} ℝ M) (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle)
    (d : Jet T.bundle → Jet T.bundle) : Prop
    extends F.IsAlgebraOfElements e
      (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O})
      (observableOne T.bundle) observableMul d where
  /-- The differential is `Q + {I, -}`. -/
  isObservableDifferential : ∀ (U : Opens M) p O, IsClassicalObservable (U : Set M) p O →
    T.IsObservableDifferential O (d O)

end StatementNotions
