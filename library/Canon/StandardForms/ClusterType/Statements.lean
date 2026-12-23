/-
The Cartan–Killing type as a complete invariant of series of cluster algebras of finite type.
-/
import Canon.Cluster.MutationFinite
import Canon.StandardForms.ClusterType
import Canon.StandardForms.ClusterType.SignSkewSymmetric

/-!
# The classification of series of cluster algebras of finite type

* `StandardForms.ClusterType.finiteTypeSeries_bijective_cartanKillingType`: finite type is a
  property of the series, the type of a cluster algebra of finite type is well defined, every type
  occurs, the type decides the series up to mutation and renumbering, and the type is a bijection
  from classes of series of finite type onto Cartan–Killing types.
-/

open Cluster Matrix
open ClusterAlgebra (CoefficientSemifield)

universe u

namespace StandardForms.ClusterType

/-- **The classification of series of finite type.** In a series all members are of finite type or
none is. A cluster algebra of finite type has a seed with Cartan companion of finite type, all
such seeds give one Cartan–Killing type, and every type arises, from every sign-skew-symmetric
matrix with that companion, which is then skew-symmetrizable. If mutations of `B` and of `B'`
have companions of finite type and one type, then `B'` is a renumbering of a mutation of `B`, and
the two series are strongly isomorphic over every semifield. Sending a series to the type of its
algebras is a bijection from classes of series of finite type onto Cartan–Killing types.

Catalogue: qt-thm-w-std-cartankilling-type-of-a-finite-type-cluster-alge -/
theorem finiteTypeSeries_bijective_cartanKillingType :
    (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.IsSkewSymmetrizable →
      (∀ (P : Type u) [CoefficientSemifield P] (F : Type u) [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F (Fin n)) (P' : Type u)
        [CoefficientSemifield P'] (F' : Type u) [Field F'] [Algebra (MonoidAlgebra ℤ P') F']
        (S' : SemifieldSeed P' F' (Fin n)),
        S.B = B → S'.B = B → (S.IsFiniteType ↔ S'.IsFiniteType)) ∧
      (IsFiniteTypeSeries.{u} B ↔ ∀ (P : Type u) [CoefficientSemifield P] (F : Type u) [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F (Fin n)),
        S.B = B → S.IsFiniteType)) ∧
    (∀ (P : Type u) [CoefficientSemifield P] (F : Type u) [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] (n : ℕ) (S₀ : SemifieldSeed P F (Fin n)),
      S₀.IsFiniteType →
        (∃ S, S₀.Reachable S ∧ S.B.cartanCounterpart.IsFiniteTypeCartan) ∧
        ∀ S S', S₀.Reachable S → S₀.Reachable S' →
          S.B.cartanCounterpart.IsFiniteTypeCartan → S'.B.cartanCounterpart.IsFiniteTypeCartan →
            S.B.cartanCounterpart.SameCartanKillingType S'.B.cartanCounterpart) ∧
    (∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ), C.IsFiniteTypeCartan →
      (∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsSkewSymmetrizable ∧ B.cartanCounterpart = C) ∧
      ∀ B : Matrix (Fin n) (Fin n) ℤ, ClusterType.IsSignSkewSymmetric B → B.cartanCounterpart = C →
        B.IsSkewSymmetrizable ∧ IsFiniteTypeSeries.{u} B) ∧
    (∀ (n n' : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (B' : Matrix (Fin n') (Fin n') ℤ),
      B.IsSkewSymmetrizable → B'.IsSkewSymmetrizable →
        ∀ M ∈ mutationClass B, ∀ M' ∈ mutationClass B',
          M.cartanCounterpart.IsFiniteTypeCartan → M'.cartanCounterpart.IsFiniteTypeCartan →
          M.cartanCounterpart.SameCartanKillingType M'.cartanCounterpart →
            (∃ N ∈ mutationClass B, ∃ e : Fin n ≃ Fin n', Matrix.reindex e e N = B') ∧
            ∀ (P : Type u) [CoefficientSemifield P], IsStronglyIsomorphicSeries P B B') ∧
    ∃ type : FiniteTypeSeriesClass.{u} → CartanKillingType,
      Function.Bijective type ∧
      ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (hB : IsFiniteTypeSeries.{u} B) (P : Type u)
        [CoefficientSemifield P] (F : Type u) [Field F] [Algebra (MonoidAlgebra ℤ P) F]
        (S : SemifieldSeed P F (Fin n)), S.B = B →
        ∀ T, S.Reachable T → ∀ hT : T.B.cartanCounterpart.IsFiniteTypeCartan,
          type (FiniteTypeSeriesClass.mk B hB) = CartanKillingType.mk T.B.cartanCounterpart hT :=
  sorry

end StandardForms.ClusterType
