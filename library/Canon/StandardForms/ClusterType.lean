/-
Strong isomorphisms and series of cluster algebras, and their Cartan–Killing types.
-/
import Canon.Cluster.CartanCounterpart
import Canon.Cluster.SemifieldSeed

/-!
# Series of cluster algebras and Cartan–Killing types

A series of cluster algebras is given by an exchange matrix; its members are the cluster algebras,
over all coefficient semifields, of the seeds with this exchange matrix.

## Main definitions

* `StandardForms.ClusterType.IsStronglyIsomorphic`: two cluster algebras over one semifield are
  strongly isomorphic.
* `StandardForms.ClusterType.IsStronglyIsomorphicSeries`: the same for two series over one
  semifield.
* `StandardForms.ClusterType.IsFiniteTypeSeries`: a series of finite type.
* `StandardForms.ClusterType.CartanKillingType`: the Cartan–Killing types.
* `StandardForms.ClusterType.FiniteTypeSeriesClass`: the classes of series of finite type up to
  strong isomorphism.
-/

open Cluster Matrix
open ClusterAlgebra (CoefficientSemifield)

universe u

namespace StandardForms.ClusterType

/-- The cluster algebras of the seeds `S₀`, in `F`, and `S₀'`, in `F'`, over one semifield `P` are
**strongly isomorphic**: an isomorphism `φ` of `ℤP`-algebras between the ambient fields carries
every seed reached from `S₀` to one reached from `S₀'`, up to a renumbering `e` of the labels
which is applied at once to cluster, coefficients and exchange matrix.

See more: fomin-zelevinsky-cluster-algebras-ii p.5
Convention: the isomorphism is one of the ambient fields, as in the source; every seed of the first algebra is to go to a seed of the second, the labelled seeds being taken up to renumbering. -/
def IsStronglyIsomorphic {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {F' : Type*} [Field F'] [Algebra (MonoidAlgebra ℤ P) F']
    {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (S₀ : SemifieldSeed P F ι) (S₀' : SemifieldSeed P F' ι') : Prop :=
  ∃ φ : F ≃ₐ[MonoidAlgebra ℤ P] F', ∀ S, S₀.Reachable S → ∃ T, S₀'.Reachable T ∧
    ∃ e : ι' ≃ ι, T.x = φ ∘ S.x ∘ e ∧ T.y = S.y ∘ e ∧ T.B = S.B.submatrix e e

/-- The series of cluster algebras with exchange matrix `B` is **of finite type**: one of its
members, the cluster algebra of a seed with exchange matrix `B` over some semifield, is of finite
type.

See more: fomin-zelevinsky-cluster-algebras-ii p.5
See more: fomin-zelevinsky-cluster-algebras-ii p.6
Convention: semifields and ambient fields are taken in one universe. A matrix that is not skew-symmetrizable has no seed, so its series is empty and not of finite type. -/
def IsFiniteTypeSeries {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (P : Type u) (_ : CoefficientSemifield P) (F : Type u) (_ : Field F)
    (_ : Algebra (MonoidAlgebra ℤ P) F) (S : SemifieldSeed P F (Fin n)),
    S.B = B ∧ S.IsFiniteType

/-- Over the semifield `P`, the series of cluster algebras with exchange matrices `B` and `B'`
are **strongly isomorphic**: each member over `P` of the first is strongly isomorphic to a member
over `P` of the second with some coefficients, and each member of the second to one of the first.

See more: fomin-zelevinsky-cluster-algebras-ii p.5
Convention: stated by correspondence in both directions, which is a bijection of the strong isomorphism classes of the members over `P`; ambient fields are taken in the universe of `P`, and both matrices are required to be skew-symmetrizable, so that neither series is empty. -/
def IsStronglyIsomorphicSeries (P : Type u) [CoefficientSemifield P] {n n' : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (B' : Matrix (Fin n') (Fin n') ℤ) : Prop :=
  B.IsSkewSymmetrizable ∧ B'.IsSkewSymmetrizable ∧
    (∀ (F : Type u) [Field F] [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F (Fin n)),
      S.B = B → ∃ (F' : Type u) (_ : Field F') (_ : Algebra (MonoidAlgebra ℤ P) F')
        (S' : SemifieldSeed P F' (Fin n')), S'.B = B' ∧ IsStronglyIsomorphic S S') ∧
    ∀ (F' : Type u) [Field F'] [Algebra (MonoidAlgebra ℤ P) F']
      (S' : SemifieldSeed P F' (Fin n')), S'.B = B' →
      ∃ (F : Type u) (_ : Field F) (_ : Algebra (MonoidAlgebra ℤ P) F)
        (S : SemifieldSeed P F (Fin n)), S.B = B ∧ IsStronglyIsomorphic S' S

/-- The **Cartan–Killing types**: Cartan matrices of finite type of all ranks, up to simultaneous
permutation of rows and columns.

See more: fomin-zelevinsky-cluster-algebras-ii p.6
Convention: indices are `0, …, n - 1`; the empty matrix of rank `0` is one type, and reducible matrices are allowed. -/
def CartanKillingType : Type :=
  Quot fun A A' : Σ n, {C : Matrix (Fin n) (Fin n) ℤ // C.IsFiniteTypeCartan} =>
    A.2.1.SameCartanKillingType A'.2.1

/-- The Cartan–Killing type of a Cartan matrix of finite type: its class up to simultaneous
permutation of rows and columns.

See more: fomin-zelevinsky-cluster-algebras-ii p.6 -/
def CartanKillingType.mk {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (h : C.IsFiniteTypeCartan) :
    CartanKillingType :=
  Quot.mk _ ⟨n, C, h⟩

/-- The **strong isomorphism classes of series of finite type**: exchange matrices of all ranks
whose series are of finite type, two being one class when their series are strongly isomorphic
over every semifield.

See more: fomin-zelevinsky-cluster-algebras-ii p.5
See more: fomin-zelevinsky-cluster-algebras-ii p.6
Convention: a series is named by its exchange matrix, with indices `0, …, n - 1`, and stands for its members over all semifields, so one class means strongly isomorphic over every semifield; rank `0` is allowed. -/
def FiniteTypeSeriesClass : Type :=
  Quot fun B B' : Σ n, {B : Matrix (Fin n) (Fin n) ℤ // IsFiniteTypeSeries.{u} B} =>
    ∀ (P : Type u) [CoefficientSemifield P], IsStronglyIsomorphicSeries P B.2.1 B'.2.1

/-- The strong isomorphism class of the series with exchange matrix `B`, when it is of finite
type.

See more: fomin-zelevinsky-cluster-algebras-ii p.5 -/
def FiniteTypeSeriesClass.mk {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (h : IsFiniteTypeSeries.{u} B) : FiniteTypeSeriesClass.{u} :=
  Quot.mk _ ⟨n, B, h⟩

end StandardForms.ClusterType
