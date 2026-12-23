import Canon.RingTheory.Poisson.DeformationQuantization
import Canon.Skein.PoissonLie.Dressing
import Canon.Skein.Algebra.Azumaya
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.RingQuot
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.EqToHom
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy


noncomputable section

namespace PoissonAlgebra

variable {k : Type*} {Z : Type*} [CommRing k] [CommRing Z] [Algebra k Z] (P : PoissonAlgebra k Z)

def IsPoissonIdeal (I : Ideal Z) : Prop :=
  ∀ a ∈ I, ∀ b : Z, P.bracket a b ∈ I

def poissonCore (I : Ideal Z) : Ideal Z :=
  sSup {J : Ideal Z | P.IsPoissonIdeal J ∧ J ≤ I}

def symplecticCore (m : MaximalSpectrum Z) : Set (MaximalSpectrum Z) :=
  {m' | P.poissonCore m'.asIdeal = P.poissonCore m.asIdeal}

def symplecticCoresPartition : Set (Set (MaximalSpectrum Z)) :=
  Set.range P.symplecticCore

end PoissonAlgebra

variable {k : Type*} {Z : Type*} [CommRing k] [CommRing Z] [Algebra k Z]

structure PoissonOrder (P : PoissonAlgebra k Z) (A : Type*) [Ring A] [Algebra k A] where
  toAlgHom : Z →ₐ[k] A
  injective : Function.Injective toAlgHom
  commute (z : Z) (a : A) : Commute (toAlgHom z) a
  finite : ∃ s : Finset A, ∀ a : A, ∃ c : A → Z, a = ∑ x ∈ s, toAlgHom (c x) * x
  derivation : Z →ₗ[k] A →ₗ[k] A
  derivation_mul (z : Z) (a b : A) : derivation z (a * b) = derivation z a * b + a * derivation z b
  derivation_toAlgHom (f g : Z) : derivation f (toAlgHom g) = toAlgHom (P.bracket f g)

namespace PoissonOrder

variable {P : PoissonAlgebra k Z} {A : Type*} [Ring A] [Algebra k A] (O : PoissonOrder P A)

abbrev fiberIdeal (I : Ideal Z) : Ideal A :=
  (TwoSidedIdeal.span (O.toAlgHom '' I)).asIdeal

abbrev FiberAlgebra (x : MaximalSpectrum Z) : Type _ :=
  A ⧸ O.fiberIdeal x.asIdeal

end PoissonOrder

structure EquivariantPoissonOrder (G : Type*) [Group G] (P : PoissonAlgebra k Z) (A : Type*)
    [Ring A] [Algebra k A] extends PoissonOrder P A where
  action : G →* A ≃ₐ[k] A
  baseAction : G →* Z ≃ₐ[k] Z
  action_toAlgHom (g : G) (z : Z) : action g (toAlgHom z) = toAlgHom (baseAction g z)
  derivation_action (g : G) (z : Z) (a : A) :
    derivation (baseAction g z) a = action g (derivation z (action g⁻¹ a))

namespace EquivariantPoissonOrder

variable {G : Type*} [Group G] {P : PoissonAlgebra k Z} {A : Type*} [Ring A] [Algebra k A]
  (E : EquivariantPoissonOrder G P A)

def pointAction (g : G) (x : MaximalSpectrum Z) : MaximalSpectrum Z :=
  haveI := x.isMaximal
  ⟨x.asIdeal.comap (E.baseAction g⁻¹),
    Ideal.comap_isMaximal_of_surjective _ (E.baseAction g⁻¹).surjective⟩

def equivariantSymplecticCore (x : MaximalSpectrum Z) : Set (MaximalSpectrum Z) :=
  ⋃ g : G, E.pointAction g '' P.symplecticCore x

end EquivariantPoissonOrder

structure FlatDegeneration (R : Type*) (Aq : Type*) [CommRing R] [Ring Aq] [Algebra R Aq]
    (Z : Type*) [CommRing Z] where
  t : R
  smul_injective : Function.Injective fun a : Aq => t • a
  q₁ : R
  reduceOne : Aq →+* Z
  reduceOne_surjective : Function.Surjective reduceOne
  ker_reduceOne : RingHom.ker reduceOne = Ideal.span {algebraMap R Aq q₁}
  toQuotient : Z →+* Aq ⧸ (TwoSidedIdeal.span {algebraMap R Aq t}).asIdeal
  injective : Function.Injective toQuotient
  commute (z : Z) (y : Aq ⧸ (TwoSidedIdeal.span {algebraMap R Aq t}).asIdeal) :
    Commute (toQuotient z) y
  lift : (Aq ⧸ (TwoSidedIdeal.span {algebraMap R Aq t}).asIdeal) →+ Aq
  mk_lift (y : Aq ⧸ (TwoSidedIdeal.span {algebraMap R Aq t}).asIdeal) :
    Ideal.Quotient.mk _ (lift y) = y
  commutator_mem_range (x y : Z) (c : Aq)
    (h : lift (toQuotient x) * lift (toQuotient y) - lift (toQuotient y) * lift (toQuotient x) =
      t • c) :
    Ideal.Quotient.mk (TwoSidedIdeal.span {algebraMap R Aq t}).asIdeal c ∈ Set.range toQuotient

namespace FlatDegeneration

variable {R : Type*} {Aq : Type*} [CommRing R] [Ring Aq] [Algebra R Aq] {Z : Type*}
  [CommRing Z] (F : FlatDegeneration R Aq Z)

open scoped Classical in
def derivation (x : Z) (y : Aq ⧸ (TwoSidedIdeal.span {algebraMap R Aq F.t}).asIdeal) :
    Aq ⧸ (TwoSidedIdeal.span {algebraMap R Aq F.t}).asIdeal :=
  let c := F.lift (F.toQuotient x) * F.lift y - F.lift y * F.lift (F.toQuotient x)
  Ideal.Quotient.mk _ (if h : ∃ d : Aq, F.t • d = c then h.choose else 0)

def bracket (x y : Z) : Z :=
  Function.invFun F.toQuotient (F.derivation x (F.toQuotient y))

end FlatDegeneration

/-- The data of a Poisson order from a flat deformation at a root of unity: a flat degeneration at
`q = 1` with the parameter `t = N (q ^ N - 1)`, and an `N`-th root of unity `ζ` in `R`.  The algebra
at the root of unity is the quotient of `Aq` by `q - ζ`.

In the source `R` is the ring of Laurent polynomials in `q` over `ℂ` and `Aq` is free and finitely
generated; here `R` is any commutative ring with a unit `q`, and of `Aq` only what
`FlatDegeneration` says is asked.  The commutative limit `Z` embeds into the quotient by `t`.  The
source takes for granted that it then embeds into the algebra at the root of unity as well; here
this is the last condition.

See more: standard; korinman-stated-skein-survey p.48 -/
structure FlatDegenerationAt (R : Type*) (Aq : Type*) [CommRing R] [Ring Aq] [Algebra R Aq]
    (Z : Type*) [CommRing Z] extends FlatDegeneration R Aq Z where
  q : R
  isUnit_q : IsUnit q
  N : ℕ
  one_le_N : 1 ≤ N
  t_eq : t = N • (q ^ N - 1)
  q₁_eq : q₁ = q - 1
  /-- The root of unity. -/
  ζ : R
  ζ_pow : ζ ^ N = 1
  /-- An element of the commutative limit is zero if its image is zero at `q = ζ`. -/
  eq_zero_of_mem_span (z : Z) (a : Aq) (h : Ideal.Quotient.mk _ a = toQuotient z)
    (ha : a ∈ (TwoSidedIdeal.span {algebraMap R Aq (q - ζ)}).asIdeal) : z = 0

namespace ComplementaryLemmas.FlatDegenerationAt

variable {R : Type*} {Aq : Type*} [CommRing R] [Ring Aq] [Algebra R Aq] {Z : Type*}
  [CommRing Z] (F : FlatDegenerationAt R Aq Z)

/-- The algebra at the root of unity: the quotient of `Aq` by `q - ζ`. -/
def AtRoot : Type _ :=
  Aq ⧸ (TwoSidedIdeal.span {algebraMap R Aq (F.q - F.ζ)}).asIdeal

instance : Ring (AtRoot F) :=
  Ideal.Quotient.ring _

theorem span_t_le : (TwoSidedIdeal.span {algebraMap R Aq F.t}).asIdeal ≤
    (TwoSidedIdeal.span {algebraMap R Aq (F.q - F.ζ)}).asIdeal := by
  refine TwoSidedIdeal.asIdeal.monotone (TwoSidedIdeal.span_le.mpr ?_)
  rintro _ rfl
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow F.q F.ζ F.N
  rw [F.t_eq, ← F.ζ_pow, hc, nsmul_eq_mul, mul_left_comm, map_mul]
  exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl)

/-- The map from the quotient by `t` to the algebra at the root of unity. -/
def toAtRoot : (Aq ⧸ (TwoSidedIdeal.span {algebraMap R Aq F.t}).asIdeal) →+* AtRoot F :=
  Ideal.Quotient.factor (span_t_le F)

theorem toAtRoot_surjective : Function.Surjective (toAtRoot F) := fun y => by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

/-- The derivation of the algebra at the root of unity that belongs to an element `x` of the
commutative limit: it is induced by the derivation of the quotient by `t`. -/
def derivationAtRoot (x : Z) (y : AtRoot F) : AtRoot F :=
  toAtRoot F (F.derivation x (Function.surjInv (toAtRoot_surjective F) y))

end ComplementaryLemmas.FlatDegenerationAt
