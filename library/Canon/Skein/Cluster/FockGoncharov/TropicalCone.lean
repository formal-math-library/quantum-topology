import Canon.Skein.Cluster.FockGoncharov.Scheme
import Canon.Skein.Cluster.FockGoncharov.Tropical
import Canon.Skein.Cluster.FockGoncharov.FiniteType
import Mathlib.Topology.MetricSpace.Pseudo.Defs


noncomputable section

open CategoryTheory

universe u v w

def AddMonoidAlgebra.tropicalization {I A : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] (F : AddMonoidAlgebra ℕ (I →₀ ℤ)) (x : I → A) : WithBot A :=
  F.coeff.support.sup fun v => ((v.sum fun i n => n • x i : A) : WithBot A)

namespace AlgebraicGeometry.PositiveSpace

variable (X : PositiveSpace.{u})

def divisibleTropicalPoints (α₀ : X.G) (N : ℕ+) : Set (X.points α₀ (MaxPlusTropical ℤ)) :=
  {l | ∀ (α : X.G) (f : α ⟶ α₀) (v : (X.ψ.obj α).Λ), ((N : ℕ) : ℤ) ∣ MaxPlusTropical.untrop
    ((X.ofChart (Groupoid.inv f) l : (X.ψ.obj α).Point (MaxPlusTropical ℤ)).toFun
      ((X.ψ.obj α).character v))}

def Hom.mapPoints {A : PositiveSpace.{u}} {X : PositiveSpace.{v}} (p : A.Hom X) (α₀ : A.G)
    (P : Type w) [ClusterAlgebra.CoefficientSemifield P] :
    A.points α₀ P → X.points (p.μ.obj α₀) P :=
  fun l => (PositiveTorus.pointsFunctor P).map (p.m.app α₀) l

def Hom.divisibleSemigroup {A : PositiveSpace.{u}} {X : PositiveSpace.{v}} (p : A.Hom X)
    (α₀ : A.G) (N : ℕ+) : AddSubmonoid (A.points α₀ (MaxPlusTropical ℤ) →₀ ℕ) :=
  AddSubmonoid.closure ((fun a => Finsupp.single a 1) ''
    (p.mapPoints α₀ (MaxPlusTropical ℤ) ⁻¹' X.divisibleTropicalPoints (p.μ.obj α₀) N))

end AlgebraicGeometry.PositiveSpace

namespace ClusterAlgebra.Feed

variable {I : Type} [Fintype I] [DecidableEq I]

def tropicalTwoForm (i : Feed I) : LinearMap.BilinForm ℝ (I → ℝ) :=
  ∑ a, ∑ b, (i.twoFormCoeff a b : ℝ) •
    ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj a : (I → ℝ) →ₗ[ℝ] ℝ) (LinearMap.proj b) -
      (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj b : (I → ℝ) →ₗ[ℝ] ℝ) (LinearMap.proj a))

variable (R : Type*) [Ring R] [LinearOrder R]

def ClusterTransformation.positiveCone {i j : Feed I} (c : i.ClusterTransformation j) :
    Set (I → R) :=
  {x | ∀ a, 0 ≤ c.tropicalXPullback x a}

def tropicalPositivePart (i : Feed I) : Set (I → R) :=
  ⋃ (j : Feed I) (c : i.ClusterTransformation j), c.positiveCone R

def IsDefiniteType (i : Feed I) : Prop := i.tropicalPositivePart ℝ = Set.univ

def IsSemiDefiniteType (i : Feed I) : Prop :=
  Dense (i.tropicalPositivePart ℝ) ∧ i.tropicalPositivePart ℝ ≠ Set.univ

def IsIndefiniteType (i : Feed I) : Prop := ¬ Dense (i.tropicalPositivePart ℝ)

def canonicalConeDecomposition (i : Feed I) : Set (Set (I → ℝ)) :=
  {C | ∃ (j : Feed I) (c : i.ClusterTransformation j), C = c.positiveCone ℝ}

end ClusterAlgebra.Feed

def ClusterAlgebra.tropicalLimitPairing {I A : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] (Φ : (I → ℤ) → AddMonoidAlgebra ℕ (I →₀ ℤ)) (l : I → ℤ)
    (m : I → A) : WithBot A :=
  (Φ l).tropicalization m
