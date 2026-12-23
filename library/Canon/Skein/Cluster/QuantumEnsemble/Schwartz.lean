import Canon.Skein.Cluster.QuantumEnsemble.Heisenberg
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.LocallyConvex.WithSeminorms


noncomputable section

open MeasureTheory
open scoped InnerProductSpace LinearPMap

namespace Submodule

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Type} [Semiring A] [Algebra ℂ A] (W : Submodule ℂ H) (ρ : A →ₐ[ℂ] Module.End ℂ W)

def schwartzOperator (a : A) : H →ₗ.[ℂ] H := ⟨W, W.subtype ∘ₗ ρ a⟩

def schwartzDomain : Submodule ℂ H := ⨅ a, (W.schwartzOperator ρ a).adjointDomain

def schwartzAdjoint (a : A) : W.schwartzDomain ρ →ₗ[ℂ] H :=
  (W.schwartzOperator ρ a)†.toFun ∘ₗ
    Submodule.inclusion (p' := (W.schwartzOperator ρ a)†.domain) (iInf_le _ a)

def SchwartzSpace : Type := W.schwartzDomain ρ

instance : AddCommGroup (W.SchwartzSpace ρ) := inferInstanceAs (AddCommGroup (W.schwartzDomain ρ))

instance : Module ℂ (W.SchwartzSpace ρ) := inferInstanceAs (Module ℂ (W.schwartzDomain ρ))

def schwartzSeminorm : SeminormFamily ℂ (W.SchwartzSpace ρ) A := fun a =>
  (normSeminorm ℂ H).comp (W.schwartzAdjoint ρ a)

instance : TopologicalSpace (W.SchwartzSpace ρ) := (W.schwartzSeminorm ρ).moduleFilterBasis.topology

abbrev DistributionSpace : Type := StrongDual ℂ (W.SchwartzSpace ρ)

end Submodule

structure CovariantStarRepresentation (A : Type) [Semiring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (G : Type) [Group G] (act : G →* (A ≃⋆ₐ[ℂ] A)) where
  V : Type
  [normedAddCommGroup : NormedAddCommGroup V]
  [innerProductSpace : InnerProductSpace ℂ V]
  [completeSpace : CompleteSpace V]
  S : Submodule ℂ V
  dense : Dense (S : Set V)
  rep : A →ₐ[ℂ] Module.End ℂ S
  rep_star : ∀ a (v w : S), ⟪(rep a v : V), w⟫_ℂ = ⟪(v : V), rep (star a) w⟫_ℂ
  schwartzDomain_eq : S.schwartzDomain rep = S
  unitary : G → unitary (V →L[ℂ] V)
  unitary_one : unitary 1 = 1
  multiplier : G → G → Circle
  unitary_mul : ∀ g h, (unitary (g * h) : V →L[ℂ] V) =
    (multiplier g h : ℂ) • ((unitary g : V →L[ℂ] V) * unitary h)
  unitary_mem : ∀ g, ∀ v ∈ S, (unitary g : V →L[ℂ] V) v ∈ S
  intertwine : ∀ g a (v : S),
    (unitary g : V →L[ℂ] V) (rep a v) = rep (act g a) ⟨_, unitary_mem g v v.2⟩

attribute [instance] CovariantStarRepresentation.normedAddCommGroup
  CovariantStarRepresentation.innerProductSpace CovariantStarRepresentation.completeSpace

namespace CovariantStarRepresentation

variable {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {G : Type} [Group G]
  {act : G →* (A ≃⋆ₐ[ℂ] A)}

abbrev schwartzSpace (π : CovariantStarRepresentation A G act) : Type := π.S.SchwartzSpace π.rep

abbrev generalizedFunctions (π : CovariantStarRepresentation A G act) : Type :=
  π.S.DistributionSpace π.rep

end CovariantStarRepresentation

namespace ClusterAlgebra

def gaussianTestFunctions (I : Type) [Fintype I] : Submodule ℂ (logFeedL2 I) :=
  Submodule.span ℂ {g | ∃ α : ℝ, 0 < α ∧ ∃ (b : I → ℂ) (P : MvPolynomial I ℂ),
    (g : (I → ℝ) → ℂ) =ᵐ[volume] fun a => MvPolynomial.eval (fun k => (a k : ℂ)) P *
      Complex.exp (-((α : ℂ) * ∑ k, ((a k : ℂ) ^ 2 / 2 + b k * a k)))}

variable {I : Type} [Fintype I] [DecidableEq I]


end ClusterAlgebra
