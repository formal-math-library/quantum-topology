import Canon.Skein.Representation.ClassicalShadow
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Instances.AddCircle.Real


noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Skein

def squareTorusMk (x y : ℝ) : UnitAddCircle × UnitAddCircle := ((x : ℝ), (y : ℝ))

abbrev PuncturedSquareTorus : Type :=
  {p : UnitAddCircle × UnitAddCircle // p ≠ squareTorusMk 0 0}

namespace PuncturedSquareTorus
def curveX1 : Set PuncturedSquareTorus := Subtype.val ⁻¹' (squareTorusMk (1 / 2) '' Icc 0 1)

def curveX2 : Set PuncturedSquareTorus :=
  Subtype.val ⁻¹' ((fun x => squareTorusMk x (1 / 2)) '' Icc 0 1)

def curveX3 : Set PuncturedSquareTorus :=
  Subtype.val ⁻¹' ((fun t => squareTorusMk (t + 1 / 2) t) '' Icc 0 (1 / 2) ∪
    (fun t => squareTorusMk t (t + 1 / 2)) '' Icc 0 (1 / 2))

def punctureLoop : Set PuncturedSquareTorus :=
  Subtype.val ⁻¹' range fun θ : ℝ => squareTorusMk (Real.cos θ / 4) (Real.sin θ / 4)
end PuncturedSquareTorus

def IsNegCurveTrace {F : Type*} [TopologicalSpace F] [PathConnectedSpace F]
    (r : sl2CharacterVarietyOfSpace F) (C : Set F) (t : ℂ) : Prop :=
  ∃ ℓ : C(Circle, F), IsEmbedding ℓ ∧ range ℓ = C ∧ HasLoopTrace r ℓ (-t)

def pillowcaseRel (p q : Icc (0 : ℝ) 2 × Icc (0 : ℝ) 1) : Prop :=
  ((p.1 : ℝ) = 0 ∧ (q.1 : ℝ) = 2 ∧ (p.2 : ℝ) = q.2) ∨
    ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0 ∧ (q.1 : ℝ) = 2 - p.1) ∨
    ((p.2 : ℝ) = 1 ∧ (q.2 : ℝ) = 1 ∧ (q.1 : ℝ) = 2 - p.1)

abbrev Pillowcase : Type := Quot pillowcaseRel

def Pillowcase.punctures : Set Pillowcase :=
  Quot.mk _ '' {p | ∃ m n : ℤ, (p.1 : ℝ) = m ∧ (p.2 : ℝ) = n}

abbrev FourPuncturedPillowcase : Type := {x : Pillowcase // x ∉ Pillowcase.punctures}

namespace FourPuncturedPillowcase
def curveX1 : Set FourPuncturedPillowcase :=
  Subtype.val ⁻¹' (Quot.mk _ '' {p | (p.1 : ℝ) = 1 / 2 ∨ (p.1 : ℝ) = 3 / 2})

def curveX2 : Set FourPuncturedPillowcase :=
  Subtype.val ⁻¹' (Quot.mk _ '' {p | ∃ t ∈ Icc (0 : ℝ) 1,
    ((p.1 : ℝ), (p.2 : ℝ)) = (t / 2, t / 2 + 1 / 2) ∨ ((p.1 : ℝ), (p.2 : ℝ)) = (t + 1 / 2, t) ∨
      ((p.1 : ℝ), (p.2 : ℝ)) = (t / 2 + 3 / 2, t / 2)})

def curveX3 : Set FourPuncturedPillowcase :=
  Subtype.val ⁻¹' (Quot.mk _ '' {p | (p.2 : ℝ) = 1 / 2})

def punctureLoop (i : Fin 4) : Set FourPuncturedPillowcase :=
  Subtype.val ⁻¹' (Quot.mk _ '' {p | ∃ c ∈ ({0, 2} : Set ℝ),
    ((p.1 : ℝ) - ![0, 0, 1, 1] i - c) ^ 2 + ((p.2 : ℝ) - ![0, 1, 1, 0] i) ^ 2 = 1 / 16})
end FourPuncturedPillowcase

def punctureQ (p : Fin 4 → ℂ) : Fin 3 → ℂ :=
  ![p 0 * p 1 + p 2 * p 3, p 0 * p 2 + p 1 * p 3, p 0 * p 3 + p 1 * p 2]

def punctureDelta (p : Fin 4 → ℂ) : ℂ :=
  p 0 * p 1 * p 2 * p 3 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

end Skein

namespace Kauffman

open Skein
variable {F : Type*} [TopologicalSpace F] {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {IF : ModelWithCorners ℝ E₂ H₂}

def curveSkeins [ChartedSpace H₂ F] [IsManifold IF ∞ F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E₂ = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1)) (R : Type*) [CommRing R]
    (A : Rˣ) (C : Set F) : Set (SkeinAlgebra F o R A) :=
  {x | ∃ (K : FramedLink (F × Ioo (-1 : ℝ) 1)) (k : K.ι), (∀ j, j = k) ∧
    SurfaceFramedLink.IsVertical K ∧ (Function.uncurry (SurfaceFramedLink.core K)).Injective ∧
    range (SurfaceFramedLink.core K k) = C ∧ SkeinAlgebra.of F o R A K = x}

namespace PuncturedSquareTorus
open Skein.PuncturedSquareTorus
variable [ChartedSpace H₂ PuncturedSquareTorus] [IsManifold IF ∞ PuncturedSquareTorus]
  [Fact (Module.finrank ℝ E₂ = 2)]
  {o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (PuncturedSquareTorus × Ioo (-1 : ℝ) 1)} {A : ℂˣ}
  (ρ : SkeinAlgebra PuncturedSquareTorus o ℂ A →ₐ[ℂ] Module.End ℂ E)

def eigenvalue (A x₃ : ℂˣ) (k : ℤ) : ℂ :=
  x₃ * (A : ℂ) ^ (2 * k) + (x₃ : ℂ)⁻¹ * (A : ℂ) ^ (-(2 * k))

def eigenspace (X₃ : curveSkeins o ℂ A curveX3) (x₃ : ℂˣ) (k : ℤ) : Submodule ℂ E :=
  (ρ X₃).eigenspace (eigenvalue A x₃ k)

def upOperator (X₁ : curveSkeins o ℂ A curveX1) (X₂ : curveSkeins o ℂ A curveX2) (x₃ : ℂˣ)
    (k : ℤ) : Module.End ℂ E :=
  (A : ℂ) • ρ X₁ - ((x₃ : ℂ) * (A : ℂ) ^ (2 * k)) • ρ X₂

def downOperator (X₁ : curveSkeins o ℂ A curveX1) (X₂ : curveSkeins o ℂ A curveX2) (x₃ : ℂˣ)
    (k : ℤ) : Module.End ℂ E :=
  (A : ℂ) • ρ X₁ - ((x₃ : ℂ)⁻¹ * (A : ℂ) ^ (-(2 * k))) • ρ X₂
end PuncturedSquareTorus

namespace FourPuncturedPillowcase
open Skein.FourPuncturedPillowcase
variable [ChartedSpace H₂ FourPuncturedPillowcase] [IsManifold IF ∞ FourPuncturedPillowcase]
  [SecondCountableTopology FourPuncturedPillowcase] [Fact (Module.finrank ℝ E₂ = 2)]
  {o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (FourPuncturedPillowcase × Ioo (-1 : ℝ) 1)}
  {A : ℂˣ} (ρ : SkeinAlgebra FourPuncturedPillowcase o ℂ A →ₐ[ℂ] Module.End ℂ E)

def eigenvalue (A x₃ : ℂˣ) (k : ℤ) : ℂ :=
  x₃ * (A : ℂ) ^ (4 * k) + (x₃ : ℂ)⁻¹ * (A : ℂ) ^ (-(4 * k))

def eigenspace (X₃ : curveSkeins o ℂ A curveX3) (x₃ : ℂˣ) (k : ℤ) : Submodule ℂ E :=
  (ρ X₃).eigenspace (eigenvalue A x₃ k)

def betaPlus (A x₃ : ℂˣ) (p : Fin 4 → ℂ) (k : ℤ) : ℂ :=
  (punctureQ p 1 + x₃ * (A : ℂ) ^ (4 * k + 2) * punctureQ p 0) /
    (x₃ * (A : ℂ) ^ (4 * k + 2) - (x₃ : ℂ)⁻¹ * (A : ℂ) ^ (-4 * k - 2))

def betaMinus (A x₃ : ℂˣ) (p : Fin 4 → ℂ) (k : ℤ) : ℂ :=
  (-punctureQ p 1 - (x₃ : ℂ)⁻¹ * (A : ℂ) ^ (-4 * k + 2) * punctureQ p 0) /
    (x₃ * (A : ℂ) ^ (4 * k - 2) - (x₃ : ℂ)⁻¹ * (A : ℂ) ^ (-4 * k + 2))

def upOperator (X₁ : curveSkeins o ℂ A curveX1) (X₂ : curveSkeins o ℂ A curveX2) (x₃ : ℂˣ)
    (p : Fin 4 → ℂ) (k : ℤ) : Module.End ℂ E :=
  (A : ℂ) ^ 2 • ρ X₁ - ((x₃ : ℂ) * (A : ℂ) ^ (4 * k)) • ρ X₂ +
    algebraMap ℂ _ (betaPlus A x₃ p k)

def downOperator (X₁ : curveSkeins o ℂ A curveX1) (X₂ : curveSkeins o ℂ A curveX2) (x₃ : ℂˣ)
    (p : Fin 4 → ℂ) (k : ℤ) : Module.End ℂ E :=
  (A : ℂ) ^ 2 • ρ X₁ - ((x₃ : ℂ)⁻¹ * (A : ℂ) ^ (-(4 * k))) • ρ X₂ +
    algebraMap ℂ _ (betaMinus A x₃ p k)
end FourPuncturedPillowcase

end Kauffman
