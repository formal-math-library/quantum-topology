import Canon.Skein.Algebra.Stacking
import Canon.Skein.Torus.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

noncomputable section

open Set
open scoped Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "D²" => Metric.closedBall (0 : ℂ) 1

def torusMulticurve (p q : ℤ) : FramedLink ((Circle × Circle) × 𝕀) :=
  (torusAnnuli (p / Int.gcd p q) (q / Int.gcd p q)).blackboard.cable fun _ => Int.gcd p q

def torusComplexity (p q : ℤ) : ℕ := p.natAbs ^ 2 + q.natAbs ^ 2

def fairlieOdesskiiRelations (R : Type*) [CommRing R] (A : Rˣ) : Set (FreeAlgebra R (Fin 3)) :=
  range fun i => deformedCommutator A (FreeAlgebra.ι R i) (FreeAlgebra.ι R (i + 1)) -
    FreeAlgebra.ι R (i + 2)

abbrev FairlieOdesskiiAlgebra (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  PresentedAlgebra R (Fin 3) (fairlieOdesskiiRelations R A)

def FairlieOdesskiiAlgebra.gen (R : Type*) [CommRing R] (A : Rˣ) (i : Fin 3) :
    FairlieOdesskiiAlgebra R A :=
  PresentedAlgebra.mk R (Fin 3) _ (FreeAlgebra.ι R i)

namespace FourHoledSphere

variable {B : Type*} [Ring B]

def boundaryP (a : Fin 4 → B) : Fin 3 → B :=
  ![a 0 * a 1 + a 2 * a 3, a 1 * a 2 + a 0 * a 3, a 0 * a 2 + a 1 * a 3]

def boundaryQ (a : Fin 4 → B) : B :=
  a 0 * a 1 * a 2 * a 3 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2

def IsBoundaryKnot (v : Fin 4 ↪ ClosedSurface 0) (i : Fin 4)
    (K : FramedLink (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀)) : Prop :=
  (Fintype.card K.ι = 1 ∧ SurfaceFramedLink.IsVertical K ∧
      (Function.uncurry (SurfaceFramedLink.core K)).Injective) ∧ ∀ k, ∃ e : D² → ClosedSurface 0, Topology.IsEmbedding e ∧
    e '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' range (SurfaceFramedLink.core K k) ∧
    ∀ j, v j ∈ range e ↔ j = i

def boundarySolution {R : Type*} [CommRing R] (A : Rˣ) : Fin 4 → R :=
  ![(A : R) + ↑A⁻¹, (A : R) + ↑A⁻¹, (A : R) + ↑A⁻¹, -((A : R) + ↑A⁻¹)]

end FourHoledSphere

namespace Kauffman

def fourHoledSphereIdeal (v : Fin 4 ↪ ClosedSurface 0)
    {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {𝓝 : ModelWithCorners ℝ E₂ H₂}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H₂ F] [IsManifold 𝓝 ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E₂ = 2)]
    (φ : F ≃ₜ FiniteTypeSurface 0 (Finset.univ.map v))
    (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (R : Type*) [CommRing R]
    (A : Rˣ) : TwoSidedIdeal (SkeinAlgebra F o R A) :=
  TwoSidedIdeal.span {x | ∃ (i : Fin 4) (K : FramedLink (F × 𝕀)),
    FourHoledSphere.IsBoundaryKnot v i (SurfaceFramedLink.transport φ K) ∧
    x = SkeinAlgebra.of F o R A K - algebraMap R _ (FourHoledSphere.boundarySolution A i)}

end Kauffman
