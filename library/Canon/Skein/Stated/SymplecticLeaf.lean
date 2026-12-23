import Canon.Skein.Stated.PoissonLie
import Canon.Skein.Stated.SemiWeight
import Mathlib.RingTheory.SimpleModule.Basic

noncomputable section

open Set
open scoped MatrixGroups

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

abbrev ArcMarkedSurface.Corner (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1)) (F × Icc (-1 : ℝ) 1)) :
    Type _ :=
  {ba : S.Edge × S.Edge // ∃ α : S.Tangle, α.IsCornerArc o ba.1 ba.2}

namespace Kauffman

open ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1)) (F × Icc (-1 : ℝ) 1))

def casimirPart (π : casimirSubalgebra S o →ₐ[ℂ] ℂ) : Set (StatedSkeinAlgebra S o ℂ 1 →ₗ[ℂ] ℂ) :=
  {χ ∈ relativeCharacterVariety S o | ∀ c : casimirSubalgebra S o, χ c = π c}

end Kauffman

namespace Matrix.SpecialLinearGroup

variable (k : Type*) [Field k]

def twistedHeisenbergDoublePart (i j : Fin 2) : Set (SL(2, k) × SL(2, k)) :=
  {g | g.2⁻¹ * g.1 ∈ ![bruhatBigCell k, bruhatSmallCell k] i ∧
    g.2 * g.1⁻¹ ∈ ![bruhatBigCell k, bruhatSmallCell k] j}

end Matrix.SpecialLinearGroup

namespace Skein

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R] {V : Type*}
  [AddCommGroup V] [Module k V]

def IsCentralRepresentation (r : R →ₐ[k] Module.End k V) : Prop :=
  ∀ z ∈ Subring.center R, ∃ c : k, r z = algebraMap k (Module.End k V) c

def IsShadow (r : R →ₐ[k] Module.End k V) (χ : Subring.center R →+* k) : Prop :=
  Nontrivial V ∧ ∀ z : Subring.center R, r z = algebraMap k (Module.End k V) (χ z)

def IsWeightRepresentation (r : R →ₐ[k] Module.End k V) : Prop :=
  letI : Module (Subring.center R) V :=
    Module.compHom V ((r : R →+* Module.End k V).comp (Subring.center R).subtype)
  IsSemisimpleModule (Subring.center R) V

def IsSemiWeightRepresentation (Z₀ : Subring (Subring.center R))
    (r : R →ₐ[k] Module.End k V) : Prop :=
  letI : Module Z₀ V := Module.compHom V
    ((r : R →+* Module.End k V).comp ((Subring.center R).subtype.comp Z₀.subtype))
  IsSemisimpleModule Z₀ V

abbrev classicalShadow (Z₀ : Subring (Subring.center R)) (r : R →ₐ[k] Module.End k V) :
    Ideal Z₀ :=
  middleShadow Z₀ r

end Skein
