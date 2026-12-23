import Mathlib.Topology.Homotopy.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

namespace Canon.Skein

open Set Topology unitInterval

variable (M : Type*) [TopologicalSpace M] (bdry : Set M)

def IsAmbientIsotopyStage (f : C(M, M)) : Prop :=
  (∃ e : M ≃ₜ M, ⇑e = ⇑f) ∧ ∀ x ∈ bdry, f x = x

def AmbientIsotopic (S T : Set M) : Prop :=
  ∃ φ : C(M, M), ContinuousMap.HomotopicWith (ContinuousMap.id M) φ
    (IsAmbientIsotopyStage M bdry) ∧ φ '' S = T

def IsAmbientIsotopyStageRelBoundary {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (𝓜 : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (f : C(M, M)) : Prop :=
  IsAmbientIsotopyStage M (𝓜.boundary M) f

def AmbientIsotopicRelBoundary {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (𝓜 : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (S T : Set M) : Prop :=
  AmbientIsotopic M (𝓜.boundary M) S T

end Canon.Skein
