import Canon.Published3.SeibergWitten.FrameSobolevMap
import Canon.SeibergWitten.Monopole

/-!
# Reducible configurations of Seiberg-Witten theory

## Main definitions

* `Published3.reducibleConfiguration he`: the configuration `(0, A₀ + i a)` with the zero spinor,
  as a function of the one-form `a` of class `L²_1`.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The **reducible configuration** `(0, A₀ + i a)` of Seiberg-Witten theory on a three-manifold:
the zero spinor and the gauge field of a real one-form `a` of class `L²_1`.  It is a continuous
linear function of `a`.

See more: bohn-intro-sw-3-manifolds p.18 ; bohn-intro-sw-3-manifolds p.27
Convention: the one-form is given by its three components in the frame `e`; `A₀` is the base connection of the frame, as in `SeibergWitten.Configuration`. -/
def reducibleConfiguration (he : IsLocalFrameOn I E ∞ e univ) :
    ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] SeibergWitten.Configuration he :=
  frameSobolevMap he (.inr ℝ (Quaternion ℝ) (Fin 3 → ℝ))

end Published3
