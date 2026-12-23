/-
Continuously differentiable functions in the Sobolev space of order one.
-/
import Canon.Lemmas.Links3.Manifold.FirstJet
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The Sobolev element of a continuously differentiable function

On a closed manifold `M` with a frame `e` of vector fields, the derivatives along `e` of a function
of class `C¹` are weak derivatives, so that the function lies in the Sobolev space `L²_1`.

* `Published3.toSobolevJets V he`: the map from `C¹(M, V)` to `L²_1(M, V)`.
-/

open scoped Manifold ContDiff
open MeasureTheory Set Manifold

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The inclusion of the functions of class `C¹` on a closed manifold `M`, with values in `V`, in
the **Sobolev space `L²_1(M, V)`**, as a linear map. An element of the Sobolev space is recorded
together with its weak derivatives along the frame `e` of `M`; for a function `f` of class `C¹` they
are its derivatives `e i f`.

See more: bohn-intro-sw-3-manifolds p.117
Convention: functions with values in `V` in place of sections of a bundle, on a manifold with a global frame `e` orthonormal for the metric; the source includes the smooth functions, this map all those of class `C¹`. -/
def toSobolevJets (he : IsLocalFrameOn I E ∞ e univ) :
    C^1⟮I, M; 𝓘(ℝ, V), V⟯ →ₗ[ℝ] ↥(frameSobolevJets V he) where
  toFun f := ⟨(memLp_firstJet he f.contMDiff).toLp fun x => (f x, fun i => frameDeriv e i f x),
    toLp_firstJet_mem he f.contMDiff⟩
  map_add' f g := Subtype.ext (toLp_firstJet_add he f.contMDiff g.contMDiff)
  map_smul' c f := Subtype.ext (toLp_firstJet_smul he f.contMDiff c (c • f).contMDiff)

end Published3
