import Canon.Manifold.SobolevJets
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Maps of Sobolev spaces induced by linear maps of the values

## Main definitions

* `Published3.frameSobolevMap he L`: the map `f ↦ L ∘ f` from the functions of class `L²_1` with
  values in `V` to those with values in `W`, for a continuous linear map `L : V → W`.
-/

open scoped Manifold ContDiff
open MeasureTheory Set Manifold

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- A continuous linear map of the values commutes with weak derivatives. -/
theorem isWeakFrameDeriv_clm {he : IsLocalFrameOn I E ∞ e univ} {i : ι} {f g : M → V}
    (h : IsWeakFrameDeriv he i f g) (L : V →L[ℝ] W) :
    IsWeakFrameDeriv he i (fun x => L (f x)) (fun x => L (g x)) := by
  intro w hw hc
  obtain ⟨h1, h2, h3⟩ := h w hw hc
  simp only [← map_smul]
  refine ⟨L.integrable_comp h1, L.integrable_comp h2, ?_⟩
  rw [L.integral_comp_comm h1, L.integral_comp_comm h2, h3, map_neg]

/-- The **map of Sobolev spaces induced by a linear map of the values**: for a continuous linear
map `L : V → W`, the continuous linear map `f ↦ L ∘ f` from the space `L²_1` of functions with
values in `V` to the space `L²_1` of functions with values in `W`.  The weak derivatives of
`L ∘ f` along the frame are the images under `L` of those of `f`.

See more: standard notion (Arendt and Kreuter, Mapping theorems for Sobolev spaces of vector-valued functions,
arXiv:1611.06161, Theorem 4.2; Hunter, Notes on Partial Differential Equations, Definition 6.37)
Convention: an element of `L²_1` is a function together with its weak derivatives along a frame of the manifold. -/
def frameSobolevMap (he : IsLocalFrameOn I E ∞ e univ) (L : V →L[ℝ] W) :
    ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets W he) :=
  (((L.prodMap (.piMap fun _ : ι => L)).compLpL 2 (frameVolume e)).comp
    (frameSobolevJets V he).subtypeL).codRestrict _ fun J i => by
      have h := (L.prodMap (.piMap fun _ : ι => L)).coeFn_compLp J.1
      refine (isWeakFrameDeriv_clm (J.2 i) L).congr ?_ ?_
      · exact h.mono fun x hx => (congrArg Prod.fst hx).symm
      · exact h.mono fun x hx => (congrArg (fun y => y.2 i) hx).symm

end Published3
