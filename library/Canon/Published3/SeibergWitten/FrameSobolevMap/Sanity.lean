import Canon.Published3.SeibergWitten.FrameSobolevMap
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# Tests for the maps of Sobolev spaces induced by linear maps of the values
-/

namespace Published3

open scoped Manifold ContDiff
open MeasureTheory Set Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Property.  The image of a function with its weak derivatives is, almost everywhere, the
function `L ∘ f` with the images under `L` of the derivatives. -/
theorem frameSobolevMap_ae_eq (he : IsLocalFrameOn I E ∞ e univ) (L : V →L[ℝ] W)
    (J : ↥(frameSobolevJets V he)) :
    ∀ᵐ x ∂frameVolume e, (frameSobolevMap he L J).1 x =
      (L (J.1 x).1, fun i => L ((J.1 x).2 i)) :=
  (L.prodMap (.piMap fun _ : ι => L)).coeFn_compLp J.1

/-- Property.  The identity of the values induces the identity. -/
theorem frameSobolevMap_id (he : IsLocalFrameOn I E ∞ e univ) :
    frameSobolevMap he (.id ℝ V) = .id ℝ _ := by
  ext1 J
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [frameSobolevMap_ae_eq he (.id ℝ V) J] with x hx
  exact hx

/-- Property.  A composite of linear maps of the values induces the composite. -/
theorem frameSobolevMap_comp (he : IsLocalFrameOn I E ∞ e univ) (L : V →L[ℝ] W) (N : W →L[ℝ] X) :
    frameSobolevMap he (N.comp L) = (frameSobolevMap he N).comp (frameSobolevMap he L) := by
  ext1 J
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [frameSobolevMap_ae_eq he (N.comp L) J, frameSobolevMap_ae_eq he L J,
    frameSobolevMap_ae_eq he N (frameSobolevMap he L J)] with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2]
  rfl

/-- Property.  On a Hausdorff, σ-compact manifold an element of `L²_1` with the function `L ∘ f`
is the image of the element with the function `f`. -/
theorem eq_frameSobolevMap [T2Space M] [SigmaCompactSpace M] {he : IsLocalFrameOn I E ∞ e univ}
    {L : V →L[ℝ] W} {J : ↥(frameSobolevJets V he)} {J' : ↥(frameSobolevJets W he)}
    (h : ∀ᵐ x ∂frameVolume e, (J'.1 x).1 = L (J.1 x).1) : J' = frameSobolevMap he L J := by
  have h' := frameSobolevMap_ae_eq he L J
  have h1 : (fun x => (J'.1 x).1) =ᵐ[frameVolume e] fun x => ((frameSobolevMap he L J).1 x).1 := by
    filter_upwards [h, h'] with x hx hx'
    rw [hx, hx']
  have h2 : ∀ᵐ x ∂frameVolume e, ∀ i, (J'.1 x).2 i = ((frameSobolevMap he L J).1 x).2 i :=
    ae_all_iff.2 fun i => (J'.2 i).ae_eq
      (((frameSobolevMap he L J).2 i).congr h1.symm (ae_eq_refl _))
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [h1, h2] with x hx1 hx2
  exact Prod.ext hx1 (funext hx2)

end General

open FlatTorus in
/-- Example.  On the flat torus the real part takes the character `γ` with frequency `n`, whose
derivatives are `2 π i (n i) γ`, to the function `Re γ` with the derivatives `-2 π (n i) Im γ`. -/
theorem frameSobolevMap_torusPhase {d : ℕ} (n : Fin d → ℤ) :
    ∃ J : ↥(frameSobolevJets ℂ (isLocalFrameOn_torusFrame (d := d))),
      (∀ᵐ q ∂frameVolume torusFrame, (J.1 q).1 = torusPhase n q) ∧
      ∀ᵐ q ∂frameVolume torusFrame,
        (frameSobolevMap isLocalFrameOn_torusFrame Complex.reCLM J).1 q =
          ((torusPhase n q).re, fun i => -(2 * Real.pi * n i * (torusPhase n q).im)) := by
  have hf : ContDiff ℝ 1 (torusPhase n ∘ proj) := (contDiff_torusPhase n).of_le (by simp)
  have hm : MemLp (fun q => (torusPhase n q, fun i => frameDeriv torusFrame i (torusPhase n) q)) 2
      (frameVolume (torusFrame (d := d))) := by
    rw [frameVolume_torusFrame_eq_haar]
    exact memLp_haar_of_continuous ((isQuotientMap_proj.continuous_iff.2 hf.continuous).prodMk
      (continuous_pi fun i => continuous_frameDeriv_torusFrame hf i)) 2
  have h := hm.coeFn_toLp
  let J : ↥(frameSobolevJets ℂ (isLocalFrameOn_torusFrame (d := d))) :=
    ⟨hm.toLp _, fun i => (isWeakFrameDeriv_torusFrame hf i).congr
      (h.mono fun q hq => (congrArg Prod.fst hq).symm)
      (h.mono fun q hq => (congrArg (fun y => y.2 i) hq).symm)⟩
  refine ⟨J, h.mono fun q hq => congrArg Prod.fst hq, ?_⟩
  filter_upwards [h, frameSobolevMap_ae_eq isLocalFrameOn_torusFrame Complex.reCLM J] with q h1 h2
  rw [h2, show J.1 q = _ from h1]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [frameDeriv_torusPhase]
  simp

end Published3
