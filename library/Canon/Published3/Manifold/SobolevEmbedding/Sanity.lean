/-
Tests for the embedding of `L²_1` in `L^p` on a closed manifold.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.Published3.Manifold.SobolevEmbedding

/-!
# Tests for `Published3.Manifold.frameSobolevToLp`

The embedding keeps the function and forgets its weak derivatives.  It is injective, because the
function determines its weak derivatives, and every smooth function on the manifold is in its image.
On a three-manifold the exponents are those up to `6`, on a surface all finite ones.  On the flat
torus, of volume one, the embedding keeps the norm of a constant function.
-/

namespace Published3.Manifold.SobolevEmbeddingTest

open MeasureTheory Set Module
open _root_.Manifold
open scoped Manifold ContDiff ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (he : IsLocalFrameOn I E ∞ e univ) {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤)
  (hn : -(finrank ℝ E / p.toReal) ≤ 1 - finrank ℝ E / 2)

/-- The image of an element of `L²_1` is the class of its function. -/
theorem coeFn_frameSobolevToLp (J : ↥(frameSobolevJets V he)) :
    frameSobolevToLp he hp hn J =ᵐ[frameVolume e] fun x => (J.1 x).1 :=
  (SobolevEmbedding.exists_eLpNorm_fst_le_of_dim he hp1.out hp (by linarith)).elim
    fun _ h => (h J).1.coeFn_toLp

/-- **The embedding is injective**: a function of class `L²_1` determines its weak derivatives. -/
theorem frameSobolevToLp_injective :
    Function.Injective (frameSobolevToLp (V := V) he hp hn) := by
  refine (injective_iff_map_eq_zero _).2 fun J hJ => Subtype.ext (Lp.ext ?_)
  have h0 : (fun x => (J.1 x).1) =ᵐ[frameVolume e] fun _ => 0 := by
    filter_upwards [coeFn_frameSobolevToLp he hp hn J, Lp.coeFn_zero V p (frameVolume e)]
      with x h1 h2
    rw [← h1, hJ, h2]
    rfl
  have h1 i : (fun x => (J.1 x).2 i) =ᵐ[frameVolume e] fun _ => 0 :=
    ((J.2 i).congr h0 (ae_eq_refl _)).ae_eq (isWeakFrameDeriv_zero he i)
  filter_upwards [h0, ae_all_iff.2 h1, Lp.coeFn_zero (V × (ι → V)) 2 (frameVolume e)]
    with x h0 h1 h2
  exact (Prod.ext h0 (funext h1)).trans h2.symm

/-- Every smooth function is the image of the element of `L²_1` formed by the function and its
derivatives along the frame. -/
theorem exists_frameSobolevToLp_eq {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    ∃ J : ↥(frameSobolevJets V he),
      (∀ᵐ x ∂frameVolume e, J.1 x = (f x, fun i => frameDeriv e i f x)) ∧
        frameSobolevToLp he hp hn J =ᵐ[frameVolume e] f := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc : Continuous fun x => ((f x, fun i => frameDeriv e i f x) : V × (ι → V)) :=
    hf.continuous.prodMk (continuous_pi fun i =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf).continuous)
  have hJ := sobolevJetOf_ae he _
    (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun i => isWeakFrameDeriv_frameDeriv he i (hf.of_le (by simp))
  exact ⟨_, hJ, (coeFn_frameSobolevToLp he hp hn _).trans
    (hJ.mono fun x hx => congrArg Prod.fst hx)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hp1 hp in
/-- On a three-manifold the exponents are those with `p ≤ 6`. -/
theorem weight_le_iff_of_finrank_eq_three (hE : finrank ℝ E = 3) :
    -(finrank ℝ E / p.toReal) ≤ 1 - finrank ℝ E / 2 ↔ p ≤ 6 := by
  have h0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp1.out).ne' hp
  rw [hE, ← ENNReal.toReal_le_toReal hp (by simp), ENNReal.toReal_ofNat]
  push_cast
  rw [neg_le, le_div_iff₀ h0]
  constructor <;> intro h <;> linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] hp1 in
/-- On a surface every finite exponent occurs. -/
theorem weight_le_of_finrank_eq_two (hE : finrank ℝ E = 2) :
    -(finrank ℝ E / p.toReal) ≤ 1 - finrank ℝ E / 2 := by
  rw [hE]
  have : 0 ≤ ((2 : ℕ) : ℝ) / p.toReal := by positivity
  push_cast at this ⊢
  linarith

open FlatTorus in
/-- On the flat torus of dimension `d`, whose volume is one, the norm of a constant function `c` in
`L^p` is `|c|`. -/
theorem norm_frameSobolevToLp_const {d : ℕ} {p : ℝ≥0∞} [h1 : Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hn : -(finrank ℝ (EuclideanSpace ℝ (Fin d)) / p.toReal) ≤
      1 - finrank ℝ (EuclideanSpace ℝ (Fin d)) / 2) (c : ℝ)
    {J : ↥(frameSobolevJets ℝ (isLocalFrameOn_torusFrame (d := d)))}
    (hJ : ∀ᵐ x ∂frameVolume (torusFrame (d := d)), J.1 x = (c, 0)) :
    ‖frameSobolevToLp isLocalFrameOn_torusFrame hp hn J‖ = |c| := by
  have h : frameSobolevToLp isLocalFrameOn_torusFrame hp hn J
      =ᵐ[frameVolume (torusFrame (d := d))] fun _ => c :=
    (coeFn_frameSobolevToLp ..).trans (hJ.mono fun x hx => congrArg Prod.fst hx)
  have hμ : frameVolume (torusFrame (d := d)) univ = 1 := by
    rw [frameVolume_torusFrame_eq_haar]
    exact measure_univ
  rw [Lp.norm_def, eLpNorm_congr_ae h, eLpNorm_const' c (one_pos.trans_le h1.out).ne' hp, hμ]
  simp

end Published3.Manifold.SobolevEmbeddingTest
