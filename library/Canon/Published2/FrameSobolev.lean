import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.WeakFrameLeibniz
import Canon.Manifold.SobolevJets
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Sobolev spaces on a manifold with a frame

On a smooth manifold without boundary with a global frame `e` of vector fields, the Sobolev space
`L²₁` is the space `Manifold.frameSobolevJets V he` of the square integrable functions given
together with square integrable weak derivatives along the frame.

## Main definitions

* `Published2.FrameSobolev.ofSmooth`: a smooth function with compact support as an element of `L²₁`.
* `Published2.FrameSobolev.mulLeft`: multiplication by a smooth function that is bounded with
  bounded derivatives, as a bounded operator on `L²₁`.
* `Published2.FrameSobolev.MemLoc`: the functions that are locally of class `L²ₖ`.
-/

open MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

namespace Published2.FrameSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  {e : ι → (x : M) → TangentSpace I x} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The function `a • f` and its derivatives along the frame, when `J` is the function `f` with its
derivatives. -/
private def mulJet (e : ι → (x : M) → TangentSpace I x) (a : M → ℝ) (J : M → V × (ι → V)) (x : M) :
    V × (ι → V) :=
  (a x • (J x).1, fun i => a x • (J x).2 i + Manifold.frameDeriv e i a x • (J x).1)

private theorem norm_mulJet_le [Fintype ι] {a : M → ℝ} {C : ℝ}
    (h : ∀ x, |a x| ≤ C ∧ ∀ i, |Manifold.frameDeriv e i a x| ≤ C) (J : M → V × (ι → V)) (x : M) :
    ‖mulJet e a J x‖ ≤ 2 * C * ‖J x‖ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h x).1
  have h1 {c : ℝ} {v : V} (hc : |c| ≤ C) (hv : ‖v‖ ≤ ‖J x‖) : ‖c • v‖ ≤ C * ‖J x‖ := by
    rw [norm_smul]
    exact mul_le_mul hc hv (norm_nonneg _) hC
  have h2 := h1 (h x).1 (norm_fst_le (J x))
  have h3 : 0 ≤ C * ‖J x‖ := mul_nonneg hC (norm_nonneg _)
  refine norm_prod_le_iff.2 ⟨h2.trans (by linarith), ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => (norm_add_le _ _).trans ?_
  have h4 := h1 (h x).1 ((norm_le_pi_norm _ i).trans (norm_snd_le (J x)))
  have h5 := h1 ((h x).2 i) (norm_fst_le (J x))
  linarith

private theorem continuous_frameDeriv [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (i : ι) : Continuous (Manifold.frameDeriv e i f) :=
  Manifold.continuous_frameDeriv
    (Manifold.contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hf (by simp)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]

private theorem memLp_ofSmooth (he : IsLocalFrameOn I E ∞ e univ) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hc : HasCompactSupport f) :
    MemLp (fun x => (f x, fun i => Manifold.frameDeriv e i f x)) 2 (Manifold.frameVolume e) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  exact memLp_prod_iff.mpr ⟨hf.continuous.memLp_of_hasCompactSupport hc,
    memLp_pi_iff.mpr fun i => (continuous_frameDeriv he hf i).memLp_of_hasCompactSupport
      (Manifold.hasCompactSupport_frameDeriv e i hc)⟩

private theorem memLp_mulJet (he : IsLocalFrameOn I E ∞ e univ) {a : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) {C : ℝ}
    (h : ∀ x, |a x| ≤ C ∧ ∀ i, |Manifold.frameDeriv e i a x| ≤ C) {J : M → V × (ι → V)}
    (hJ : MemLp J 2 (Manifold.frameVolume e)) :
    MemLp (mulJet e a J) 2 (Manifold.frameVolume e) := by
  have h1 {b : M → ℝ} {f : M → V} (hb : Continuous b) (hbC : ∀ x, |b x| ≤ C)
      (hf : MemLp f 2 (Manifold.frameVolume e)) :
      MemLp (fun x => b x • f x) 2 (Manifold.frameVolume e) :=
    hf.of_le_mul (c := C) (hb.aestronglyMeasurable.smul hf.1) (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hbC x) (norm_nonneg _))
  have h2 := memLp_pi_iff.mp hJ.snd
  exact memLp_prod_iff.mpr ⟨h1 ha.continuous (fun x => (h x).1) hJ.fst, memLp_pi_iff.mpr fun i =>
    (h1 ha.continuous (fun x => (h x).1) (h2 i)).add
      (h1 (continuous_frameDeriv he ha i) (fun x => (h x).2 i) hJ.fst)⟩

variable [BoundarylessManifold I M] [T2Space M] [CompleteSpace V]

/-- A smooth function with compact support, regarded as an element of the Sobolev space `L²₁`: the
function together with its derivatives along the frame.
See more: bohn-intro-sw-3-manifolds p.117
Convention: an element of `L²₁` is recorded with its weak derivatives along the frame. -/
def ofSmooth [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ) (f : M → V)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hc : HasCompactSupport f) : Manifold.frameSobolevJets V he :=
  ⟨(memLp_ofSmooth he hf hc).toLp _, fun i => by
    refine (Manifold.isWeakFrameDeriv_frameDeriv he i (hf.of_le (by simp))).congr ?_ ?_
    all_goals
      filter_upwards [(memLp_ofSmooth he hf hc).coeFn_toLp] with x hx
      rw [hx]⟩

private theorem toLp_mulJet_mem (he : IsLocalFrameOn I E ∞ e univ) {a : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) {J : Lp (V × (ι → V)) 2 (Manifold.frameVolume e)}
    (hJ : J ∈ Manifold.frameSobolevJets V he)
    (h : MemLp (mulJet e a J) 2 (Manifold.frameVolume e)) :
    h.toLp _ ∈ Manifold.frameSobolevJets V he := fun i => by
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  refine ((hJ i).smul_left ha (continuous_frameDeriv he ha i)
    ((Lp.memLp J).fst.locallyIntegrable one_le_two)).congr ?_ ?_
  all_goals
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx]
    rfl

/-- Multiplication by a smooth function `a` that is bounded and has bounded derivatives along the
frame, as a bounded operator on the Sobolev space `L²₁`.
See more: standard notion (Behzadan and Holst, Sobolev-Slobodeckij spaces on compact manifolds, revisited,
arXiv:1704.07930, Theorem 7.42 (2))
Convention: an element of `L²₁` is recorded with its weak derivatives along the frame. -/
def mulLeft (he : IsLocalFrameOn I E ∞ e univ) (a : M → ℝ) (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (h : ∃ C, ∀ x, |a x| ≤ C ∧ ∀ i, |Manifold.frameDeriv e i a x| ≤ C) :
    Manifold.frameSobolevJets V he →L[ℝ] Manifold.frameSobolevJets V he :=
  have hm (J : Manifold.frameSobolevJets V he) := memLp_mulJet he ha h.choose_spec (Lp.memLp J.1)
  LinearMap.mkContinuousOfExistsBound
    { toFun J := ⟨(hm J).toLp (mulJet e a J.1), toLp_mulJet_mem he ha J.2 (hm J)⟩
      map_add' J K := by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [(hm (J + K)).coeFn_toLp, (hm J).coeFn_toLp, (hm K).coeFn_toLp,
          Lp.coeFn_add J.1 K.1, Lp.coeFn_add ((hm J).toLp _) ((hm K).toLp _)] with x h1 h2 h3 h4 h5
        refine h1.trans (Eq.trans ?_ h5.symm)
        rw [Pi.add_apply, h2, h3]
        simp only [mulJet, Submodule.coe_add, h4, Pi.add_apply, Prod.fst_add, Prod.snd_add,
          smul_add]
        exact Prod.ext rfl (funext fun i => add_add_add_comm _ _ _ _)
      map_smul' c J := by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [(hm (c • J)).coeFn_toLp, (hm J).coeFn_toLp, Lp.coeFn_smul c J.1,
          Lp.coeFn_smul c ((hm J).toLp _)] with x h1 h2 h3 h4
        refine h1.trans (Eq.trans ?_ h4.symm)
        rw [Pi.smul_apply, h2]
        simp only [mulJet, Submodule.coe_smul, h3, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
          smul_comm _ c]
        exact Prod.ext rfl (funext fun i => (smul_add _ _ _).symm) }
    ⟨2 * h.choose, fun J => Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [(hm J).coeFn_toLp] with x hx
      exact hx.symm ▸ norm_mulJet_le h.choose_spec J.1 x⟩

/-- The function `f` is *locally of Sobolev class* `L²ₖ`: its product with every smooth function of
compact support is of class `L²ₖ`.
Original citation: Lawson, Michelsohn, Spin Geometry.
See more: standard notion (Nicolaescu, Lectures on the Geometry of Manifolds, Definition 10.2.8; Hunter, Notes
on Partial Differential Equations, Definition 3.23) -/
def MemLoc (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) (f : M → V) : Prop :=
  ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
    Manifold.MemFrameL2Sobolev he k fun x => φ x • f x

end Published2.FrameSobolev
