/-
Tests for the local slice of the gauge action.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.SeibergWitten.DirectionFrame
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation
import Canon.Published3.SeibergWitten.InfinitesimalGauge
import Canon.Published3.SeibergWitten.LocalSlice
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Tests for `Published3.SeibergWitten.localSlice`

A variation `(φ, i b)` of the configuration `(ψ, A)` lies in the slice when `2 d^* b = Im ⟨φ, ψ⟩`.
On a closed manifold the slice is the orthogonal complement, for the `L²` scalar product, of the
infinitesimal gauge transformations of the configuration; at `ψ = 0` it consists of the pairs of any
spinor and a co-closed one-form.  On the flat three-torus with `ψ = 1`, the variation `1` of the
spinor lies in the slice and the variation `i`, a gauge direction, does not.
-/

namespace Published3.SeibergWitten.LocalSliceTest

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory _root_.SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- The variation `(φ, i b)` lies in the local slice at `(ψ, A)` when `2 d^* b = Im ⟨φ, ψ⟩` almost
everywhere, where `d^* b = -∑ i, (e i (b i) + (div e i) b i)`. -/
theorem mem_localSlice_iff (ψ : M → ℍ[ℝ]) (c : Configuration he) :
    c ∈ localSlice he u ψ ↔ ∀ᵐ x ∂frameVolume e,
      -2 * ∑ i, (((c.1 x).2 i).2 i + frameDivergence he i x * (c.1 x).1.2 i) =
        (spinorInner (direction he u x) (c.1 x).1.1 (ψ x)).im := by
  rw [localSlice, LinearMap.mem_ker]
  refine Filter.Germ.coe_eq.trans
    (Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_))
  exact sub_eq_zero

/-- At a reducible configuration the local slice consists of the pairs of any spinor and a co-closed
one-form. -/
theorem mem_localSlice_zero_iff (c : Configuration he) :
    c ∈ localSlice he u (fun _ => 0) ↔ ∀ᵐ x ∂frameVolume e,
      ∑ i, (((c.1 x).2 i).2 i + frameDivergence he i x * (c.1 x).1.2 i) = 0 := by
  rw [mem_localSlice_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
  simp [spinorInner, spinorSMul]

/-- The `L²` scalar product of a variation `(φ, i b)` of a configuration with the infinitesimal
gauge transformation by `i f` is the integral of `f` times `(2 d^*(i b) - i Im ⟨φ, ψ⟩) / i`. -/
theorem integral_infinitesimalGauge (ψ : M → ℍ[ℝ]) (c : Configuration he) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, (((c.1 x).1.1 * star (infinitesimalGauge he u ψ f x).1).re +
        (c.1 x).1.2 ⬝ᵥ (infinitesimalGauge he u ψ f x).2) ∂frameVolume e =
      ∫ x, f x * gaugeAdjointBlock he u x (ψ x) (c.1 x) ∂frameVolume e := by
  let A : Fin 3 → M → ℝ := fun i x =>
    f x * ((c.1 x).2 i).2 i + (frameDeriv e i f x + frameDivergence he i x * f x) * (c.1 x).1.2 i
  have hA (i : Fin 3) : Integrable (A i) (frameVolume e) ∧ ∫ x, A i x ∂frameVolume e = 0 := by
    obtain ⟨h1, h2, h3⟩ := (c.2 i).clm_comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))) f hf hfc
    exact ⟨h1.add h2, (integral_add h1 h2).trans (by rw [h3, neg_add_cancel])⟩
  have hsum : Integrable (fun x => 2 * ∑ i, A i x) (frameVolume e) ∧
      ∫ x, 2 * ∑ i, A i x ∂frameVolume e = 0 := by
    refine ⟨(integrable_finsetSum _ fun i _ => (hA i).1).const_mul 2, ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hA i).1]
    simp [fun i => (hA i).2]
  have hpt (x : M) : ((c.1 x).1.1 * star (infinitesimalGauge he u ψ f x).1).re +
      (c.1 x).1.2 ⬝ᵥ (infinitesimalGauge he u ψ f x).2 =
        f x * gaugeAdjointBlock he u x (ψ x) (c.1 x) + 2 * ∑ i, A i x := by
    simp only [infinitesimalGauge, gaugeBlock, gaugeAdjointBlock, LinearMap.coe_mk, AddHom.coe_mk,
      spinorInner, dotProduct, Fin.sum_univ_three, A]
    simp
    ring
  simp only [hpt]
  by_cases h : Integrable (fun x => f x * gaugeAdjointBlock he u x (ψ x) (c.1 x)) (frameVolume e)
  · rw [integral_add h hsum.1, hsum.2, add_zero]
  · rw [integral_undef h, integral_undef fun h' => h ?_]
    exact (h'.sub hsum.1).congr (ae_of_all _ fun x => add_sub_cancel_right _ _)

/-- **The orthogonal complement of the gauge orbit**: on a closed manifold, for a continuous spinor
and a smooth vector field without zeros, a variation lies in the local slice exactly when it is
orthogonal to the infinitesimal gauge transformations by all smooth functions. -/
theorem mem_localSlice_iff_orthogonal [T2Space M] [CompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {ψ : M → ℍ[ℝ]} (hψ : Continuous ψ) (c : Configuration he) :
    c ∈ localSlice he u ψ ↔ ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ∫ x, (((c.1 x).1.1 * star (infinitesimalGauge he u ψ f x).1).re +
        (c.1 x).1.2 ⬝ᵥ (infinitesimalGauge he u ψ f x).2) ∂frameVolume e = 0 := by
  have hfin := isLocallyFiniteMeasure_frameVolume he
  have key : c ∈ localSlice he u ψ ↔ ∀ᵐ x ∂frameVolume e,
      gaugeAdjointBlock he u x (ψ x) (c.1 x) = 0 := by
    rw [localSlice, LinearMap.mem_ker]
    exact Filter.Germ.coe_eq
  rw [key]
  constructor
  · intro h f hf
    rw [integral_infinitesimalGauge ψ c hf (HasCompactSupport.of_compactSpace f)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_zero]
    rfl
  · intro h
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I ?_ fun f hf hfc =>
      (integral_infinitesimalGauge ψ c hf hfc).symm.trans (h f hf)
    have hJ := Lp.memLp c.1
    have hn := (contMDiff_direction he u hu hu0).continuous
    have hn' : Continuous fun x => imQ (direction he u x) := imQCLM.continuous.comp hn
    have hs : Continuous fun x => spinorSMul (direction he u x) Complex.I (ψ x) := by
      unfold spinorSMul
      fun_prop
    have hg : MemLp (fun x => spinorSMul (direction he u x) Complex.I (ψ x)) 2 (frameVolume e) :=
      hs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine Integrable.locallyIntegrable (Integrable.sub ((integrable_finsetSum _ fun i _ =>
      ((hJ.snd.eval i).snd.eval i |>.integrable one_le_two).add
        (MemLp.integrable_mul (p := 2) (q := 2) ?_ (hJ.fst.snd.eval i))).const_mul (-2)) ?_)
    · exact (continuous_frameDivergence he i).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · refine (L2.integrable_inner (𝕜 := ℝ) (hJ.fst.fst.toLp _) (hg.toLp _)).congr ?_
      filter_upwards [hJ.fst.fst.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
      rw [h1, h2]
      rfl

section Torus

open FlatTorus

/-- On the flat three-torus with the third frame field, the variation of the spinor `1` by a
constant spinor `φ` lies in the slice exactly when `⟨φ, 1⟩` is real. -/
theorem exists_mem_localSlice_torus_iff (φ : ℍ[ℝ]) :
    ∃ c : Configuration (isLocalFrameOn_torusFrame (d := 3)),
      (∀ᵐ x ∂frameVolume (torusFrame (d := 3)), c.1 x = ((φ, 0), 0)) ∧
      (c ∈ localSlice isLocalFrameOn_torusFrame (torusFrame 2) (fun _ => 1) ↔ φ.imK = 0) := by
  obtain ⟨c, hc⟩ := exists_configuration_of_contMDiff (isLocalFrameOn_torusFrame (d := 3))
    (contMDiff_const (c := ((φ, 0) : ℍ[ℝ] × (Fin 3 → ℝ))))
  simp only [frameDeriv_fun_const] at hc
  refine ⟨c, hc, ?_⟩
  have h : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)),
      (-2 * ∑ i, (((c.1 x).2 i).2 i +
          frameDivergence isLocalFrameOn_torusFrame i x * (c.1 x).1.2 i) =
        (spinorInner (direction isLocalFrameOn_torusFrame (torusFrame 2) x)
          (c.1 x).1.1 (1 : ℍ[ℝ])).im ↔ φ.imK = 0) := by
    filter_upwards [hc] with x hx
    rw [hx, direction_frame_eq]
    simp [spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, eq_comm]
  have := ae_neBot.2 (frameVolume_torusFrame_ne_zero (d := 3))
  rw [mem_localSlice_iff, Filter.eventually_congr h, Filter.eventually_const]

end Torus

end Published3.SeibergWitten.LocalSliceTest
