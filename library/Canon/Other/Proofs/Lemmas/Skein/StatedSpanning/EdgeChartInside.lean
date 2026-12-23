import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Charts along an edge inside an open set

On a boundary edge in a circle with a marked point a compact connected set lies in a positive half
plane chart whose range stays inside any given open set around it: a chart around the set is
squashed onto a thin rectangle on the edge.

## Main results

* `Canon.Skein.IsPositiveHalfPlaneChart.exists_squash`
* `Canon.Skein.exists_edgeChart_inside`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- An open set around a segment of the edge of a chart contains a chart around that segment. -/
theorem IsPositiveHalfPlaneChart.exists_squash {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) {L : ℝ} (hL : 0 < L) {W : Set F} (hW : IsOpen W)
    (hmem : ∀ v ∈ Icc (-L) L, ψ (edgePoint v) ∈ W) :
    ∃ ψ', IsPositiveHalfPlaneChart o ψ' ∧ range ψ' ⊆ W ∧
      ∀ v ∈ Ioo (-L) L, ψ (edgePoint v) ∈ range ψ' := by
  -- a strip of the half plane over the segment
  obtain ⟨ε, hε, hεW⟩ : ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) ε, ∀ v ∈ Icc (-L) L,
      ψ (planeCoords u v) ∈ W := by
    have hc : Continuous fun p : ℝ × ℝ => ψ (planeCoords (max p.1 0) p.2) := by
      refine hψ.1.continuous.comp (Topology.IsInducing.subtypeVal.continuous_iff.2 ?_)
      refine (show Continuous fun p : ℝ × ℝ => (!₂[max p.1 0, p.2] : EuclideanSpace ℝ (Fin 2)) by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop).congr fun p => ?_
      ext i
      fin_cases i
      · exact (planeCoords_zero (le_max_right _ _)).symm
      · exact (planeCoords_one (le_max_right _ _)).symm
    have h : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ v ∈ Icc (-L) L, ψ (planeCoords (max u 0) v) ∈ W := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun v hv => ?_
      refine (hc.tendsto (0, v)).eventually (hW.mem_nhds ?_)
      simpa [edgePoint, planeCoords] using hmem v hv
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨δ / 2, half_pos hδ, fun u hu v hv => ?_⟩
    have := hball (y := u)
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2]) v hv
    rwa [max_eq_left hu.1] at this
  set a : ℝ := ε / Real.pi
  set b : ℝ := 2 * L / Real.pi
  have ha : 0 < a := div_pos hε Real.pi_pos
  have hb : 0 < b := by positivity
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w =>
    (a * Real.arctan (w 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (b * Real.arctan (w 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with hf
  have hfs : ContDiff ℝ ∞ f :=
    ((contDiff_const.mul (Real.contDiff_arctan.comp (by fun_prop))).smul contDiff_const).add
      ((contDiff_const.mul (Real.contDiff_arctan.comp (by fun_prop))).smul contDiff_const)
  have hf0 : ∀ w, f w 0 = a * Real.arctan (w 0) := fun w => by simp [hf]
  have hf1 : ∀ w, f w 1 = b * Real.arctan (w 1) := fun w => by simp [hf]
  have h := isPositiveHalfPlaneChart_planeCoords hfs
    (fun v w e => by
      ext i
      fin_cases i
      · exact Real.arctan_injective (mul_left_cancel₀ ha.ne'
          ((hf0 v).symm.trans ((congrArg (fun z => z 0) e).trans (hf0 w))))
      · exact Real.arctan_injective (mul_left_cancel₀ hb.ne'
          ((hf1 v).symm.trans ((congrArg (fun z => z 1) e).trans (hf1 w)))))
    (fun v => by
      rw [hf0, mul_nonneg_iff_of_pos_left ha]
      conv_lhs => rw [← Real.arctan_zero]
      exact Real.arctan_strictMono.le_iff_le)
    fun v => by
      have hd : ∀ i : Fin 2, ∀ w : EuclideanSpace ℝ (Fin 2),
          HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => Real.arctan (z i))
            ((1 / (1 + w i ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) i) w := fun i w =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := w)).arctan
      have hD := ((((hd 0 v).const_mul a).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
          (((hd 1 v).const_mul b).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))))
      rw [show fderiv ℝ f v = _ from hD.fderiv]
      simp [SmoothDisc.cross]
      positivity
  refine ⟨_, hψ.comp h, range_subset_iff.2 fun p => ?_, fun v hv => ?_⟩
  · have h0 : 0 ≤ Real.arctan (p.1 0) := by
      simpa using Real.arctan_strictMono.monotone p.2
    have h1 := Real.arctan_lt_pi_div_two (p.1 0)
    have h2 := Real.arctan_lt_pi_div_two (p.1 1)
    have h3 := Real.neg_pi_div_two_lt_arctan (p.1 1)
    have ea : a * Real.pi = ε := div_mul_cancel₀ _ Real.pi_ne_zero
    have eb : b * Real.pi = 2 * L := div_mul_cancel₀ _ Real.pi_ne_zero
    exact hεW _ ⟨by rw [hf0]; positivity, by rw [hf0]; nlinarith⟩ _
      ⟨by rw [hf1]; nlinarith, by rw [hf1]; nlinarith⟩
  · have ev : v / b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have eb : b * Real.pi = 2 * L := div_mul_cancel₀ _ Real.pi_ne_zero
      constructor
      · rw [lt_div_iff₀ hb]; nlinarith [hv.1]
      · rw [div_lt_iff₀ hb]; nlinarith [hv.2]
    refine ⟨edgePoint (Real.tan (v / b)), congrArg ψ ?_⟩
    show planeCoords (f (edgePoint (Real.tan (v / b))).1 0)
      (f (edgePoint (Real.tan (v / b))).1 1) = _
    rw [hf0, hf1, edgePoint_val]
    simp [Real.arctan_tan ev.1 ev.2, mul_div_cancel₀ _ hb.ne', edgePoint]

variable {S : MarkedSurface}

/-- On an edge in a circle with a marked point a compact connected set lies in a chart inside any
open set around it. -/
theorem exists_edgeChart_inside {x : S.punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x)
    (hm : HasMarkedCircle x) {K : Set S.punctured} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hxK : x ∈ K)
    (hKx : ∀ y ∈ K, SameBoundaryEdge x y) {W : Set S.punctured} (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ ψ, IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧ K ⊆ range ψ ∧ range ψ ⊆ W := by
  obtain ⟨ψ, hψ, hKψ⟩ := exists_edgeChart_compact hx hm hK hKx
  have hbd : ∀ y ∈ K, (𝓡∂ 2).IsBoundaryPoint y := fun y hy => (hKx y hy).symm.mem_boundary
  set c : ℝ → S.punctured := ψ ∘ edgePoint
  have hci : Topology.IsEmbedding c := hψ.1.isEmbedding.comp
    (Function.LeftInverse.isEmbedding (f := fun p : EuclideanHalfSpace 2 => p.1 1)
      (fun v => by simp [edgePoint_val])
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val) continuous_edgePoint)
  have hcK : c '' (c ⁻¹' K) = K := image_preimage_eq_of_subset fun y hy =>
    hψ.eq_edgePoint (hbd y hy) (hKψ (mem_insert_of_mem _ hy))
  have hcc : IsCompact (c ⁻¹' K) := hci.isInducing.isCompact_iff.2 (hcK.symm ▸ hK)
  have hcn : (c ⁻¹' K).Nonempty :=
    (hψ.eq_edgePoint hx (hKψ (mem_insert _ _))).elim fun v hv =>
      ⟨v, show ψ (edgePoint v) ∈ K from hv.symm ▸ hxK⟩
  obtain ⟨m, hmK, hm'⟩ := hcc.exists_isLeast hcn
  obtain ⟨M, hMK, hM'⟩ := hcc.exists_isGreatest hcn
  have hseg : Icc m M ⊆ c ⁻¹' K :=
    (hci.isInducing.isPreconnected_image.1 (hcK.symm ▸ hKc)).Icc_subset hmK hMK
  -- a wider segment still lies in the open set
  obtain ⟨η, hη, hηW⟩ := (isCompact_Icc (a := m) (b := M)).exists_cthickening_subset_open
    (hW.preimage hci.continuous) (hseg.trans (preimage_mono hKW))
  obtain ⟨ψ₁, hψ₁, -, h₁⟩ := hψ.exists_rescale ((m + M) / 2) (s := 1) one_pos
  have hmM : m ≤ M := hm' hMK
  obtain ⟨ψ₂, hψ₂, hW₂, h₂⟩ := hψ₁.exists_squash (L := (M - m) / 2 + η) (by linarith) hW
    fun v hv => by
      rw [h₁]
      refine hηW (Metric.mem_cthickening_of_dist_le ((m + M) / 2 + 1 * v)
        (max m (min M ((m + M) / 2 + 1 * v))) η _ ⟨le_max_left _ _,
          max_le hmM (min_le_left _ _)⟩ ?_)
      rw [Real.dist_eq, abs_le]
      rcases max_choice m (min M ((m + M) / 2 + 1 * v)) with e | e <;>
        rcases min_choice M ((m + M) / 2 + 1 * v) with e' | e' <;>
        constructor <;>
        linarith [hv.1, hv.2, le_max_left m (min M ((m + M) / 2 + 1 * v)),
          le_max_right m (min M ((m + M) / 2 + 1 * v)),
          min_le_left M ((m + M) / 2 + 1 * v), min_le_right M ((m + M) / 2 + 1 * v)]
  refine ⟨ψ₂, hψ₂, fun y hy => ?_, hW₂⟩
  obtain ⟨v, hv, rfl⟩ : y ∈ c '' (c ⁻¹' K) := hcK.symm ▸ hy
  have := h₂ (v - (m + M) / 2) ⟨by linarith [hm' hv], by linarith [hM' hv]⟩
  rwa [h₁, show (m + M) / 2 + 1 * (v - (m + M) / 2) = v by ring] at this

end Canon.Skein

end
