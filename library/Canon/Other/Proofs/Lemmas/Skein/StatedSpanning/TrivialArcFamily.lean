import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlane
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopy of arcs over the half plane with falling height

An arc over the half plane is described by a plane curve `ζ`, whose imaginary part is the distance
from the edge, its heights and its framing. When the height falls at constant speed the straight
line family between two curves with ends on the edge is a family of tangles: the framing follows a
family of nonvanishing plane fields between the two velocities. Such fields exist when the two
velocities have logarithms with angles in the same half turns at both ends.

## Main results

* `Canon.Skein.isIsotopic_descendingArcs`
-/

noncomputable section

open Set Filter Complex
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

/-- A complex number as a vector of the half plane: the imaginary part is across the edge. -/
def edgeCoords : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm : (Fin 2 → ℝ) →L[ℝ]
    EuclideanSpace ℝ (Fin 2)).comp (ContinuousLinearMap.pi ![imCLM, reCLM])

lemma edgeCoords_apply (ζ : ℂ) : edgeCoords ζ = !₂[ζ.im, ζ.re] := by
  ext i
  fin_cases i <;> simp [edgeCoords]

lemma edgeCoords_injective : Function.Injective edgeCoords := fun a b h => by
  rw [edgeCoords_apply, edgeCoords_apply] at h
  exact Complex.ext (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h)

/-- The point of the half plane with the complex coordinate `ζ`. -/
def edgeCoordsPoint (ζ : ℂ) : EuclideanHalfSpace 2 := halfPlanePoint !₂[ζ.im, ζ.re, 0]

lemma val_edgeCoordsPoint {ζ : ℂ} (h : 0 ≤ ζ.im) : (edgeCoordsPoint ζ).1 = edgeCoords ζ := by
  rw [edgeCoordsPoint, val_halfPlanePoint (by simpa using h), edgeCoords_apply]
  simp

/-- The framed point over the half plane at `ζ` with height `z` and vector `(W, r)`. -/
def edgeFramed (ζ : ℂ) (z : ℝ) (W : ℂ) (r : ℝ) : FramedPoint (EuclideanHalfSpace 2) :=
  ⟨(edgeCoordsPoint ζ, z), (edgeCoords W, r)⟩

lemma val_edgeFramed {ζ : ℂ} (h : 0 ≤ ζ.im) (z : ℝ) (W : ℂ) (r : ℝ) :
    (edgeFramed ζ z W r).proj.1.1 = edgeCoords ζ :=
  val_edgeCoordsPoint h

section Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ζ W : P → ℂ} {z r : P → ℝ}
  {s : Set P}

lemma contMDiffOn_edgeFramed (hζ : ContDiffOn ℝ ∞ ζ s) (hz : ContDiffOn ℝ ∞ z s)
    (hW : ContDiffOn ℝ ∞ W s) (hr : ContDiffOn ℝ ∞ r s) (h0 : ∀ t ∈ s, 0 ≤ (ζ t).im) :
    ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞
      (fun t => edgeFramed (ζ t) (z t) (W t) (r t)) s := by
  have hp : ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2) ∞
      (fun t => halfPlanePoint !₂[(ζ t).im, (ζ t).re, 0]) s := by
    have h := contDiffOn_val_halfPlanePoint (imCLM.contDiff.comp_contDiffOn hζ)
      (reCLM.contDiff.comp_contDiffOn hζ) h0
    refine contMDiffOn_iff.2 ⟨?_, fun a b => ?_⟩
    · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 h.continuousOn
    · simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
      exact h.mono (by simp)
  have h1 : ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2).tangent ∞ (fun t =>
      (⟨halfPlanePoint !₂[(ζ t).im, (ζ t).re, 0], edgeCoords (W t)⟩ :
        TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2))) s :=
    fun t ht => Bundle.contMDiffWithinAt_totalSpace.2
      ⟨hp t ht, by
        simpa [Function.comp_def] using (edgeCoords.contDiff.comp_contDiffOn hW).contMDiffOn t ht⟩
  have h2 : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ).tangent ∞
      (fun t => (⟨z t, r t⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s :=
    fun t ht => Bundle.contMDiffWithinAt_totalSpace.2
      ⟨hz.contMDiffOn t ht, by simpa using hr.contMDiffOn t ht⟩
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := EuclideanHalfSpace 2)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp_contMDiffOn (h1.prodMk h2)

end Smooth

variable {ζ W : ℝ → ℂ} {z r : ℝ → ℝ}

lemma hasMFDerivWithinAt_edgeCoordsPoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ζ' : ℂ}
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ u).im) (hζ : HasDerivWithinAt ζ ζ' (Icc 0 1) t) :
    HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun u => edgeCoordsPoint (ζ u)) (Icc 0 1) t
      (ContinuousLinearMap.toSpanSingleton ℝ (edgeCoords ζ')) := by
  have hv : HasFDerivWithinAt (fun u => (edgeCoordsPoint (ζ u)).1)
      (ContinuousLinearMap.toSpanSingleton ℝ (edgeCoords ζ')) (Icc 0 1) t :=
    ((edgeCoords.hasFDerivAt.comp_hasDerivWithinAt t hζ).hasFDerivWithinAt).congr'
      (fun u hu => val_edgeCoordsPoint (h0 u hu)) ht
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hv.continuousWithinAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
    mfld_simps]
  exact hv

lemma arcVelocity_edgeFramed {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ζ' : ℂ} {z' : ℝ}
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ u).im) (hζ : HasDerivWithinAt ζ ζ' (Icc 0 1) t)
    (hz : HasDerivWithinAt z z' (Icc 0 1) t) :
    arcVelocity (fun u => (edgeFramed (ζ u) (z u) (W u) (r u)).proj) t =
      (edgeCoords ζ', z') := by
  have hp := hasMFDerivWithinAt_edgeCoordsPoint ht h0 hζ
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have e : mfderivWithin 𝓘(ℝ) thickeningModel
      (fun u => (edgeFramed (ζ u) (z u) (W u) (r u)).proj) (Icc 0 1) t = _ :=
    (hp.prodMk hz.hasFDerivWithinAt.hasMFDerivWithinAt).mfderivWithin hu
  simp only [arcVelocity, e]
  exact Prod.ext (one_smul ℝ _) (one_smul ℝ _)

/-- The conditions on coordinates, heights and framing for an arc of a tangle over the half plane:
the framing is independent of the velocity when `r ζ' - z' W` has no zero. -/
lemma isTangleBand_edgeFramed (hζ : ContDiffOn ℝ ∞ ζ (Icc 0 1))
    (hz : ContDiffOn ℝ ∞ z (Icc 0 1)) (hW : ContDiffOn ℝ ∞ W (Icc 0 1))
    (hr : ContDiffOn ℝ ∞ r (Icc 0 1)) (e0 : ∀ b, (ζ (endTime b)).im = 0)
    (pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (ζ t).im) (hh : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ Ioo (0 : ℝ) 1)
    (hd : ∀ b, (derivWithin ζ (Icc 0 1) (endTime b)).im ≠ 0)
    (vert : ∀ b, W (endTime b) = 0 ∧ 0 < r (endTime b))
    (reg : ∀ t ∈ Icc (0 : ℝ) 1,
      r t • derivWithin ζ (Icc 0 1) t - derivWithin z (Icc 0 1) t • W t ≠ 0)
    (inj : InjOn z (Icc 0 1)) :
    IsTangleBand (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => fun t => edgeFramed (ζ t) (z t) (W t) (r t)) := by
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ t).im := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact (e0 false).ge
    rcases ht.2.eq_or_lt with rfl | h'
    exacts [(e0 true).ge, (pos t ⟨h, h'⟩).le]
  have vel : ∀ t ∈ Icc (0 : ℝ) 1,
      arcVelocity (fun u => (edgeFramed (ζ u) (z u) (W u) (r u)).proj) t =
        (edgeCoords (derivWithin ζ (Icc 0 1) t), derivWithin z (Icc 0 1) t) := fun t ht =>
    arcVelocity_edgeFramed ht h0 (hζ.differentiableOn (by simp) t ht).hasDerivWithinAt
      (hz.differentiableOn (by simp) t ht).hasDerivWithinAt
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    fun _ => contMDiffOn_edgeFramed hζ hz hW hr h0,
    fun i j s hs t ht h => ⟨Subsingleton.elim _ _, inj hs ht (congrArg Prod.snd h)⟩,
    fun i => i.elim0, fun i => i.elim0, fun _ t ht => hh t ht,
    fun i => i.elim0, fun i t ht => ?_, fun i b => ?_, fun i b => ?_, fun i t ht => ?_,
    fun i b => ⟨r (endTime b), (vert b).2, ?_⟩, fun p q hpq _ => ?_⟩
  · refine (isInteriorPoint_halfPlane _).2 ?_
    rw [val_edgeFramed (h0 t (Ioo_subset_Icc_self ht)), edgeCoords_apply]
    simpa using pos t ht
  · refine (isBoundaryPoint_halfPlane _).2 ?_
    rw [val_edgeFramed (e0 b).ge, edgeCoords_apply]
    simpa using e0 b
  · rw [vel _ (endTime_mem b), edgeCoords_apply]
    simpa using hd b
  · rw [vel t ht, LinearIndependent.pair_iff]
    intro a b hab
    set ζ' := derivWithin ζ (Icc 0 1) t
    set z' := derivWithin z (Icc 0 1) t
    have h1 : a • ζ' + b • W t = 0 := edgeCoords_injective <| by
      rw [map_add, map_smul, map_smul, map_zero]
      exact congrArg Prod.fst hab
    have h2 : a * z' + b * r t = 0 := congrArg Prod.snd hab
    have ha : a • (r t • ζ' - z' • W t) = 0 := by
      have : a • (r t • ζ' - z' • W t) =
          r t • (a • ζ' + b • W t) - (a * z' + b * r t) • W t := by module
      rw [this, h1, h2, smul_zero, zero_smul, sub_zero]
    obtain rfl : a = 0 := (smul_eq_zero.1 ha).resolve_right (reg t ht)
    refine ⟨rfl, by_contra fun hb => reg t ht ?_⟩
    rw [zero_smul, zero_add, smul_eq_zero, or_iff_right hb] at h1
    rw [zero_mul, zero_add, mul_eq_zero, or_iff_right hb] at h2
    simp [h1, h2]
  · show (edgeCoords (W (endTime b)), r (endTime b)) = _
    rw [(vert b).1, map_zero]
  · obtain ⟨i, b⟩ := p
    obtain ⟨j, c⟩ := q
    refine fun e => hpq (Prod.ext (Subsingleton.elim _ _) ?_)
    have := inj (endTime_mem b) (endTime_mem c) e
    cases b <;> cases c <;> simp [endTime] at this ⊢

/-- The height that falls from `hi` to `lo` at constant speed. -/
def descent (hi lo t : ℝ) : ℝ := hi - (hi - lo) * t

/-- A stated tangle over the half plane with one arc. -/
@[reducible] def edgeArc (γ : ℝ → FramedPoint (EuclideanHalfSpace 2))
    (h : IsTangleBand (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => γ)) (ε ε' : ℤˣ) :
    StatedTangle (EuclideanHalfSpace 2) where
  numLoops := 0
  numArcs := 1
  loop i := i.elim0
  arc _ := γ
  isTangleBand := h
  state p := cond p.2 ε' ε

/-- Two curves with their ends on the edge, with falling height and vertical framing, give
isotopic arcs when their velocities have logarithms whose angles start in `(0, π)` and end in the
same half turn
`(c, c + π)` below the axis. -/
theorem isIsotopic_descendingArcs {ζ₀ ζ₁ L₀ L₁ : ℝ → ℂ} {hi lo c : ℝ}
    (hlt : lo < hi) (hlo : 0 < lo) (hhi : hi < 1)
    (hζ₀ : ContDiffOn ℝ ∞ ζ₀ (Icc 0 1)) (hζ₁ : ContDiffOn ℝ ∞ ζ₁ (Icc 0 1))
    (e0 : ∀ b, (ζ₀ (endTime b)).im = 0) (e1 : ∀ b, (ζ₁ (endTime b)).im = 0)
    (p₀ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (ζ₀ t).im) (p₁ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (ζ₁ t).im)
    (hL₀ : ContDiffOn ℝ ∞ L₀ (Icc 0 1)) (hL₁ : ContDiffOn ℝ ∞ L₁ (Icc 0 1))
    (x₀ : ∀ t ∈ Icc (0 : ℝ) 1, exp (L₀ t) = derivWithin ζ₀ (Icc 0 1) t)
    (x₁ : ∀ t ∈ Icc (0 : ℝ) 1, exp (L₁ t) = derivWithin ζ₁ (Icc 0 1) t)
    (a₀ : (L₀ 0).im ∈ Ioo 0 π) (a₁ : (L₁ 0).im ∈ Ioo 0 π)
    (b₀ : (L₀ 1).im ∈ Ioo c (c + π)) (b₁ : (L₁ 1).im ∈ Ioo c (c + π))
    (hc : ∀ a ∈ Ioo c (c + π), Real.sin a < 0)
    (h₀ : IsTangleBand (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => fun t =>
      edgeFramed (ζ₀ t) (descent hi lo t) 0 (hi - lo))
    (h₁ : IsTangleBand (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => fun t =>
      edgeFramed (ζ₁ t) (descent hi lo t) 0 (hi - lo)) (ε ε' : ℤˣ) :
    (edgeArc _ h₀ ε ε').IsIsotopic (edgeArc _ h₁ ε ε') := by
  have hk : 0 < hi - lo := sub_pos.2 hlt
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- where the angles keep their half turns
  obtain ⟨δ, hδ, near0, near1⟩ : ∃ δ > (0 : ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, t ≤ 2 * δ → (L₀ t).im ∈ Ioo 0 π ∧ (L₁ t).im ∈ Ioo 0 π) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 1 - 2 * δ ≤ t →
        (L₀ t).im ∈ Ioo c (c + π) ∧ (L₁ t).im ∈ Ioo c (c + π) := by
    have key : ∀ {L : ℝ → ℂ}, ContDiffOn ℝ ∞ L (Icc 0 1) → ∀ {t₀ a b : ℝ},
        t₀ ∈ Icc (0 : ℝ) 1 → (L t₀).im ∈ Ioo a b →
        ∀ᶠ t in 𝓝[Icc 0 1] t₀, (L t).im ∈ Ioo a b := fun hL _ _ _ ht h =>
      (continuous_im.continuousAt.comp_continuousWithinAt
        (hL.continuousOn _ ht)).eventually_mem (isOpen_Ioo.mem_nhds h)
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    obtain ⟨η, hη, hη'⟩ := Metric.mem_nhdsWithin_iff.1 ((key hL₀ m0 a₀).and (key hL₁ m0 a₁))
    obtain ⟨κ, hκ, hκ'⟩ := Metric.mem_nhdsWithin_iff.1 ((key hL₀ m1 b₀).and (key hL₁ m1 b₁))
    refine ⟨min η κ / 4, by positivity, fun t ht h => hη' ⟨?_, ht⟩,
      fun t ht h => hκ' ⟨?_, ht⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [min_le_left η κ]
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      linarith [min_le_right η κ]
  let σ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1)
  let φ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s) * Real.smoothTransition (3 - 3 * s)
  let χ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - δ) / δ) * Real.smoothTransition ((1 - δ - t) / δ)
  let lam : ℝ × ℝ → ℝ := fun q => φ q.1 * χ q.2
  let γ : ℝ × ℝ → ℂ := fun q => (1 - σ q.1) • ζ₀ q.2 + σ q.1 • ζ₁ q.2
  let w : ℝ × ℝ → ℂ := fun q => exp ((1 - σ q.1) • L₀ q.2 + σ q.1 • L₁ q.2)
  let Ψ : ℝ × ℝ → FramedPoint (EuclideanHalfSpace 2) := fun q =>
    edgeFramed (γ q) (descent hi lo q.2) (lam q • w q) ((1 - lam q) * (hi - lo))
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ : ContDiff ℝ ∞ φ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hχ : ContDiff ℝ ∞ χ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hσ01 : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlam : ∀ q, lam q ∈ Icc (0 : ℝ) 1 := fun q => by
    have a := Real.smoothTransition.nonneg
    have b := Real.smoothTransition.le_one
    exact ⟨mul_nonneg (mul_nonneg (a _) (a _)) (mul_nonneg (a _) (a _)),
      mul_le_one₀ (mul_le_one₀ (b _) (a _) (b _)) (mul_nonneg (a _) (a _))
        (mul_le_one₀ (b _) (a _) (b _))⟩
  have hlam_end : ∀ s b, lam (s, endTime b) = 0 := fun s b => by
    cases b
    · simp [lam, χ, endTime, Real.smoothTransition.zero_of_nonpos, div_nonpos_iff, hδ.le]
    · simp [lam, χ, endTime, Real.smoothTransition.zero_of_nonpos, div_nonpos_iff, hδ.le]
  have hγend : ∀ s b, (γ (s, endTime b)).im = 0 := fun s b => by
    simp [γ, e0, e1]
  have hγ' : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun u => γ (s, u)) (Icc 0 1) t =
      (1 - σ s) • exp (L₀ t) + σ s • exp (L₁ t) := fun s t ht => by
    rw [x₀ t ht, x₁ t ht]
    exact ((((hζ₀.differentiableOn (by simp) t ht).hasDerivWithinAt).const_smul (1 - σ s)).add
      (((hζ₁.differentiableOn (by simp) t ht).hasDerivWithinAt).const_smul (σ s))).derivWithin
        (hU t ht)
  -- the angle of a blend of two directions in one half turn stays there
  have half : ∀ {a b : ℂ} {A B s : ℝ}, s ∈ Icc (0 : ℝ) 1 → a.im ∈ Ioo A B → b.im ∈ Ioo A B →
      ((1 - s) • a + s • b).im ∈ Ioo A B := fun {a b A B s} hs ha hb => by
    have := convex_Ioo A B ha hb (sub_nonneg.2 hs.2) hs.1 (by ring)
    simpa using this
  have sgn0 : ∀ {a b : ℂ} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → 0 < a.im → 0 < b.im →
      0 < ((1 - u) • a + u • b).im := fun hu ha hb => by
    simpa using convex_Ioi (0 : ℝ) ha hb (sub_nonneg.2 hu.2) hu.1 (by ring)
  have sgn1 : ∀ {a b : ℂ} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → a.im < 0 → b.im < 0 →
      ((1 - u) • a + u • b).im < 0 := fun hu ha hb => by
    simpa using convex_Iio (0 : ℝ) ha hb (sub_nonneg.2 hu.2) hu.1 (by ring)
  have hband : ∀ s, IsTangleBand (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => fun t => Ψ (s, t)) := by
    intro s
    have hs : ContDiff ℝ ∞ fun t : ℝ => (s, t) := contDiff_const.prodMk contDiff_id
    refine isTangleBand_edgeFramed ((hζ₀.const_smul (1 - σ s)).add (hζ₁.const_smul (σ s)))
      (by unfold descent; fun_prop) ?_ ?_ (fun b => ?_) (fun t ht => ?_) (fun t ht => ?_)
      (fun b => ?_) (fun b => ⟨?_, ?_⟩) (fun t ht => ?_) (fun t _ t' _ e => ?_)
    · exact ((hφ.comp contDiff_const).mul hχ).contDiffOn.smul
        (((hL₀.const_smul (1 - σ s)).add (hL₁.const_smul (σ s))).cexp)
    · exact ((contDiff_const.sub ((hφ.comp contDiff_const).mul hχ)).mul
        contDiff_const).contDiffOn
    · exact hγend s b
    · exact sgn0 (hσ01 s) (p₀ t ht) (p₁ t ht)
    · unfold descent
      constructor <;> nlinarith [ht.1, ht.2]
    · rw [hγ' s _ (endTime_mem b)]
      cases b
      · refine (sgn0 (hσ01 s) ?_ ?_).ne' <;> rw [exp_im]
        exacts [mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi a₀.1 a₀.2),
          mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi a₁.1 a₁.2)]
      · refine (sgn1 (hσ01 s) ?_ ?_).ne <;> rw [exp_im]
        exacts [mul_neg_of_pos_of_neg (Real.exp_pos _) (hc _ b₀),
          mul_neg_of_pos_of_neg (Real.exp_pos _) (hc _ b₁)]
    · show lam (s, endTime b) • _ = 0
      rw [hlam_end, zero_smul]
    · show 0 < (1 - lam (s, endTime b)) * _
      rw [hlam_end, sub_zero, one_mul]
      exact hk
    · have hz : derivWithin (descent hi lo) (Icc 0 1) t = -(hi - lo) := by
        refine HasDerivWithinAt.derivWithin ?_ (hU t ht)
        show HasDerivWithinAt (fun x => hi - (hi - lo) * x) _ _ _
        simpa using ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_mul (hi - lo)).const_sub hi
      rw [hγ' s t ht, show (fun t => descent hi lo t) = descent hi lo from rfl, hz]
      set v := (1 - σ s) • exp (L₀ t) + σ s • exp (L₁ t) with hv
      have e : ((1 - lam (s, t)) * (hi - lo)) • v - -(hi - lo) • (lam (s, t) • w (s, t)) =
          (hi - lo) • ((1 - lam (s, t)) • v + lam (s, t) • w (s, t)) := by module
      rw [e]
      refine smul_ne_zero hk.ne' ?_
      by_cases hσe : σ s = 0 ∨ σ s = 1
      · have hvw : w (s, t) = v := by rcases hσe with h | h <;> simp [w, v, h]
        rw [hvw, ← add_smul, sub_add_cancel, one_smul, ← hvw]
        exact exp_ne_zero _
      have hφ1 : φ s = 1 := by
        push Not at hσe
        have h1 : 0 < 3 * s - 1 := by
          by_contra h
          exact hσe.1 (Real.smoothTransition.zero_of_nonpos (not_lt.1 h))
        have h2 : 3 * s - 1 < 1 := by
          by_contra h
          exact hσe.2 (Real.smoothTransition.one_of_one_le (not_lt.1 h))
        simp only [φ]
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rcases (hlam (s, t)).2.eq_or_lt with h | h
      · rw [h, sub_self, zero_smul, zero_add, one_smul]
        exact exp_ne_zero _
      intro hzero
      have him := congrArg Complex.im hzero
      simp only [Complex.add_im, Complex.smul_im, Complex.zero_im, smul_eq_mul] at him
      have hwi : (w (s, t)).im = Real.exp ((1 - σ s) • L₀ t + σ s • L₁ t).re *
          Real.sin ((1 - σ s) • L₀ t + σ s • L₁ t).im := exp_im _
      have hχ1 : t ≤ 2 * δ ∨ 1 - 2 * δ ≤ t := by
        by_contra hn
        push Not at hn
        refine h.ne ?_
        simp only [lam, χ, hφ1, one_mul]
        rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith),
          Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith), one_mul]
      have hl := (hlam (s, t)).1
      rcases hχ1 with ht' | ht'
      · obtain ⟨A, B⟩ := near0 t ht ht'
        have hw0 : 0 < (w (s, t)).im := hwi ▸ mul_pos (Real.exp_pos _)
          (Real.sin_pos_of_pos_of_lt_pi (half (hσ01 s) A B).1 (half (hσ01 s) A B).2)
        have hv0 : 0 < v.im := sgn0 (hσ01 s)
          (exp_im _ ▸ mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi A.1 A.2))
          (exp_im _ ▸ mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi B.1 B.2))
        nlinarith [mul_pos (sub_pos.2 h) hv0, mul_nonneg hl hw0.le]
      · obtain ⟨A, B⟩ := near1 t ht ht'
        have hw0 : (w (s, t)).im < 0 := hwi ▸ mul_neg_of_pos_of_neg (Real.exp_pos _)
          (hc _ (half (hσ01 s) A B))
        have hv0 : v.im < 0 := sgn1 (hσ01 s)
          (exp_im _ ▸ mul_neg_of_pos_of_neg (Real.exp_pos _) (hc _ A))
          (exp_im _ ▸ mul_neg_of_pos_of_neg (Real.exp_pos _) (hc _ B))
        nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h) hv0,
          mul_nonpos_of_nonneg_of_nonpos hl hw0.le]
    · simpa [descent, hk.ne'] using e
  have hΨ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ Ψ (univ ×ˢ Icc 0 1) := by
    have m : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ Icc 0 1) (Icc 0 1) := fun q hq => hq.2
    have s1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => σ q.1) (univ ×ˢ Icc 0 1) :=
      (hσ.comp contDiff_fst).contDiffOn
    have hl : ContDiff ℝ ∞ lam := (hφ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
    refine contMDiffOn_edgeFramed
      (((contDiffOn_const.sub s1).smul (hζ₀.comp contDiffOn_snd m)).add
        (s1.smul (hζ₁.comp contDiffOn_snd m)))
      (by unfold descent; fun_prop)
      (hl.contDiffOn.smul ((((contDiffOn_const.sub s1).smul (hL₀.comp contDiffOn_snd m)).add
        (s1.smul (hL₁.comp contDiffOn_snd m))).cexp))
      ((contDiff_const.sub hl).mul contDiff_const).contDiffOn fun q hq => ?_
    rcases hq.2.1.eq_or_lt with h | h
    · rw [show q = (q.1, endTime false) from Prod.ext rfl h.symm]
      exact (hγend _ _).ge
    rcases hq.2.2.eq_or_lt with h' | h'
    · rw [show q = (q.1, endTime true) from Prod.ext rfl h']
      exact (hγend _ _).ge
    · exact (sgn0 (hσ01 _) (p₀ _ ⟨h, h'⟩) (p₁ _ ⟨h, h'⟩)).le
  have hstart : ∀ t, Ψ (0, t) = edgeFramed (ζ₀ t) (descent hi lo t) 0 (hi - lo) := fun t => by
    simp [Ψ, γ, lam, φ, σ, Real.smoothTransition.zero_of_nonpos]
  have hfin : ∀ t, Ψ (1, t) = edgeFramed (ζ₁ t) (descent hi lo t) 0 (hi - lo) := fun t => by
    have e : σ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp [Ψ, γ, lam, φ, e, Real.smoothTransition.zero_of_nonpos]
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false,
    ⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0, fun _ => Ψ, fun i => i.elim0, fun _ => hΨ,
      fun s => ?_, fun i => i.elim0, fun _ t _ => hstart t, fun i => i.elim0,
      fun _ t _ => hfin t⟩, fun i b => by simp⟩
  convert hband s using 2

end Canon.Skein

end
