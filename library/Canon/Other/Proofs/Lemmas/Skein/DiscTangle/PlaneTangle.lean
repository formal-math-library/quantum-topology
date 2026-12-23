import Canon.Other.Proofs.Lemmas.Manifold.Marked.Disc
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Curves
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tangles over marked discs given by plane curves

Plane curves with heights give tangles over the punctured disc. Loops lie at constant heights.
The framing is vertical, or tilted along the curve by a given amount away from the boundary.
-/

noncomputable section

open Set Bundle Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.DiscTangle

open SmoothDisc

variable {P : Finset SmoothDisc}

/-- The parameter pushed into the unit interval. -/
def clampTime (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clampTime_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clampTime t = t := by
  simp [clampTime, ht.1, ht.2]

lemma clampTime_mem (t : ℝ) : clampTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A smooth function equal to one at one half and zero outside `(1/4,3/4)`. -/
def middleBump (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 1) * Real.smoothTransition (3 - 4 * t)

lemma middleBump_half : middleBump (1 / 2) = 1 := by
  norm_num [middleBump, Real.smoothTransition.one]

lemma contDiff_middleBump : ContDiff ℝ ∞ middleBump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

lemma middleBump_eq_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : middleBump t = 0 := by
  rcases h with h | h
  · rw [middleBump, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 1 ≤ 0), zero_mul]
  · rw [middleBump, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - 4 * t ≤ 0), mul_zero]

/-- The conditions for a plane curve with a height to be an arc of the disc with marked points
`P` which meets the boundary circle transversally and may be tilted by `k`. -/
structure IsArcCurve (P : Finset SmoothDisc) (c : ℝ → EuclideanSpace ℝ (Fin 2)) (h : ℝ → ℝ)
    (k : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ c
  smooth_height : ContDiff ℝ ∞ h
  deriv_ne : ∀ t ∈ Icc (0 : ℝ) 1, deriv c t ≠ 0
  end_norm : ∀ b, ‖c (endTime b)‖ = 1
  inner_norm : ∀ t ∈ Ioo (0 : ℝ) 1, ‖c t‖ < 1
  radial : ∀ b, c (endTime b) 0 * deriv c (endTime b) 0 +
    c (endTime b) 1 * deriv c (endTime b) 1 ≠ 0
  avoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, SmoothDisc.val p ≠ c t
  height_mem : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Ioo (0 : ℝ) 1
  tilt : ∀ t ∈ Icc (0 : ℝ) 1, k * middleBump t * deriv h t ≠ 1

/-- The conditions for a closed plane curve to be a loop of the disc at height `a`. -/
structure IsLoopCurve (P : Finset SmoothDisc) (l : ℝ → EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    Prop where
  smooth : ContDiff ℝ ∞ l
  periodic : Function.Periodic l 1
  deriv_ne : ∀ t, deriv l t ≠ 0
  norm_lt : ∀ t, ‖l t‖ < 1
  avoid : ∀ t, ∀ p ∈ P, SmoothDisc.val p ≠ l t
  height_mem : a ∈ Ioo (0 : ℝ) 1

variable {c : ℝ → EuclideanSpace ℝ (Fin 2)} {h : ℝ → ℝ} {k : ℝ} (hc : IsArcCurve P c h k)
  {l : ℝ → EuclideanSpace ℝ (Fin 2)} {a : ℝ} (hl : IsLoopCurve P l a)

include hc in
lemma IsArcCurve.norm_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖c t‖ ≤ 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact (hc.end_norm false).le
  · rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact (hc.end_norm true).le
    · exact (hc.inner_norm t ⟨h0, h1⟩).le

/-- The arc as a path in the punctured disc, constant outside the unit interval. -/
def arcPoint (t : ℝ) : (discSurface P).punctured :=
  ⟨clamp (c (clampTime t)), fun hm => hc.avoid _ (clampTime_mem t) _ hm
    (val_clamp (hc.norm_le (clampTime_mem t)))⟩

lemma val_arcPoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : val (arcPoint hc t).1 = c t := by
  show val (clamp _) = _
  rw [clampTime_of_mem ht, val_clamp (hc.norm_le ht)]

lemma continuous_arcPoint : Continuous (arcPoint hc) :=
  ((continuous_clamp.comp (hc.smooth.continuous.comp
    (continuous_const.max (continuous_const.min continuous_id)))).subtype_mk _)

/-- The loop as a path in the punctured disc. -/
def loopPoint (t : ℝ) : (discSurface P).punctured :=
  ⟨clamp (l t), fun hm => hl.avoid t _ hm (val_clamp (hl.norm_lt t).le)⟩

lemma val_loopPoint (t : ℝ) : val (loopPoint hl t).1 = l t := val_clamp (hl.norm_lt t).le

lemma continuous_loopPoint : Continuous (loopPoint hl) :=
  (continuous_clamp.comp hl.smooth.continuous).subtype_mk _

lemma isBoundaryPoint_iff {z : (discSurface P).punctured} :
    (𝓡∂ 2).IsBoundaryPoint z ↔ ‖SmoothDisc.val z.1‖ = 1 :=
  (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (x := z)).trans
    (SmoothDisc.mem_boundary_iff (z := z.1))

lemma isInteriorPoint_of_norm_lt {z : (discSurface P).punctured}
    (hz : ‖SmoothDisc.val z.1‖ < 1) : (𝓡∂ 2).IsInteriorPoint z := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact fun hb => hz.ne (isBoundaryPoint_iff.1 hb)

lemma continuous_val_coe :
    Continuous fun z : (discSurface P).punctured => SmoothDisc.val z.1 :=
  SmoothDisc.continuous_val.comp (@continuous_subtype_val (discSurface P).carrier _ _)

lemma extChartAt_comp_eventuallyEq {f : ℝ → (discSurface P).punctured}
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} (hf : ContinuousWithinAt f s t)
    (he : ∀ u ∈ s, SmoothDisc.val (f u).1 = g u) :
    extChartAt (𝓡∂ 2) (f t) ∘ f =ᶠ[𝓝[s] t] chartFun (chartIndex (f t).1) ∘ g := by
  filter_upwards [(continuous_val_coe.continuousAt.comp_continuousWithinAt
      hf).preimage_mem_nhdsWithin
      ((isOpen_chartDomain _).mem_nhds (mem_chartDomain_chartIndex (f t).1)),
    self_mem_nhdsWithin] with u hu hu'
  exact (coe_extChartAt hu).trans (congrArg _ (he u hu'))

lemma contMDiffWithinAt_of_plane {f : ℝ → (discSurface P).punctured}
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hf : ContinuousWithinAt f s t) (hg : ContDiffAt ℝ ∞ g t)
    (he : ∀ u ∈ s, SmoothDisc.val (f u).1 = g u) :
    ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 2) ∞ f s t := by
  refine contMDiffWithinAt_iff_target.2 ⟨hf, ?_⟩
  have hJ : ContDiffAt ℝ ∞ (chartFun (chartIndex (f t).1)) (g t) :=
    he t ht ▸ contDiffAt_chartFun (mem_chartDomain_chartIndex _)
  exact ((hJ.comp t hg).contMDiffAt.contMDiffWithinAt).congr_of_eventuallyEq
    (extChartAt_comp_eventuallyEq hf he) ((extChartAt_comp_eventuallyEq hf
      he).self_of_nhdsWithin ht)

lemma hasMFDerivWithinAt_of_plane {f : ℝ → (discSurface P).punctured}
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} {w : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hf : ContinuousWithinAt f s t) (hg : HasDerivAt g w t)
    (he : ∀ u ∈ s, SmoothDisc.val (f u).1 = g u) :
    HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) f s t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (chartJac (f t).1 w)) := by
  refine ⟨hf, ?_⟩
  have hJ : HasFDerivAt (chartFun (chartIndex (f t).1)) (chartJac (f t).1) (g t) :=
    he t ht ▸ (hasUnitJacobian_chartFun (mem_chartDomain_chartIndex _)).1.hasFDerivAt
  have h := (hJ.comp_hasDerivAt t hg).hasDerivWithinAt (s := s)
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, preimage_id, inter_univ,
    Function.comp_id, id_eq]
  exact h.hasFDerivWithinAt.congr_of_eventuallyEq (extChartAt_comp_eventuallyEq hf he)
    ((extChartAt_comp_eventuallyEq hf he).self_of_nhdsWithin ht)

lemma chartIndex_of_norm_lt {z : SmoothDisc} (hz : ‖z.val‖ < 1) : chartIndex z = none := if_pos hz

lemma chartJac_of_norm_lt {z : SmoothDisc} (hz : ‖z.val‖ < 1) (w : EuclideanSpace ℝ (Fin 2)) :
    chartJac z w = w := by
  rw [chartJac, chartIndex_of_norm_lt hz]
  simp [chartFun, fderiv_add_const]

/-- A framed point whose vector is `v` horizontally and one upwards. -/
def framedPoint (x : (discSurface P).punctured) (v : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    FramedPoint (discSurface P).punctured :=
  ⟨(x, r), (v, (1 : ℝ))⟩

/-- In the interior all points share their chart. -/
lemma tangentCoordChange_of_norm_lt {x y : (discSurface P).punctured}
    (hx : ‖SmoothDisc.val x.1‖ < 1) (hy : ‖SmoothDisc.val y.1‖ < 1)
    (v : EuclideanSpace ℝ (Fin 2)) : tangentCoordChange (𝓡∂ 2) x y x v = v := by
  have e : achart (EuclideanHalfSpace 2) y = achart (EuclideanHalfSpace 2) x := by
    refine Subtype.ext ?_
    show chartAt _ y = chartAt _ x
    rw [TopologicalSpace.Opens.chartAt_eq, TopologicalSpace.Opens.chartAt_eq]
    congr 1
    show chart (chartIndex y.1) = chart (chartIndex x.1)
    rw [chartIndex_of_norm_lt hx, chartIndex_of_norm_lt hy]
  rw [tangentCoordChange, e]
  exact (tangentBundleCore (𝓡∂ 2) (discSurface P).punctured).coordChange_self _ x
    (mem_chart_source _ _) v

/-- Near a time where the framing is vertical or the curve is interior, a horizontal vector given
in plane coordinates varies smoothly with the point. -/
lemma contMDiffWithinAt_framedPoint {f : ℝ → (discSurface P).punctured}
    {v : ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ → ℝ} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hf : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 2) ∞ f s t) (hv : ContDiff ℝ ∞ v) (hg : ContDiff ℝ ∞ g)
    (hz : (∀ᶠ u in 𝓝[s] t, v u = 0) ∨ ‖SmoothDisc.val (f t).1‖ < 1) :
    ContMDiffWithinAt 𝓘(ℝ) thickeningModel.tangent ∞ (fun u => framedPoint (f u) (v u) (g u))
      s t := by
  have h₁ : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 2).tangent ∞ (fun u =>
      (⟨f u, v u⟩ : TangentBundle (𝓡∂ 2) (discSurface P).punctured)) s t := by
    rcases hz with hz | hz
    · refine ((contMDiff_zeroSection ℝ _).contMDiffAt.comp_contMDiffWithinAt t hf
        ).congr_of_eventuallyEq_of_mem (hz.mono fun u hu => ?_) ht
      exact congrArg (TotalSpace.mk (f u)) hu
    · refine contMDiffWithinAt_totalSpace.2 ⟨hf, ?_⟩
      refine (hv.contMDiff t).contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
      filter_upwards [(continuous_val_coe.continuousAt.comp_continuousWithinAt
        hf.continuousWithinAt).preimage_mem_nhdsWithin
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)] with u hu
      exact tangentCoordChange_of_norm_lt hu hz (v u)
  have h₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ => (⟨g t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro t
    rw [contMDiffAt_totalSpace]
    refine ⟨hg.contMDiff t, ?_⟩
    simpa [TangentBundle.trivializationAt_apply] using contMDiffAt_const
  exact contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp_contMDiffWithinAt t
    (h₁.prodMk (h₂ t).contMDiffWithinAt)

/-- The arc with its framing. -/
def arcBand (t : ℝ) : FramedPoint (discSurface P).punctured :=
  framedPoint (arcPoint hc t) ((k * middleBump t) • deriv c t) (h t)

/-- The loop with its framing, tilted along it by `r`. -/
def loopBand (r t : ℝ) : FramedPoint (discSurface P).punctured :=
  framedPoint (loopPoint hl t) (r • deriv l t) a

lemma smooth_arcBand : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arcBand hc) (Icc 0 1) :=
  fun t ht => by
  refine contMDiffWithinAt_framedPoint ht (contMDiffWithinAt_of_plane ht
    (continuous_arcPoint hc).continuousWithinAt hc.smooth.contDiffAt fun u hu => val_arcPoint hc hu)
    ((contDiff_const.mul contDiff_middleBump).smul (contDiff_infty_iff_deriv.1 hc.smooth).2)
    hc.smooth_height ?_
  by_cases hb : 0 < t ∧ t < 1
  · exact .inr (by rw [val_arcPoint hc ht]; exact hc.inner_norm t hb)
  · left
    have hU : t < 1 / 4 ∨ 3 / 4 < t := by
      by_contra hn
      push Not at hn
      exact hb ⟨by linarith [hn.1], by linarith [hn.2]⟩
    have hopen : IsOpen {u : ℝ | u < 1 / 4 ∨ 3 / 4 < u} :=
      (isOpen_gt' _).union (isOpen_lt' _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hU)] with u hu
    simp [middleBump_eq_zero (hu.imp le_of_lt le_of_lt)]

lemma smooth_loopBand (r : ℝ) : ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loopBand hl r) :=
  fun t => contMDiffWithinAt_univ.1 <| contMDiffWithinAt_framedPoint (mem_univ t)
    (contMDiffWithinAt_of_plane (mem_univ t) (continuous_loopPoint hl).continuousWithinAt
      hl.smooth.contDiffAt fun u _ => val_loopPoint hl u)
    ((contDiff_infty_iff_deriv.1 hl.smooth).2.const_smul r) contDiff_const
    (.inr (by rw [val_loopPoint hl]; exact hl.norm_lt t))

lemma arcVelocity_arcBand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (fun u => (arcBand hc u).proj) t =
      (chartJac (arcPoint hc t).1 (deriv c t), deriv h t) := by
  have h₁ := hasMFDerivWithinAt_of_plane ht (continuous_arcPoint hc).continuousWithinAt
    ((hc.smooth.differentiable (by simp) t).hasDerivAt) fun u hu => val_arcPoint hc hu
  have h₂ := ((hc.smooth_height.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
    (s := Icc 0 1)).hasFDerivWithinAt.hasMFDerivWithinAt
  have hd := h₁.prodMk h₂
  have hu := (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt (E := ℝ)
  have e : mfderivWithin 𝓘(ℝ) thickeningModel (fun u => (arcBand hc u).proj) (Icc 0 1) t = _ :=
    hd.mfderivWithin hu
  show mfderivWithin 𝓘(ℝ) thickeningModel (fun u => (arcBand hc u).proj) (Icc 0 1) t _ = _
  rw [e]
  exact Prod.ext (one_smul ℝ _) (one_smul ℝ _)

lemma curveVelocity_loopBand (r t : ℝ) :
    curveVelocity thickeningModel (fun u => (loopBand hl r u).proj) t = (deriv l t, (0 : ℝ)) := by
  have h₁ := hasMFDerivWithinAt_univ.1 (hasMFDerivWithinAt_of_plane (mem_univ t)
    (continuous_loopPoint hl).continuousWithinAt
    ((hl.smooth.differentiable (by simp) t).hasDerivAt) fun u _ => val_loopPoint hl u)
  have h₂ := (hasDerivAt_const t a).hasFDerivAt.hasMFDerivAt
  have e : mfderiv 𝓘(ℝ) thickeningModel (fun u => (loopBand hl r u).proj) t = _ :=
    (h₁.prodMk h₂).mfderiv
  show mfderiv 𝓘(ℝ) thickeningModel (fun u => (loopBand hl r u).proj) t _ = _
  rw [e]
  refine Prod.ext ?_ (one_smul ℝ _)
  exact (one_smul ℝ _).trans
    (chartJac_of_norm_lt (by rw [val_loopPoint hl]; exact hl.norm_lt t) _)

lemma independent_of_ne_zero {w v : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) {b q : ℝ}
    (hv : v = q • w) (hq : q * b ≠ 1) :
    LinearIndependent ℝ ![((w, b) : EuclideanSpace ℝ (Fin 2) × ℝ), (v, 1)] := by
  subst hv
  refine LinearIndependent.pair_iff.2 fun s u e => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, Prod.fst_zero, Prod.snd_zero]
    at h1 h2
  rw [smul_smul, ← add_smul] at h1
  have hs : s + u * q = 0 := (smul_eq_zero.1 h1).resolve_right hw
  have hu : u * (1 - q * b) = 0 := by linear_combination h2 - b * hs
  have hu0 : u = 0 := (mul_eq_zero.1 hu).resolve_right (sub_ne_zero.2 (Ne.symm hq))
  exact ⟨by simpa [hu0] using hs, hu0⟩

/-- Plane curves that together give a tangle. -/
structure IsPlaneTangle (P : Finset SmoothDisc) {n m : ℕ}
    (l : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (a : Fin n → ℝ)
    (c : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)) (h : Fin m → ℝ → ℝ) (k : Fin m → ℝ) : Prop where
  loop : ∀ i, IsLoopCurve P (l i) (a i)
  arc : ∀ i, IsArcCurve P (c i) (h i) (k i)
  loop_inj : ∀ i j s t, l i s = l j t → a i = a j → i = j ∧ ∃ z : ℤ, t = s + z
  disjoint : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, l i s = c j t → a i ≠ h j t
  arc_inj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    c i s = c j t → h i s = h j t → i = j ∧ s = t
  ends : ∀ i j b d, h i (endTime b) = h j (endTime d) → i = j ∧ b = d

variable {n m : ℕ} {ls : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {as : Fin n → ℝ}
  {cs : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)} {hs : Fin m → ℝ → ℝ} {ks : Fin m → ℝ}
  (H : IsPlaneTangle P ls as cs hs ks) (r : Fin n → ℝ)

lemma isTangleBand_plane :
    IsTangleBand (fun i => loopBand (H.loop i) (r i)) fun i => arcBand (H.arc i) where
  loops :=
    { smooth := fun i => smooth_loopBand (H.loop i) (r i)
      periodic := fun i t => by
        have hp := (H.loop i).periodic
        have hd : deriv (ls i) (t + 1) = deriv (ls i) t := by
          rw [← deriv_comp_add_const, funext hp]
        have hl : loopPoint (H.loop i) (t + 1) = loopPoint (H.loop i) t :=
          Subtype.ext (congrArg clamp (hp t))
        show framedPoint _ _ _ = framedPoint _ _ _
        rw [hl, hd]
      injective := fun i j s t e => by
        refine H.loop_inj i j s t ?_ (congrArg Prod.snd e)
        rw [← val_loopPoint (H.loop i), ← val_loopPoint (H.loop j)]
        exact congrArg (fun p : (discSurface P).punctured × ℝ => SmoothDisc.val p.1.1) e
      independent := fun i t => by
        rw [curveVelocity_loopBand]
        exact independent_of_ne_zero ((H.loop i).deriv_ne t) rfl (by simp) }
  smooth i := smooth_arcBand (H.arc i)
  injective i j s hs t ht e := by
    refine H.arc_inj i j s hs t ht ?_ (congrArg Prod.snd e)
    rw [← val_arcPoint (H.arc i) hs, ← val_arcPoint (H.arc j) ht]
    exact congrArg (fun p : (discSurface P).punctured × ℝ => SmoothDisc.val p.1.1) e
  disjoint i j s t ht e := by
    refine H.disjoint i j s t ht ?_ (congrArg Prod.snd e)
    rw [← val_loopPoint (H.loop i), ← val_arcPoint (H.arc j) ht]
    exact congrArg (fun p : (discSurface P).punctured × ℝ => SmoothDisc.val p.1.1) e
  loop_height i _ := (H.loop i).height_mem
  arc_height i t ht := (H.arc i).height_mem t ht
  loop_interior i t := isInteriorPoint_of_norm_lt
    (show ‖SmoothDisc.val (loopPoint (H.loop i) t).1‖ < 1 by
      rw [val_loopPoint]; exact (H.loop i).norm_lt t)
  arc_interior i t ht := isInteriorPoint_of_norm_lt
    (show ‖SmoothDisc.val (arcPoint (H.arc i) t).1‖ < 1 by
      rw [val_arcPoint (H.arc i) (Ioo_subset_Icc_self ht)]; exact (H.arc i).inner_norm t ht)
  end_boundary i b := isBoundaryPoint_iff.2
    (show ‖SmoothDisc.val (arcPoint (H.arc i) (endTime b)).1‖ = 1 by
      rw [val_arcPoint (H.arc i) (endTime_mem b)]; exact (H.arc i).end_norm b)
  transverse i b := by
    rw [arcVelocity_arcBand (H.arc i) (endTime_mem b)]
    refine SmoothDisc.chartJac_zero_ne ?_ ?_
    · rw [val_arcPoint (H.arc i) (endTime_mem b)]; exact (H.arc i).end_norm b
    · rw [val_arcPoint (H.arc i) (endTime_mem b)]; exact (H.arc i).radial b
  independent i t ht := by
    rw [arcVelocity_arcBand (H.arc i) ht]
    refine independent_of_ne_zero (q := ks i * middleBump t) (fun e => (H.arc i).deriv_ne t ht
      (chartJac_injective _ (e.trans (map_zero _).symm))) ?_ ((H.arc i).tilt t ht)
    show (ks i * middleBump t) • deriv (cs i) t = _
    by_cases hb : 0 < t ∧ t < 1
    · exact congrArg _ (chartJac_of_norm_lt
        (by rw [val_arcPoint (H.arc i) ht]; exact (H.arc i).inner_norm t hb) _).symm
    · have : middleBump t = 0 := middleBump_eq_zero (by
        by_contra hn
        push Not at hn
        exact hb ⟨by linarith [hn.1], by linarith [hn.2]⟩)
      simp [this]
  vertical i b := ⟨1, one_pos, by
    show ((ks i * middleBump (endTime b)) • deriv (cs i) (endTime b), (1 : ℝ)) = _
    rw [middleBump_eq_zero (by cases b <;> norm_num [endTime]), mul_zero, zero_smul]⟩
  heights_ne := fun ⟨i, b⟩ ⟨j, d⟩ hne _ e =>
    hne (Prod.ext_iff.2 (H.ends i j b d e))

/-- The tangle of the given curves, the loops tilted by `r`. -/
def planeTangle : Tangle (discSurface P).punctured where
  numLoops := n
  numArcs := m
  loop i := loopBand (H.loop i) (r i)
  arc i := arcBand (H.arc i)
  isTangleBand := isTangleBand_plane H r

lemma val_loop (i : Fin n) (t : ℝ) :
    SmoothDisc.val ((planeTangle H r).loop i t).proj.1.1 = ls i t := val_loopPoint (H.loop i) t

lemma val_arc (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    SmoothDisc.val ((planeTangle H r).arc i t).proj.1.1 = cs i t := val_arcPoint (H.arc i) ht

lemma vector_arc (i : Fin m) (t : ℝ) :
    ((planeTangle H r).arc i t).vector = ((ks i * middleBump t) • deriv (cs i) t, 1) := rfl

lemma vector_loop (i : Fin n) (t : ℝ) :
    ((planeTangle H r).loop i t).vector = (r i • deriv (ls i) t, 1) := rfl

end Canon.Skein.DiscTangle

end
