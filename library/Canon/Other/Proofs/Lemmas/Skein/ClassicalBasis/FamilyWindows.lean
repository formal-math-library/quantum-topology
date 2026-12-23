import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyCrossingless
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FrameCutExists
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneWindow
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord

/-!
# Crossing windows along families

At a crossing of a diagram the sum of the two strands, read in a chart, gives coordinates in which
the strands are the axes. So in a family of diagrams each crossing has a crossing frame for nearby
times; in particular it has windows that move smoothly with the time, and a crossing of a single
diagram has windows in every neighbourhood.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The plane pressed into the square of half side `2 * δ`, axes to axes. -/
def squeeze (δ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint (δ * Real.arctan (z 0)) (δ * Real.arctan (z 1))

@[simp] lemma squeeze_apply (δ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (m : Fin 2) :
    squeeze δ z m = δ * Real.arctan (z m) := by
  fin_cases m <;> simp [squeeze]

lemma contDiff_squeeze (δ : ℝ) : ContDiff ℝ ∞ (squeeze δ) :=
  contDiff_euclidean.2 fun m => by
    simp only [squeeze_apply]
    exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_euclidean.1 contDiff_id m))

lemma injective_squeeze {δ : ℝ} (hδ : δ ≠ 0) : Function.Injective (squeeze δ) := fun z w h => by
  ext m
  exact Real.arctan_injective
    (mul_left_cancel₀ hδ (by simpa using congrArg (fun v => v m) h))

lemma abs_squeeze_lt {δ : ℝ} (hδ : 0 < δ) (z : EuclideanSpace ℝ (Fin 2)) (m : Fin 2) :
    |squeeze δ z m| < 2 * δ := by
  rw [squeeze_apply, abs_mul, abs_of_pos hδ]
  nlinarith [Real.arctan_lt_pi_div_two (z m), Real.neg_pi_div_two_lt_arctan (z m),
    Real.pi_le_four, abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan (z m),
      Real.arctan_lt_pi_div_two (z m)⟩]

/-- The derivative of `squeeze` is diagonal. -/
lemma fderiv_squeeze_apply (δ : ℝ) (z v : EuclideanSpace ℝ (Fin 2)) (m : Fin 2) :
    fderiv ℝ (squeeze δ) z v m = δ * (1 / (1 + z m ^ 2) * v m) := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp z
    ((contDiff_squeeze δ).differentiable (by simp) z).hasFDerivAt
  have h2 := ((Real.hasDerivAt_arctan (z m)).comp_hasFDerivAt z
    (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt).const_mul δ
  have := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun w => by simp))
  simpa using DFunLike.congr_fun this v

lemma injective_fderiv_squeeze {δ : ℝ} (hδ : δ ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (fderiv ℝ (squeeze δ) z) := fun v w h => by
  ext m
  have := congrArg (fun x => x m) h
  simp only [fderiv_squeeze_apply] at this
  exact mul_left_cancel₀ (one_div_pos.2 (by positivity)).ne' (mul_left_cancel₀ hδ this)

lemma fderiv_squeeze_zero (δ : ℝ) :
    fderiv ℝ (squeeze δ) 0 = δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v m
  simp [fderiv_squeeze_apply]

/-- An injective linear map of the plane is bijective, also between tangent planes. -/
lemma bijective_of_injective_plane
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (h : Function.Injective A) :
    Function.Bijective A :=
  ⟨h, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 h⟩

/-- The open square of half side `δ`. -/
def openBox (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {w | ∀ m, |w m| < δ}

lemma squeeze_mem_openBox {ρ δ : ℝ} (hρ : 0 < ρ) (h : 2 * ρ ≤ δ)
    (z : EuclideanSpace ℝ (Fin 2)) : squeeze ρ z ∈ openBox δ :=
  fun m => (abs_squeeze_lt hρ z m).trans_le h

lemma planePoint_mem_openBox {δ p q : ℝ} :
    Canon.planePoint p q ∈ openBox δ ↔ |p| < δ ∧ |q| < δ := by
  simp [openBox, Fin.forall_fin_two]

/-- What holds near a time and the origin holds for nearby times on a small square. -/
lemma eventually_prod_openBox {s₀ : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin 2) → Prop}
    (h : ∀ᶠ q in 𝓝 (s₀, (0 : EuclideanSpace ℝ (Fin 2))), p q) :
    ∃ ε > 0, ∃ δ > 0, ∀ s ∈ ball s₀ ε, ∀ w ∈ openBox δ, p (s, w) := by
  obtain ⟨η, hη, hp⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨η, hη, η / 4, by positivity, fun s hs w hw => hp ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨hs, ?_⟩
  have h0 := hw 0
  have h1 := hw 1
  rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (Real.sqrt_lt' hη).2 (by nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)])

/-- The differential of a chart inverse is bijective in the interior. -/
lemma bijective_differential_extChartAt_symm {x : S.carrier} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : (extChartAt (𝓡∂ 2) x).target ∈ 𝓝 y) :
    ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (extChartAt (𝓡∂ 2) x).symm y ∧
      Function.Bijective (differential (𝓡 2) (𝓡∂ 2) (extChartAt (𝓡∂ 2) x).symm y) := by
  set e := extChartAt (𝓡∂ 2) x
  have hs : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ e.symm y :=
    ((contMDiffOn_extChartAt_symm x) y (mem_of_mem_nhds hy)).contMDiffAt hy
  refine ⟨hs, bijective_of_injective_plane _ fun v w hvw => ?_⟩
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e (e.symm y) :=
    mdifferentiableAt_extChartAt (by simpa [e] using e.map_target (mem_of_mem_nhds hy))
  have hid : (e ∘ e.symm) =ᶠ[𝓝 y] id := eventually_of_mem hy fun z hz => e.right_inv hz
  have hc := mfderiv_comp y hd (hs.mdifferentiableAt (by simp))
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc v).trans
    ((congrArg (mfderiv (𝓡∂ 2) (𝓡 2) e (e.symm y)) hvw).trans (DFunLike.congr_fun hc w).symm)

/-- A family of local coordinates at an interior point gives planar windows that depend smoothly
on the time, after one interchange of the axes for all times if needed. -/
lemma exists_windowFamily {x : S.carrier} (hx : (𝓡∂ 2).IsInteriorPoint x) (hxm : x ∉ S.marked)
    {s₀ : ℝ} {F : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF' : ∀ᶠ q in 𝓝 (s₀, 0), ContDiffAt ℝ ∞ F q) (hF0 : F (s₀, 0) = extChartAt (𝓡∂ 2) x x)
    (hinj : ∀ w, fderiv ℝ F (s₀, 0) (0, w) = 0 → w = 0) {U : Set S.carrier} (hU : U ∈ 𝓝 x) :
    ∃ ε > 0, ∃ δ > 0,
      (∀ s ∈ ball s₀ ε, InjOn (fun w => (extChartAt (𝓡∂ 2) x).symm (F (s, w))) (openBox δ)) ∧
      ∀ ρ > 0, 2 * ρ ≤ δ →
        ∃ σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), (σ = id ∨ σ = swapPlane) ∧
          ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 2) ∞
            (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
              (extChartAt (𝓡∂ 2) x).symm (F (q.1, squeeze ρ (σ q.2)))) (ball s₀ ε ×ˢ univ) ∧
          ∀ s ∈ ball s₀ ε,
            IsPlanarWindow S (fun z => (extChartAt (𝓡∂ 2) x).symm (F (s, squeeze ρ (σ z)))) ∧
            range (fun z => (extChartAt (𝓡∂ 2) x).symm (F (s, squeeze ρ (σ z)))) ⊆ U := by
  set e := extChartAt (𝓡∂ 2) x
  have hxs : x ∈ e.source := mem_extChartAt_source x
  have hex : e.symm (e x) = x := e.left_inv hxs
  have hF := hF'.self_of_nhds
  have hO : _root_.interior e.target ∈ 𝓝 (e x) :=
    isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hx)
  have hsm : ∀ y ∈ _root_.interior e.target, _ := fun y hy =>
    bijective_differential_extChartAt_symm (x := x) (mem_interior_iff_mem_nhds.1 hy)
  -- the determinant of the coordinates
  let inr' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.inr ℝ ℝ _
  let D : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q => ((fderiv ℝ F q).comp inr').det
  have hD0 : D (s₀, 0) ≠ 0 := by
    refine fun h0 => ?_
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (ne_of_gt (LinearMap.bot_lt_ker_of_det_eq_zero h0))
    exact hw0 (hinj w hw)
  have hDc : ContinuousAt D (s₀, 0) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (((hF.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const)
  -- the time and the coordinates are coordinates near the point
  let G' : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod (fderiv ℝ F (s₀, 0))
  have hG'inj : Function.Injective G' := (injective_iff_map_eq_zero G').2 fun ⟨a, w⟩ hq => by
    obtain rfl : a = 0 := congrArg Prod.fst hq
    simp [hinj w (congrArg Prod.snd hq)]
  have hG : HasStrictFDerivAt (fun q => (q.1, F q))
      ((LinearEquiv.ofInjectiveEndo G'.toLinearMap hG'inj).toContinuousLinearEquiv :
        ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)) (s₀, 0) :=
    (hasStrictFDerivAt_fst.prodMk (hF.hasStrictFDerivAt (by simp))).congr_fderiv
      (ContinuousLinearMap.ext fun q => rfl)
  let T := hG.toOpenPartialHomeomorph _
  obtain ⟨Ui, hUi, hUo, hxU⟩ := _root_.mem_nhds_iff.1
    (inter_mem (inter_mem hU ((isOpen_extChartAt_source x).mem_nhds hxs))
      (S.marked.finite_toSet.isClosed.isOpen_compl.mem_nhds hxm))
  have hsymm : ∀ᶠ y in 𝓝 (e x), e.symm y ∈ Ui ∧
      (PreservesOrientationAt (standardOrientation 2) S.orientation e.symm y ↔
        PreservesOrientationAt (standardOrientation 2) S.orientation e.symm (e x)) := by
    have hy := mem_of_mem_nhds hO
    refine ((hsm _ hy).1.continuousAt.eventually_mem (hUo.mem_nhds (by rwa [hex]))).and ?_
    by_cases hP : PreservesOrientationAt (standardOrientation 2) S.orientation e.symm (e x)
    · filter_upwards [hP.eventually ((hsm _ hy).1.of_le (by simp))] with y hy' using
        iff_of_true hy' hP
    · filter_upwards [((preservesOrientationAt_or_neg (hsm _ hy).2).resolve_left hP).eventually
        ((hsm _ hy).1.of_le (by simp))] with y hy' using iff_of_false (fun h => h.not_neg hy') hP
  have hFt : Tendsto F (𝓝 (s₀, 0)) (𝓝 (e x)) := hF0 ▸ hF.continuousAt
  obtain ⟨ε, hε, δ, hδ, hall⟩ := eventually_prod_openBox
    ((T.open_source.eventually_mem hG.mem_toOpenPartialHomeomorph_source).and
      (hF'.and ((hFt.eventually hO).and
        ((hFt.eventually hsymm).and
          ((hDc.mul continuousAt_const).eventually (lt_mem_nhds (mul_self_pos.2 hD0)))))))
  refine ⟨ε, hε, δ, hδ, fun s hs v hv w hw hvw => ?_, fun ρ hρ hρδ => ?_⟩
  · have h : F (s, v) = F (s, w) := by
      rw [← e.right_inv (interior_subset (hall s hs v hv).2.2.1),
        show e.symm (F (s, v)) = e.symm (F (s, w)) from hvw,
        e.right_inv (interior_subset (hall s hs w hw).2.2.1)]
    exact (Prod.ext_iff.1 (T.injOn (hall s hs v hv).1 (hall s hs w hw).1 (Prod.ext rfl h))).2
  let R := squeeze ρ
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier := fun s z => e.symm (F (s, R z))
  have hR := fun s hs z => hall s hs (R z) (squeeze_mem_openBox hρ hρδ z)
  have hψ : ∀ s ∈ ball s₀ ε, ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (ψ s) ∧ Function.Injective (ψ s) ∧
      ∀ z, (𝓡∂ 2).IsInteriorPoint (ψ s z) ∧ ψ s z ∉ S.marked := fun s hs => by
    refine ⟨fun z => (hsm _ (hR s hs z).2.2.1).1.comp z (contMDiffAt_iff_contDiffAt.2
      ((hR s hs z).2.1.comp z (contDiffAt_const.prodMk (contDiff_squeeze ρ).contDiffAt))),
      fun z w h => injective_squeeze hρ.ne' ?_, fun z => ?_⟩
    · have h' : F (s, R z) = F (s, R w) := by
        rw [← e.right_inv (interior_subset (hR s hs z).2.2.1),
          show e.symm (F (s, R z)) = e.symm (F (s, R w)) from h,
          e.right_inv (interior_subset (hR s hs w).2.2.1)]
      exact (Prod.ext_iff.1 (T.injOn (hR s hs z).1 (hR s hs w).1 (Prod.ext rfl h'))).2
    · obtain ⟨-, -, h3, ⟨h4, -⟩, -⟩ := hR s hs z
      refine ⟨?_, fun hm => (hUi h4).2 hm⟩
      rw [Skein.isInteriorPoint_iff_extChartAt (hUi h4).1.2,
        show e (ψ s z) = F (s, R z) from e.right_inv (interior_subset h3)]
      exact interior_mono (extChartAt_target_subset_range x) h3
  have hg : ∀ s ∈ ball s₀ ε, ∀ z, HasFDerivAt (fun z => F (s, R z))
      (((fderiv ℝ F (s, R z)).comp inr').comp (fderiv ℝ R z)) z := fun s hs z => by
    have h1 : HasFDerivAt (fun w => F (s, w)) ((fderiv ℝ F (s, R z)).comp inr') (R z) :=
      ((hR s hs z).2.1.differentiableAt (by simp)).hasFDerivAt.comp (R z)
        (hasFDerivAt_prodMk_right s (R z))
    exact h1.comp z ((contDiff_squeeze ρ).differentiable (by simp) z).hasFDerivAt
  have himm : ∀ s ∈ ball s₀ ε, ∀ z,
      Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (ψ s) z) := fun s hs z => by
    have h2 : Function.Injective ((fderiv ℝ F (s, R z)).comp inr') :=
      LinearMap.ker_eq_bot.1 (not_bot_lt_iff.1 fun hb => (hR s hs z).2.2.2.2.ne'
        (mul_eq_zero_of_left (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hb.ne') _))
    rw [show ψ s = e.symm ∘ fun z => F (s, R z) from rfl,
      (((hsm _ (hR s hs z).2.2.1).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
        (hasMFDerivAt_iff_hasFDerivAt.2 (hg s hs z))).mfderiv]
    exact ((hsm _ (hR s hs z).2.2.1).2.1.comp (h2.comp (injective_fderiv_squeeze hρ.ne' z)))
  -- the orientation does not depend on the time
  have horient : ∀ s ∈ ball s₀ ε, (IsPlanarWindow S (ψ s) ↔
      (PreservesOrientationAt (standardOrientation 2) S.orientation e.symm (e x) ↔
        0 < D (s₀, 0))) := fun s hs => by
    rw [isPlanarWindow_iff (hψ s hs).1 (hψ s hs).2.1 (himm s hs) (hψ s hs).2.2]
    obtain ⟨-, hd, h3, ⟨-, h5⟩, h6⟩ := hR s hs 0
    rw [← h5]
    let g := fun z => F (s, R z)
    have hdet : LinearMap.det (fderiv ℝ g 0).toLinearMap = ρ ^ 2 * D (s, R 0) := by
      rw [(hg s hs 0).fderiv, fderiv_squeeze_zero, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_id, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
        finrank_euclideanSpace_fin]
    have hgpos : PreservesOrientationAt (standardOrientation 2) (standardOrientation 2) g 0 ↔
        0 < D (s₀, 0) := by
      refine Iff.trans (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 2)) ?_
      rw [differential, mfderiv_eq_fderiv]
      refine (iff_of_eq (congrArg _ hdet)).trans ?_
      rw [mul_pos_iff_of_pos_left (by positivity)]
      exact ⟨fun h => (pos_iff_pos_of_mul_pos h6).1 h, fun h => (pos_iff_pos_of_mul_pos h6).2 h⟩
    have hgdiff : MDifferentiableAt (𝓡 2) (𝓡 2) g 0 :=
      (hasMFDerivAt_iff_hasFDerivAt.2 (hg s hs 0)).mdifferentiableAt
    have hed' := (hsm _ h3).1.mdifferentiableAt (by simp)
    have hgbij : Function.Bijective (differential (𝓡 2) (𝓡 2) g 0) := by
      refine bijective_of_injective_plane _ (LinearMap.ker_eq_bot.1 (not_bot_lt_iff.1 fun hb => ?_))
      have h0 := LinearMap.det_eq_zero_iff_ker_ne_bot.2 hb.ne'
      rw [differential, mfderiv_eq_fderiv, hdet] at h0
      exact (mul_ne_zero (pow_ne_zero _ hρ.ne') (left_ne_zero_of_mul h6.ne')) h0
    rw [← hgpos]
    constructor
    · exact fun h => ⟨fun he' => PreservesOrientationAt.of_comp_left (f := g) he' h hed' hgdiff,
        fun hg' => PreservesOrientationAt.of_comp_right (f := g) hg' h hed' hgdiff⟩
    · intro h
      by_cases hg' : PreservesOrientationAt (standardOrientation 2) (standardOrientation 2) g 0
      · exact (h.2 hg').comp (f := g) hg' hed' hgdiff
      · refine PreservesOrientationAt.comp (f := g) (o' := -standardOrientation 2) ?_
          ((preservesOrientationAt_or_neg hgbij).resolve_left hg') hed' hgdiff
        exact preservesOrientationAt_neg_left_iff.2
          ((preservesOrientationAt_or_neg (hsm _ h3).2).resolve_left fun he' => hg' (h.1 he'))
  have hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 2) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ψ q.1 q.2) (ball s₀ ε ×ˢ univ) := by
    rintro ⟨s, z⟩ ⟨hs, -⟩
    have h : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (q.1, R q.2)) (s, z) :=
      contMDiffAt_fst.prodMk_space
        ((contDiff_squeeze ρ).contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
    exact ((hsm _ (hR s hs z).2.2.1).1.comp (s, z)
      ((hR s hs z).2.1.contMDiffAt.comp (s, z) h)).contMDiffWithinAt
  have hrange : ∀ s ∈ ball s₀ ε, range (ψ s) ⊆ U := fun s hs => range_subset_iff.2 fun z =>
    (hUi (hR s hs z).2.2.2.1.1).1.1
  by_cases hpos : PreservesOrientationAt (standardOrientation 2) S.orientation e.symm (e x) ↔
      0 < D (s₀, 0)
  · exact ⟨id, .inl rfl, hjoint, fun s hs => ⟨(horient s hs).2 hpos, hrange s hs⟩⟩
  · refine ⟨swapPlane, .inr rfl, hjoint.comp (contMDiff_fst.prodMk
      (contDiff_swapPlane.contMDiff.comp contMDiff_snd)).contMDiffOn fun q hq => ⟨hq.1, trivial⟩,
      fun s hs => ⟨(isPlanarWindow_or_swap (hψ s hs).1 (hψ s hs).2.1 (himm s hs)
        (hψ s hs).2.2).resolve_left fun h => hpos ((horient s hs).1 h),
        (range_comp_subset_range swapPlane (ψ s)).trans (hrange s hs)⟩⟩

variable {n : ℕ} {isArc : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
  (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
    (univ ×ˢ paramDomain (isArc i)))
  (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s)

include hΦ hT

/-- Near a crossing only the two strands through it pass, at nearby times too. -/
lemma eventually_forall_near_crossing {i j : Fin n} {s₀ t u : ℝ} (ht : t ∈ innerDomain (isArc i))
    (hu : u ∈ innerDomain (isArc j)) (he : Φ j s₀ u = Φ i s₀ t)
    (hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℝ × S.carrier in 𝓝 (s₀, Φ i s₀ t),
      ∀ k, ∀ r ∈ paramDomain (isArc k), Φ k q.1 r = q.2 → ∃ m : ℤ,
        (k = i ∧ |r + m - t| < η ∧ Φ i q.1 (r + m) = q.2) ∨
        (k = j ∧ |r + m - u| < η ∧ Φ j q.1 (r + m) = q.2) := by
  refine eventually_all.2 fun k => ?_
  have hsub : Icc (0 : ℝ) 1 ⊆ paramDomain (isArc k) := by
    cases isArc k
    · exact subset_univ _
    · exact subset_rfl
  have key : ∀ᶠ q : ℝ × S.carrier in 𝓝 (s₀, Φ i s₀ t), ∀ r ∈ Icc (0 : ℝ) 1,
      r ∈ Icc (0 : ℝ) 1 → Φ k q.1 r = q.2 →
      ∃ m : ℤ, (k = i ∧ |r + m - t| < η ∧ Φ i q.1 (r + m) = q.2) ∨
        (k = j ∧ |r + m - u| < η ∧ Φ j q.1 (r + m) = q.2) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    by_cases hx : Φ k s₀ r = Φ i s₀ t
    · have hr' : r ∈ innerDomain (isArc k) := by
        refine (mem_innerDomain_or_eq_endParam (hsub hr)).resolve_right ?_
        rintro ⟨hk, b, rfl⟩
        exact (hT s₀).notMem_marked ht (hx ▸ (hT s₀).end_mem_marked hk b)
      have hs : ∀ᶠ z : (ℝ × S.carrier) × ℝ in 𝓝 ((s₀, Φ i s₀ t), r), |z.2 - r| < η := by
        filter_upwards [(continuousAt_snd (p := ((s₀, Φ i s₀ t), r))).eventually_mem
          (ball_mem_nhds r hη)] with z hz
        rwa [← Real.dist_eq]
      rcases (hT s₀).2.2.2.2.2.2.1 k i j r hr' t ht u hu hx he.symm with h | h | h
      · obtain ⟨m, hm, hp⟩ := exists_translate hT ht hr' h
        filter_upwards [hs] with z hz _ e
        exact ⟨m, .inl ⟨h.1, by rwa [hm, add_sub_add_right_eq_sub], (hp _ _).trans e⟩⟩
      · exact absurd h hne
      · obtain ⟨m, hm, hp⟩ := exists_translate hT hu hr' h
        filter_upwards [hs] with z hz _ e
        exact ⟨m, .inr ⟨h.1, by rwa [hm, add_sub_add_right_eq_sub], (hp _ _).trans e⟩⟩
    · obtain ⟨A, B, hA, hB, hrA, hxB, hAB⟩ := t2_separation hx
      obtain ⟨V, hV, hVA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        (((hΦ k).continuousOn (s₀, r) ⟨trivial, hsub hr⟩).preimage_mem_nhdsWithin
          (hA.mem_nhds hrA))
      filter_upwards [(continuousAt_snd.comp (x := ((s₀, Φ i s₀ t), r)) continuousAt_fst)
          |>.eventually_mem
          (hB.mem_nhds hxB),
        ((continuousAt_fst.comp (x := ((s₀, Φ i s₀ t), r)) continuousAt_fst).prodMk
          continuousAt_snd).eventually_mem hV]
        with z hz hzV hz2 e
      have hzA := hVA ⟨hzV, trivial, hsub hz2⟩
      simp only [mem_preimage, Function.comp_apply, e] at hzA
      exact absurd hz (Set.disjoint_left.1 hAB hzA)
  filter_upwards [key] with q hq r hr e
  cases hk : isArc k
  · have hp : Φ k q.1 (r - ⌊r⌋) = Φ k q.1 r := by
      simpa [sub_eq_add_neg] using ((hT q.1).periodic hk).int_mul (-⌊r⌋) r
    have hI : r - ⌊r⌋ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (Int.floor_le r), by linarith [Int.lt_floor_add_one r]⟩
    obtain ⟨m, hm⟩ := hq (r - ⌊r⌋) hI hI (hp.trans e)
    refine ⟨m - ⌊r⌋, ?_⟩
    rw [show r + ((m - ⌊r⌋ : ℤ) : ℝ) = r - ⌊r⌋ + m by push_cast; ring]
    exact hm
  · rw [hk] at hr
    exact hq r hr hr e

/-- The parameters of a crossing depend smoothly on the time near each time. -/
lemma exists_smooth_crossing_param {i j : Fin n} {s₀ t u : ℝ} (ht : t ∈ innerDomain (isArc i))
    (hu : u ∈ innerDomain (isArc j)) (he : Φ j s₀ u = Φ i s₀ t)
    (hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k)) :
    ∃ τ : ℝ → ℝ × ℝ, τ s₀ = (t, u) ∧ ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ τ s ∧
      (τ s).1 ∈ innerDomain (isArc i) ∧ (τ s).2 ∈ innerDomain (isArc j) ∧
      Φ j s (τ s).2 = Φ i s (τ s).1 := by
  obtain ⟨τ, hτ, hτ0, hcross, huniq⟩ := exists_crossing_param hΦ hT ht hu he hne
  have hsep := eventually_not_samePlace hτ.continuousAt hτ0 hne
  refine ⟨τ, hτ0, ?_⟩
  have hpair : Tendsto (fun s => (s, τ s)) (𝓝 s₀) (𝓝 (s₀, t, u)) :=
    hτ0 ▸ continuousAt_id.prodMk hτ.continuousAt
  filter_upwards [hcross, hsep, hpair.eventually huniq.eventually_nhds] with s hc hs hu'
  obtain ⟨τ', hτ', hτ'0, hcross', -⟩ := exists_crossing_param hΦ hT hc.1 hc.2.1 hc.2.2 hs
  have hback : Tendsto (fun r => (r, τ' r)) (𝓝 s) (𝓝 (s, τ s)) :=
    by simpa [ContinuousAt, hτ'0] using (continuousAt_id (x := s)).prodMk hτ'.continuousAt
  refine ⟨hτ'.congr_of_eventuallyEq ?_, hc⟩
  filter_upwards [hback.eventually hu', hcross'] with r hr hr'
  exact (hr hr'.2.2).symm

/-- The sum of the two strands at a crossing, read in a chart, gives coordinates that depend
smoothly on the time and in which the strands are the axes. -/
lemma exists_strand_coordinates {i j : Fin n} {s₀ t u : ℝ} (ht : t ∈ innerDomain (isArc i))
    (hu : u ∈ innerDomain (isArc j)) (he : Φ j s₀ u = Φ i s₀ t)
    (hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k)) :
    ∃ (F : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (τ : ℝ → ℝ × ℝ),
      (∀ᶠ q in 𝓝 (s₀, 0), ContDiffAt ℝ ∞ F q) ∧
      F (s₀, 0) = extChartAt (𝓡∂ 2) (Φ i s₀ t) (Φ i s₀ t) ∧
      (∀ w, fderiv ℝ F (s₀, 0) (0, w) = 0 → w = 0) ∧
      (∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ τ s ∧ ¬(i = j ∧ ∃ k : ℤ, (τ s).2 = (τ s).1 + k)) ∧
      τ s₀ = (t, u) ∧
      ∀ᶠ q in 𝓝 (s₀, (0 : EuclideanSpace ℝ (Fin 2))),
        (τ q.1).1 + q.2 0 ∈ innerDomain (isArc i) ∧ (τ q.1).2 + q.2 1 ∈ innerDomain (isArc j) ∧
        (q.2 1 = 0 →
          (extChartAt (𝓡∂ 2) (Φ i s₀ t)).symm (F q) = Φ i q.1 ((τ q.1).1 + q.2 0)) ∧
        (q.2 0 = 0 →
          (extChartAt (𝓡∂ 2) (Φ i s₀ t)).symm (F q) = Φ j q.1 ((τ q.1).2 + q.2 1)) := by
  have hni : univ ×ˢ paramDomain (isArc i) ∈ 𝓝 (s₀, t) :=
    mem_of_superset ((isOpen_univ.prod (isOpen_innerDomain _)).mem_nhds ⟨trivial, ht⟩)
      (prod_mono subset_rfl (innerDomain_subset _))
  have hnj : univ ×ˢ paramDomain (isArc j) ∈ 𝓝 (s₀, u) :=
    mem_of_superset ((isOpen_univ.prod (isOpen_innerDomain _)).mem_nhds ⟨trivial, hu⟩)
      (prod_mono subset_rfl (innerDomain_subset _))
  obtain ⟨Li, hci, hdi, hvi⟩ := exists_chart_family hΦ (s₀ := s₀) (innerDomain_subset _ ht)
  obtain ⟨Lj, hcj, hdj, hvj⟩ := exists_chart_family hΦ (s₀ := s₀) (innerDomain_subset _ hu)
  obtain ⟨τ, hτ0, hτs⟩ := exists_smooth_crossing_param hΦ hT ht hu he hne
  rw [he] at hcj hdj
  set x := Φ i s₀ t with hx
  set e := extChartAt (𝓡∂ 2) x
  let F : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q =>
    e (Φ i q.1 ((τ q.1).1 + q.2 0)) + e (Φ j q.1 ((τ q.1).2 + q.2 1)) - e (Φ i q.1 (τ q.1).1)
  have hτ := hτs.self_of_nhds.1
  have hp : ∀ (m : Fin 2) (q₀ : ℝ × EuclideanSpace ℝ (Fin 2)),
      ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.2 m) q₀ :=
    fun m _ => (contDiff_euclidean.1 contDiff_snd m).contDiffAt
  have hτ₁ : ∀ {q₀ : ℝ × EuclideanSpace ℝ (Fin 2)}, ContDiffAt ℝ ∞ τ q₀.1 →
      ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => τ q.1) q₀ := fun {q₀} h =>
    h.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.1) q₀ contDiffAt_fst
  have hτ' := hτ₁ (q₀ := (s₀, 0)) hτ
  have hqi := contDiffAt_fst.prodMk (hτ'.fst.add (hp 0 _))
  have hqj := contDiffAt_fst.prodMk (hτ'.snd.add (hp 1 _))
  -- the curves are smooth in the chart where they run in it
  have hcurve : ∀ (k : Fin n) {p : ℝ × ℝ}, p.2 ∈ innerDomain (isArc k) →
      Φ k p.1 p.2 ∈ e.source → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => e (Φ k p.1 p.2)) p := by
    intro k p hp hpe
    have h := ((hΦ k) p ⟨trivial, innerDomain_subset _ hp⟩).contMDiffAt (mem_of_superset
      ((isOpen_univ.prod (isOpen_innerDomain _)).mem_nhds ⟨trivial, hp⟩)
      (prod_mono subset_rfl (innerDomain_subset _)))
    have h' := (contMDiffAt_extChartAt' (by simpa [e] using hpe)).comp p h
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
    exact contMDiffAt_iff_contDiffAt.1 h'
  have hpi : ∀ {k : Fin n} {r : ℝ}, r ∈ innerDomain (isArc k) →
      ContinuousAt (fun p : ℝ × ℝ => Φ k p.1 p.2) (s₀, r) := fun {k r} hr =>
    (hΦ k).continuousOn.continuousAt (mem_of_superset
      ((isOpen_univ.prod (isOpen_innerDomain _)).mem_nhds ⟨trivial, hr⟩)
      (prod_mono subset_rfl (innerDomain_subset _)))
  have hsrc := (isOpen_extChartAt_source (I := 𝓡∂ 2) x).mem_nhds (mem_extChartAt_source x)
  have hall : ∀ᶠ q in 𝓝 (s₀, (0 : EuclideanSpace ℝ (Fin 2))),
      (τ q.1).1 + q.2 0 ∈ innerDomain (isArc i) ∧ (τ q.1).2 + q.2 1 ∈ innerDomain (isArc j) ∧
      Φ i q.1 ((τ q.1).1 + q.2 0) ∈ e.source ∧ Φ j q.1 ((τ q.1).2 + q.2 1) ∈ e.source ∧
      Φ i q.1 (τ q.1).1 ∈ e.source ∧ ContDiffAt ℝ ∞ τ q.1 ∧
      (τ q.1).1 ∈ innerDomain (isArc i) ∧ (τ q.1).2 ∈ innerDomain (isArc j) ∧
      Φ j q.1 (τ q.1).2 = Φ i q.1 (τ q.1).1 := by
    filter_upwards [(hτ'.fst.add (hp 0 _)).continuousAt.eventually_mem
      ((isOpen_innerDomain _).mem_nhds (by simpa [hτ0] using ht)),
    (hτ'.snd.add (hp 1 _)).continuousAt.eventually_mem
      ((isOpen_innerDomain _).mem_nhds (by simpa [hτ0] using hu)),
    (((hpi ht).comp_of_eq hqi.continuousAt (by simp [hτ0]))).eventually_mem
      (by simpa [hτ0] using hsrc),
    (((hpi hu).comp_of_eq hqj.continuousAt (by simp [hτ0]))).eventually_mem
      (by simpa [hτ0, he, hx] using hsrc),
    (continuousAt_fst (p := (s₀, (0 : EuclideanSpace ℝ (Fin 2))))).eventually
      hτs,
    ((hpi ht).comp_of_eq (continuousAt_fst.prodMk hτ'.fst.continuousAt)
      (by simp [hτ0])).eventually_mem
      (by simpa [hτ0] using hsrc)] with q h7 h8 h9 h10 h11 h12
    exact ⟨h7, h8, by simpa [e] using h9, by simpa [e] using h10, by simpa [e] using h12, h11⟩
  have hFd : ∀ᶠ q in 𝓝 (s₀, (0 : EuclideanSpace ℝ (Fin 2))), ContDiffAt ℝ ∞ F q := by
    filter_upwards [hall] with q ⟨h7, h8, h9, h10, h12, hτq, hτi, _, _⟩
    exact ((((hcurve i h7 h9).comp q (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (q.1, (τ q.1).1 + q.2 0)) (contDiffAt_fst.prodMk ((hτ₁ hτq).fst.add (hp 0 _))))).add
      ((hcurve j h8 h10).comp q (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (q.1, (τ q.1).2 + q.2 1)) (contDiffAt_fst.prodMk ((hτ₁ hτq).snd.add (hp 1 _))))).sub
      ((hcurve i hτi h12).comp q (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (q.1, (τ q.1).1)) (contDiffAt_fst.prodMk (hτ₁ hτq).fst))
  have hF'0 : ∀ w : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ F (s₀, 0) (0, w) = w 0 • Li (0, 1) + w 1 • Lj (0, 1) := fun w => by
    have hline : HasDerivAt (fun r : ℝ => ((s₀, r • w) : ℝ × EuclideanSpace ℝ (Fin 2)))
        (0, w) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) s₀).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const w)
    have h1 := (hFd.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hline (by simp)
    have hl : ∀ c t : ℝ, HasDerivAt (fun r : ℝ => ((s₀, t + r * c) : ℝ × ℝ)) (0, c) 0 :=
      fun c t => by
        simpa using (hasDerivAt_const (0 : ℝ) s₀).prodMk
          (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add t)
    have h2 := (((hdi.hasFDerivAt hni).comp_hasDerivAt_of_eq 0 (hl (w 0) t) (by simp)).add
      ((hdj.hasFDerivAt hnj).comp_hasDerivAt_of_eq 0 (hl (w 1) u) (by simp))).sub_const
        (e (Φ i s₀ t))
    refine (h1.unique (h2.congr_of_eventuallyEq (.of_forall fun r => ?_))).trans ?_
    · simp [F, hτ0]
    · rw [show ((0 : ℝ), w 0) = w 0 • ((0 : ℝ), (1 : ℝ)) by simp,
        show ((0 : ℝ), w 1) = w 1 • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, map_smul]
  refine ⟨F, τ, hFd, by simp [F, hτ0, he, hx], fun w hw => ?_, 
    (hτs.mono fun s h => h.1).and (eventually_not_samePlace hτ.continuousAt hτ0 hne), hτ0, ?_⟩
  · rw [hF'0] at hw
    have hli : LinearIndependent ℝ ![Li (0, 1), Lj (0, 1)] := by
      rw [← hvi, ← hvj]
      exact (hT s₀).2.2.2.2.2.1 i j t ht u hu he.symm hne
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 hli _ _ hw
    ext m; fin_cases m <;> assumption
  filter_upwards [hall] with q ⟨h7, h8, h9, h10, _, _, _, _, h11⟩
  refine ⟨h7, h8, fun h0 => ?_, fun h0 => ?_⟩
  · simp only [F, h0, add_zero, h11, add_sub_cancel_right]
    exact e.left_inv h9
  · simp only [F, h0, add_zero, add_sub_cancel_left]
    exact e.left_inv h10

namespace IsCrossingFrame

omit hΦ
variable {I : Set ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier} {k : Fin 2 → Fin n}
  {a : Fin 2 → ℝ → ℝ} {ρ : ℝ} (hF : IsCrossingFrame isArc Φ I φ k a ρ) {s : ℝ} (hs : s ∈ I)

include hF hs

/-- The points of the curves in a frame are those of the two axes. -/
lemma image_inter_range :
    CurveDiagram.image ⟨n, isArc, fun i => Φ i s, hT s⟩ ∩ range (φ s) = φ s '' crossingShape := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hy, z, rfl⟩
    obtain ⟨i, r, hr, hi⟩ := mem_iUnion.1 hy
    obtain ⟨m, p, w, rfl, hw, e⟩ := hF.exists_axis s hs i r hr ⟨z, hi.symm⟩
    refine ⟨axisPoint m p, by fin_cases m <;> simp [crossingShape, axisPoint], ?_⟩
    rw [hF.axis_eq s hs, ← e, (hT s).apply_add_int hw]
    exact hi
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_iUnion.2 ?_, mem_range_self _⟩
    obtain ⟨m, p, rfl⟩ : ∃ m p, axisPoint m p = z := by
      rcases mul_eq_zero.1 (show z 0 * z 1 = 0 from hz) with h0 | h0
      · exact ⟨1, z 1, by ext q; fin_cases q <;> simp [axisPoint, h0]⟩
      · exact ⟨0, z 0, by ext q; fin_cases q <;> simp [axisPoint, h0]⟩
    refine ⟨k m, _, innerDomain_subset _ (hF.mem_innerDomain s hs m _ ?_),
      (hF.axis_eq s hs m p).symm⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hF.radius_pos]
    nlinarith [hF.radius_pos, Real.pi_le_four, abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan p,
      Real.arctan_lt_pi_div_two p⟩]

/-- The windows of a frame are crossing windows. -/
lemma isCrossingWindow :
    CurveDiagram.IsCrossingWindow ⟨n, isArc, fun i => Φ i s, hT s⟩ (φ s) :=
  ⟨hF.isPlanarWindow s hs, by
    rw [image_inter (hF.isPlanarWindow s hs).2.1, ← hF.image_inter_range hT hs, inter_assoc,
      inter_eq_right.2 (image_subset_range _ _)]⟩

/-- The only crossing in a frame is its centre. -/
lemma crossingPoints_inter_range :
    CurveDiagram.crossingPoints ⟨n, isArc, fun i => Φ i s, hT s⟩ ∩ range (φ s) = {φ s 0} := by
  have hinj := (hF.isPlanarWindow s hs).2.1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨i, j, r, hr, r', hr', e, e', hne⟩, z, rfl⟩
    obtain ⟨m, p, w, rfl, hw, ep⟩ :=
      hF.exists_axis s hs i r (innerDomain_subset _ hr) ⟨z, e.symm⟩
    obtain ⟨m', p', w', rfl, hw', ep'⟩ :=
      hF.exists_axis s hs j r' (innerDomain_subset _ hr') ⟨z, e'.symm⟩
    have hz : axisPoint m p = z :=
      hinj (by rw [hF.axis_eq s hs, ← ep, (hT s).apply_add_int hw]; exact e)
    have hz' : axisPoint m' p' = z :=
      hinj (by rw [hF.axis_eq s hs, ← ep', (hT s).apply_add_int hw']; exact e')
    have hp := congrArg (fun v => v m) (hz.trans hz'.symm)
    by_cases hm : m = m'
    · subst hm
      simp [axisPoint] at hp
      subst hp
      exact absurd ⟨rfl, w - w', by push_cast; linarith⟩ hne
    · simp [axisPoint, hm] at hp
      subst hp
      refine congrArg (φ s) ?_
      rw [← hz]
      simp [axisPoint]
  · rintro _ rfl
    refine ⟨⟨k 0, k 1, a 0 s, hF.mem_innerDomain s hs 0 _ (by simp [hF.radius_pos]), a 1 s,
      hF.mem_innerDomain s hs 1 _ (by simp [hF.radius_pos]), ?_, ?_, ?_⟩, mem_range_self _⟩
    · rw [show (0 : EuclideanSpace ℝ (Fin 2)) = axisPoint 0 0 by
        ext q; fin_cases q <;> simp [axisPoint], hF.axis_eq s hs]
      simp
    · rw [show (0 : EuclideanSpace ℝ (Fin 2)) = axisPoint 1 0 by
        ext q; fin_cases q <;> simp [axisPoint], hF.axis_eq s hs]
      simp
    · rintro ⟨hk, z, hz⟩
      have hz0 : isArc (k 0) = true → z = 0 := fun hA => by
        have h0 := hF.mem_innerDomain s hs 0 (a 0 s) (by simp [hF.radius_pos])
        have h1 := hF.mem_innerDomain s hs 1 (a 1 s) (by simp [hF.radius_pos])
        rw [hA] at h0
        rw [← hk, hA] at h1
        have h2 : ((z : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.2, h0.1]
        have h3 : (((-1) : ℤ) : ℝ) < z := by push_cast; linarith [h1.1, h0.2]
        rw [Int.cast_lt] at h2 h3
        omega
      exact Fin.zero_ne_one (hF.axis_param_unique hT hs hk (p := 0) (q := 0) hz0
        (by simp [hz])).1

end IsCrossingFrame

/-- Near each time a crossing has a frame inside a given neighbourhood. -/
theorem exists_crossingFrame_family {i j : Fin n} {s₀ t u : ℝ} (ht : t ∈ innerDomain (isArc i))
    (hu : u ∈ innerDomain (isArc j)) (he : Φ j s₀ u = Φ i s₀ t)
    (hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k)) {U : Set S.carrier} (hU : U ∈ 𝓝 (Φ i s₀ t)) :
    ∃ ε > 0, ∃ (φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier) (k : Fin 2 → Fin n)
      (a : Fin 2 → ℝ → ℝ) (ρ : ℝ),
      IsCrossingFrame isArc Φ (ball s₀ ε) φ k a ρ ∧ φ s₀ 0 = Φ i s₀ t ∧
      ∀ s ∈ ball s₀ ε, range (φ s) ⊆ U := by
  obtain ⟨F, τ, hF, hF0, hinj, hτev, hτ0, hax⟩ := exists_strand_coordinates hΦ hT ht hu he hne
  obtain ⟨hxi, hxm⟩ := (hT s₀).2.2.2.2.1 i t ht
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, hinj', hwin⟩ := exists_windowFamily hxi hxm hF hF0 hinj hU
  set e := extChartAt (𝓡∂ 2) (Φ i s₀ t)
  obtain ⟨ε₂, hε₂, δ₂, hδ₂, hax'⟩ := eventually_prod_openBox hax
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsymm : ContinuousAt (fun q => (q.1, e.symm (F q))) (s₀, 0) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt_symm (Φ i s₀ t)).comp_of_eq
      hF.self_of_nhds.continuousAt hF0)
  obtain ⟨ε₃, hε₃, δ₃, hδ₃, hnear⟩ := eventually_prod_openBox (hsymm.eventually
    (p := fun q => ∀ k, ∀ r ∈ paramDomain (isArc k), Φ k q.1 r = q.2 → ∃ m : ℤ,
      (k = i ∧ |r + m - t| < δ / 2 ∧ Φ i q.1 (r + m) = q.2) ∨
        (k = j ∧ |r + m - u| < δ / 2 ∧ Φ j q.1 (r + m) = q.2))
    (by
      show ∀ᶠ y in 𝓝 (s₀, e.symm (F (s₀, 0))), _
      rw [hF0, e.left_inv (mem_extChartAt_source _)]
      exact eventually_forall_near_crossing hΦ hT ht hu he hne (half_pos hδ)))
  obtain ⟨ε₄, hε₄, hτn⟩ : ∃ ε₄ > 0, ∀ s ∈ ball s₀ ε₄, (|(τ s).1 - t| < δ / 2 ∧
      |(τ s).2 - u| < δ / 2) ∧ ContDiffAt ℝ ∞ τ s ∧ ¬(i = j ∧ ∃ k : ℤ, (τ s).2 = (τ s).1 + k) :=
    have hτ := hτev.self_of_nhds.1.continuousAt
    Metric.eventually_nhds_iff.1 (Filter.Eventually.and
      (((hτ.fst.eventually_mem (ball_mem_nhds _ (half_pos hδ))).and
      (hτ.snd.eventually_mem (ball_mem_nhds _ (half_pos hδ)))).mono fun s h => by
        simpa [Real.dist_eq, hτ0] using h) hτev)
  set ρ := min δ δ₃ / 2
  have hρ : 0 < ρ := half_pos (lt_min hδ hδ₃)
  have hρδ : 2 * ρ ≤ δ ∧ 2 * ρ ≤ δ₃ := by
    constructor <;> linarith [min_le_left δ δ₃, min_le_right δ δ₃, show 2 * ρ = min δ δ₃ by
      simp [ρ]; ring]
  obtain ⟨σ, hσ, hjoint, hplanar⟩ := hwin ρ hρ (hρδ.1.trans (min_le_left _ _))
  set ε := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hball : ∀ s ∈ ball s₀ ε, s ∈ ball s₀ ε₁ ∧ s ∈ ball s₀ ε₂ ∧ s ∈ ball s₀ ε₃ ∧
      s ∈ ball s₀ ε₄ := fun s hs => by
    simp only [mem_ball, ε, lt_min_iff] at hs ⊢
    tauto
  let R := squeeze ρ
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier := fun s z => e.symm (F (s, R z))
  have hRδ : ∀ z, R z ∈ openBox δ := squeeze_mem_openBox hρ hρδ.1
  have hax'' : ∀ s ∈ ball s₀ ε, ∀ w ∈ openBox δ, _ := fun s hs w hw =>
    hax' s (hball s hs).2.1 w fun m => (hw m).trans_le (min_le_right _ _)
  have hinj'' : ∀ s ∈ ball s₀ ε, InjOn (fun w => e.symm (F (s, w))) (openBox δ) :=
    fun s hs => (hinj' s (hball s hs).1).mono fun w hw m => (hw m).trans_le (min_le_left _ _)
  -- every point of the diagrams in the window is on one of the two axes
  have himg : ∀ s ∈ ball s₀ ε, ∀ z k, ∀ r ∈ paramDomain (isArc k), Φ k s r = ψ s z →
      ∃ m : ℤ, (k = i ∧ R z = planePoint (r + m - (τ s).1) 0) ∨
        (k = j ∧ R z = planePoint 0 (r + m - (τ s).2)) := by
    intro s hs z k r hr hk
    obtain ⟨-, -, hs3, hs4⟩ := hball s hs
    obtain ⟨⟨hs1, hs2⟩, -⟩ := hτn s hs4
    obtain ⟨m, ⟨rfl, hm, e'⟩ | ⟨rfl, hm, e'⟩⟩ :=
      hnear s hs3 (R z) (squeeze_mem_openBox hρ hρδ.2 z) k r hr hk
    · have hw : planePoint (r + m - (τ s).1) 0 ∈ openBox δ := planePoint_mem_openBox.2
        ⟨by rw [abs_lt] at hm hs1 ⊢; constructor <;> linarith, by simpa using hδ⟩
      refine ⟨m, .inl ⟨rfl, hinj'' s hs (hRδ z) hw ?_⟩⟩
      exact ((hax'' s hs _ hw).2.2.1 (by simp)).trans (by simpa using e') |>.symm
    · have hw : planePoint 0 (r + m - (τ s).2) ∈ openBox δ := planePoint_mem_openBox.2
        ⟨by simpa using hδ, by rw [abs_lt] at hm hs2 ⊢; constructor <;> linarith⟩
      refine ⟨m, .inr ⟨rfl, hinj'' s hs (hRδ z) hw ?_⟩⟩
      exact ((hax'' s hs _ hw).2.2.2 (by simp)).trans (by simpa using e') |>.symm
  have hR0 : ∀ z m, R z m = ρ * Real.arctan (z m) := squeeze_apply ρ
  have hε0 : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
  let k₀ : Fin 2 → Fin n := ![i, j]
  let a₀ : Fin 2 → ℝ → ℝ := ![fun s => (τ s).1, fun s => (τ s).2]
  -- the axes run along the strands
  have hinner : ∀ s ∈ ball s₀ ε, ∀ m r, |r - a₀ m s| < 2 * ρ → r ∈ innerDomain (isArc (k₀ m)) :=
    fun s hs m r hr => by
      have hr' : |r - a₀ m s| < δ := hr.trans_le hρδ.1
      fin_cases m
      · simpa [k₀, a₀] using (hax'' s hs (planePoint (r - (τ s).1) 0)
          (planePoint_mem_openBox.2 ⟨hr', by simpa using hδ⟩)).1
      · simpa [k₀, a₀] using (hax'' s hs (planePoint 0 (r - (τ s).2))
          (planePoint_mem_openBox.2 ⟨by simpa using hδ, hr'⟩)).2.1
  have haxis : ∀ s ∈ ball s₀ ε, ∀ m p,
      ψ s (axisPoint m p) = Φ (k₀ m) s (a₀ m s + ρ * Real.arctan p) := fun s hs m p => by
    obtain ⟨-, -, h9, h10⟩ := hax'' s hs (R (axisPoint m p)) (hRδ _)
    fin_cases m
    · simpa [k₀, a₀, ψ, hR0, axisPoint] using h9 (by simp [hR0, axisPoint])
    · simpa [k₀, a₀, ψ, hR0, axisPoint] using h10 (by simp [hR0, axisPoint])
  have hexists : ∀ s ∈ ball s₀ ε, ∀ l, ∀ r ∈ paramDomain (isArc l), Φ l s r ∈ range (ψ s) →
      ∃ (m : Fin 2) (p : ℝ) (w : ℤ), l = k₀ m ∧ (isArc l = true → w = 0) ∧
        r + w = a₀ m s + ρ * Real.arctan p := by
    rintro s hs l r hr ⟨z, hz⟩
    obtain ⟨w, hw⟩ := himg s hs z l r hr hz.symm
    have key : ∀ m p, l = k₀ m → r + w = a₀ m s + ρ * Real.arctan p →
        ∃ (m : Fin 2) (p : ℝ) (w : ℤ), l = k₀ m ∧ (isArc l = true → w = 0) ∧
          r + w = a₀ m s + ρ * Real.arctan p := by
      rintro m p rfl e
      refine ⟨m, p, w, rfl, fun hA => ?_, e⟩
      have hmem := hinner s hs m (r + w) (by
        rw [e, add_sub_cancel_left, abs_mul, abs_of_pos hρ]
        nlinarith [Real.pi_le_four, abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan p,
          Real.arctan_lt_pi_div_two p⟩])
      rw [hA] at hmem hr
      have h2 : ((w : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hmem.2, hr.1]
      have h3 : (((-1) : ℤ) : ℝ) < w := by push_cast; linarith [hmem.1, hr.2]
      rw [Int.cast_lt] at h2 h3
      omega
    rcases hw with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine key 0 (z 0) rfl ?_
      have := congrArg (fun v => v 0) h
      simp [hR0] at this
      show r + w = (τ s).1 + _
      linarith
    · refine key 1 (z 1) rfl ?_
      have := congrArg (fun v => v 1) h
      simp [hR0] at this
      show r + w = (τ s).2 + _
      linarith
  have hasm : ∀ m, ContDiffOn ℝ ∞ (a₀ m) (ball s₀ ε) := fun m s hs => by
    have h := (hτn s (hball s hs).2.2.2).2.1
    fin_cases m
    exacts [h.fst.contDiffWithinAt, h.snd.contDiffWithinAt]
  have h00 : ψ s₀ 0 = Φ i s₀ t := by
    rw [show (0 : EuclideanSpace ℝ (Fin 2)) = axisPoint 0 0 by
        ext q; fin_cases q <;> simp [axisPoint],
      haxis s₀ (mem_ball_self hε0)]
    simp [k₀, a₀, hτ0]
  have hsub := prod_mono (fun s hs => (hball s hs).1)
    (subset_refl (univ : Set (EuclideanSpace ℝ (Fin 2))))
  rcases hσ with rfl | rfl
  · exact ⟨ε, hε0, ψ, k₀, a₀, ρ, ⟨hρ, hjoint.mono hsub, hasm,
      fun s hs => (hplanar s (hball s hs).1).1, hinner, haxis, hexists⟩, h00,
      fun s hs => (hplanar s (hball s hs).1).2⟩
  -- with the axes interchanged the strands change places
  · have hax0 : ∀ (m : Fin 2) (p : ℝ), swapPlane (axisPoint m p) = axisPoint (1 - m) p :=
      fun m p => by ext q; fin_cases m <;> fin_cases q <;> simp [swapPlane, axisPoint]
    refine ⟨ε, hε0, fun s => ψ s ∘ swapPlane, fun m => k₀ (1 - m), fun m => a₀ (1 - m), ρ,
      ⟨hρ, hjoint.mono hsub, fun m => hasm _, fun s hs => (hplanar s (hball s hs).1).1,
        fun s hs m => hinner s hs _, fun s hs m p => by simp [hax0, haxis s hs],
        fun s hs l r hr hl => ?_⟩, ?_, fun s hs => (hplanar s (hball s hs).1).2⟩
    · obtain ⟨m, p, w, e1, e2, e3⟩ := hexists s hs l r hr (range_comp_subset_range _ _ hl)
      exact ⟨1 - m, p, w, by simpa using e1, e2, by simpa using e3⟩
    · show ψ s₀ (swapPlane 0) = _
      rw [show swapPlane 0 = 0 by ext q; fin_cases q <;> simp [swapPlane], h00]

omit hΦ hT in
/-- A crossing of a family of diagrams has a crossing frame for nearby times. -/
theorem CurveDiagram.IsFamilyFrom.exists_crossingFrame {D : CurveDiagram S}
    {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier} (h : D.IsFamilyFrom Φ) {s₀ : ℝ} {x : S.carrier}
    (hx : x ∈ crossingPoints ⟨D.numCurves, D.isArc, fun i => Φ i s₀, h.2.1 s₀⟩)
    {U : Set S.carrier} (hU : U ∈ 𝓝 x) :
    ∃ ε > 0, ∃ (φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier) (k : Fin 2 → Fin D.numCurves)
      (a : Fin 2 → ℝ → ℝ) (ρ : ℝ),
      IsCrossingFrame D.isArc Φ (ball s₀ ε) φ k a ρ ∧ φ s₀ 0 = x ∧
      ∀ s ∈ ball s₀ ε, range (φ s) ⊆ U := by
  obtain ⟨i, j, t, ht, u, hu, rfl, e, hne⟩ := hx
  exact exists_crossingFrame_family h.1 h.2.1 ht hu e hne hU

omit hΦ hT in
/-- A crossing of a diagram has a frame, standing still, in every neighbourhood. -/
theorem CurveDiagram.exists_crossingFrame {D : CurveDiagram S} {x : S.carrier}
    (hx : x ∈ D.crossingPoints) {U : Set S.carrier} (hU : U ∈ 𝓝 x) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (k : Fin 2 → Fin D.numCurves)
      (a : Fin 2 → ℝ) (ρ : ℝ),
      IsCrossingFrame D.isArc (fun i _ => D.curve i) univ (fun _ => φ) k (fun m _ => a m) ρ ∧
      φ 0 = x ∧ range φ ⊆ U := by
  have h : D.IsFamilyFrom fun i _ => D.curve i :=
    ⟨fun i => (D.isTransverse.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ hp => hp.2,
      fun _ => D.isTransverse, fun _ => eqOn_refl _ _⟩
  obtain ⟨ε, hε, φ, k, a, ρ, hF, h0, hU'⟩ := h.exists_crossingFrame (s₀ := 0) hx hU
  have h00 : (0 : ℝ) ∈ ball (0 : ℝ) ε := mem_ball_self hε
  exact ⟨φ 0, k, fun m => a m 0, ρ, ⟨hF.radius_pos,
    ((hF.isPlanarWindow 0 h00).1.comp contMDiff_snd).contMDiffOn, fun _ => contDiffOn_const,
    fun _ _ => hF.isPlanarWindow 0 h00, fun _ _ => hF.mem_innerDomain 0 h00,
    fun _ _ => hF.axis_eq 0 h00, fun _ _ => hF.exists_axis 0 h00⟩, h0, hU' 0 h00⟩

omit hΦ hT in
/-- A crossing of a diagram has crossing windows in every neighbourhood. -/
theorem CurveDiagram.exists_isCrossingWindow {D : CurveDiagram S} {x : S.carrier}
    (hx : x ∈ D.crossingPoints) {U : Set S.carrier} (hU : U ∈ 𝓝 x) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → S.carrier, D.IsCrossingWindow φ ∧ φ 0 = x ∧
      range φ ⊆ U ∧ D.crossingPoints ∩ range φ = {x} := by
  obtain ⟨φ, k, a, ρ, hF, h0, h2⟩ := exists_crossingFrame hx hU
  exact ⟨φ, hF.isCrossingWindow (fun _ => D.isTransverse) (mem_univ (0 : ℝ)), h0, h2,
    (hF.crossingPoints_inter_range (fun _ => D.isTransverse) (mem_univ (0 : ℝ))).trans (by rw [h0])⟩

end Canon.MarkedSurface

end
