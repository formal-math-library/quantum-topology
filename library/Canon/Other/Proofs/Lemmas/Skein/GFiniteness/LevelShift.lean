import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Straightening graphs of functions across a level

Finitely many disjoint graphs `q = cᵢ(r)` over a short interval of the first coordinate `r` of
space, with a transverse vector at each, are carried by motions of space that keep the first
coordinate, and are supported over the interval inside the open square, to straight lines through
given points, each vector going to a positive or negative multiple of the first plane axis as
prescribed.
-/

noncomputable section

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Level

/-- The plane of a level. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point of space at the level `r` over the plane point `q`. -/
def join (r : ℝ) (q : Plane) : EuclideanSpace ℝ (Fin 3) := !₂[r, q 0, q 1]

/-- The plane point of a point of space. -/
def across : EuclideanSpace ℝ (Fin 3) →L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 1, EuclideanSpace.proj 2])

/-- The coordinates of the plane point. -/
lemma across_apply (x : EuclideanSpace ℝ (Fin 3)) : across x = !₂[x 1, x 2] := by
  ext i; fin_cases i <;> simp [across]

/-- The plane point of a joined point. -/
@[simp] lemma across_join (r : ℝ) (q : Plane) : across (join r q) = q := by
  ext i; fin_cases i <;> simp [across_apply, join]

/-- The level of a joined point. -/
@[simp] lemma join_zero (r : ℝ) (q : Plane) : join r q 0 = r := by simp [join]

/-- A point is joined from its level and its plane point. -/
lemma join_across (x : EuclideanSpace ℝ (Fin 3)) : join (x 0) (across x) = x := by
  ext i; fin_cases i <;> simp [across_apply, join]

/-- Joining is smooth. -/
lemma contDiff_join : ContDiff ℝ ∞ fun p : ℝ × Plane => join p.1 p.2 :=
  contDiff_piLp' 2 fun i => by fin_cases i <;> simp [join] <;> fun_prop

/-- The velocity of a graph over the levels. -/
lemma hasDerivAt_join {c : ℝ → Plane} {d : Plane} {t : ℝ} (h : HasDerivAt c d t) :
    HasDerivAt (fun r => join r (c r)) (join 1 d) t := by
  have hk : ∀ k : Fin 2, HasDerivAt (fun r => c r k) (d k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t h
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
    (f := fun r : ℝ => ![r, c r 0, c r 1]) t
    ((hasDerivAt_pi (φ' := ![1, d 0, d 1])).2 fun k => ?_))
  fin_cases k
  · exact hasDerivAt_id' t
  · exact hk 0
  · exact hk 1

/-- The points over a closed interval and a set of the plane. -/
def columns (a b : ℝ) (D : Set Plane) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun p : ℝ × Plane => join p.1 p.2) '' Icc a b ×ˢ D

/-- The columns over a compact set are compact. -/
lemma isCompact_columns (a b : ℝ) {D : Set Plane} (hD : IsCompact D) :
    IsCompact (columns a b D) :=
  (isCompact_Icc.prod hD).image contDiff_join.continuous

/-- Membership of the columns in coordinates. -/
lemma mem_columns {a b : ℝ} {D : Set Plane} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ columns a b D ↔ x 0 ∈ Icc a b ∧ across x ∈ D :=
  ⟨by rintro ⟨⟨r, q⟩, ⟨hr, hq⟩, rfl⟩; simpa using ⟨hr, hq⟩,
    fun h => ⟨(x 0, across x), h, join_across x⟩⟩

/-- The motion of space that applies to each level a map of the plane. -/
def levelMap (P : ℝ → Plane → Plane) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  join (x 0) (P (x 0) (across x))

/-- A smooth family of injective immersions of the plane gives a supported diffeotopy of space. -/
lemma isSupportedDiffeotopic_levelMap {P : ℝ → ℝ → Plane → Plane}
    (hP : ContDiff ℝ ∞ fun p : ℝ × ℝ × Plane => P p.1 p.2.1 p.2.2) (hinj : ∀ s r, Injective (P s r))
    (himm : ∀ s r q, Injective (fderiv ℝ (P s r) q)) (h0 : ∀ r q, P 0 r q = q) {a b : ℝ}
    {D : Set Plane} (hsupp : ∀ s r q, r ∉ Icc a b ∨ q ∉ D → P s r q = q) :
    ∃ g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ s, g s = levelMap (P s)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2) ∧
      (∀ s x, x ∉ columns a b D → g s x = x) ∧ (∀ x, g 0 x = x) ∧ (∀ s, Injective (g s)) ∧
      ∀ s x, Injective (fderiv ℝ (g s) x) := by
  have hsm : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => levelMap (P p.1) p.2) := by
    have hr : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 0 := by fun_prop
    exact contDiff_join.comp (hr.prodMk (hP.comp (contDiff_fst.prodMk
      (hr.prodMk (across.contDiff.comp contDiff_snd)))))
  refine ⟨fun s => levelMap (P s), fun _ => rfl, hsm, fun s x hx => ?_, fun x => ?_,
    fun s x y h => ?_, fun s x => ?_⟩
  · rw [mem_columns, not_and_or] at hx
    simp only [levelMap, hsupp s _ _ hx, join_across]
  · simp only [levelMap, h0, join_across]
  · have h1 : x 0 = y 0 := by simpa [levelMap] using congrArg (fun z => z 0) h
    have h2 : P s (x 0) (across x) = P s (y 0) (across y) := by
      simpa [levelMap] using congrArg across h
    rw [← h1] at h2
    rw [← join_across x, ← join_across y, hinj s _ h2, h1]
  refine (injective_iff_map_eq_zero (fderiv ℝ (levelMap (P s)) x)).2 fun v hv => ?_
  have hd : DifferentiableAt ℝ (levelMap (P s)) x :=
    ((hsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x :)
  have hv0 : v 0 = 0 := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    have he : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ∘ levelMap (P s)) =
        fun z => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z := funext fun z => by simp [levelMap]
    rw [he, ContinuousLinearMap.fderiv] at h
    simpa [hv] using DFunLike.congr_fun h v
  have hPd : DifferentiableAt ℝ (P s (x 0)) (across x) :=
    ((hP.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      (by simp) _ :)
  have hline : ∀ r : ℝ, (x + r • v) 0 = x 0 := fun r => by simp [hv0]
  have h1 : HasDerivAt (fun r : ℝ => levelMap (P s) (x + r • v)) 0 0 := by
    rw [← hv]
    exact hd.hasFDerivAt.hasLineDerivAt v
  have h2 : HasDerivAt (fun r : ℝ => across (levelMap (P s) (x + r • v)))
      (fderiv ℝ (P s (x 0)) (across x) (across v)) 0 := by
    have hl : HasDerivAt (fun r : ℝ => across x + r • across v) (across v) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (across v)).const_add (across x)
    refine (hPd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).congr_of_eventuallyEq
      (.of_forall fun r => ?_)
    simp [levelMap, hline r]
  have h3 : fderiv ℝ (P s (x 0)) (across x) (across v) = 0 :=
    h2.unique (by simpa [Function.comp_def] using across.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
  have h4 : across v = 0 := himm s _ _ (h3.trans (map_zero _).symm)
  ext i
  fin_cases i
  · exact hv0
  · simpa [across_apply] using congrArg (fun z : Plane => z 0) h4
  · simpa [across_apply] using congrArg (fun z : Plane => z 1) h4

/-- Finitely many short moves of distinct points of an open set, given by functions vanishing at a
level, are made by one motion over a short interval. -/
theorem exists_shear {ι : Type*} [Finite ι] {t δ₀ : ℝ} (hδ₀ : 0 < δ₀) {c : ι → ℝ → Plane}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (Ioo (t - δ₀) (t + δ₀))) (hinj : Injective fun i => c i t)
    {Q : Set Plane} (hQ : IsOpen Q) (hcQ : ∀ i, c i t ∈ Q) :
    ∃ (G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (D : Set Plane) (δ : ℝ),
      0 < δ ∧ δ < δ₀ / 2 ∧ IsCompact D ∧ D ⊆ Q ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => G p.1 p.2) ∧
      (∀ s x, x ∉ columns (t - δ₀ / 2) (t + δ₀ / 2) D → G s x = x) ∧ (∀ x, G 0 x = x) ∧
      (∀ s, Injective (G s)) ∧ (∀ s x, Injective (fderiv ℝ (G s) x)) ∧
      (∀ s x, G s x 0 = x 0) ∧
      ∀ i, ∀ r, |r - t| ≤ δ → G 1 (join r (c i r)) = join r (c i t) := by
  classical
  have := Fintype.ofFinite ι
  -- separate balls about the points
  obtain ⟨η, hη, hsep, hball⟩ : ∃ η > 0, (∀ i j, i ≠ j → 4 * η < dist (c i t) (c j t)) ∧
      ∀ i, closedBall (c i t) (2 * η) ⊆ Q := by
    have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → 4 * η < dist (c i t) (c j t) :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i = j
        · simp [hij]
        · have : (0 : ℝ) < dist (c i t) (c j t) := dist_pos.2 (hinj.ne hij)
          filter_upwards [(continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero (4 : ℝ))
            |>.eventually (eventually_lt_nhds this)] with η hη _
          exact hη
    have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i, closedBall (c i t) (2 * η) ⊆ Q := eventually_all.2 fun i => by
      obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.1 hQ _ (hcQ i)
      filter_upwards [(continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero (2 : ℝ))
        |>.eventually (eventually_lt_nhds hr)] with η hη
      exact (closedBall_subset_ball hη).trans hrQ
    obtain ⟨η, ⟨hη1, hη2⟩, hpos⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨η, hpos, hη1, hη2⟩
  set D : Set Plane := ⋃ i, closedBall (c i t) (2 * η)
  let ψ : ∀ i, ContDiffBump (c i t) := fun i => ⟨η, 2 * η, hη, by linarith⟩
  -- the bump derivatives are bounded
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ i q, ‖fderiv ℝ (ψ i) q‖ ≤ B := by
    have h : ∀ i, ∃ B : ℝ, ∀ q, ‖fderiv ℝ (ψ i) q‖ ≤ B := fun i =>
      (((ψ i).contDiff (n := ⊤)).continuous_fderiv (by simp)).bounded_above_of_compact_support
        ((ψ i).hasCompactSupport.fderiv ℝ)
    choose B hB using h
    exact ⟨∑ i, |B i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i q => (hB i q).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)))⟩
  -- displacements are short near the level
  obtain ⟨δ, hδ, hδ₀', hshort⟩ : ∃ δ > 0, δ < δ₀ / 4 ∧ ∀ i, ∀ r, |r - t| ≤ 2 * δ →
      ‖c i t - c i r‖ ≤ η ∧ B * ‖c i t - c i r‖ ≤ 1 / 2 := by
    have hev : ∀ᶠ r in 𝓝 t, ∀ i, ‖c i t - c i r‖ ≤ η ∧ B * ‖c i t - c i r‖ ≤ 1 / 2 :=
      eventually_all.2 fun i => by
        have hca : ContinuousAt (c i) t := ((hc i).continuousOn).continuousAt
          (Ioo_mem_nhds (by linarith) (by linarith))
        have h0 : Tendsto (fun r => ‖c i t - c i r‖) (𝓝 t) (𝓝 0) := by
          simpa using ((continuousAt_const (y := c i t)).sub hca).norm.tendsto
        have h1 := h0.eventually (eventually_le_nhds hη)
        have h2 := (h0.const_mul B).eventually
          (eventually_le_nhds (show B * 0 < 1 / 2 by norm_num))
        exact h1.and h2
    obtain ⟨r, hr, hrev⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (r / 3) (δ₀ / 5), lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), fun i r' hr' => hrev ?_ i⟩
    rw [Real.dist_eq]
    linarith [min_le_left (r / 3) (δ₀ / 5)]
  let χ : ContDiffBump t := ⟨δ, 2 * δ, hδ, by linarith⟩
  -- the displacements, cut off
  set X : ι → ℝ → Plane := fun i r => χ r • (c i t - c i r)
  have hXs : ∀ i, ContDiff ℝ ∞ (X i) := fun i => by
    refine contDiff_iff_contDiffAt.2 fun r => ?_
    by_cases hr : r ∈ tsupport χ
    · rw [χ.tsupport_eq, mem_closedBall, Real.dist_eq] at hr
      have hIoo : r ∈ Ioo (t - δ₀) (t + δ₀) := by
        obtain ⟨h1, h2⟩ := abs_le.1 hr
        constructor <;> linarith [show χ.rOut = 2 * δ from rfl]
      exact χ.contDiff.contDiffAt.smul
        (contDiffAt_const.sub ((hc i).contDiffAt (isOpen_Ioo.mem_nhds hIoo)))
    · refine (contDiffAt_const (c := (0 : Plane))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hr] with z hz
      simp [X, image_eq_zero_of_notMem_tsupport hz]
  have hXb : ∀ i r, B * ‖X i r‖ ≤ 1 / 2 ∧ ‖X i r‖ ≤ η := fun i r => by
    rcases le_or_gt (|r - t|) (2 * δ) with h | h
    · have hχ : ‖χ r‖ ≤ 1 := by rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
      have hle : ‖X i r‖ ≤ ‖c i t - c i r‖ := by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hχ
      exact ⟨(mul_le_mul_of_nonneg_left hle hB0).trans (hshort i r h).2,
        hle.trans (hshort i r h).1⟩
    · have : χ r = 0 := χ.zero_of_le_dist (by rw [Real.dist_eq]; exact h.le)
      simp [X, this, hη.le]
  have hout : ∀ i r, r ∉ Icc (t - δ₀ / 2) (t + δ₀ / 2) → X i r = 0 := fun i r hr => by
    have h : 2 * δ ≤ |r - t| := by
      by_contra h
      obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 h)
      exact hr ⟨by linarith, by linarith⟩
    simp [X, χ.zero_of_le_dist (show χ.rOut ≤ dist r t by rw [Real.dist_eq]; exact h)]
  let τ : ℝ → ℝ := Real.smoothTransition
  set Y : ℝ → ℝ → Plane → Plane := fun s r q => ∑ i, ψ i q • (τ s • X i r)
  have hYs : ContDiff ℝ ∞ fun p : ℝ × ℝ × Plane => Y p.1 p.2.1 p.2.2 :=
    ContDiff.sum fun i _ => ((ψ i).contDiff.comp (contDiff_snd.comp contDiff_snd)).smul
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        ((hXs i).comp (contDiff_fst.comp contDiff_snd)))
  have hzero : ∀ i q, 2 * η ≤ dist q (c i t) → ψ i q = 0 := fun i q h => (ψ i).zero_of_le_dist h
  have hYout : ∀ s r q, r ∉ Icc (t - δ₀ / 2) (t + δ₀ / 2) ∨ q ∉ D → Y s r q = 0 := by
    intro s r q h
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases h with h | h
    · simp [hout i r h]
    · rw [hzero i q (le_of_lt (not_le.1 fun h' => h (mem_iUnion.2 ⟨i, h'⟩))), zero_smul]
  -- the displacement is a contraction
  have hYd : ∀ s r q, ‖fderiv ℝ (Y s r) q‖ ≤ 1 / 2 := fun s r q => by
    have hd : ∀ i, HasFDerivAt (fun q => ψ i q • (τ s • X i r))
        ((fderiv ℝ (ψ i) q).smulRight (τ s • X i r)) q := fun i =>
      (((ψ i).contDiff (n := ⊤)).differentiable (by simp) q).hasFDerivAt.smul_const _
    rw [show Y s r = fun q => ∑ i, ψ i q • (τ s • X i r) from rfl,
      (HasFDerivAt.fun_sum fun i _ => hd i).fderiv]
    by_cases hall : ∀ i, fderiv ℝ (ψ i) q = 0
    · simp [hall]
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hnear : ∀ j, fderiv ℝ (ψ j) q ≠ 0 → dist q (c j t) ≤ 2 * η := fun j hj => by
      by_contra hfar
      refine hj ?_
      have hev : ψ j =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
          (eventually_gt_nhds (not_le.1 hfar))] with z hz
        exact hzero j z (le_of_lt hz)
      rw [hev.fderiv_eq, fderiv_fun_const]
      rfl
    rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)]
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
      refine le_trans ?_ (hXb i r).1
      refine mul_le_mul (hB i q) (mul_le_of_le_one_left (norm_nonneg _) ?_) (by positivity) hB0
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
      exact Real.smoothTransition.le_one s
    · by_contra hne
      have hj : fderiv ℝ (ψ j) q ≠ 0 := fun h => hne (by simp [h])
      linarith [hsep j i hji, dist_triangle_left (c j t) (c i t) q, hnear i hi, hnear j hj]
  have hYdiff : ∀ s r, Differentiable ℝ (Y s r) := fun s r =>
    ((hYs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      (by simp) :)
  set P : ℝ → ℝ → Plane → Plane := fun s r q => q + Y s r q
  have hPinj : ∀ s r, Injective (P s r) := fun s r p q h => by
    have hl : ‖Y s r p - Y s r q‖ ≤ 1 / 2 * ‖p - q‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hYdiff s r z)
        (fun z _ => hYd s r z) (mem_univ _) (mem_univ _)
    have he : Y s r p - Y s r q = -(p - q) := by
      simp only [P] at h
      linear_combination (norm := module) h
    rw [he, norm_neg] at hl
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  have hPimm : ∀ s r q, Injective (fderiv ℝ (P s r) q) := fun s r q => by
    have hPd : HasFDerivAt (P s r) (ContinuousLinearMap.id ℝ Plane + fderiv ℝ (Y s r) q) q :=
      (hasFDerivAt_id q).add (hYdiff s r q).hasFDerivAt
    rw [hPd.fderiv]
    refine (injective_iff_map_eq_zero (ContinuousLinearMap.id ℝ Plane + fderiv ℝ (Y s r) q)).2
      fun v hv => norm_le_zero_iff.1 ?_
    have h1 : v = -(fderiv ℝ (Y s r) q v) := eq_neg_of_add_eq_zero_left hv
    have h2 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
      conv_lhs => rw [h1, norm_neg]
      exact ((fderiv ℝ (Y s r) q).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hYd s r q) (norm_nonneg _))
    linarith
  obtain ⟨g, hg, hgs, hgC, hg0, hgi, hgd⟩ := isSupportedDiffeotopic_levelMap
    (P := P) ((contDiff_snd.comp contDiff_snd).add hYs) hPinj hPimm
    (fun r q => by simp [P, Y, τ]) (a := t - δ₀ / 2) (b := t + δ₀ / 2) (D := D)
    (fun s r q h => by simp [P, hYout s r q h])
  refine ⟨g, D, δ, hδ, by linarith, isCompact_iUnion fun i => isCompact_closedBall _ _,
    iUnion_subset hball, hgs, hgC, hg0, hgi, hgd, fun s x => by simp [hg, levelMap],
    fun i r hr => ?_⟩
  have hdist : dist (c i r) (c i t) ≤ η := by
    rw [dist_eq_norm, norm_sub_rev]; exact (hshort i r (by linarith)).1
  have hY1 : Y 1 r (c i r) = c i t - c i r := by
    show ∑ j, ψ j (c i r) • (τ 1 • X j r) = _
    rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp),
      (ψ i).one_of_mem_closedBall (mem_closedBall.2 hdist)]
    · simp [τ, X, χ.one_of_mem_closedBall (show r ∈ closedBall t χ.rIn by
        rw [mem_closedBall, Real.dist_eq]; exact hr)]
    · rw [hzero j _ ?_, zero_smul]
      linarith [hsep j i hji, dist_triangle_left (c j t) (c i t) (c i r)]
  simp [hg, levelMap, P, hY1]

/-- The open square of a level. -/
def square : Set Plane := {q | |q 0| < 1 ∧ |q 1| < 1}

/-- The plane onto the open square, coordinate by coordinate. -/
def intoSquare (q : Plane) : Plane :=
  !₂[2 / Real.pi * Real.arctan (q 0), 2 / Real.pi * Real.arctan (q 1)]

/-- The derivative of the map onto the square. -/
lemma fderiv_intoSquare (q v : Plane) :
    fderiv ℝ intoSquare q v =
      !₂[2 / Real.pi * (1 / (1 + q 0 ^ 2) * v 0), 2 / Real.pi * (1 / (1 + q 1 ^ 2) * v 1)] := by
  have hs : ContDiff ℝ ∞ intoSquare := contDiff_piLp' 2 fun i => by
    fin_cases i <;> simp [intoSquare] <;>
      exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_piLp_apply (p := 2)))
  have key : ∀ i, HasDerivAt (fun r : ℝ => 2 / Real.pi * Real.arctan (q i + r * v i))
      (2 / Real.pi * (1 / (1 + q i ^ 2) * v i)) 0 := fun i => by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (q i)).arctan).const_mul
      (2 / Real.pi)
  have hl : HasDerivAt (fun r : ℝ => intoSquare (q + r • v)) (!₂[2 / Real.pi * (1 / (1 + q 0 ^ 2) *
      v 0), 2 / Real.pi * (1 / (1 + q 1 ^ 2) * v 1)] : Plane) 0 := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
      (f := fun r : ℝ => ![2 / Real.pi * Real.arctan (q 0 + r * v 0),
        2 / Real.pi * Real.arctan (q 1 + r * v 1)]) (0 : ℝ) (hasDerivAt_pi.2 fun i => ?_)
      |>.congr_of_eventuallyEq (.of_forall fun r => ?_)
    · fin_cases i
      · exact key 0
      · exact key 1
    · ext i; fin_cases i <;> simp [intoSquare]
  exact (((hs.differentiable (by simp) q).hasFDerivAt.hasLineDerivAt v).lineDeriv).symm.trans
    (HasLineDerivAt.lineDeriv hl)

/-- Distinct points of the square, each with a vector, are carried by a motion of the plane inside
the square to given points, each vector to a positive multiple of the prescribed axis vector. -/
theorem exists_planeMotion {ι : Type*} [Finite ι] {a b : ι → Plane} (ha : Injective a)
    (hb : Injective b) (haS : ∀ i, a i ∈ square) (hbS : ∀ i, b i ∈ square) {v : ι → Plane}
    (hv : ∀ i, v i ≠ 0) {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ Φ : ℝ → Plane → Plane, ∃ D : Set Plane, IsCompact D ∧ D ⊆ square ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => Φ p.1 p.2) ∧ (∀ q, Φ 0 q = q) ∧
      (∀ s, Injective (Φ s)) ∧ (∀ s q, Injective (fderiv ℝ (Φ s) q)) ∧
      (∀ s q, q ∉ D → Φ s q = q) ∧
      ∀ i, Φ 1 (a i) = b i ∧
        ∃ r : ℝ, 0 < r ∧ fderiv ℝ (Φ 1) (a i) (v i) = !₂[σ i * r, 0] := by
  classical
  set e := intoSquare
  have hπ : 0 < 2 / Real.pi := by positivity
  have hes : ContDiff ℝ ∞ e := contDiff_piLp' 2 fun i => by
    fin_cases i <;> simp [e, intoSquare] <;>
      exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_piLp_apply (p := 2)))
  have hinj : Injective e := fun p q h => by
    have h0 := congrArg (fun z : Plane => z 0) h
    have h1 := congrArg (fun z : Plane => z 1) h
    simp [e, intoSquare, Real.pi_ne_zero] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hde : ∀ q, Bijective (fderiv ℝ e q) := fun q => by
    have hi : Injective (fderiv ℝ e q) := (injective_iff_map_eq_zero _).2 fun w hw => by
      rw [fderiv_intoSquare] at hw
      have h0 := congrArg (fun z : Plane => z 0) hw
      have h1 := congrArg (fun z : Plane => z 1) hw
      simp at h0 h1
      ext i
      fin_cases i
      · exact h0.resolve_left (by positivity)
      · exact h1.resolve_left (by positivity)
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ e q).toLinearMap) hi⟩
  have hld : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e := fun q =>
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hes.contMDiff.contMDiffOn
      (mem_univ q) (by rw [mfderiv_eq_fderiv]; exact hde q)
  have hrange : ∀ q, e q ∈ square := fun q => by
    constructor <;>
    · simp only [e, intoSquare, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [abs_mul, abs_of_pos hπ, div_mul_eq_mul_div, div_lt_one Real.pi_pos]
      have key : ∀ x : ℝ, |Real.arctan x| < Real.pi / 2 := fun x =>
        abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
      linarith [key (q 0), key (q 1)]
  have hpre : ∀ p ∈ square, ∃ q, e q = p := fun p hp => by
    have hπ2 : 0 < Real.pi / 2 := by positivity
    refine ⟨!₂[Real.tan (Real.pi / 2 * p 0), Real.tan (Real.pi / 2 * p 1)], ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_lt.1 hp.1, abs_lt.1 hp.2
    ext i
    fin_cases i <;> simp [e, intoSquare] <;>
      rw [Real.arctan_tan (by nlinarith) (by nlinarith)] <;> field_simp
  choose α hα using fun i => hpre _ (haS i)
  choose β hβ using fun i => hpre _ (hbS i)
  choose u hu using fun i => (hde (α i)).2 (v i)
  have hu0 : ∀ i, u i ≠ 0 := fun i h => hv i (by rw [← hu i, h, map_zero])
  -- the germs
  let A : ι → Plane →L[ℝ] Plane := fun i =>
    (EuclideanSpace.proj 0).smulRight (u i) +
      (EuclideanSpace.proj 1).smulRight (!₂[-(u i 1), u i 0] : Plane)
  have hA : ∀ i, 0 < LinearMap.det (A i).toLinearMap := fun i => by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, A]
    by_contra h
    have h0 : u i 0 = 0 := by nlinarith [sq_nonneg (u i 0), sq_nonneg (u i 1)]
    have h1 : u i 1 = 0 := by nlinarith [sq_nonneg (u i 0), sq_nonneg (u i 1)]
    exact hu0 i (by ext k; fin_cases k <;> simp [h0, h1])
  let B : ι → Plane →L[ℝ] Plane := fun i => σ i • ContinuousLinearMap.id ℝ Plane
  have hB : ∀ i, 0 < LinearMap.det (B i).toLinearMap := fun i => by
    rw [show (B i).toLinearMap = σ i • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace_fin]
    rcases hσ i with h | h <;> rw [h] <;> norm_num
  have germ : ∀ (L : Plane →L[ℝ] Plane) (z₀ : Plane), 0 < LinearMap.det L.toLinearMap →
      HasFDerivAt (fun z => z₀ + L z) L 0 ∧
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun z => z₀ + L z) 0 ∧
      PreservesOrientationAt (standardOrientation 2) (standardOrientation 2)
        (fun z => z₀ + L z) 0 := fun L z₀ hL => by
    have hbij : Bijective L := (LinearMap.equivOfDetNeZero L.toLinearMap hL.ne').bijective
    have hd : HasFDerivAt (fun z => z₀ + L z) L 0 := L.hasFDerivAt.const_add z₀
    refine ⟨hd, isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (contDiff_const.add L.contDiff).contMDiff.contMDiffOn (mem_univ _) ?_, ?_⟩
    · rw [mfderiv_eq_fderiv, hd.fderiv]; exact hbij
    · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
      rw [show differential (𝓡 2) (𝓡 2) (fun z => z₀ + L z) 0 = L from
        mfderiv_eq_fderiv.trans hd.fderiv]
      exact hL
  have hαinj : Injective α := fun i j h => ha ((hα i).symm.trans ((congrArg e h).trans (hα j)))
  have hβinj : Injective β := fun i j h => hb ((hβ i).symm.trans ((congrArg e h).trans (hβ j)))
  obtain ⟨g, hg, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (F := Plane) (n := 2) le_rfl
    (o := standardOrientation 2) (p := euclideanOrientation 2)
    (j := fun i z => α i + A i z) (j' := fun i z => β i + B i z)
    (fun i => (germ _ _ (hA i)).2.1) (fun i => (germ _ _ (hB i)).2.1)
    (fun i => (germ _ _ (hA i)).2.2) (fun i => (germ _ _ (hB i)).2.2)
    (fun i j h => hαinj (by simpa using h)) (fun i j h => hβinj (by simpa using h))
  obtain ⟨Ψ, hΨ, -, hΨ0, hΨ1, K, hK, hΨK⟩ := hg
  set ψ : ℝ → Plane → Plane := fun s => Ψ s
  have hψs : ContDiff ℝ ∞ fun p : ℝ × Plane => ψ p.1 p.2 :=
    contMDiff_iff_contDiff.1 (hΨ.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))
  have hemb : Topology.IsOpenEmbedding e :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hes.continuous hinj hld.isOpenMap
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × Plane => extendById e (ψ p.1) p.2 :=
    contMDiff_extendById hes.contMDiff hemb
      (fun q => by rw [mfderiv_eq_fderiv]; exact hde q) hψs hK hΨK
  have hsm' : ContDiff ℝ ∞ fun p : ℝ × Plane => extendById e (ψ p.1) p.2 :=
    contMDiff_iff_contDiff.1 (hsm.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))
  have hψd : ∀ s q, Injective (fderiv ℝ (ψ s) q) := fun s q => by
    rw [← mfderiv_eq_fderiv]
    exact ((Ψ s).mfderivToContinuousLinearEquiv (by simp) q).injective
  refine ⟨fun s => extendById e (ψ s), e '' K, hK.image hes.continuous,
    image_subset_iff.2 fun q _ => hrange q, hsm', fun q => ?_,
    fun s => injective_extendById hemb hΨK (fun s => (Ψ s).injective) s, fun s q => ?_,
    fun s q hq => extendById_of_notMem hemb hΨK hq, fun i => ?_⟩
  · by_cases h : q ∈ range e
    · obtain ⟨z, rfl⟩ := h
      show extendById e (ψ 0) (e z) = e z
      rw [extendById_apply hinj]
      exact congrArg e (hΨ0 z)
    · exact extend_apply' _ _ _ h
  · have := injective_mfderiv_extendById hes.contMDiff hemb
      (fun z => by rw [mfderiv_eq_fderiv]; exact hde z) hψs hK hΨK hψd s q
    rwa [mfderiv_eq_fderiv] at this
  have hg1 : ψ 1 = g := hΨ1
  have hev : (fun z => g (α i + A i z)) =ᶠ[𝓝 0] fun z => β i + B i z := hgerm i
  have hgα : g (α i) = β i := by simpa using hev.self_of_nhds
  have hval : extendById e (ψ 1) (a i) = b i := by
    rw [← hα i, extendById_apply hinj, hg1, hgα, hβ i]
  refine ⟨hval, 2 / Real.pi * (1 / (1 + β i 0 ^ 2)), mul_pos hπ (by positivity), ?_⟩
  have hgd : DifferentiableAt ℝ g (α i) := by
    rw [← hg1]
    exact ((hψs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _ :)
  have hdg : fderiv ℝ g (α i) (u i) = B i (EuclideanSpace.single 0 1) := by
    have h1 : HasFDerivAt (fun z => g (α i + A i z)) ((fderiv ℝ g (α i)).comp (A i)) 0 :=
      HasFDerivAt.comp (g := g) (f := fun z => α i + A i z) (0 : Plane)
        (by simpa using hgd.hasFDerivAt) (germ _ _ (hA i)).1
    have h2 := (h1.congr_of_eventuallyEq hev.symm).unique (germ _ _ (hB i)).1
    have h3 := DFunLike.congr_fun h2 (EuclideanSpace.single 0 1)
    have hAe : A i (EuclideanSpace.single 0 1) = u i := by simp [A]
    rw [← h3, ContinuousLinearMap.comp_apply, hAe]
  have hF : DifferentiableAt ℝ (extendById e (ψ 1)) (a i) :=
    ((hsm'.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _ :)
  have h1 : HasFDerivAt (extendById e (ψ 1) ∘ e)
      ((fderiv ℝ (extendById e (ψ 1)) (a i)).comp (fderiv ℝ e (α i))) (α i) :=
    HasFDerivAt.comp (α i) (by rw [hα i]; exact hF.hasFDerivAt)
      (hes.differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (e ∘ g) ((fderiv ℝ e (β i)).comp (fderiv ℝ g (α i))) (α i) :=
    HasFDerivAt.comp (α i) (by rw [hgα]; exact (hes.differentiable (by simp) _).hasFDerivAt)
      hgd.hasFDerivAt
  have he : extendById e (ψ 1) ∘ e = e ∘ g := funext fun z => by
    rw [comp_apply, extendById_apply hinj, hg1, comp_apply]
  have h3 := DFunLike.congr_fun (h1.unique (he ▸ h2)) (u i)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hu i, hdg,
    fderiv_intoSquare] at h3
  rw [h3]
  ext k
  fin_cases k <;> (simp [B]; try ring)

/-- Finitely many graphs across a level, each with a vector not tangent to it, are carried by a
motion that keeps the levels to straight lines through given points of the square, the vectors to
vectors over the first plane axis of prescribed signs. -/
theorem exists_straightening {ι : Type*} [Finite ι] {t δ₀ : ℝ} (hδ₀ : 0 < δ₀) {c : ι → ℝ → Plane}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (Ioo (t - δ₀) (t + δ₀))) (hcinj : Injective fun i => c i t)
    (hcS : ∀ i, c i t ∈ square) {b : ι → Plane} (hb : Injective b) (hbS : ∀ i, b i ∈ square)
    {F : ι → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i, LinearIndependent ℝ ![join 1 (deriv (c i) t), F i])
    {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ (g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (D : Set Plane) (δ : ℝ),
      0 < δ ∧ δ < δ₀ ∧ IsCompact D ∧ D ⊆ square ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2) ∧
      (∀ s x, x ∉ columns (t - δ₀ / 2) (t + δ₀ / 2) D → g s x = x) ∧ (∀ x, g 0 x = x) ∧
      (∀ s, Injective (g s)) ∧ (∀ s x, Injective (fderiv ℝ (g s) x)) ∧
      (∀ s x, g s x 0 = x 0) ∧
      ∀ i, (∀ r, |r - t| ≤ δ → g 1 (join r (c i r)) = join r (b i)) ∧
        ∃ r : ℝ, 0 < r ∧ across (fderiv ℝ (g 1) (join t (c i t)) (F i)) = !₂[σ i * r, 0] := by
  classical
  have hsq : IsOpen square := by
    simp only [square, ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨G, D₁, δ₁, hδ₁, hδ₁', hD₁, hD₁S, hGs, hGC, hG0, hGi, hGd, hGlev, hGc⟩ :=
    exists_shear hδ₀ hc hcinj hsq hcS
  have hG1 : Differentiable ℝ (G 1) :=
    ((hGs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) :)
  have hjoin : ∀ q : Plane, HasDerivAt (fun r => join r q) (EuclideanSpace.single 0 1) t := by
    intro q
    have h := ((hasDerivAt_id' t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add
      (join 0 q)
    simp only [one_smul] at h
    refine h.congr_of_eventuallyEq (.of_forall fun r => ?_)
    ext k; fin_cases k <;> simp [join]
  have hcd : ∀ i, HasDerivAt (fun r => join r (c i r)) (join 1 (deriv (c i) t)) t := fun i =>
    hasDerivAt_join (((hc i).contDiffAt
      (Ioo_mem_nhds (by linarith) (by linarith))).differentiableAt (by simp)).hasDerivAt
  have hGd1 : ∀ i, fderiv ℝ (G 1) (join t (c i t)) (join 1 (deriv (c i) t)) =
      EuclideanSpace.single 0 1 := fun i => by
    refine ((hG1 _).hasFDerivAt.comp_hasDerivAt t (hcd i)).unique
      ((hjoin (c i t)).congr_of_eventuallyEq ?_)
    filter_upwards [Metric.closedBall_mem_nhds t hδ₁] with r hr
    exact hGc i r (by rwa [mem_closedBall, Real.dist_eq] at hr)
  -- the transverse parts after shearing
  set v : ι → Plane := fun i => across (fderiv ℝ (G 1) (join t (c i t)) (F i))
  have hv : ∀ i, v i ≠ 0 := fun i hvi => by
    set w := fderiv ℝ (G 1) (join t (c i t)) (F i)
    have hw : w = w 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      have h1 := congrArg (fun z : Plane => z 0) hvi
      have h2 := congrArg (fun z : Plane => z 1) hvi
      ext k
      fin_cases k
      · simp
      · simpa [v, across_apply] using h1
      · simpa [v, across_apply] using h2
    rw [← hGd1 i, ← map_smul] at hw
    have := hGd 1 _ hw
    exact one_ne_zero (((LinearIndependent.pair_iff.1 (hF i)) (-(w 0)) 1
      (by rw [one_smul, this]; module)).2)
  obtain ⟨Φ, D₂, hD₂, hD₂S, hΦs, hΦ0, hΦi, hΦd, hΦC, hΦ⟩ :=
    exists_planeMotion hcinj hb hcS hbS hv hσ
  let χ : ContDiffBump t := ⟨δ₁ / 2, δ₁, by positivity, by linarith⟩
  let τ : ℝ → ℝ := Real.smoothTransition
  obtain ⟨L, hL, hLs, hLC, hL0, hLi, hLd⟩ := isSupportedDiffeotopic_levelMap
    (P := fun s r => Φ (τ s * χ r))
    (hΦs.comp (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (χ.contDiff.comp (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)))
    (fun s r => hΦi _) (fun s r q => hΦd _ q) (fun r q => by simp [τ, hΦ0])
    (a := t - δ₀ / 2) (b := t + δ₀ / 2) (D := D₂) (fun s r q h => by
      rcases h with h | h
      · have hh : ¬|r - t| < δ₀ / 2 := fun h' => by
          obtain ⟨h1, h2⟩ := abs_lt.1 h'
          exact h ⟨by linarith, by linarith⟩
        rcases le_or_gt δ₁ |r - t| with h' | h'
        · simp [χ.zero_of_le_dist (show χ.rOut ≤ dist r t by rw [Real.dist_eq]; exact h'), hΦ0]
        · exact absurd (by linarith : |r - t| < δ₀ / 2) hh
      · exact hΦC _ q h)
  refine ⟨fun s x => L s (G s x), D₁ ∪ D₂, δ₁ / 2, by positivity, by linarith, hD₁.union hD₂,
    union_subset hD₁S hD₂S, hLs.comp (contDiff_fst.prodMk hGs), fun s x hx => ?_,
    fun x => by simp [hG0, hL0], fun s => (hLi s).comp (hGi s), fun s x => ?_,
    fun s x => by simp [hL, levelMap, hGlev], fun i => ⟨fun r hr => ?_, ?_⟩⟩
  · rw [mem_columns, not_and] at hx
    have h1 : x ∉ columns (t - δ₀ / 2) (t + δ₀ / 2) D₁ := fun h =>
      hx (mem_columns.1 h).1 (.inl (mem_columns.1 h).2)
    have h2 : x ∉ columns (t - δ₀ / 2) (t + δ₀ / 2) D₂ := fun h =>
      hx (mem_columns.1 h).1 (.inr (mem_columns.1 h).2)
    show L s (G s x) = x
    rw [hGC s x h1, hLC s x h2]
  · have h := fderiv_comp x (g := L s) (f := G s)
      ((hLs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _ :)
      ((hGs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _ :)
    show Injective (fderiv ℝ (L s ∘ G s) x)
    rw [h]
    exact (hLd s _).comp (hGd s x)
  · show L 1 (G 1 (join r (c i r))) = _
    rw [hGc i r (by linarith), hL]
    simp [levelMap, τ, χ.one_of_mem_closedBall
      (show r ∈ closedBall t χ.rIn by rw [mem_closedBall, Real.dist_eq]; exact hr), (hΦ i).1]
  obtain ⟨-, r₀, hr₀, hr₀'⟩ := hΦ i
  refine ⟨r₀, hr₀, ?_⟩
  set x₀ := join t (c i t)
  have hL1 : Differentiable ℝ (L 1) :=
    ((hLs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) :)
  have hGx : G 1 x₀ = x₀ := hGc i t (by simp [hδ₁.le])
  have hnear : ∀ᶠ y in 𝓝 x₀, across (L 1 y) = Φ 1 (across y) := by
    have hc0 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0 := by fun_prop
    filter_upwards [hc0.continuousAt.preimage_mem_nhds
      (show closedBall t (δ₁ / 2) ∈ 𝓝 (x₀ 0) by
        simp [x₀]; exact Metric.closedBall_mem_nhds t (by positivity))] with y hy
    rw [hL]
    simp [levelMap, τ, χ.one_of_mem_closedBall hy]
  have hΦ1 : DifferentiableAt ℝ (Φ 1) (across x₀) :=
    ((hΦs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _ :)
  have h1 : HasFDerivAt (fun y => across (L 1 y)) (across.comp (fderiv ℝ (L 1) x₀)) x₀ :=
    across.hasFDerivAt.comp x₀ (hL1 _).hasFDerivAt
  have h2 : HasFDerivAt (fun y => across (L 1 y)) ((fderiv ℝ (Φ 1) (across x₀)).comp across) x₀ :=
    (hΦ1.hasFDerivAt.comp x₀ across.hasFDerivAt).congr_of_eventuallyEq hnear
  have h3 : HasFDerivAt (fun y => L 1 (G 1 y))
      ((fderiv ℝ (L 1) x₀).comp (fderiv ℝ (G 1) x₀)) x₀ :=
    HasFDerivAt.comp (g := L 1) x₀ (by rw [hGx]; exact (hL1 _).hasFDerivAt) (hG1 _).hasFDerivAt
  rw [h3.fderiv, ContinuousLinearMap.comp_apply]
  refine (DFunLike.congr_fun (h1.unique h2) _).trans ?_
  rw [ContinuousLinearMap.comp_apply]
  simpa [x₀, v] using hr₀'

end Canon.Skein.Level
