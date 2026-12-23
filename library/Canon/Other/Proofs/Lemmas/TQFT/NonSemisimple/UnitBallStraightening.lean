import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.SpatialStraightening
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBall
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Planar arcs across the ball are carried onto the orthogonal arc

The inversion about the lowest point of the sphere takes the ball to the upper half space and the
orthogonal arc to a semicircle. So an arc across the ball in the plane `y = 0` with the ends of the
orthogonal arc is the image of that arc under a diffeomorphism of space that fixes the sphere, and
keeps the ball and the plane.

## Main results

* `Canon.BallArc.exists_diffeomorph_planarArc`
-/

noncomputable section

open Set Filter Function Metric
open Canon.Skein.PlanePicture (spacePoint shadow shadow_spacePoint contDiff_shadow)
open scoped Topology ContDiff Manifold RealInnerProductSpace

namespace Canon.BallArc

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The lowest point of the unit sphere. -/
def lowestPoint : V := !₂[0, 0, -1]

/-- The inversion about the lowest point that exchanges the ball with the upper half space. -/
def toHalfSpace : V → V := EuclideanGeometry.inversion lowestPoint (√2)

lemma toHalfSpace_toHalfSpace (p : V) : toHalfSpace (toHalfSpace p) = p :=
  EuclideanGeometry.inversion_inversion _ (by positivity) p

lemma toHalfSpace_eq_iff {p : V} : toHalfSpace p = lowestPoint ↔ p = lowestPoint :=
  EuclideanGeometry.inversion_eq_center (by positivity)

lemma toHalfSpace_lowestPoint : toHalfSpace lowestPoint = lowestPoint :=
  EuclideanGeometry.inversion_self _ _

lemma contDiffAt_toHalfSpace {p : V} (hp : p ≠ lowestPoint) : ContDiffAt ℝ ∞ toHalfSpace p :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id hp

lemma dist_lowestPoint_sq (p : V) :
    dist p lowestPoint ^ 2 = p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [lowestPoint]

/-- The squared distance from the lowest point is positive elsewhere. -/
lemma dist_lowestPoint_sq_pos {p : V} (hp : p ≠ lowestPoint) :
    0 < p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2 := by
  rw [← dist_lowestPoint_sq]
  exact pow_pos (dist_pos.2 hp) 2

lemma toHalfSpace_apply (p : V) :
    toHalfSpace p 0 = 2 * p 0 / (p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2) ∧
      toHalfSpace p 1 = 2 * p 1 / (p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2) ∧
      toHalfSpace p 2 = 2 * (p 2 + 1) / (p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2) - 1 := by
  have h : (√2 / dist p lowestPoint) ^ 2 = 2 / (p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2) := by
    rw [div_pow, dist_lowestPoint_sq, Real.sq_sqrt zero_le_two]
  simp only [toHalfSpace, EuclideanGeometry.inversion, h, vsub_eq_sub, vadd_eq_add]
  refine ⟨?_, ?_, ?_⟩ <;> simp [lowestPoint] <;> ring

/-- Height in the half space is the power of the point with respect to the sphere, scaled. -/
lemma toHalfSpace_apply_two {p : V} (hp : p ≠ lowestPoint) :
    toHalfSpace p 2 = (1 - ‖p‖ ^ 2) / (p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2) := by
  rw [(toHalfSpace_apply p).2.2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have := (dist_lowestPoint_sq_pos hp).ne'
  field_simp
  ring

lemma norm_le_one_iff {p : V} (hp : p ≠ lowestPoint) : ‖p‖ ≤ 1 ↔ 0 ≤ toHalfSpace p 2 := by
  rw [toHalfSpace_apply_two hp, le_div_iff₀ (dist_lowestPoint_sq_pos hp), zero_mul,
    sub_nonneg]
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).symm

lemma norm_eq_one_iff {p : V} (hp : p ≠ lowestPoint) : ‖p‖ = 1 ↔ toHalfSpace p 2 = 0 := by
  rw [toHalfSpace_apply_two hp, div_eq_zero_iff,
    or_iff_left (dist_lowestPoint_sq_pos hp).ne', sub_eq_zero, eq_comm (a := (1 : ℝ)),
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

lemma apply_one_eq_zero_iff (p : V) : toHalfSpace p 1 = 0 ↔ p 1 = 0 := by
  rcases eq_or_ne p lowestPoint with rfl | hp
  · rw [toHalfSpace_lowestPoint]
  rw [(toHalfSpace_apply p).2.1, div_eq_zero_iff,
    or_iff_left (dist_lowestPoint_sq_pos hp).ne']
  simp

/-- In the half space the orthogonal arc is the semicircle of radius one half about the origin. -/
lemma mem_image_point_iff {p : V} :
    p ∈ point '' Icc 0 1 ↔
      p ∈ toHalfSpace '' (spacePoint '' PlaneCurves.semicircle 0 (1 / 2)) := by
  have key : ∀ q : V, q ≠ lowestPoint → q 1 = 0 →
      (‖shadow (toHalfSpace q)‖ = 1 / 2 ↔ (circleFunction q).re = 0) := fun q hq h1 => by
    have hN := dist_lowestPoint_sq_pos hq
    have e : ‖shadow (toHalfSpace q)‖ ^ 2 - (1 / 2) ^ 2 =
        3 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 10 / 3 * q 2 + 1) /
          (4 * (q 0 ^ 2 + q 1 ^ 2 + (q 2 + 1) ^ 2)) := by
      obtain ⟨a, -, b⟩ := toHalfSpace_apply q
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [shadow, a, b, h1]
      rw [h1] at hN
      field_simp
      ring
    have hre : (circleFunction q).re =
        -(q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 10 / 3 * q 2 + 1) / 2 := rfl
    rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2) two_ne_zero,
      ← sub_eq_zero, e, div_eq_zero_iff, or_iff_left (by positivity), hre]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hy : point t 1 = 0 := by simp [point]
    have hne : point t ≠ lowestPoint := fun h => by
      have := congrArg (fun q : V => q 2) h
      simp [point, lowestPoint] at this
      linarith [Real.cos_le_one (angle t)]
    have h1 : toHalfSpace (point t) 1 = 0 := (apply_one_eq_zero_iff _).2 hy
    refine ⟨toHalfSpace (point t), ⟨shadow (toHalfSpace (point t)), ⟨?_, ?_⟩,
      PlaneCurves.spacePoint_shadow h1⟩,
      toHalfSpace_toHalfSpace _⟩
    · exact (norm_le_one_iff hne).1 (norm_point_le ht)
    · rw [Complex.ofReal_zero, sub_zero, key _ hne hy,
        (circleFunction_eq_zero (norm_point_le ht)).2 ⟨t, ht, rfl⟩]
      rfl
  · rintro ⟨_, ⟨w, ⟨hw, hwn⟩, rfl⟩, rfl⟩
    rw [Complex.ofReal_zero, sub_zero] at hwn
    have hne' : spacePoint w ≠ lowestPoint := fun h => by
      have := congrArg (fun q : V => q 2) h
      simp [spacePoint, lowestPoint] at this
      linarith
    set q := toHalfSpace (spacePoint w)
    have hne : q ≠ lowestPoint := fun h => hne' (toHalfSpace_eq_iff.1 h)
    have hq : toHalfSpace q = spacePoint w := toHalfSpace_toHalfSpace _
    have hy : q 1 = 0 := (apply_one_eq_zero_iff q).1 (by simp [hq, spacePoint])
    have hle : ‖q‖ ≤ 1 := (norm_le_one_iff hne).2 (by rw [hq]; simpa [spacePoint] using hw)
    have hre : (circleFunction q).re = 0 :=
      (key q hne hy).1 (by rw [hq, shadow_spacePoint]; exact hwn)
    obtain ⟨t, ht, e⟩ := (circleFunction_eq_zero hle).1
      (Complex.ext hre (by simpa [circleFunction] using hy))
    exact ⟨t, ht, e⟩

/-- An arc across the ball in the plane `y = 0`, transversal to the sphere at its ends, which are
those of the orthogonal arc, is the image of that arc under a diffeomorphism of space that fixes
the sphere, keeps the ball and the plane, and is the identity far away. -/
theorem exists_diffeomorph_planarArc {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) (hinj : InjOn γ (Icc 0 1))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, γ t 1 = 0) (hin : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < 1)
    (h0 : γ 0 = point 0) (h1 : γ 1 = point 1) (ht0 : ⟪γ 0, deriv γ 0⟫ ≠ 0)
    (ht1 : ⟪γ 1, deriv γ 1⟫ ≠ 0) :
    ∃ Φ : V ≃ₘ[ℝ] V, (∀ p : V, ‖p‖ = 1 → Φ p = p) ∧ (∀ p : V, ‖p‖ ≤ 1 ↔ ‖Φ p‖ ≤ 1) ∧
      (∀ p : V, p 1 = 0 → Φ p 1 = 0) ∧ (∀ᶠ p in cocompact V, Φ p = p) ∧
      Φ '' (point '' Icc 0 1) = γ '' Icc 0 1 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ lowestPoint ∧ ‖γ t‖ ≤ 1 := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · rw [h0, point_zero]
      exact ⟨fun e => by simpa [lowestPoint] using congrArg (fun q : V => q 0) e,
        point_zero ▸ norm_point_le (left_mem_Icc.2 zero_le_one)⟩
    rcases ht.2.eq_or_lt with rfl | h'
    · rw [h1, point_one]
      exact ⟨fun e => by simpa [lowestPoint] using congrArg (fun q : V => q 0) e,
        point_one ▸ norm_point_le (right_mem_Icc.2 zero_le_one)⟩
    refine ⟨fun e => ?_, (hin t ⟨h, h'⟩).le⟩
    have := hin t ⟨h, h'⟩
    rw [e, EuclideanSpace.norm_eq, Fin.sum_univ_three] at this
    simp [lowestPoint] at this
  set u : ℝ → ℂ := fun t => shadow (toHalfSpace (γ t))
  set O := γ ⁻¹' {lowestPoint}ᶜ
  have hO : IsOpen O := isOpen_compl_singleton.preimage hγ.continuous
  have hus : ContDiffOn ℝ ∞ u O := fun t ht =>
    (contDiff_shadow.contDiffAt.comp t
      ((contDiffAt_toHalfSpace ht).comp t hγ.contDiffAt)).contDiffWithinAt
  have hsp : ∀ t ∈ Icc (0 : ℝ) 1, spacePoint (u t) = toHalfSpace (γ t) := fun t ht =>
    PlaneCurves.spacePoint_shadow ((apply_one_eq_zero_iff _).2 (hy t ht))
  have hleft : ∀ t ∈ Icc (0 : ℝ) 1, γ t = toHalfSpace (spacePoint (u t)) := fun t ht => by
    rw [hsp t ht, toHalfSpace_toHalfSpace]
  have huim : ∀ t ∈ O, (u t).im =
      (1 - ‖γ t‖ ^ 2) / (γ t 0 ^ 2 + γ t 1 ^ 2 + (γ t 2 + 1) ^ 2) := fun t ht =>
    toHalfSpace_apply_two ht
  have hu0 : u 0 = ((-(1 / 2) : ℝ) : ℂ) := by
    obtain ⟨a, -, b⟩ := toHalfSpace_apply (point 0)
    apply Complex.ext <;> simp [u, shadow, h0, a, b] <;>
      norm_num [point_zero, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have hu1 : u 1 = ((1 / 2 : ℝ) : ℂ) := by
    obtain ⟨a, -, b⟩ := toHalfSpace_apply (point 1)
    apply Complex.ext <;> simp [u, shadow, h1, a, b] <;>
      norm_num [point_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have htrans : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = 1 → ⟪γ t, deriv γ t⟫ ≠ 0 →
      (deriv u t).im ≠ 0 := fun t ht hn hne => by
    have htO : t ∈ O := (hmem t ht).1
    have hd1 := (hus.contDiffAt (hO.mem_nhds htO)).differentiableAt (by simp)
    have hg := (hγ.differentiable (by simp) t).hasDerivAt
    have e1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd1.hasDerivAt
    have hk : ∀ k : Fin 3, DifferentiableAt ℝ (fun s => γ s k) t := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp t hg.differentiableAt
    have hNd : DifferentiableAt ℝ (fun s => γ s 0 ^ 2 + γ s 1 ^ 2 + (γ s 2 + 1) ^ 2) t :=
      (((hk 0).pow 2).add ((hk 1).pow 2)).add (((hk 2).add_const 1).pow 2)
    have e2 := ((hg.norm_sq).const_sub 1).div hNd.hasDerivAt
      (dist_lowestPoint_sq_pos htO).ne'
    have e3 := e1.congr_of_eventuallyEq
      (f₁ := fun s => (1 - ‖γ s‖ ^ 2) / (γ s 0 ^ 2 + γ s 1 ^ 2 + (γ s 2 + 1) ^ 2))
      (by filter_upwards [hO.mem_nhds htO] with s hs; exact (huim s hs).symm)
    have e4 : (deriv u t).im = _ := e3.unique e2
    rw [e4, hn]
    simp only [one_pow, sub_self, zero_mul, sub_zero, ne_eq, div_eq_zero_iff, mul_eq_zero,
      neg_eq_zero, OfNat.ofNat_ne_zero, false_or]
    push Not
    exact ⟨⟨hne, (dist_lowestPoint_sq_pos htO).ne'⟩,
      pow_ne_zero 2 (dist_lowestPoint_sq_pos htO).ne'⟩
  have hu : PlaneCurves.IsHalfPlaneArc u := by
    refine ⟨⟨O, hO, fun t ht => (hmem t ht).1, hus⟩, fun t ht e => hd t ht ?_,
      fun s hs t ht e => hinj hs ht (by rw [hleft s hs, hleft t ht, e]), fun t ht => ?_,
      by simp [hu0], by simp [hu1], htrans 0 (left_mem_Icc.2 zero_le_one) ?_ ht0,
      htrans 1 (right_mem_Icc.2 zero_le_one) ?_ ht1⟩
    · have hu' := ((hus.contDiffAt (hO.mem_nhds (hmem t ht).1)).differentiableAt
        (by simp)).hasDerivAt
      rw [e] at hu'
      have hne : spacePoint (u t) ≠ lowestPoint := fun h => by
        rw [hsp t ht] at h
        exact (hmem t ht).1 (toHalfSpace_eq_iff.1 h)
      have hsd : DifferentiableAt ℝ spacePoint (u t) :=
        PlaneCurves.contDiff_spacePoint.differentiable (by simp) (u t)
      have h2 := ((((contDiffAt_toHalfSpace hne).differentiableAt (by simp)).comp (u t)
        hsd).hasFDerivAt.comp_hasDerivAt t hu')
      rw [map_zero] at h2
      have hu2 := uniqueDiffOn_Icc zero_lt_one t ht
      rw [← ((hγ.differentiable (by simp) t).derivWithin hu2)]
      exact (h2.hasDerivWithinAt.congr (fun s hs => hleft s hs) (hleft t ht)).derivWithin hu2
    · rw [huim t (hmem t (Ioo_subset_Icc_self ht)).1]
      exact div_pos (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (hin t ht) two_ne_zero))
        (dist_lowestPoint_sq_pos (hmem t (Ioo_subset_Icc_self ht)).1)
    · rw [h0]
      exact ((norm_eq_one_iff (h0 ▸ (hmem 0 (left_mem_Icc.2 zero_le_one)).1)).2
        (by rw [← h0]; show (u 0).im = 0; simp [hu0]))
    · rw [h1]
      exact ((norm_eq_one_iff (h1 ▸ (hmem 1 (right_mem_Icc.2 zero_le_one)).1)).2
        (by rw [← h1]; show (u 1).im = 0; simp [hu1]))
  obtain ⟨Ψ, K, hK, hKlow, hfix, hfix0, hpos, hplane, him⟩ :=
    PlaneCurves.exists_diffeomorph_semicircle hu (by norm_num : (0 : ℝ) < 1 / 2) hu0 hu1
  have hlow : lowestPoint ∉ K := fun h => by
    have := hKlow _ h
    simp [lowestPoint] at this
    linarith
  have hsymm : ∀ p, Ψ p = p → Ψ.symm p = p := fun p h => by
    conv_lhs => rw [← h]
    exact Ψ.symm_apply_apply p
  have hΨlow : Ψ.symm lowestPoint = lowestPoint := hsymm _ (hfix _ hlow)
  have hfix' : ∀ p ∉ K, Ψ.symm p = p := fun p hp => hsymm p (hfix p hp)
  have hK' : IsCompact (toHalfSpace '' K) := hK.image_of_continuousOn fun p hp =>
    (contDiffAt_toHalfSpace
      fun e => hlow (e ▸ hp)).continuousAt.continuousWithinAt
  -- a diffeomorphism with compact support away from the centre is conjugated by the inversion
  have hconj : ∀ F : V ≃ₘ[ℝ] V, (∀ p ∉ K, F p = p) →
      ContDiff ℝ ∞ fun p => toHalfSpace (F (toHalfSpace p)) := fun F hF =>
      contDiff_iff_contDiffAt.2 fun p => by
    rcases eq_or_ne p lowestPoint with rfl | hp
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds (show lowestPoint ∈ (toHalfSpace '' K)ᶜ
        from
        fun ⟨q, hq, e⟩ => hlow (toHalfSpace_eq_iff.1 e ▸ hq))] with q hq
      rw [hF _ fun h => hq ⟨_, h, toHalfSpace_toHalfSpace q⟩,
        toHalfSpace_toHalfSpace]
      rfl
    · have h1' : F (toHalfSpace p) ≠ lowestPoint := fun e => hp (toHalfSpace_eq_iff.1
        (F.injective (e.trans (hF _ hlow).symm)))
      exact (contDiffAt_toHalfSpace h1').comp p
        (F.contMDiff.contDiff.contDiffAt.comp p (contDiffAt_toHalfSpace hp))
  let Φ : V ≃ₘ[ℝ] V :=
    { toFun := fun p => toHalfSpace (Ψ.symm (toHalfSpace p))
      invFun := fun p => toHalfSpace (Ψ (toHalfSpace p))
      left_inv := fun p => by simp [toHalfSpace_toHalfSpace]
      right_inv := fun p => by simp [toHalfSpace_toHalfSpace]
      contMDiff_toFun := (hconj Ψ.symm hfix').contMDiff
      contMDiff_invFun := (hconj Ψ hfix).contMDiff }
  have hΦlow : Φ lowestPoint = lowestPoint := by
    show toHalfSpace (Ψ.symm (toHalfSpace lowestPoint)) = _
    rw [toHalfSpace_lowestPoint, hΨlow, toHalfSpace_lowestPoint]
  have hJΦ : ∀ p, toHalfSpace (Φ p) = Ψ.symm (toHalfSpace p) := fun p => toHalfSpace_toHalfSpace _
  refine ⟨Φ, fun p hp => ?_, fun p => ?_, fun p hp => ?_, ?_, ?_⟩
  · rcases eq_or_ne p lowestPoint with rfl | hne
    · exact hΦlow
    show toHalfSpace (Ψ.symm (toHalfSpace p)) = p
    rw [hsymm _ (hfix0 _ ((norm_eq_one_iff hne).1 hp)),
      toHalfSpace_toHalfSpace]
  · rcases eq_or_ne p lowestPoint with rfl | hne
    · rw [hΦlow]
    have hne' : Φ p ≠ lowestPoint := fun e => hne (Φ.injective (e.trans hΦlow.symm))
    rw [norm_le_one_iff hne, norm_le_one_iff hne', hJΦ]
    rcases lt_trichotomy (toHalfSpace p 2) 0 with h | h | h
    · refine iff_of_false h.not_ge fun h' => ?_
      rcases h'.eq_or_lt with h'' | h''
      · have e : toHalfSpace p = Ψ.symm (toHalfSpace p) := by
          conv_lhs => rw [← Ψ.apply_symm_apply (toHalfSpace p), hfix0 _ h''.symm]
        exact h.ne (by rw [e]; exact h''.symm)
      · have := (hpos _).1 h''
        rw [Ψ.apply_symm_apply] at this
        exact h.not_gt this
    · rw [hsymm _ (hfix0 _ h)]
    · refine iff_of_true h.le ((hpos _).2 ?_).le
      rwa [Ψ.apply_symm_apply]
  · refine (apply_one_eq_zero_iff _).1 ?_
    rw [hJΦ, ← hplane (Ψ.symm (toHalfSpace p)), Ψ.apply_symm_apply]
    exact (apply_one_eq_zero_iff _).2 hp
  · filter_upwards [hK'.compl_mem_cocompact] with p hp
    show toHalfSpace (Ψ.symm (toHalfSpace p)) = p
    rw [hfix' _ fun h => hp ⟨_, h, toHalfSpace_toHalfSpace p⟩,
      toHalfSpace_toHalfSpace]
  · have hsemi : spacePoint '' PlaneCurves.semicircle 0 (1 / 2) =
        Ψ '' (toHalfSpace '' (γ '' Icc 0 1)) := by
      rw [← him, ← image_comp, ← image_comp, ← image_comp]
      refine image_congr fun t ht => ?_
      show spacePoint (shadow (Ψ (spacePoint (u t)))) = Ψ (toHalfSpace (γ t))
      rw [PlaneCurves.spacePoint_shadow (by rw [hplane]; simp [spacePoint]), hsp t ht]
    rw [show point '' Icc (0 : ℝ) 1 =
      toHalfSpace '' (spacePoint '' PlaneCurves.semicircle 0 (1 / 2)) from
      Set.ext fun p => mem_image_point_iff, hsemi, ← image_comp, ← image_comp, ← image_comp]
    refine (image_congr (g := id) fun q _ => ?_).trans (image_id _)
    show toHalfSpace (Ψ.symm (toHalfSpace (toHalfSpace (Ψ (toHalfSpace q))))) = q
    rw [toHalfSpace_toHalfSpace, Ψ.symm_apply_apply,
      toHalfSpace_toHalfSpace]

end Canon.BallArc

end
