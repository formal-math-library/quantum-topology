/-
Tests for smoothly embedded closed balls.
-/
import Canon.Knot.BallTangle.Wiring
import Canon.Lemmas.Links2.SmoothBall.Criterion
import Canon.Manifold3.WeakReducibility
import Canon.Published2.SmoothBall
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Tests for smoothly embedded closed balls

* The smooth closed balls of dimension 3 of `ℝ³` are those of `Knot.IsSmoothBall`, and the ones of
  dimension 2 in a 3-manifold are the discs of `Manifold3.IsSmoothDisc`.
* The smooth closed balls of dimension 0 are the points.
* The interval `[0, 1]`, a manifold with boundary, is a smooth closed ball of dimension 1 in itself.
* The unit circle of the plane is not a smooth closed ball of dimension 1.
* The square is homeomorphic to a closed ball of the plane, but is not a smooth one, and two of its
  sides that meet at a corner do not form a smooth closed ball of dimension 1.
-/

namespace Published2.SmoothBallTests

open Function Manifold Metric Module SmoothBall Set
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

/-! ### First properties and examples -/

/-- Property: a smooth closed ball is compact and connected. -/
theorem isCompact_and_isConnected {B : Set M} (h : IsSmoothBall I k B) :
    IsCompact B ∧ IsConnected B := by
  obtain ⟨f, hf, -, -, rfl⟩ := h
  exact ⟨(isCompact_closedBall 0 1).image_of_continuousOn hf.continuousOn,
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).isConnected
      ⟨0, by simp⟩).image f hf.continuousOn⟩

/-- The differential of a map on the closed unit ball is injective if the one of its composition
with a smooth map is. -/
theorem injective_mfderivWithin_of_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {f : EuclideanSpace ℝ (Fin k) → M}
    (hf : ContMDiffOn (𝓡 k) I ∞ f (closedBall 0 1)) {g : M → N} (hg : ContMDiff I J ∞ g)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ closedBall 0 1)
    (h : Injective (mfderivWithin (𝓡 k) J (g ∘ f) (closedBall 0 1) x)) :
    Injective (mfderivWithin (𝓡 k) I f (closedBall 0 1) x) := by
  rw [mfderiv_comp_mfderivWithin x (hg.mdifferentiableAt (by simp))
    ((hf x hx).mdifferentiableWithinAt (by simp)) (uniqueMDiffWithinAt_closedBall hx)] at h
  exact fun v w hvw => h (congrArg (mfderiv I J g (f x)) hvw)

/-- Property: a diffeomorphism carries smooth closed balls to smooth closed balls. -/
theorem isSmoothBall_image {B : Set M} (h : IsSmoothBall I k B) (φ : M ≃ₘ⟮I, I⟯ M) :
    IsSmoothBall I k (φ '' B) := by
  obtain ⟨f, hf, hd, hemb, rfl⟩ := h
  have hφf : ContMDiffOn (𝓡 k) I ∞ (φ ∘ f) (closedBall 0 1) := φ.contMDiff.comp_contMDiffOn hf
  refine ⟨φ ∘ f, hφf, fun x hx => ?_, φ.toHomeomorph.isEmbedding.comp hemb, image_comp φ f _⟩
  refine injective_mfderivWithin_of_comp hφf φ.symm.contMDiff hx ?_
  rw [← comp_assoc, show φ.symm ∘ φ = id from funext φ.symm_apply_apply, id_comp]
  exact hd x hx

/-- Example: the closed unit ball. -/
theorem isSmoothBall_closedBall :
    IsSmoothBall (𝓡 k) k (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
  isSmoothBall_iff_exists_isSmoothEmbedding.2 ⟨id, IsSmoothEmbedding.id, image_id _⟩

/-- Example: the interval `[0, 1]`, a manifold with boundary, is a smooth closed ball of dimension 1
in itself, although the ball contains the boundary. -/
theorem isSmoothBall_univ_Icc : IsSmoothBall (𝓡∂ 1) 1 (univ : Set (Icc (0 : ℝ) 1)) := by
  let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (x 0 + 1) / 2
  let b : ℝ → EuclideanSpace ℝ (Fin 1) := fun t =>
    (2 * t - 1) • EuclideanSpace.single 0 1
  have hab : ∀ t, a (b t) = t := fun t => by simp [a, b]
  have hba : ∀ x, b (a x) = x := fun x => by
    ext i
    obtain rfl := Subsingleton.elim i 0
    simp [a, b, mul_div_cancel₀]
  have ha : ContDiff ℝ ∞ a := by fun_prop
  have hb : ContDiff ℝ ∞ b := by fun_prop
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ closedBall 0 1 ↔ a x ∈ Icc (0 : ℝ) 1 := by
    intro x
    simp only [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, mem_Icc, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
      abs_le, a]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hf : ContMDiffOn (𝓡 1) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one ∘ a) (closedBall 0 1) :=
    contMDiffOn_projIcc.comp ha.contMDiff.contMDiffOn fun x hx => (hmem x).1 hx
  have hg : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ fun t : Icc (0 : ℝ) 1 => b t :=
    hb.contMDiff.comp contMDiff_subtypeVal_Icc
  have hgf : EqOn ((fun t : Icc (0 : ℝ) 1 => b t) ∘ projIcc (0 : ℝ) 1 zero_le_one ∘ a) id
      (closedBall 0 1) := fun x hx => by
    simp [projIcc_of_mem zero_le_one ((hmem x).1 hx), hba]
  refine ⟨projIcc 0 1 zero_le_one ∘ a, hf, fun x hx => ?_, ?_, ?_⟩
  · refine injective_mfderivWithin_of_comp hf hg hx ?_
    rw [mfderivWithin_congr hgf (hgf hx), mfderivWithin_id (uniqueMDiffWithinAt_closedBall hx)]
    exact injective_id
  · have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact (hf.continuousOn.domRestrict.isClosedEmbedding fun x y hxy => Subtype.ext
      ((hgf x.2).symm.trans ((congrArg (fun t : Icc (0 : ℝ) 1 => b t) hxy).trans
        (hgf y.2)))).isEmbedding
  · exact eq_univ_of_forall fun t => ⟨b t, (hmem _).2 (by rw [hab]; exact t.2), by simp [hab]⟩

/-- Value: the smooth closed balls of dimension `0` are the points. -/
theorem isSmoothBall_zero_iff {B : Set M} : IsSmoothBall I 0 B ↔ ∃ x, B = {x} := by
  have h0 : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = {0} :=
    (subsingleton_of_subsingleton.eq_singleton_of_mem (by simp))
  constructor
  · rintro ⟨f, -, -, -, rfl⟩
    exact ⟨f 0, by rw [h0, image_singleton]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun _ => x, contMDiffOn_const, fun _ _ =>
      injective_of_subsingleton (α := EuclideanSpace ℝ (Fin 0)) _, .of_subsingleton _,
      by rw [h0, image_singleton]⟩

/-! ### Agreement with the balls and discs of the library -/

/-- Agreement: in `ℝ³` the smooth closed balls of dimension 3 are those of `Knot.IsSmoothBall`. -/
theorem isSmoothBall_three_iff {B : Set (EuclideanSpace ℝ (Fin 3))} :
    IsSmoothBall (𝓡 3) 3 B ↔ Knot.IsSmoothBall B :=
  isSmoothBall_iff_exists_diffeomorph

/-- A change of the source by a linear isometry carries a map that is smooth near the closed unit
ball, and injective with injective differentials on it, to a map of the same kind. -/
theorem comp_linearIsometryEquiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) {f : W → M} {U : Set W}
    (hU : IsOpen U) (hDU : closedBall 0 1 ⊆ U) (hf : ContMDiffOn 𝓘(ℝ, W) I ∞ f U)
    (hinj : InjOn f (closedBall 0 1))
    (hd : ∀ x ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ, W) I f x)) :
    IsOpen (e ⁻¹' U) ∧ closedBall 0 1 ⊆ e ⁻¹' U ∧ ContMDiffOn 𝓘(ℝ, V) I ∞ (f ∘ e) (e ⁻¹' U) ∧
      InjOn (f ∘ e) (closedBall 0 1) ∧
      (∀ x ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ, V) I (f ∘ e) x)) ∧
      (f ∘ e) '' closedBall 0 1 = f '' closedBall 0 1 := by
  have he : ∀ x ∈ closedBall (0 : V) 1, e x ∈ closedBall (0 : W) 1 := fun x hx => by
    simpa using hx
  refine ⟨hU.preimage e.continuous, fun x hx => hDU (he x hx),
    hf.comp e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn subset_rfl,
    hinj.comp e.injective.injOn he, fun x hx => ?_, ?_⟩
  · rw [mfderiv_comp x ((hf.contMDiffAt (hU.mem_nhds (hDU (he x hx)))).mdifferentiableAt (by simp))
      e.differentiable.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, e.fderiv]
    exact (hd _ (he x hx)).comp e.injective
  · rw [image_comp, e.image_closedBall, map_zero]

/-- Agreement: in a 3-manifold the smooth closed balls of dimension 2 are the discs of
`Manifold3.IsSmoothDisc`. -/
theorem isSmoothBall_two_iff {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {D : Set N} :
    IsSmoothBall (𝓡 3) 2 D ↔ ∃ C, Manifold3.IsSmoothDisc D C := by
  rw [isSmoothBall_iff_exists_contMDiffOn]
  constructor
  · rintro ⟨f, U, hU, hDU, hf, hinj, hd, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := comp_linearIsometryEquiv Complex.orthonormalBasisOneI.repr
      hU hDU hf hinj hd
    exact ⟨_, _, ⟨_, h1, h2, h3⟩, h4, h5, h6, rfl⟩
  · rintro ⟨_, f, ⟨U, hU, hDU, hf⟩, hinj, hd, rfl, -⟩
    exact ⟨_, _, comp_linearIsometryEquiv Complex.orthonormalBasisOneI.repr.symm hU hDU hf hinj hd⟩

/-! ### Sets that are not smooth balls -/

/-- Non-example: the unit circle of the plane is not a smooth closed ball of dimension 1.  A
continuous function on the circle takes the same value at some pair of opposite points, so it is not
injective. -/
theorem not_isSmoothBall_sphere :
    ¬ IsSmoothBall (𝓡 2) 1 (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rintro ⟨f, -, -, hemb, hB⟩
  have hmem : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (z : EuclideanSpace ℝ (Fin 2)) ∈
        range ((closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).domRestrict f) := fun z => by
    rw [range_domRestrict, hB]
    exact z.2
  -- the inverse of the embedding, as a function on the circle
  let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 1) := fun z =>
    hemb.toHomeomorph.symm ⟨z, hmem z⟩
  have hg : Continuous g := by fun_prop
  have hfg : ∀ z, f (g z) = z := fun z =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨z, hmem z⟩)
  have hS : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast one_lt_two) 0 1)
  have hd : Continuous fun z => g z 0 - g (-z) 0 := by fun_prop
  let z₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨z, hz⟩ : ∃ z, g z 0 - g (-z) 0 = 0 := by
    rcases le_total (g z₀ 0 - g (-z₀) 0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hd ⟨z₀, h⟩ ⟨-z₀, by rw [neg_neg]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hd ⟨-z₀, by rw [neg_neg]; linarith⟩ ⟨z₀, h⟩
  have h1 : g z = g (-z) := by
    ext i
    rw [Subsingleton.elim i 0]
    exact sub_eq_zero.1 hz
  have h2 : (z : EuclideanSpace ℝ (Fin 2)) = -z := by
    rw [← coe_neg_sphere, ← hfg z, ← hfg (-z), h1]
  have h3 : (z : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    exact self_eq_neg.1 (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) h2)
  simpa [h3] using z.2

/-- Non-example: two sides of a square that meet at a corner do not form a smooth closed ball of
dimension 1.  Both coordinates are smallest at the corner, so the differential of the embedding
would vanish there. -/
theorem not_isSmoothBall_angle :
    ¬ IsSmoothBall (𝓡 2) 1 {x : EuclideanSpace ℝ (Fin 2) | x 0 * x 1 = 0 ∧ ∀ i, x i ∈ Icc 0 1} := by
  rw [isSmoothBall_iff_exists_isSmoothEmbedding]
  rintro ⟨f, hf, hB⟩
  have hfc : ContDiff ℝ ∞ f := hf.contMDiff.contDiff
  have hfB : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, f x 0 * f x 1 = 0 ∧
      ∀ i, f x i ∈ Icc (0 : ℝ) 1 := fun x hx => hB.subset (mem_image_of_mem f hx)
  obtain ⟨u, hu, hfu⟩ : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ f '' closedBall 0 1 := by
    rw [hB]
    refine ⟨by simp, fun i => ?_⟩
    fin_cases i <;> simp
  obtain ⟨v, hv, hfv⟩ : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ f '' closedBall 0 1 := by
    rw [hB]
    refine ⟨by simp, fun i => ?_⟩
    fin_cases i <;> simp
  -- the corner is the image of a point between the preimages of the two end points
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := AffineMap.lineMap u v
  have hγ : Continuous fun t => f (γ t) 1 - f (γ t) 0 := by
    have := hfc.continuous
    have : Continuous γ := AffineMap.lineMap_continuous
    fun_prop
  obtain ⟨t, ht, hft⟩ : (0 : ℝ) ∈ (fun t => f (γ t) 1 - f (γ t) 0) '' Ioo 0 1 :=
    intermediate_value_Ioo zero_le_one hγ.continuousOn (by simp [γ, hfu, hfv])
  have huv : u ≠ v := by
    rintro rfl
    simpa using congrArg (fun x => x 0) (hfu.symm.trans hfv)
  have hw : γ t ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [← interior_closedBall _ one_ne_zero]
    exact (strictConvex_closedBall ℝ 0 1).openSegment_subset hu hv huv
      (openSegment_eq_image_lineMap ℝ u v ▸ mem_image_of_mem _ ht)
  have h0 : ∀ i, f (γ t) i = 0 := by
    have h1 := (hfB _ (ball_subset_closedBall hw)).1
    have h2 : f (γ t) 1 = f (γ t) 0 := sub_eq_zero.1 hft
    rw [h2, mul_self_eq_zero] at h1
    intro i
    fin_cases i
    exacts [h1, h2.trans h1]
  have hd : fderiv ℝ f (γ t) = 0 := by
    ext x i
    let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hmin : IsLocalMin (p ∘ f) (γ t) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx
      exact (h0 i).trans_le ((hfB x (ball_subset_closedBall hx)).2 i).1
    have := hmin.fderiv_eq_zero
    rw [fderiv_comp _ p.differentiableAt (hfc.differentiable (by simp) _), p.fderiv] at this
    exact DFunLike.congr_fun this x
  have h := hf.isImmersion.injective_mfderiv (by simp) (γ t)
  rw [mfderiv_eq_fderiv, hd] at h
  have : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 := h rfl
  simp at this

/-- A linear functional whose largest value on the closed unit ball is the one at the point `u` is
zero on the unit vectors orthogonal to `u`. -/
theorem apply_eq_zero_of_forall_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : V →L[ℝ] ℝ) {u v : V} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (hL : ∀ z ∈ closedBall (0 : V) 1, L z ≤ L u) : L v = 0 := by
  have h0 : 0 ≤ L u := by simpa using hL 0 (by simp)
  have h : ∀ t : ℝ, t * L v ≤ t ^ 2 / 2 * L u := fun t => by
    have hp : 0 < 1 + t ^ 2 / 2 := by positivity
    have hz : ‖(1 + t ^ 2 / 2)⁻¹ • (u + t • v)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp, mul_one]
      refine (abs_le_of_sq_le_sq' ?_ hp.le).2
      rw [norm_add_sq_real, real_inner_smul_right, huv, norm_smul, hv, Real.norm_eq_abs, mul_one,
        sq_abs]
      nlinarith [norm_nonneg u, sq_nonneg (t ^ 2)]
    have := hL _ (mem_closedBall_zero_iff.2 hz)
    rw [map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_le_iff₀ hp] at this
    linarith
  have h1 := h (L v / (L u + 1))
  have hp : 0 < L u + 1 := by linarith
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hp] at h1
  have h2 : L v ^ 2 / (L u + 1) ^ 2 / 2 * L u * (L u + 1) =
      L v ^ 2 * (L u / (2 * (L u + 1))) := by
    field_simp
  rw [h2] at h1
  have h3 : L u / (2 * (L u + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  nlinarith [sq_nonneg (L v)]

/-- Non-example: the square is not a smooth closed ball.  At a corner both coordinates are largest,
so the differential of the embedding would vanish on the tangent of the unit circle. -/
theorem not_isSmoothBall_square :
    ¬ IsSmoothBall (𝓡 2) 2 {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i| ≤ 1} := by
  rw [isSmoothBall_iff_exists_isSmoothEmbedding]
  rintro ⟨f, hf, hB⟩
  obtain ⟨u, hu, hfu⟩ : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ f '' closedBall 0 1 := by
    rw [hB]
    intro i
    fin_cases i <;> simp
  have hfd := hf.contMDiff.contDiff.differentiable (by simp) u
  obtain ⟨v, hv, huv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 := by
    have hne : (Submodule.span ℝ {u})ᗮ ≠ ⊥ := fun h => by
      have h1 := (Submodule.span ℝ {u}).finrank_add_finrank_orthogonal
      rw [h, finrank_bot, finrank_euclideanSpace_fin] at h1
      have h2 := finrank_span_le_card (R := ℝ) ({u} : Set (EuclideanSpace ℝ (Fin 2)))
      simp at h2
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw0, by
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]⟩
  have h0 : fderiv ℝ f u v = 0 := by
    ext i
    let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
    refine apply_eq_zero_of_forall_le (p.comp (fderiv ℝ f u)) (mem_closedBall_zero_iff.1 hu) hv huv
      fun z hz => ?_
    have hmax : IsMaxOn (fun z => f z i) (closedBall 0 1) u := fun z hz => by
      have h1 : f z ∈ {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i| ≤ 1} := hB ▸ mem_image_of_mem f hz
      have h2 : f u i = 1 := by rw [hfu]; fin_cases i <;> rfl
      exact ((le_abs_self _).trans (h1 i)).trans_eq h2.symm
    have := hmax.localize.hasFDerivWithinAt_nonpos
      (p.hasFDerivAt.comp u hfd.hasFDerivAt).hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset (y := z - u) ?_)
    · simpa using this
    · rw [add_sub_cancel]
      exact (convex_closedBall 0 1).segment_subset hu hz
  have h := hf.isImmersion.injective_mfderiv (by simp) u
  rw [mfderiv_eq_fderiv] at h
  have : v = 0 := h (h0.trans (map_zero _).symm)
  simp [this] at hv

end Published2.SmoothBallTests
