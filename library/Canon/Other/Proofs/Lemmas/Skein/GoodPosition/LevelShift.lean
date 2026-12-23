import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Bands
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Shifts of levels and the diffeomorphisms of bands they give

A shift of levels is a diffeomorphism of the real line with positive derivative that is the
identity outside an interval. Such shifts of the levels of disjoint bands extend by the identity to
a diffeomorphism of the surface, as the closed strips are closed.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- A smooth self-map of the line with positive derivative that fixes the complement of an
interval. -/
structure LevelShift where
  /-- The map. -/
  toFun : ℝ → ℝ
  /-- The lower bound of the moved levels. -/
  lower : ℝ
  /-- The upper bound of the moved levels. -/
  upper : ℝ
  contDiff : ContDiff ℝ ∞ toFun
  deriv_pos : ∀ x, 0 < deriv toFun x
  eq_self : ∀ x ∉ Icc lower upper, toFun x = x

namespace LevelShift

variable (σ : LevelShift)

/-- A shift increases. -/
lemma strictMono : StrictMono σ.toFun := strictMono_of_deriv_pos σ.deriv_pos

/-- A shift is onto. -/
lemma surjective : Surjective σ.toFun := by
  refine σ.contDiff.continuous.surjective ?_ ?_
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop σ.upper] with x hx
    exact (σ.eq_self x fun h => hx.not_ge h.2).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_lt_atBot σ.lower] with x hx
    exact (σ.eq_self x fun h => hx.not_ge h.1).symm

/-- The inverse map of a shift. -/
def inverse : ℝ → ℝ := (Equiv.ofBijective σ.toFun ⟨σ.strictMono.injective, σ.surjective⟩).symm

/-- The inverse map undoes the shift on the left. -/
lemma inverse_apply (x : ℝ) : σ.inverse (σ.toFun x) = x :=
  (Equiv.ofBijective σ.toFun ⟨σ.strictMono.injective, σ.surjective⟩).symm_apply_apply x

/-- The inverse map undoes the shift on the right. -/
lemma apply_inverse (x : ℝ) : σ.toFun (σ.inverse x) = x :=
  (Equiv.ofBijective σ.toFun ⟨σ.strictMono.injective, σ.surjective⟩).apply_symm_apply x

/-- The inverse map is differentiable, with the reciprocal derivative. -/
lemma hasDerivAt_inverse (x : ℝ) :
    HasDerivAt σ.inverse (deriv σ.toFun (σ.inverse x))⁻¹ x := by
  have hc : Continuous σ.inverse :=
    (σ.strictMono.orderIsoOfSurjective _ σ.surjective).toHomeomorph.symm.continuous.congr
      fun y => σ.strictMono.injective <| by
        rw [σ.apply_inverse]
        exact (σ.strictMono.orderIsoOfSurjective _ σ.surjective).apply_symm_apply y
  exact HasDerivAt.of_local_left_inverse hc.continuousAt
    ((σ.contDiff.differentiable (by simp)) _).hasDerivAt (σ.deriv_pos _).ne'
    (.of_forall σ.apply_inverse)

/-- The inverse map is smooth. -/
lemma contDiff_inverse : ContDiff ℝ ∞ σ.inverse := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  set q := σ.inverse x
  have hd : HasFDerivAt σ.toFun ((ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (deriv σ.toFun q) (σ.deriv_pos q).ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) q := by
    refine ((σ.contDiff.differentiable (by simp)) q).hasDerivAt.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  have h := σ.contDiff.contDiffAt.to_localInverse hd (by simp)
  rw [show σ.toFun q = x from σ.apply_inverse x] at h
  refine h.congr_of_eventuallyEq ?_
  have hst := σ.contDiff.contDiffAt.hasStrictFDerivAt' hd (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have := hst.eventually_right_inverse
  rw [show σ.toFun q = x from σ.apply_inverse x] at this
  filter_upwards [this] with y hy
  exact σ.strictMono.injective ((σ.apply_inverse y).trans hy.symm)

/-- The inverse shift. -/
def symm : LevelShift where
  toFun := σ.inverse
  lower := σ.lower
  upper := σ.upper
  contDiff := σ.contDiff_inverse
  deriv_pos x := by
    rw [(σ.hasDerivAt_inverse x).deriv]
    exact inv_pos.2 (σ.deriv_pos _)
  eq_self x hx := by rw [← σ.eq_self x hx, σ.inverse_apply, σ.eq_self x hx]

/-- The shift part way from `σ` to `τ`. -/
def interpolate (τ : LevelShift) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) : LevelShift where
  toFun x := (1 - l) * σ.toFun x + l * τ.toFun x
  lower := min σ.lower τ.lower
  upper := max σ.upper τ.upper
  contDiff := (contDiff_const.mul σ.contDiff).add (contDiff_const.mul τ.contDiff)
  deriv_pos x := by
    have h : HasDerivAt (fun x => (1 - l) * σ.toFun x + l * τ.toFun x)
        ((1 - l) * deriv σ.toFun x + l * deriv τ.toFun x) x :=
      (((σ.contDiff.differentiable (by simp)) x).hasDerivAt.const_mul _).add
        (((τ.contDiff.differentiable (by simp)) x).hasDerivAt.const_mul _)
    rw [h.deriv]
    rcases eq_or_lt_of_le hl.1 with h0 | h0
    · rw [← h0]
      simpa using σ.deriv_pos x
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hl.2]) (σ.deriv_pos x).le)
        (mul_pos h0 (τ.deriv_pos x))
  eq_self x hx := by
    rw [σ.eq_self x fun h => hx ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩,
      τ.eq_self x fun h => hx ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩]
    ring

/-- The shift that moves nothing. -/
protected def refl : LevelShift where
  toFun := id
  lower := 0
  upper := 0
  contDiff := contDiff_id
  deriv_pos _ := by simp
  eq_self _ _ := rfl

/-- A shift translates a given interval of levels, moving only levels whose distance from its
centre is at most proportional to the translation and the width, up to any positive slack. -/
lemma exists_forall_exists_translate : ∃ C : ℝ, 0 ≤ C ∧ ∀ a c η W : ℝ, 0 < η → 0 ≤ W →
    ∃ σ : LevelShift, (∀ x ∈ Icc (a - W) (a + W), σ.toFun x = x + (c - a)) ∧
      σ.lower = a - 2 * (2 * (C * |c - a|) + η + W) ∧
      σ.upper = a + 2 * (2 * (C * |c - a|) + η + W) := by
  set θ : ℝ → ℝ := Real.smoothTransition
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  have hθd : ∀ x, HasDerivAt θ (deriv θ x) x := fun x =>
    ((hθ.differentiable (by simp)) x).hasDerivAt
  obtain ⟨C, hC⟩ := (show HasCompactSupport (deriv θ) from
    HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => by
      rcases lt_or_gt_of_ne (show x ≠ 0 from fun h => hx (by simp [h])) with h | h
      · have : θ =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        rw [this.deriv_eq, deriv_const]
      · have h1 : 1 < x := lt_of_not_ge fun h1 => hx ⟨h.le, h1⟩
        have : θ =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h1] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [this.deriv_eq, deriv_const]).exists_bound_of_continuous
    (contDiff_infty_iff_deriv.1 hθ).2.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun a c η W hη hW => ?_⟩
  set d := c - a
  set R := 2 * (C * |d|) + η + W
  have hR : 0 < R := by positivity
  set u : ℝ → ℝ := fun x => (x - a) / R + 2
  set v : ℝ → ℝ := fun x => (a - x) / R + 2
  set ψ : ℝ → ℝ := fun x => θ (u x) * θ (v x)
  have hψ : ∀ x, HasDerivAt ψ (deriv θ (u x) * R⁻¹ * θ (v x) +
      θ (u x) * (deriv θ (v x) * -R⁻¹)) x := fun x => by
    refine ((hθd _).comp x ?_).mul ((hθd _).comp x ?_)
    · simpa [u, div_eq_mul_inv] using (((hasDerivAt_id x).sub_const a).div_const R).add_const (2:ℝ)
    · simpa [v, div_eq_mul_inv, neg_div] using
        (((hasDerivAt_id x).const_sub a).div_const R).add_const (2 : ℝ)
  refine ⟨⟨fun x => x + d * ψ x, a - 2 * R, a + 2 * R, ?_, fun x => ?_, fun x hx => ?_⟩, ?_,
    rfl, rfl⟩
  · exact contDiff_id.add (contDiff_const.mul ((hθ.comp (by fun_prop)).mul (hθ.comp (by fun_prop))))
  · rw [((hasDerivAt_id' x).fun_add ((hψ x).const_mul d)).deriv]
    have hb : ∀ y z, |deriv θ y * R⁻¹ * θ z| ≤ C * R⁻¹ := fun y z => by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hR),
        abs_of_nonneg (Real.smoothTransition.nonneg z)]
      exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one z) |>.trans
        (mul_le_mul_of_nonneg_right (hC y) (by positivity))
    have h := abs_sub (deriv θ (u x) * R⁻¹ * θ (v x)) (deriv θ (v x) * R⁻¹ * θ (u x))
    have h₁ := hb (u x) (v x)
    have h₂ := hb (v x) (u x)
    have hlt : |d| * (2 * (C * R⁻¹)) < 1 := by
      rw [show |d| * (2 * (C * R⁻¹)) = 2 * (C * |d|) / R by ring, div_lt_one hR]
      simp only [R]
      linarith
    have := neg_abs_le (d * (deriv θ (u x) * R⁻¹ * θ (v x) +
      θ (u x) * (deriv θ (v x) * -R⁻¹)))
    have hle : |d * (deriv θ (u x) * R⁻¹ * θ (v x) + θ (u x) * (deriv θ (v x) * -R⁻¹))| ≤
        |d| * (2 * (C * R⁻¹)) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg d)
      rw [show θ (u x) * (deriv θ (v x) * -R⁻¹) = -(deriv θ (v x) * R⁻¹ * θ (u x)) by ring,
        ← sub_eq_add_neg]
      linarith
    linarith
  · have : θ (u x) * θ (v x) = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · rw [show θ (u x) = 0 from Real.smoothTransition.zero_of_nonpos (by
          show (x - a) / R + 2 ≤ 0
          rw [div_add' _ _ _ hR.ne', div_nonpos_iff]
          exact .inr ⟨by linarith, hR.le⟩), zero_mul]
      · rw [show θ (v x) = 0 from Real.smoothTransition.zero_of_nonpos (by
          show (a - x) / R + 2 ≤ 0
          rw [div_add' _ _ _ hR.ne', div_nonpos_iff]
          exact .inr ⟨by linarith, hR.le⟩), mul_zero]
    simp [ψ, this]
  · intro x hx
    have hWR : W ≤ R := by
      have : 0 ≤ C * |d| := by positivity
      simp only [R]
      linarith
    have hu : 1 ≤ u x := by
      show 1 ≤ (x - a) / R + 2
      rw [div_add' _ _ _ hR.ne', le_div_iff₀ hR]
      linarith [hx.1]
    have hv : 1 ≤ v x := by
      show 1 ≤ (a - x) / R + 2
      rw [div_add' _ _ _ hR.ne', le_div_iff₀ hR]
      linarith [hx.2]
    simp [ψ, θ, Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.one_of_one_le hv, d]

/-- A shift that translates a given interval of levels. -/
lemma exists_translate (a c : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    ∃ σ : LevelShift, ∀ x ∈ Icc (a - W) (a + W), σ.toFun x = x + (c - a) :=
  let ⟨_, _, h⟩ := exists_forall_exists_translate
  let ⟨σ, hσ, _⟩ := h a c 1 W one_pos hW
  ⟨σ, hσ⟩

/-- A shift taking any given level to any other. -/
lemma exists_shift (a c : ℝ) : ∃ σ : LevelShift, σ.toFun a = c :=
  let ⟨σ, hσ⟩ := exists_translate a c le_rfl
  ⟨σ, by simpa using hσ a (by simp)⟩

/-- Levels near zero are taken to zero by shifts of the levels near zero. -/
lemma exists_shift_near {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, δ ≤ ε ∧ ∀ a : ℝ, |a| ≤ δ →
    ∃ σ : LevelShift, σ.toFun a = 0 ∧ -ε ≤ σ.lower ∧ σ.upper ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_forall_exists_translate
  refine ⟨ε / (2 * (4 * C + 1)), by positivity, div_le_self hε.le (by linarith), fun a ha => ?_⟩
  obtain ⟨σ, hσ, hl, hu⟩ := h a 0 (ε / 4) 0 (by positivity) le_rfl
  rw [le_div_iff₀ (by positivity)] at ha
  rw [zero_sub, abs_neg] at hl hu
  obtain ⟨h₁, h₂⟩ := abs_le.1 (le_refl |a|)
  exact ⟨σ, by simpa using hσ a (by simp), by rw [hl]; nlinarith, by rw [hu]; nlinarith⟩

end LevelShift

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {ι : Type*}

open scoped Classical in
/-- The self-map of the surface that applies `g e` to the levels of the band `b e` and fixes the
points outside all bands. -/
def bandsMap (b : ι → LevelBand F) (g : ι → ℝ → ℝ) (x : F) : F :=
  if h : ∃ e, x ∈ (b e).range then
    (b h.choose).toFun (g h.choose ((b h.choose).level x), (invFun (b h.choose).toFun x).2)
  else x

variable {b : ι → LevelBand F} (hb : Pairwise (Disjoint on fun e => (b e).range))
include hb

/-- Within a band the levels are changed and the places kept. -/
lemma bandsMap_toFun (g : ι → ℝ → ℝ) (e : ι) (q : ℝ × ℝ) :
    bandsMap b g ((b e).toFun q) = (b e).toFun (g e q.1, q.2) := by
  have h : ∃ e', (b e).toFun q ∈ (b e').range := ⟨e, q, rfl⟩
  have he : h.choose = e :=
    by_contra fun hne => (hb hne).notMem_of_mem_left h.choose_spec ⟨q, rfl⟩
  rw [bandsMap, dif_pos h, he, LevelBand.level_toFun,
    leftInverse_invFun (b e).isOpenEmbedding.injective q]

omit hb in
/-- Outside the bands nothing moves. -/
lemma bandsMap_of_notMem (g : ι → ℝ → ℝ) {x : F} (hx : ∀ e, x ∉ (b e).range) :
    bandsMap b g x = x :=
  dif_neg fun ⟨e, he⟩ => hx e he

/-- Outside strips that contain all the moved levels nothing moves. -/
lemma bandsMap_eq_self {g : ι → ℝ → ℝ} {A B : ι → ℝ} (hg : ∀ e, ∀ x ∉ Icc (A e) (B e), g e x = x)
    {x : F} (hx : ∀ e, x ∉ (b e).strip (A e) (B e)) : bandsMap b g x = x := by
  by_cases h : ∃ e, x ∈ (b e).range
  · obtain ⟨e, q, rfl⟩ := h
    rw [bandsMap_toFun hb, hg e q.1 fun h => hx e ⟨q, ⟨h, trivial⟩, rfl⟩]
  · exact bandsMap_of_notMem g (not_exists.1 h)

/-- A smooth family of changes of levels, supported in fixed strips, gives a smooth family of
self-maps of the surface. -/
theorem contMDiff_bandsMap [IsManifold (𝓡∂ 2) ∞ F] [Finite ι] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {g : X → ι → ℝ → ℝ} (hg : ∀ e, ContDiff ℝ ∞ fun p : X × ℝ => g p.1 e p.2)
    {A B : ι → ℝ} (hgA : ∀ s e, ∀ x ∉ Icc (A e) (B e), g s e x = x) :
    ContMDiff (𝓘(ℝ, X).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : X × F => bandsMap b (g p.1) p.2 := by
  rintro ⟨s, x⟩
  by_cases h : ∃ e, x ∈ (b e).range
  · obtain ⟨e, q, rfl⟩ := h
    have hi : ContMDiffAt (𝓘(ℝ, X).prod (𝓡∂ 2)) 𝓘(ℝ, X × (ℝ × ℝ)) ∞
        (fun p : X × F => (p.1, invFun (b e).toFun p.2)) (s, (b e).toFun q) :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_invFun (b e).contMDiff (b e).isOpenEmbedding
        ((b e).bijective_mfderiv q)).comp (f := fun p : X × F => p.2) (s, (b e).toFun q)
          contMDiffAt_snd)
    have hc : ContDiff ℝ ∞ fun p : X × (ℝ × ℝ) => (g p.1 e p.2.1, p.2.2) :=
      ((hg e).comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd
    refine (((b e).contMDiff _).comp _
      (hc.contMDiff.contMDiffAt.comp _ hi)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem
      ((b e).isOpen_range.mem_nhds ⟨q, rfl⟩)] with p hp
    obtain ⟨y, hy⟩ := hp
    show bandsMap b (g p.1) p.2 =
      (b e).toFun (g p.1 e (invFun (b e).toFun p.2).1, (invFun (b e).toFun p.2).2)
    rw [← hy, bandsMap_toFun hb, leftInverse_invFun (b e).isOpenEmbedding.injective y]
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hx : ∀ e, x ∉ (b e).strip (A e) (B e) := fun e he =>
      h ⟨e, (b e).strip_subset_range _ _ he⟩
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_all.2 fun e =>
      ((b e).isClosed_strip (A e) (B e)).isOpen_compl.mem_nhds (hx e))] with p hp
    exact bandsMap_eq_self hb (hgA p.1) hp

/-- The diffeomorphism of the surface given by shifts of the levels of the bands. -/
def bandsDiffeomorph [IsManifold (𝓡∂ 2) ∞ F] [Finite ι] (σ : ι → LevelShift) :
    F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F where
  toFun := bandsMap b fun e => (σ e).toFun
  invFun := bandsMap b fun e => (σ e).symm.toFun
  left_inv x := by
    by_cases h : ∃ e, x ∈ (b e).range
    · obtain ⟨e, q, rfl⟩ := h
      rw [bandsMap_toFun hb, bandsMap_toFun hb]
      exact congrArg (b e).toFun (Prod.ext ((σ e).inverse_apply q.1) rfl)
    · rw [bandsMap_of_notMem _ (not_exists.1 h), bandsMap_of_notMem _ (not_exists.1 h)]
  right_inv x := by
    by_cases h : ∃ e, x ∈ (b e).range
    · obtain ⟨e, q, rfl⟩ := h
      rw [bandsMap_toFun hb, bandsMap_toFun hb]
      exact congrArg (b e).toFun (Prod.ext ((σ e).apply_inverse q.1) rfl)
    · rw [bandsMap_of_notMem _ (not_exists.1 h), bandsMap_of_notMem _ (not_exists.1 h)]
  contMDiff_toFun := (contMDiff_bandsMap hb (g := fun (_ : ℝ) e => (σ e).toFun)
    (fun e => (σ e).contDiff.comp contDiff_snd) fun _ e => (σ e).eq_self).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_bandsMap hb (g := fun (_ : ℝ) e => (σ e).symm.toFun)
    (fun e => (σ e).symm.contDiff.comp contDiff_snd) fun _ e => (σ e).symm.eq_self).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

end Canon.Skein
