import Canon.Published5.SpectrumCollapse
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Tests for the collapse map of the Madsen–Tillmann spectrum

* The zero section goes to the planes of the tangential structure.
* A vector `v` other than zero moves the plane of `x` to the side of `v`.
* The coordinates on the unit ball do not matter: each map of the collapse is homotopic, with fixed
  base point, to the one that moves the plane of `x` by the vector `v / √(1 - |v|²)`.
-/

namespace Published5.SpectrumCollapseSanity

open CobordismProgram CobordismProgram.MadsenTillmann Filter Metric OpenPartialHomeomorph Set
open scoped Topology unitInterval

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) {n : ℕ}

/-- The zero section goes to the planes of the tangential structure. -/
theorem app_zero (x : stage θ n) :
    (spectrumCollapse θ).app n (ThomSpace.mk θ ⟨(x, 0), x.2, by simp, by simp⟩) =
      planeManifold θ n x := by
  have h : discCoordinate (0 : EuclideanSpace ℝ (Fin n)) = (0 : EuclideanSpace ℝ (Fin n)) := by
    rw [discCoordinate, if_pos (by simp)]
    congr 1
    ext i
    simp [ballPoint]
  change (planeManifold θ n x).translate (discCoordinate 0) = _
  rw [h]
  refine ManifoldSpace.ext (ext fun u => ?_) fun q hM hN => ?_
  · exact iff_of_eq (congrArg (· ∈ (planeManifold θ n x).manifold.1) (sub_zero u))
  · exact congrArg (planeManifold θ n x).toFun (Subtype.ext (Prod.ext (sub_zero q.1) rfl))

/-- A vector `v` of the open unit ball other than zero moves the plane of `x` to the side of `v`. -/
theorem exists_app_eq_translate {p : Disc θ n} (hp : ‖p.1.2‖ < 1) (h0 : p.1.2 ≠ 0) :
    ∃ c : EuclideanSpace ℝ (Fin n), 0 < inner ℝ c p.1.2 ∧
      (spectrumCollapse θ).app n (ThomSpace.mk θ p) =
        (planeManifold θ n ⟨p.1.1, p.2.1⟩).translate c := by
  refine ⟨ballPoint p.1.2, ?_, congrArg (ManifoldSpace.translate · _) (if_pos hp)⟩
  obtain ⟨i, hi⟩ : ∃ i, p.1.2 i ≠ 0 := by
    by_contra! h
    exact h0 (PiLp.ext h)
  have h1 := abs_lt.1 (abs_div_restRadius_lt_one hp i)
  have h2 : Real.artanh (p.1.2 i / restRadius p.1.2 i) ≠ 0 := by
    rw [Ne, Real.artanh_eq_zero_iff, not_or, not_or]
    exact ⟨h1.1.not_ge, div_ne_zero hi ((abs_nonneg _).trans_lt (abs_lt_restRadius hp i)).ne',
      h1.2.not_ge⟩
  have h3 : inner ℝ (ballPoint p.1.2) p.1.2 = ∑ i, p.1.2 i * ballPoint p.1.2 i := by
    simp [PiLp.inner_apply]
  simp only [h3, mul_ballPoint_eq]
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩

section Homotopy

/-- Coordinates on the open unit ball between those of the collapse map and `v / √(1 - |v|²)`. -/
noncomputable def mixedPoint (p : I × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 - (p.1 : ℝ)) • ballPoint p.2 + (p.1 : ℝ) • univUnitBall.symm p.2

/-- The inner product of a vector with its image tends to infinity towards the unit sphere. -/
theorem eventually_lt_inner_mixedPoint {p₀ : I × EuclideanSpace ℝ (Fin n)} (h₀ : ‖p₀.2‖ = 1)
    (R : ℝ) : ∀ᶠ p : I × EuclideanSpace ℝ (Fin n) in 𝓝 p₀, ‖p.2‖ < 1 →
      R < inner ℝ (mixedPoint p) p.2 := by
  have h1 : ∀ᶠ v in 𝓝 p₀.2, v ∈ ball 0 1 → R < inner ℝ (ballPoint v) v :=
    eventually_nhdsWithin_iff.1 ((tendsto_inner_ballPoint h₀).eventually_gt_atTop R)
  have h2 : ∀ᶠ v in 𝓝 p₀.2, v ∈ ball 0 1 → R < inner ℝ (univUnitBall.symm v) v := by
    have h3 : ∀ᶠ v in 𝓝 p₀.2, |R| * √(1 - ‖v‖ ^ 2) < ‖v‖ ^ 2 :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [h₀])
    filter_upwards [h3] with v hv hv1
    have h4 : 0 < √(1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by
      nlinarith [norm_nonneg v, mem_ball_zero_iff.1 hv1])
    rw [univUnitBall_symm_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div,
      lt_div_iff₀ h4]
    exact (mul_le_mul_of_nonneg_right (le_abs_self R) h4.le).trans_lt hv
  filter_upwards [continuous_snd.continuousAt.eventually (h1.and h2)] with p hp hp1
  have h3 := hp.1 (mem_ball_zero_iff.2 hp1)
  have h4 := hp.2 (mem_ball_zero_iff.2 hp1)
  have h5 := p.1.2.1
  have h6 := p.1.2.2
  simp only [mixedPoint, inner_add_left, inner_smul_left, conj_trivial]
  rcases h5.eq_or_lt with h | h
  · rw [← h]
    simpa using h3
  · nlinarith

open scoped Classical in
/-- The same coordinates with the value `∞` outside the open ball. -/
noncomputable def mixedCoordinate (p : I × EuclideanSpace ℝ (Fin n)) :
    OnePoint (EuclideanSpace ℝ (Fin n)) :=
  if ‖p.2‖ < 1 then mixedPoint p else .infty

theorem continuousAt_mixedCoordinate {p₀ : I × EuclideanSpace ℝ (Fin n)} (h₀ : ‖p₀.2‖ ≤ 1) :
    ContinuousAt mixedCoordinate p₀ := by
  rcases h₀.lt_or_eq with h | h
  · have hev : ∀ᶠ p : I × EuclideanSpace ℝ (Fin n) in 𝓝 p₀, ‖p.2‖ < 1 :=
      continuous_snd.norm.continuousAt.eventually (gt_mem_nhds h)
    have h1 : ContinuousAt univUnitBall.symm p₀.2 :=
      univUnitBall.continuousAt_symm (mem_ball_zero_iff.2 h)
    have h2 : ContinuousAt mixedPoint p₀ :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt.smul
        ((continuousAt_ballPoint h).comp continuousAt_snd)).add
        ((continuous_subtype_val.comp continuous_fst).continuousAt.smul (h1.comp continuousAt_snd))
    exact (OnePoint.continuous_coe.continuousAt.comp h2).congr
      (hev.mono fun p hp => (if_pos hp).symm)
  · rw [ContinuousAt, mixedCoordinate, if_neg h.not_lt,
      OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
    filter_upwards [eventually_lt_inner_mixedPoint h R] with p hp
    by_cases hp1 : ‖p.2‖ < 1
    · refine .inl ⟨mixedPoint p, fun hps => ?_, (if_pos hp1).symm⟩
      exact (hp hp1).not_ge ((real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hp1.le).trans (hR _ hps)))
    · exact .inr (if_neg hp1)

/-- The affine planes for these coordinates. -/
noncomputable def mixedManifold (p : I × Disc θ n) :
    ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (EuclideanSpace ℝ (Fin n)) :=
  (planeManifold θ n ⟨p.2.1.1, p.2.2.1⟩).translate (mixedCoordinate (p.1, p.2.1.2))

theorem continuous_mixedManifold : Continuous (mixedManifold θ (n := n)) := by
  have hc : Continuous fun p : I × Disc θ n => (p.1, p.2.1.2) :=
    continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hm : Continuous fun p : I × Disc θ n => mixedCoordinate (p.1, p.2.1.2) :=
    continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (f := fun p : I × Disc θ n => (p.1, p.2.1.2))
        (continuousAt_mixedCoordinate p.2.2.2.2) hc.continuousAt
  refine continuous_translate_planeManifold θ n continuous_snd hm fun p hp R => ?_
  have h : ‖p.2.1.2‖ = 1 := p.2.2.2.2.antisymm
    (not_lt.1 fun h => OnePoint.coe_ne_infty _ ((if_pos h).symm.trans hp))
  have hev := hc.continuousAt.eventually (eventually_lt_inner_mixedPoint (p₀ := (p.1, p.2.1.2)) h R)
  filter_upwards [hev] with q hq u hu
  by_cases hq1 : ‖q.2.1.2‖ < 1
  · rw [← OnePoint.coe_injective ((if_pos hq1).symm.trans hu)]
    exact hq hq1
  · exact (OnePoint.infty_ne_coe u ((if_neg hq1).symm.trans hu)).elim

/-- Up to a homotopy that fixes the base point, the collapse map moves the plane of `x` by the
vector `v / √(1 - |v|²)`. -/
theorem exists_homotopicRel : ∃ f : C(ThomSpace θ n, ManifoldSpace (EuclideanSpace ℝ (Fin d))
    (TangentialFibre θ) d (EuclideanSpace ℝ (Fin n))),
      (∀ p : Disc θ n, ‖p.1.2‖ < 1 → f (ThomSpace.mk θ p) =
        (planeManifold θ n ⟨p.1.1, p.2.1⟩).translate
          ((√(1 - ‖p.1.2‖ ^ 2))⁻¹ • p.1.2 : EuclideanSpace ℝ (Fin n))) ∧
      ((spectrumCollapse θ).app n).HomotopicRel f {ThomSpace.base θ n} := by
  let H : I × ThomSpace θ n → ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
      (EuclideanSpace ℝ (Fin n)) := fun q =>
    Quot.lift (Sum.elim (fun p => mixedManifold θ (q.1, p)) fun _ => .empty) (by
      rintro _ _ ⟨p, rfl, rfl, hp⟩
      change (planeManifold θ n _).translate (mixedCoordinate (q.1, p.1.2)) = _
      rw [mixedCoordinate, if_neg hp.not_lt]
      rfl) q.2
  have hH : Continuous H := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    have h := ((continuous_mixedManifold θ (n := n)).sumElim
      (continuous_const (X := I × Unit) (y := ManifoldSpace.empty))).comp
        (Homeomorph.prodSumDistrib (X := I) (Y := Disc θ n) (Z := Unit)).continuous
    refine h.congr ?_
    rintro ⟨t, p | u⟩ <;> rfl
  refine ⟨⟨fun z => H (1, z), hH.comp (continuous_const.prodMk continuous_id)⟩, fun p hp => ?_,
    ⟨⟨⟨⟨H, hH⟩, fun z => ?_, fun z => rfl⟩, ?_⟩⟩⟩
  · change (planeManifold θ n _).translate (mixedCoordinate (1, p.1.2)) = _
    rw [mixedCoordinate, if_pos hp]
    simp [mixedPoint, univUnitBall_symm_apply]
  · induction z using Quot.ind with
    | _ a =>
      rcases a with p | u
      · change (planeManifold θ n _).translate (mixedCoordinate (0, p.1.2)) =
          (planeManifold θ n _).translate (discCoordinate p.1.2)
        simp [mixedCoordinate, discCoordinate, mixedPoint]
      · rfl
  · rintro t _ rfl
    rfl

end Homotopy

end Published5.SpectrumCollapseSanity
