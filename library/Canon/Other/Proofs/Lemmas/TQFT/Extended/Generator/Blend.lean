import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.LevelFlow
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ZeroSet

/-!
# Blending two regular functions

If all convex combinations of two regular functions are regular and the two have the same signs on
an open set, then the first may be moved towards the second by any weight which is locally constant
off that set: every stage is regular, and at the end the signs are those of the second where the
weight is one or the signs agree.

## Main definitions

* `Bord2.Blend`: the data, with `Bord2.Blend.fn` the moving function and `Bord2.Blend.path` its
  level path.
-/

open Set Filter Topology Module
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Two functions with regular convex combinations and a weight which, off an open set where their
signs agree, is locally constant. -/
structure Blend (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The first function. -/
  first : E → ℝ
  /-- The second function. -/
  second : E → ℝ
  /-- The weight of the second. -/
  weight : E → ℝ
  /-- The cutoff of the motion. -/
  cutoff : E → ℝ
  /-- An open set on which the signs agree. -/
  agree : Set E
  isOpen_agree : IsOpen agree
  contDiff_weight : ContDiff ℝ ∞ weight
  contDiff_cutoff : ContDiff ℝ ∞ cutoff
  weight_mem : ∀ x, weight x ∈ Icc (0 : ℝ) 1
  regular : ∀ c ∈ Icc (0 : ℝ) 1, IsRegularFunction fun x ↦ (1 - c) * first x + c * second x
  sign_eq : ∀ x ∈ agree, SignType.sign (first x) = SignType.sign (second x)
  weight_eq : ∀ x, x ∉ agree → ∀ᶠ y in 𝓝 x, weight y = weight x
  cutoff_eq_one : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x, (1 - c) * first x + c * second x = 0 →
    ∀ᶠ y in 𝓝 x, cutoff y = 1

/-- A convex combination of positive numbers is positive. -/
theorem combination_pos {c u v : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (hv : 0 < v) :
    0 < (1 - c) * u + c * v :=
  convex_Ioi (0 : ℝ) hu hv (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 c)

/-- A convex combination of negative numbers is negative. -/
theorem combination_neg {c u v : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hu : u < 0) (hv : v < 0) :
    (1 - c) * u + c * v < 0 :=
  convex_Iio (0 : ℝ) hu hv (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 c)

namespace Blend

variable (D : Blend E)

/-- The moving function. -/
def fn (z : ℝ × E) : ℝ :=
  D.first z.2 + Real.smoothTransition z.1 * D.weight z.2 * (D.second z.2 - D.first z.2)

theorem regular_first : IsRegularFunction D.first := by
  simpa using D.regular 0 ⟨le_rfl, zero_le_one⟩

theorem regular_second : IsRegularFunction D.second := by
  simpa using D.regular 1 ⟨zero_le_one, le_rfl⟩

theorem contDiff_fn : ContDiff ℝ ∞ D.fn :=
  (D.regular_first.contDiff.comp contDiff_snd).add
    (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (D.contDiff_weight.comp contDiff_snd)).mul
        ((D.regular_second.contDiff.comp contDiff_snd).sub
          (D.regular_first.contDiff.comp contDiff_snd)))

theorem fn_of_le {τ : ℝ} (h : τ ≤ 0) (x : E) : D.fn (τ, x) = D.first x := by
  simp [fn, Real.smoothTransition.zero_of_nonpos h]

/-- The share of the second function at a stage. -/
def share (z : ℝ × E) : ℝ := Real.smoothTransition z.1 * D.weight z.2

theorem share_mem (z : ℝ × E) : D.share z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (D.weight_mem _).1,
    mul_le_one₀ (Real.smoothTransition.le_one _) (D.weight_mem _).1 (D.weight_mem _).2⟩

theorem fn_eq (z : ℝ × E) :
    D.fn z = (1 - D.share z) * D.first z.2 + D.share z * D.second z.2 := by
  simp only [fn, share]
  ring

theorem fn_eq_zero {z : ℝ × E} (hz : D.fn z = 0) (hU : z.2 ∈ D.agree) :
    D.first z.2 = 0 ∧ D.second z.2 = 0 := by
  have hs := D.sign_eq z.2 hU
  obtain ⟨h0, h1⟩ := D.share_mem z
  rw [fn_eq] at hz
  rcases lt_trichotomy (D.first z.2) 0 with h | h | h
  · rw [sign_neg h, eq_comm, sign_eq_neg_one_iff] at hs
    exact absurd hz (combination_neg ⟨h0, h1⟩ h hs).ne
  · rw [h, sign_zero, eq_comm, sign_eq_zero_iff] at hs
    exact ⟨h, hs⟩
  · rw [sign_pos h, eq_comm, sign_eq_one_iff] at hs
    exact absurd hz (combination_pos ⟨h0, h1⟩ h hs).ne'

theorem exists_fderiv_ne_zero (τ : ℝ) (x : E) (hz : D.fn (τ, x) = 0) :
    ∃ v : E, fderiv ℝ D.fn (τ, x) (0, v) ≠ 0 := by
  have hF : HasFDerivAt (fun y : E ↦ D.fn (τ, y))
      ((fderiv ℝ D.fn (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    (D.contDiff_fn.differentiable (by simp) (τ, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right τ x)
  suffices ∃ v, fderiv ℝ (fun y : E ↦ D.fn (τ, y)) x v ≠ 0 by
    obtain ⟨v, hv⟩ := this
    exact ⟨v, by rwa [hF.fderiv] at hv⟩
  by_cases hU : x ∈ D.agree
  · obtain ⟨h0, h1⟩ := D.fn_eq_zero hz hU
    obtain ⟨v, hv⟩ := exists_fderiv_pos D.regular_first h0
    have hev : ∀ᶠ y in 𝓝 x, SignType.sign (D.second y) = SignType.sign (D.first y) :=
      mem_of_superset (D.isOpen_agree.mem_nhds hU) fun y hy ↦ (D.sign_eq y hy).symm
    have hv' := fderiv_pos_of_sign D.regular_second D.regular_first h0 hev hv
    refine ⟨v, ne_of_gt ?_⟩
    have d0 := (D.regular_first.contDiff.differentiable (by simp) x).hasFDerivAt
    have d1 := (D.regular_second.contDiff.differentiable (by simp) x).hasFDerivAt
    have dw := (D.contDiff_weight.differentiable (by simp) x).hasFDerivAt
    have d : HasFDerivAt (fun y : E ↦ D.fn (τ, y)) _ x :=
      d0.add ((dw.const_mul (Real.smoothTransition τ)).mul (d1.sub d0))
    rw [d.fderiv]
    obtain ⟨hs0, hs1⟩ := D.share_mem (τ, x)
    have key : 0 < (1 - D.share (τ, x)) * fderiv ℝ D.first x v +
        D.share (τ, x) * fderiv ℝ D.second x v := by
      rcases hs0.eq_or_lt with h | h
      · simp [← h, hv]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs1) hv.le) (mul_pos h hv')
    simp only [share] at key
    simp [h0, h1]
    linarith
  · set c := D.share (τ, x) with hc
    have hcI := D.share_mem (τ, x)
    have he : (fun y : E ↦ D.fn (τ, y)) =ᶠ[𝓝 x] fun y ↦ (1 - c) * D.first y + c * D.second y := by
      filter_upwards [D.weight_eq x hU] with y hy
      simp [fn_eq, share, hc, hy]
    have hzero : (1 - c) * D.first x + c * D.second x = 0 := he.eq_of_nhds.symm.trans hz
    obtain ⟨v, hv⟩ := exists_fderiv_pos (D.regular c hcI) hzero
    exact ⟨v, by rw [he.fderiv_eq]; exact hv.ne'⟩

theorem rate_eq (z : ℝ × E) : fderiv ℝ D.fn z (1, 0) =
    deriv Real.smoothTransition z.1 * D.weight z.2 * (D.second z.2 - D.first z.2) := by
  have h1 : HasDerivAt (fun τ ↦ D.fn (τ, z.2)) (fderiv ℝ D.fn z (1, 0)) z.1 :=
    (D.contDiff_fn.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt (f := fun τ ↦ (τ, z.2))
      z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have h2 : HasDerivAt (fun τ ↦ D.fn (τ, z.2))
      (deriv Real.smoothTransition z.1 * D.weight z.2 * (D.second z.2 - D.first z.2)) z.1 :=
    ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      z.1).hasDerivAt.mul_const (D.weight z.2)).mul_const
        (D.second z.2 - D.first z.2)).const_add (D.first z.2)
  exact h1.unique h2

/-- The level path of a blend, given where its motion is seen. -/
def path (b : Basis (Fin n) ℝ E)
    (h : ∃ C : Set (ℝ × E), IsCompact C ∧ ∀ q : ℝ × E,
      (∀ᶠ k in 𝓝 (0 : ℝ × E), fderiv ℝ D.fn (q + k) (1, 0) * D.cutoff (q + k).2 = 0) ∨
        ∃ c : ℝ × E, q + c ∈ C ∧ ∀ᶠ k in 𝓝 (0 : ℝ × E),
          D.fn (q + k + c) = D.fn (q + k) ∧ D.cutoff (q + k + c).2 = D.cutoff (q + k).2) :
    LevelPath E n where
  basis := b
  fn := D.fn
  cutoff := D.cutoff
  contDiff_fn := D.contDiff_fn
  contDiff_cutoff := D.contDiff_cutoff
  fderiv_ne_zero := D.exists_fderiv_ne_zero
  cutoff_eq_one τ x hx := D.cutoff_eq_one _ (D.share_mem (τ, x)) x ((D.fn_eq (τ, x)).symm.trans hx)
  exists_isCompact := h

/-- At the end the signs are those of the second function, if they agree where the weight is not
one. -/
theorem sign_fn_one (h : ∀ x, x ∉ D.agree → D.weight x = 1) (x : E) :
    SignType.sign (D.fn (1, x)) = SignType.sign (D.second x) := by
  have h1 : D.fn (1, x) = (1 - D.weight x) * D.first x + D.weight x * D.second x := by
    simp [fn_eq, share]
  by_cases hU : x ∈ D.agree
  · obtain ⟨hw0, hw1⟩ := D.weight_mem x
    have hs := D.sign_eq x hU
    rcases lt_trichotomy (D.second x) 0 with h2 | h2 | h2
    · rw [sign_neg h2, sign_eq_neg_one_iff] at hs
      rw [sign_neg h2, h1, sign_eq_neg_one_iff]
      exact combination_neg ⟨hw0, hw1⟩ hs h2
    · rw [h2, sign_zero, sign_eq_zero_iff] at hs
      simp [h1, h2, hs]
    · rw [sign_pos h2, sign_eq_one_iff] at hs
      rw [sign_pos h2, h1, sign_eq_one_iff]
      exact combination_pos ⟨hw0, hw1⟩ hs h2
  · simp [h1, h x hU]

/-- The field is at rest over points at which the weight or the cutoff vanishes or the functions
are equal. -/
theorem velocity_eq_zero {b : Basis (Fin n) ℝ E} {h} {x : E}
    (hx : D.weight x = 0 ∨ D.cutoff x = 0 ∨ D.first x = D.second x) (u : ℝ) :
    (D.path b h).velocity (u, x) = 0 := by
  have h0 : (D.path b h).rate (u, x) * D.cutoff x = 0 := by
    show fderiv ℝ D.fn (u, x) (1, 0) * D.cutoff x = 0
    rw [rate_eq]
    rcases hx with hx | hx | hx <;> simp [hx]
  simp only [LevelPath.velocity]
  show (-((D.path b h).rate (u, x) * D.cutoff x) / _) • _ = 0
  simp [h0]

/-- The level path of a blend exists if it moves only inside a closed set whose points are, with
their surroundings, translates of those of a compact set. -/
theorem exists_isCompact {K C : Set E} (hK : IsClosed K)
    (hsupp : ∀ x, x ∉ K → D.weight x = 0 ∨ D.cutoff x = 0) (hC : IsCompact C)
    (h : ∀ x ∈ K, ∃ c, x + c ∈ C ∧ ∀ᶠ k in 𝓝 (0 : E), D.first (x + k + c) = D.first (x + k) ∧
      D.second (x + k + c) = D.second (x + k) ∧ D.weight (x + k + c) = D.weight (x + k) ∧
        D.cutoff (x + k + c) = D.cutoff (x + k)) :
    ∃ C' : Set (ℝ × E), IsCompact C' ∧ ∀ q : ℝ × E,
      (∀ᶠ k in 𝓝 (0 : ℝ × E), fderiv ℝ D.fn (q + k) (1, 0) * D.cutoff (q + k).2 = 0) ∨
        ∃ c : ℝ × E, q + c ∈ C' ∧ ∀ᶠ k in 𝓝 (0 : ℝ × E),
          D.fn (q + k + c) = D.fn (q + k) ∧ D.cutoff (q + k + c).2 = D.cutoff (q + k).2 := by
  refine ⟨Icc (0 : ℝ) 1 ×ˢ C, isCompact_Icc.prod hC, fun q ↦ ?_⟩
  by_cases hq : q ∈ Icc (0 : ℝ) 1 ×ˢ K
  · obtain ⟨c, hc, hk⟩ := h q.2 hq.2
    refine Or.inr ⟨(0, c), ⟨by simpa using hq.1, hc⟩, ?_⟩
    filter_upwards [(continuous_snd.tendsto (0 : ℝ × E)).eventually hk] with k hk
    simp [fn, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
  · have ht : Tendsto (fun k ↦ q + k) (𝓝 0) (𝓝 q) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ × E) (f := fun k ↦ q + k)
    refine Or.inl ((ht.eventually ((isClosed_Icc.prod hK).isOpen_compl.mem_nhds hq)).mono
      fun k hk ↦ ?_)
    generalize q + k = z at hk ⊢
    rw [rate_eq]
    rcases not_and_or.1 (mt mem_prod.2 hk) with h1 | h1
    · suffices deriv Real.smoothTransition z.1 = 0 by simp [this]
      rw [mem_Icc, not_and_or, not_le, not_le] at h1
      rcases h1 with h1 | h1
      · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds h1)
          fun y hy ↦ Real.smoothTransition.zero_of_nonpos (le_of_lt hy)), deriv_const]
      · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds h1)
          fun y hy ↦ Real.smoothTransition.one_of_one_le (le_of_lt hy)), deriv_const]
    · rcases hsupp _ h1 with h1 | h1 <;> simp [h1]

/-- The diffeomorphism of a blend whose signs agree where the weight is not one: it carries the
signs of the first function to those of the second and fixes the points of weight zero. -/
theorem exists_diffeo [FiniteDimensional ℝ E] (b : Basis (Fin n) ℝ E) (h)
    (hone : ∀ x, x ∉ D.agree → D.weight x = 1) :
    ∃ θ : E ≃ₜ E, ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      (∀ x, SignType.sign (D.second (θ x)) = SignType.sign (D.first x)) ∧
      (∀ x, 0 < LinearMap.det (fderiv ℝ θ x).toLinearMap) ∧
      (∀ x, D.weight x = 0 → θ x = x ∧ θ.symm x = x) ∧
      (∀ γ : ℝ → E, (∀ u, HasDerivAt γ ((D.path b h).velocity (u, γ u)) u) → θ (γ 0) = γ 1) ∧
      ∀ x, ∃ γ : ℝ → E, γ 0 = x ∧ ∀ u, HasDerivAt γ ((D.path b h).velocity (u, γ u)) u := by
  obtain ⟨θ, hθ, hθ', hsgn, hdet, hflow, hex⟩ := (D.path b h).exists_diffeo
  refine ⟨θ, hθ, hθ', fun x ↦ ?_, hdet, fun x hx ↦ ?_, hflow, hex⟩
  · rw [← D.sign_fn_one hone (θ x)]
    refine (hsgn x).trans ?_
    show SignType.sign (D.fn (0, x)) = _
    rw [D.fn_of_le le_rfl]
  · have hfix : θ x = x := hflow (fun _ ↦ x) fun u ↦
      (hasDerivAt_const u x).congr_deriv (D.velocity_eq_zero (Or.inl hx) u).symm
    exact ⟨hfix, θ.symm_apply_eq.2 hfix.symm⟩

end Blend

end Canon.Bord2
