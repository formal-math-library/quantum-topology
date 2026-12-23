import Canon.Lemmas.Skein.Interpolation
import Canon.Skein.SimpleMulticurveClass.Witnesses.DiscCurves

/-!
# Small perturbations of the curves in the closed unit disc

A path of the closed unit disc is moved inwards, and along a small combination of the products
of two of the functions `1, t, t²` or `1, cos 2πt, sin 2πt`. The ends of an arc stay where they
are. If the marked points lie on the boundary circle, then for small coefficients the moved path
is followed by a curve again, at every time of the motion.
-/

noncomputable section

open Set Module Manifold Topology Filter
open scoped ContDiff Real

namespace Skein.DiscPerturbation

open HomotopicMulticurves TransverseFamily DiscCurves Interpolation

attribute [local instance] DiscCurves.fact_finrank

/-- The weight of the perturbation of a curve: `1` for a loop, and for an arc a function which
is positive between the two ends and vanishes at the ends. -/
def weight (loop : Bool) (t : ℝ) : ℝ := if loop then 1 else t * (1 - t)

theorem contDiff_weight (loop : Bool) : ContDiff ℝ ∞ (weight loop) := by
  cases loop
  · exact contDiff_id.mul (contDiff_const.sub contDiff_id)
  · exact contDiff_const

theorem weight_mem_Icc {loop : Bool} {t : ℝ} (ht : t ∈ MarkedCurve.domain loop) :
    weight loop t ∈ Icc (0 : ℝ) 1 := by
  cases loop
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    exact ⟨mul_nonneg ht'.1 (sub_nonneg.2 ht'.2),
      show t * (1 - t) ≤ 1 by nlinarith [ht'.1, ht'.2]⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem weight_pos {loop : Bool} {t : ℝ} (ht : loop = true ∨ t ∈ Ioo 0 1) : 0 < weight loop t := by
  cases loop
  · have ht' := ht.resolve_left Bool.false_ne_true
    exact mul_pos ht'.1 (sub_pos.2 ht'.2)
  · exact one_pos

/-- The coefficients of a perturbation. -/
abbrev Coeff : Type := Fin 3 × Fin 3 → ℂ

/-- The path `γ` moved inwards by the factor `ε` and along the combination with the coefficients
`a`, at the time `σ`. -/
def moved (loop : Bool) (γ : ℝ → ℂ) (ε : ℝ) (a : Coeff) (σ t : ℝ) : ℂ :=
  γ t + σ * weight loop t * (comb (fun k => products loop k t) a - ε * γ t)

theorem moved_zero (loop : Bool) (γ : ℝ → ℂ) (ε : ℝ) (a : Coeff) : moved loop γ ε a 0 = γ :=
  funext fun t => by simp [moved]

theorem abs_products_le {loop : Bool} {t : ℝ} (ht : t ∈ MarkedCurve.domain loop)
    (k : Fin 3 × Fin 3) : |products loop k t| ≤ 1 := by
  have h : ∀ k, |basic loop k t| ≤ 1 := fun k => by
    cases loop
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have h1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht'.1], ht'.2⟩
      fin_cases k
      · exact (abs_one).le
      · exact h1
      · show |t ^ 2| ≤ 1
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg t) h1
    · fin_cases k
      · exact (abs_one).le
      · exact Real.abs_cos_le_one _
      · exact Real.abs_sin_le_one _
  rw [products, abs_mul]
  exact mul_le_one₀ (h k.1) (abs_nonneg _) (h k.2)

theorem norm_comb_products_le {loop : Bool} {t : ℝ} (ht : t ∈ MarkedCurve.domain loop) (a : Coeff) :
    ‖comb (fun k => products loop k t) a‖ ≤ 9 * ‖a‖ := by
  rw [comb_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ k ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
      ‖(products loop k t : ℂ) * a k‖ ≤ ‖a‖ := fun k _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_products_le ht k)).trans (norm_le_pi_norm a k)
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  simp

/-- A moved path stays in the disc, and where it has been moved it is inside the disc. -/
theorem norm_moved_le {loop : Bool} {γ : ℝ → ℂ} {ε σ t : ℝ} {a : Coeff}
    (ht : t ∈ MarkedCurve.domain loop) (hγ : ‖γ t‖ ≤ 1) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Icc (0 : ℝ) 1) (ha : 9 * ‖a‖ < ε) :
    ‖moved loop γ ε a σ t‖ ≤ 1 ∧ (0 < σ * weight loop t → ‖moved loop γ ε a σ t‖ < 1) := by
  have hw := weight_mem_Icc ht
  obtain ⟨r, hr⟩ : ∃ r, r = σ * weight loop t := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg hσ.1 hw.1
  have hr1 : r ≤ 1 := hr ▸ mul_le_one₀ hσ.2 hw.1 hw.2
  have hε1 : 0 ≤ 1 - r * ε := by nlinarith [hε.1, hε.2]
  have e : moved loop γ ε a σ t =
      ((1 - r * ε : ℝ) : ℂ) * γ t + (r : ℂ) * comb (fun k => products loop k t) a := by
    rw [moved, hr]
    push_cast
    ring
  have h1 : ‖moved loop γ ε a σ t‖ ≤ (1 - r * ε) + r * (9 * ‖a‖) := by
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε1]
      exact mul_le_of_le_one_right hε1 hγ
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact mul_le_mul_of_nonneg_left (norm_comb_products_le ht a) hr0
  refine ⟨h1.trans (by nlinarith), fun hpos => h1.trans_lt ?_⟩
  rw [← hr] at hpos
  nlinarith

theorem contDiff_comb {κ : Type*} [Fintype κ] {f : κ → ℝ → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k)) :
    ContDiff ℝ ∞ fun t => comb fun k => f k t :=
  ContDiff.sum fun k _ => (hf k).smul contDiff_const

theorem hasDerivAt_comb {κ : Type*} [Fintype κ] {f : κ → ℝ → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (a : κ → ℂ) (t : ℝ) :
    HasDerivAt (fun t => comb (fun k => f k t) a) (comb (fun k => deriv (f k) t) a) t := by
  simp only [comb_apply]
  exact HasDerivAt.fun_sum fun k _ =>
    (((hf k).differentiable (by simp) t).hasDerivAt.ofReal_comp).mul_const (a k)

variable {B : Set (ClosedBall 2)} {loop : Bool} {γ : ℝ → ℂ}

/-- The velocity of a moved path, as a function of the position `z` and the velocity `v` of the
path at the parameter `t`. -/
def movedVelocity (loop : Bool) (ε : ℝ) (a : Coeff) (σ t : ℝ) (z v : ℂ) : ℂ :=
  v + σ * (deriv (weight loop) t * (comb (fun k => products loop k t) a - ε * z) +
    weight loop t * (comb (fun k => deriv (products loop k) t) a - ε * v))

theorem hasDerivWithinAt_moved (h : IsDiscPath B loop γ) (ε : ℝ) (a : Coeff) (σ : ℝ) {t : ℝ}
    (ht : t ∈ MarkedCurve.domain loop) :
    HasDerivWithinAt (moved loop γ ε a σ) (movedVelocity loop ε a σ t (γ t)
      (derivWithin γ (MarkedCurve.domain loop) t)) (MarkedCurve.domain loop) t := by
  have h1 : HasDerivWithinAt γ (derivWithin γ (MarkedCurve.domain loop) t)
      (MarkedCurve.domain loop) t :=
    ((h.contDiffOn t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t => (weight loop t : ℂ)) (deriv (weight loop) t : ℝ)
      (MarkedCurve.domain loop) t :=
    (((contDiff_weight loop).differentiable (by simp) t).hasDerivAt.ofReal_comp).hasDerivWithinAt
  have h3 := (hasDerivAt_comb (contDiff_products loop) a t).hasDerivWithinAt
    (s := MarkedCurve.domain loop)
  have h4 := h1.add ((h2.mul (h3.sub (h1.const_mul (ε : ℂ)))).const_mul (σ : ℂ))
  refine (h4.congr_of_mem (fun u _ => ?_) ht)
  simp only [moved, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  ring

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    (hf : Function.Periodic f 1) : Function.Periodic (deriv f) 1 := fun t => by
  rw [← deriv_comp_add_const, show (fun x => f (x + 1)) = f from funext hf]

theorem continuous_clamp (loop : Bool) : Continuous (clamp loop) := by
  cases loop
  · exact continuous_subtype_val.comp continuous_projIcc
  · exact continuous_id

theorem continuous_movedVelocity (loop : Bool) {G V : ℝ → ℂ} (hG : Continuous G)
    (hV : Continuous V) : Continuous fun x : (ℝ × Coeff) × (ℝ × ℝ) =>
      movedVelocity loop x.1.1 x.1.2 x.2.1 x.2.2 (G x.2.2) (V x.2.2) := by
  have h1 : ∀ k, Continuous (products loop k) := fun k => (contDiff_products loop k).continuous
  have h2 : ∀ k, Continuous (deriv (products loop k)) := fun k =>
    (contDiff_products loop k).continuous_deriv (by simp)
  have h3 := (contDiff_weight loop).continuous
  have h4 := (contDiff_weight loop).continuous_deriv (by simp)
  simp only [movedVelocity, comb_apply]
  fun_prop

/-- The velocity of a slightly moved path vanishes nowhere. -/
theorem eventually_movedVelocity_ne_zero (h : IsDiscPath B loop γ) :
    ∀ᶠ x : ℝ × Coeff in 𝓝 0, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ MarkedCurve.domain loop,
      movedVelocity loop x.1 x.2 σ t (γ t) (derivWithin γ (MarkedCurve.domain loop) t) ≠ 0 := by
  have hG : Continuous fun t => γ (clamp loop t) :=
    h.contDiffOn.continuousOn.comp_continuous (continuous_clamp loop) (clamp_mem loop)
  have hV : Continuous fun t => derivWithin γ (MarkedCurve.domain loop) (clamp loop t) :=
    (h.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_domain loop) (by simp)).comp_continuous
      (continuous_clamp loop) (clamp_mem loop)
  have key := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    |>.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ × Coeff))
      (P := fun x y => movedVelocity loop x.1 x.2 y.1 y.2 (γ (clamp loop y.2))
        (derivWithin γ (MarkedCurve.domain loop) (clamp loop y.2)) ≠ 0) fun y _ => by
    refine (continuous_movedVelocity loop hG hV).continuousAt.eventually_ne ?_
    simp only [movedVelocity, Prod.fst_zero, Prod.snd_zero, map_zero, Complex.ofReal_zero, zero_mul,
      sub_zero, mul_zero, add_zero]
    exact h.derivWithin_ne_zero _ (clamp_mem loop _)
  filter_upwards [key] with x hx σ hσ t ht
  cases loop
  · have := hx (σ, t) ⟨hσ, ht⟩
    rwa [clamp_of_mem ht] at this
  · have hp : Function.Periodic (fun t => movedVelocity true x.1 x.2 σ t (γ t)
        (derivWithin γ (MarkedCurve.domain true) t)) 1 := fun t => by
      have h1 : ∀ k, Function.Periodic (products true k) 1 := fun k =>
        (periodic_basic k.1).mul (periodic_basic k.2)
      have h2 : ∀ k, deriv (products true k) (t + 1) = deriv (products true k) t := fun k =>
        periodic_deriv (h1 k) t
      have h3 : deriv (weight true) (t + 1) = deriv (weight true) t :=
        periodic_deriv (f := weight true) (fun _ => rfl) t
      have h4 : ∀ t, derivWithin γ (MarkedCurve.domain true) t = deriv γ t := fun t => by
        rw [PlaneMarkedCurve.domain_true, derivWithin_univ]
      simp only [movedVelocity, h4, h3, h2, fun k => h1 k t, h.periodic rfl t,
        periodic_deriv (h.periodic rfl) t]
      rfl
    have hf := hp.sub_int_mul_eq ⌊t⌋ (x := t)
    rw [mul_one, ← Int.fract] at hf
    have := hx (σ, Int.fract t) ⟨hσ, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [← hf]
    exact this

/-- When the marked points lie on the boundary of the disc, the paths which are moved slightly
are followed by curves again. -/
theorem eventually_isDiscPath_moved (hB : ∀ p ∈ B, ‖coord p‖ = 1) (h : IsDiscPath B loop γ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝 (0 : Coeff), ∀ σ ∈ Icc (0 : ℝ) 1,
      IsDiscPath B loop (moved loop γ ε a σ) := by
  have key := eventually_movedVelocity_ne_zero h
  rw [Prod.zero_eq_mk, nhds_prod_eq] at key
  filter_upwards [nhdsWithin_le_nhds key.curry, Ioo_mem_nhdsGT one_pos] with ε hε hε1
  have hsmall : ∀ᶠ a in 𝓝 (0 : Coeff), 9 * ‖a‖ < ε := by
    have : Continuous fun a : Coeff => 9 * ‖a‖ := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hε1.1)
  filter_upwards [hε, hsmall] with a ha ha' σ hσ
  have hdom : ∀ t, (loop = true ∨ t ∈ Ioo 0 1) → t ∈ MarkedCurve.domain loop := fun t ht => by
    cases loop
    · exact Ioo_subset_Icc_self (ht.resolve_left Bool.false_ne_true)
    · exact mem_univ t
  refine ⟨fun hl t => ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun hl => ?_, fun t ht hm => ?_⟩
  · subst hl
    have h1 : ∀ k, products true k (t + 1) = products true k t :=
      fun k => (periodic_basic k.1).mul (periodic_basic k.2) t
    simp only [moved, h1, h.periodic rfl t]
    rfl
  · have h1 : ContDiff ℝ ∞ fun t => comb (fun k => products loop k t) a :=
      (contDiff_comb (contDiff_products loop)).clm_apply contDiff_const
    have h2 : ContDiff ℝ ∞ fun t => (weight loop t : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_weight loop)
    exact h.contDiffOn.add (((contDiff_const.mul h2).contDiffOn).mul
      (h1.contDiffOn.sub (contDiffOn_const.mul h.contDiffOn)))
  · rw [(hasDerivWithinAt_moved h ε a σ ht).derivWithin (uniqueDiffOn_domain loop t ht)]
    exact ha σ hσ t ht
  · exact (norm_moved_le ht (h.norm_le t ht) hε1 hσ ha').1
  · subst hl
    have e0 : moved false γ ε a σ 0 = γ 0 := by simp [moved, weight]
    have e1 : moved false γ ε a σ 1 = γ 1 := by simp [moved, weight]
    rw [e0, e1]
    exact h.mem_marked rfl
  · rcases eq_or_lt_of_le hσ.1 with rfl | hσ0
    · rw [moved_zero] at hm
      exact h.notMem_marked t ht hm
    · have h1 := norm_moved_le (hdom t ht) (h.norm_le t (hdom t ht)) hε1 hσ ha'
      have h2 := hB _ hm
      rw [coord_point h1.1] at h2
      exact (h1.2 (mul_pos hσ0 (weight_pos ht))).ne h2

theorem contDiffOn_moved (h : IsDiscPath B loop γ) (ε : ℝ) (a : Coeff) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => moved loop γ ε a p.1 p.2)
      (Icc 0 1 ×ˢ MarkedCurve.domain loop) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ p.2) (Icc 0 1 ×ˢ MarkedCurve.domain loop) :=
    h.contDiffOn.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) * weight loop p.2 :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      (Complex.ofRealCLM.contDiff.comp ((contDiff_weight loop).comp contDiff_snd))
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => comb (fun k => products loop k p.2) a :=
    ((contDiff_comb (contDiff_products loop)).clm_apply contDiff_const).comp contDiff_snd
  exact h1.add (h2.contDiffOn.mul (h3.contDiffOn.sub (contDiffOn_const.mul h1)))

theorem moved_ends (γ : ℝ → ℂ) (ε : ℝ) (a : Coeff) (σ : ℝ) :
    moved false γ ε a σ 0 = γ 0 ∧ moved false γ ε a σ 1 = γ 1 := by
  simp [moved, weight]

end Skein.DiscPerturbation

end
