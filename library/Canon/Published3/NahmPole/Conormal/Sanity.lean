/-
Tests for conormal functions.
-/
import Canon.Published3.NahmPole.Conormal
import Canon.Gauge.NahmPole.Polyhomogeneous.Sanity
import Canon.Lemmas.Links3.NahmPole.Conormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tests for conormal functions

* For a complex exponent `γ` the function `y^γ` is conormal of order `a` exactly if `a ≤ Re γ`, with
  any number of derivatives; so `y^i` is conormal of order zero.
* `1 / log y` is conormal of order zero, though it is not polyhomogeneous.
* `sin (1 / y)` is conormal of order zero only without derivatives: the order `k` of regularity
  matters.
* Functions that are smooth up to the boundary are conormal of order zero, and polyhomogeneous
  functions are conormal of some order.
* Derivatives along the tangent vector fields cost one order of regularity and no power of `y`.
* The bounds may be asked on compact sets, and infinitely many derivatives are all finite numbers.
-/

noncomputable section

namespace Published3.ConormalSanity

open Set Filter KapustinWitten KapustinWitten.PolyhomogeneousSanity
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The half space `y ≥ 0`. -/
def halfSpace : Set Coord := {z | 0 ≤ z 3}

/-- It is open in itself. -/
theorem halfSpace_eq : ∃ U : Set Coord, IsOpen U ∧ halfSpace = U ∩ {z | 0 ≤ z 3} := half_eq

/-- Its part above the boundary. -/
theorem halfSpace_inter_pos : halfSpace ∩ {z | 0 < z 3} = pos := half_inter_pos

/-! ### Functions of the height -/

/-- The conormal derivatives of a function of the height `y`: if `g (j + 1)` is `y` times the
derivative of `g j`, they are zero or one of the functions `g j`. -/
theorem conormalDeriv_height {O : Set Coord} (hO : IsOpen O) (h0 : ∀ z ∈ O, z 3 ≠ 0)
    {g : ℕ → ℝ → E}
    (hg : ∀ j, ∀ z ∈ O, HasDerivAt (g j) ((z 3)⁻¹ • g (j + 1) (z 3)) (z 3)) (l : List (Fin 4)) :
    (∀ z ∈ O, conormalDeriv l (fun w => g 0 (w 3)) z = g l.length (z 3)) ∨
      ∀ z ∈ O, conormalDeriv l (fun w => g 0 (w 3)) z = 0 := by
  induction l with
  | nil => exact Or.inl fun z _ => rfl
  | cons μ l ih =>
    rcases ih with ih | ih
    · have hF : ∀ z ∈ O, fderiv ℝ (conormalDeriv l fun w => g 0 (w 3)) z (Pi.single μ 1) =
          (Pi.single μ (1 : ℝ) : Coord) 3 • (z 3)⁻¹ • g (l.length + 1) (z 3) := fun z hz => by
        have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z
        have hev : (conormalDeriv l fun w => g 0 (w 3)) =ᶠ[𝓝 z] g l.length ∘ fun w => w 3 :=
          eventually_of_mem (hO.mem_nhds hz) ih
        rw [hev.fderiv_eq, ((hg l.length z hz).hasFDerivAt.comp z h3).fderiv]
        simp
      by_cases hμ : μ = 3
      · subst hμ
        refine Or.inl fun z hz => ?_
        simp only [conormalDeriv, if_true, hF z hz, List.length_cons, Pi.single_eq_same, one_smul]
        rw [smul_smul, mul_inv_cancel₀ (h0 z hz), one_smul]
      · refine Or.inr fun z hz => ?_
        simp only [conormalDeriv, hF z hz, Pi.single_eq_of_ne (Ne.symm hμ), zero_smul, smul_zero]
    · refine Or.inr fun z hz => ?_
      have hev : (conormalDeriv l fun w => g 0 (w 3)) =ᶠ[𝓝 z] fun _ => 0 :=
        eventually_of_mem (hO.mem_nhds hz) ih
      simp only [conormalDeriv, hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply,
        zero_apply, smul_zero]

/-- The path that goes straight down to the origin. -/
theorem tendsto_single : Tendsto (fun y : ℝ => (Pi.single 3 y : Coord)) (𝓝[>] 0)
    (𝓝[halfSpace ∩ {z | 0 < z 3}] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((continuous_single (A := fun _ : Fin 4 => ℝ) 3).tendsto' 0 0
    (Pi.single_zero 3)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  exact ⟨show 0 ≤ (Pi.single 3 y : Coord) 3 by simpa using hy.le,
    show 0 < (Pi.single 3 y : Coord) 3 by simpa using hy⟩

/-- The functions `γ ^ j y ^ γ`, with complex values. -/
def powDeriv (γ : ℂ) (j : ℕ) (y : ℝ) : ℂ := γ ^ j * (y : ℂ) ^ γ

/-- Each is `y` times the derivative of the one before. -/
theorem hasDerivAt_powDeriv (γ : ℂ) (j : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (powDeriv γ j) (y⁻¹ • powDeriv γ (j + 1) y) y := by
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have h : HasDerivAt (fun y : ℝ => (y : ℂ) ^ γ) (γ * (y : ℂ) ^ (γ - 1)) y := by
    have h1 := (Complex.hasStrictDerivAt_cpow_const (c := γ) (x := (y : ℂ))
      (Complex.ofReal_mem_slitPlane.2 hy)).hasDerivAt
    exact h1.comp_ofReal
  refine (h.const_mul (γ ^ j)).congr_deriv ?_
  rw [powDeriv, Complex.real_smul, Complex.cpow_sub _ _ hy', Complex.cpow_one]
  push_cast
  field_simp
  ring

/-- If a function of the height is conormal of order `a` on the half space, then so is bounded its
quotient by `y^a` along the normal axis. -/
theorem exists_bound_single {k : ℕ∞} {a : ℝ} {f : Coord → E} (h : IsConormalOn k a halfSpace f)
    {l : List (Fin 4)} (hl : (l.length : ℕ∞) ≤ k) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝[>] (0 : ℝ), ‖conormalDeriv l f (Pi.single 3 y)‖ ≤ C * y ^ a := by
  obtain ⟨C, hC⟩ := h.2.2 l hl 0 (show (0 : Coord) ∈ halfSpace from le_refl (0 : ℝ)) rfl
  exact ⟨C, by simpa using tendsto_single.eventually hC⟩

/-- **Powers of `y`**: for a complex exponent `γ` the function `y^γ` is conormal of order `a`
exactly if `a ≤ Re γ`, with any number of derivatives. -/
theorem isConormalOn_cpow_iff (k : ℕ∞) (a : ℝ) (γ : ℂ) :
    IsConormalOn k a halfSpace (fun z => (z 3 : ℂ) ^ γ) ↔ a ≤ γ.re := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := exists_bound_single h (l := []) (by simp)
    by_contra! hlt
    have hlim := (tendsto_rpow_atTop (show 0 < a - γ.re by linarith)).comp
      tendsto_inv_nhdsGT_zero
    obtain ⟨y, h1, h2, (hy : 0 < y)⟩ :=
      (hC.and ((hlim.eventually_gt_atTop C).and self_mem_nhdsWithin)).exists
    simp only [conormalDeriv, Pi.single_eq_same, Complex.norm_cpow_eq_rpow_re_of_pos hy] at h1
    have h3 : y⁻¹ ^ (a - γ.re) * y ^ a = y ^ γ.re := by
      rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]
      ring_nf
    rw [← h3] at h1
    exact absurd (le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hy _)) (not_le.2 h2)
  · intro h
    refine ⟨halfSpace_eq, ?_, fun l _ z₀ _ h0 => ⟨‖γ‖ ^ l.length, ?_⟩⟩
    · rw [halfSpace_inter_pos]
      have hl : ContDiffOn ℝ ∞ (fun z : Coord => ((Real.log (z 3) : ℝ) : ℂ)) pos :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.log fun z (hz : 0 < z 3) => hz.ne')
      refine (hl.mul (contDiffOn_const (c := γ))).cexp.congr fun z (hz : 0 < z 3) => ?_
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hz.ne'),
        Complex.ofReal_log hz.le]
    · rw [halfSpace_inter_pos]
      have hd := conormalDeriv_height isOpen_pos (fun z (hz : 0 < z 3) => hz.ne')
        (g := powDeriv γ) (fun j z hz => hasDerivAt_powDeriv γ j hz) l
      have h1 : ∀ᶠ z : Coord in 𝓝[pos] z₀, z 3 < 1 := nhdsWithin_le_nhds
        ((continuous_apply 3).continuousAt.eventually_lt continuousAt_const
          (show z₀ 3 < 1 by rw [h0]; exact one_pos))
      filter_upwards [self_mem_nhdsWithin, h1] with z (hz : 0 < z 3) hz1
      have hb : ‖powDeriv γ l.length (z 3)‖ ≤ ‖γ‖ ^ l.length * z 3 ^ a := by
        rw [powDeriv, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hz]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hz hz1.le h)
          (by positivity)
      simp only [powDeriv, pow_zero, one_mul] at hd
      rcases hd with hd | hd
      · rw [hd z hz]
        exact hb
      · rw [hd z hz, norm_zero]
        exact (norm_nonneg _).trans hb

/-- The source's first example: `y^i` is conormal of order zero. -/
theorem isConormalOn_cpow_I : IsConormalOn ⊤ 0 halfSpace fun z => (z 3 : ℂ) ^ Complex.I :=
  (isConormalOn_cpow_iff _ _ _).2 (by simp)

/-- The source's second example: `1 / log y` is conormal of order zero, here below height one. -/
theorem isConormalOn_inv_log : IsConormalOn ⊤ 0 strip fun z => (Real.log (z 3))⁻¹ := by
  have hS : strip ∩ {z | 0 < z 3} = openStrip := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, le_of_lt (show 0 < z 3 from h.1)⟩, h.1⟩⟩
  refine ⟨⟨_, isOpen_lt (continuous_apply 3) continuous_const, rfl⟩, ?_, fun l _ z₀ _ h0 => ?_⟩
  · rw [hS]
    exact ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.log
      fun z (hz : z ∈ openStrip) => (show 0 < z 3 from hz.1).ne').inv
        fun z hz => (Real.log_neg hz.1 hz.2).ne
  · rw [hS]
    have hd := conormalDeriv_height isOpen_openStrip (fun z hz => (show 0 < z 3 from hz.1).ne')
      (g := logInvDeriv) (fun j z hz => by
        simpa [div_eq_inv_mul] using hasDerivAt_logInvDeriv j hz.1 hz.2) l
    have hlim : Tendsto (fun z : Coord => logInvDeriv l.length (z 3)) (𝓝[openStrip] z₀) (𝓝 0) := by
      have h1 : Tendsto (logInvDeriv l.length) (𝓝[>] 0) (𝓝 0) := by
        have := ((Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot).pow (l.length + 1)).const_mul
          ((-1 : ℝ) ^ l.length * l.length.factorial)
        rwa [zero_pow (by omega), mul_zero] at this
      exact h1.comp ((tendsto_height h0).mono_left (nhdsWithin_mono _ inter_subset_left))
    refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hlim (Metric.closedBall_mem_nhds 0 one_pos)] with z hz h1
    have h2 : ‖logInvDeriv l.length (z 3)‖ ≤ 1 := by simpa [Real.dist_eq] using h1
    simp only [Real.rpow_zero, mul_one]
    have h3 : logInvDeriv 0 = fun y => (Real.log y)⁻¹ := by
      funext y
      simp [logInvDeriv]
    simp only [h3] at hd
    rcases hd with hd | hd
    · rwa [hd z hz]
    · rw [hd z hz, norm_zero]
      exact zero_le_one

/-! ### The order of regularity -/

/-- `sin (1 / y)` is conormal of order zero without derivatives. -/
theorem isConormalOn_sin_inv : IsConormalOn 0 0 halfSpace fun z => Real.sin (z 3)⁻¹ := by
  refine ⟨halfSpace_eq, ?_, fun l hl z₀ _ _ => ⟨1, Eventually.of_forall fun z => ?_⟩⟩
  · rw [halfSpace_inter_pos]
    exact ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z (hz : 0 < z 3) => hz.ne').sin
  · obtain rfl : l = [] := by simpa using hl
    simpa [conormalDeriv] using Real.abs_sin_le_one _

/-- **The order of regularity matters**: one derivative of `sin (1 / y)` is not bounded. -/
theorem not_isConormalOn_sin_inv : ¬ IsConormalOn 1 0 halfSpace fun z => Real.sin (z 3)⁻¹ := by
  intro h
  obtain ⟨C, hC⟩ := exists_bound_single h (l := [3]) (by simp)
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) * (2 * Real.pi))⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        Real.two_pi_pos).inv_tendsto_atTop
    · exact inv_pos.2 (mul_pos (by positivity) Real.two_pi_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt C
  obtain ⟨n, hn, hnm⟩ := ((hlim.eventually hC).and (eventually_ge_atTop m)).exists
  set y : ℝ := ((n + 1 : ℕ) * (2 * Real.pi))⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 (mul_pos (by positivity) Real.two_pi_pos)
  have hval : conormalDeriv [3] (fun z : Coord => Real.sin (z 3)⁻¹) (Pi.single 3 y) = -y⁻¹ := by
    have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 (Pi.single 3 y)
    have hi : HasDerivAt (fun s : ℝ => s⁻¹) (-((Pi.single 3 y : Coord) 3 ^ 2)⁻¹)
        ((Pi.single 3 y : Coord) 3) := hasDerivAt_inv (by simpa using hy0.ne')
    have hF := (hi.comp_hasFDerivAt (Pi.single 3 y : Coord) h3).sin
    simp only [conormalDeriv, if_true]
    erw [hF.fderiv]
    have hc : Real.cos y⁻¹ = 1 := by
      rw [hy, inv_inv]
      exact Real.cos_nat_mul_two_pi _
    simp [hc]
    field_simp
  rw [hval, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy0), Real.rpow_zero, mul_one, hy,
    inv_inv] at hn
  have h1 : (m : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hnm.trans (Nat.le_succ n)
  have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity]

/-- Fewer derivatives and a smaller order ask for less. -/
theorem isConormalOn_mono {k k' : ℕ∞} {a a' : ℝ} {S : Set Coord} {f : Coord → E} (hk : k' ≤ k)
    (ha : a' ≤ a) (h : IsConormalOn k a S f) : IsConormalOn k' a' S f := by
  refine ⟨h.1, h.2.1, fun l hl z₀ hz₀ h0 => ?_⟩
  obtain ⟨C, hC⟩ := h.2.2 l (hl.trans hk) z₀ hz₀ h0
  refine ⟨max C 0, ?_⟩
  have h1 : ∀ᶠ z : Coord in 𝓝[S ∩ {z | 0 < z 3}] z₀, z 3 < 1 := nhdsWithin_le_nhds
    ((continuous_apply 3).continuousAt.eventually_lt continuousAt_const
      (show z₀ 3 < 1 by rw [h0]; exact one_pos))
  filter_upwards [hC, h1, self_mem_nhdsWithin] with z hz hz1 hz2
  have hy : 0 < z 3 := hz2.2
  exact (hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _))).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hy hz1.le ha) (le_max_right _ _))

/-- Conormality is conormality with every finite number of derivatives. -/
theorem isConormalOn_top_iff {a : ℝ} {S : Set Coord} {f : Coord → E} :
    IsConormalOn ⊤ a S f ↔ ∀ n : ℕ, IsConormalOn n a S f :=
  ⟨fun h _ => isConormalOn_mono le_top le_rfl h, fun h => ⟨(h 0).1, (h 0).2.1, fun l _ =>
    (h l.length).2.2 l le_rfl⟩⟩

/-- The derivative along the last vector field of a list. -/
theorem conormalDeriv_append (l : List (Fin 4)) (μ : Fin 4) (f : Coord → E) :
    conormalDeriv (l ++ [μ]) f = conormalDeriv l (conormalDeriv [μ] f) := by
  induction l with
  | nil => rfl
  | cons ν l ih => simp only [List.cons_append, conormalDeriv, ih]

/-- **Derivatives along the tangent vector fields** `y ∂_y` and `∂ₓ` lose one order of regularity
and no power of `y`. -/
theorem isConormalOn_deriv {k : ℕ} {a : ℝ} {S : Set Coord} {f : Coord → E}
    (h : IsConormalOn (k + 1 : ℕ) a S f) (μ : Fin 4) :
    IsConormalOn k a S (conormalDeriv [μ] f) := by
  refine ⟨h.1, contDiffOn_conormalDeriv (isOpen_inter_pos h.1) h.2.1 [μ], fun l hl z₀ hz₀ h0 => ?_⟩
  rw [← conormalDeriv_append]
  refine h.2.2 _ ?_ z₀ hz₀ h0
  have : l.length ≤ k := by exact_mod_cast hl
  exact_mod_cast (show (l ++ [μ]).length ≤ k + 1 by simpa using this)

/-! ### Smooth and polyhomogeneous functions -/

/-- **Functions smooth up to the boundary** are conormal of order zero. -/
theorem isConormalOn_of_contDiff {f : Coord → E} (hf : ContDiff ℝ ∞ f) :
    IsConormalOn ⊤ 0 halfSpace f := by
  refine ⟨halfSpace_eq, hf.contDiffOn, fun l _ z₀ _ h0 => ?_⟩
  have hl : ∀ l, IsFlatOfOrder 0 (conormalDeriv l f) := fun l => by
    induction l with
    | nil => exact hf
    | cons μ l ih => exact ih.step μ
  obtain ⟨C, δ, hδ, hb⟩ := (hl l).bound z₀ h0
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hδ)] with z hz hz'
  simpa using hb z hz' (le_of_lt (show 0 < z 3 from hz.2))

/-- **Polyhomogeneous functions** are conormal of some order. -/
theorem exists_isConormalOn {S : Set Coord} {f : Coord → E} (h : IsPolyhomogeneousOn S f) :
    ∃ a, IsConormalOn ⊤ a S f := by
  obtain ⟨a, ha⟩ := exists_order h
  exact ⟨a, h.1, h.2.1, fun l _ => ha l⟩

/-- Conormality does not imply polyhomogeneity. -/
theorem exists_isConormalOn_not_isPolyhomogeneousOn :
    ∃ (S : Set Coord) (f : Coord → ℝ), IsConormalOn ⊤ 0 S f ∧ ¬ IsPolyhomogeneousOn S f :=
  ⟨_, _, isConormalOn_inv_log, not_isPolyhomogeneousOn_inv_log⟩

/-- A function with a kink in the interior is not conormal, whatever the number of derivatives. -/
theorem not_isConormalOn_kink (k : ℕ∞) (a : ℝ) :
    ¬ IsConormalOn k a halfSpace fun z => |z 3 - 1| + (z 3 - 1) := by
  rintro ⟨-, hsm, -⟩
  rw [halfSpace_inter_pos] at hsm
  have hd : DifferentiableAt ℝ (fun t : ℝ => |t| + t) 0 := by
    have hline : DifferentiableAt ℝ (fun t : ℝ => (Pi.single 3 (t + 1) : Coord)) 0 :=
      differentiableAt_pi.2 fun μ => by
        by_cases h : μ = 3
        · subst h; simp
        · simp [h]
    have hz : (Pi.single 3 ((0 : ℝ) + 1) : Coord) ∈ pos := by simp [pos]
    have := ((hsm.differentiableOn (by simp)).differentiableAt
      (isOpen_pos.mem_nhds hz)).comp 0 hline
    simpa [Function.comp_def] using this
  exact not_differentiableAt_abs_zero (by simpa using hd.sub differentiableAt_id)

/-- **Bounds on compact sets** say the same. -/
theorem isConormalOn_half_iff {k : ℕ∞} {a : ℝ} {f : Coord → E} :
    IsConormalOn k a halfSpace f ↔ ContDiffOn ℝ ∞ f pos ∧
      ∀ l : List (Fin 4), (l.length : ℕ∞) ≤ k → ∀ K ⊆ halfSpace, IsCompact K →
        ∃ C : ℝ, ∀ z ∈ K, 0 < z 3 → ‖conormalDeriv l f z‖ ≤ C * z 3 ^ a := by
  rw [isConormalOn_iff_isCompact halfSpace_eq, halfSpace_inter_pos]

end Published3.ConormalSanity

end
