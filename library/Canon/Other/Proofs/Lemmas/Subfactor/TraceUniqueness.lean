import Canon.Other.Proofs.Lemmas.Subfactor.Averaging

/-!
# Uniqueness of the trace of a II₁ factor

Projections of a II₁ factor are compared by their traces. So a positive tracial functional takes
at a projection of small trace a small value, and as the averages of the unitary conjugates of an
element converge to its trace in the norm of the trace, such a functional is a multiple of the
trace.

## Main results

* `Canon.FiniteVonNeumannAlgebra.exists_isStarProjection_cut`: spectral cut of `x⋆x`.
* `Canon.FiniteVonNeumannAlgebra.exists_partialIsometry_of_tr_le`: comparison of projections.
* `Canon.FiniteVonNeumannAlgebra.eq_tr_of_tracial`: the trace is unique.
-/

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder ComplexConjugate

universe u

namespace Canon.FiniteVonNeumannAlgebra

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- A bounded sequence that is Cauchy in `L²(M)` has a limit in `M`. -/
theorem exists_tendsto_toL2 {x : ℕ → M} (hx : ∀ n, ‖x n‖ ≤ 1)
    (hc : CauchySeq fun n => toL2 (x n)) :
    ∃ a, ‖a‖ ≤ 1 ∧ Tendsto (fun n => toL2 (x n)) atTop (𝓝 (toL2 a)) := by
  obtain ⟨a, ha, hlim⟩ := complete_unitBall x hx fun ε hε => by
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hc (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨K, fun m hm n hn => ?_⟩
    have h := hK m hm n hn
    rw [dist_eq_norm, ← map_sub] at h
    rw [← norm_toL2_sq, ← Real.sq_sqrt hε.le]
    exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  refine ⟨a, ha, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have h := hlim.sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr fun n => ?_
  rw [← map_sub, norm_toL2]
  rfl

theorem tendsto_toL2_mul {x y : ℕ → M} {a b : M} {C : ℝ} (hy : ∀ n, ‖y n‖ ≤ C)
    (hxa : Tendsto (fun n => toL2 (x n)) atTop (𝓝 (toL2 a)))
    (hyb : Tendsto (fun n => toL2 (y n)) atTop (𝓝 (toL2 b))) :
    Tendsto (fun n => toL2 (x n * y n)) atTop (𝓝 (toL2 (a * b))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hxa hyb ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using (hxa.mul_const C).add (hyb.const_mul ‖a‖))
  rw [← map_sub, show x n * y n - a * b = (x n - a) * y n + a * (y n - b) by
    rw [sub_mul, mul_sub]; abel, map_add, ← map_sub, ← map_sub]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_toL2_mul_le' _ _).trans (mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _)))
    (norm_toL2_mul_le _ _))

theorem tendsto_toL2_star {x : ℕ → M} {a : M}
    (h : Tendsto (fun n => toL2 (x n)) atTop (𝓝 (toL2 a))) :
    Tendsto (fun n => toL2 (star (x n))) atTop (𝓝 (toL2 (star a))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine h.congr fun n => ?_
  rw [← map_sub, ← map_sub, ← star_sub, norm_toL2_star]

theorem tr_re_isStarProjection {p : M} (hp : IsStarProjection p) :
    (tr p).re = ‖toL2 p‖ ^ 2 := by
  rw [norm_toL2_sq, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]

/-- For `δ > 0` a projection `p` and a partial isometry `v` in `x M` with `v⋆ v = p`, such that
`x` has norm at most `δ` on `1 - p`; the isometric part is near `x p` when `x⋆ x` is near `1`
on `p`. -/
theorem exists_isStarProjection_cut (x : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p z : M, IsStarProjection p ∧ star (x * z) * (x * z) = p ∧ x * z * p = x * z ∧
      Commute p (star x * x) ∧ (∀ r, r * star x = star x → r * p = p) ∧ ‖x * (1 - p)‖ ≤ δ ∧
        δ * ‖toL2 p‖ ≤ ‖toL2 x‖ ∧
        ‖toL2 (x * z - x * p)‖ ≤ ‖toL2 ((1 - star x * x) * p)‖ := by
  set b := star x * x with hb
  have hb0 : 0 ≤ b := star_mul_self_nonneg x
  have hbsa : IsSelfAdjoint b := IsSelfAdjoint.star_mul_self x
  set f : ℕ → ℝ → ℝ := fun n t => min 1 (max 0 ((2 : ℝ) ^ n * (t - δ ^ 2) - 1)) with hf
  have hf0 : ∀ n t, 0 ≤ f n t := fun n t => le_min zero_le_one (le_max_left _ _)
  have hf1 : ∀ n t, f n t ≤ 1 := fun n t => min_le_left _ _
  have hfpos : ∀ n t, f n t ≠ 0 → 1 < (2 : ℝ) ^ n * (t - δ ^ 2) := fun n t h => by
    by_contra h'
    exact h (by simp [hf, max_eq_left (sub_nonpos.2 (not_lt.1 h'))])
  have hmul : ∀ {n m}, n < m → ∀ t, f m t * f n t = f n t := fun {n m} hnm t => by
    rcases eq_or_ne (f n t) 0 with h | h
    · rw [h, mul_zero]
    · have h1 := hfpos n t h
      have h2 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hnm
      have h3 : 0 < t - δ ^ 2 := by
        by_contra h4
        nlinarith [pow_pos (two_pos (α := ℝ)) n, not_lt.1 h4]
      have h5 : f m t = 1 := by
        refine le_antisymm (hf1 _ _) (le_min le_rfl (le_max_of_le_right ?_))
        have h6 := mul_le_mul_of_nonneg_right h2 h3.le
        rw [pow_succ] at h6
        linarith
      rw [h5, one_mul]
  have hfc : ∀ n, ContinuousOn (f n) (spectrum ℝ b) := fun n => by fun_prop
  set q : ℕ → M := fun n => cfc (f n) b with hq
  have hqn : ∀ n, ‖q n‖ ≤ 1 := fun n => norm_cfc_le zero_le_one fun t _ => by
    rw [Real.norm_of_nonneg (hf0 _ _)]; exact hf1 _ _
  have hqmul : ∀ {n m}, n < m → q m * q n = q n := fun {n m} hnm => by
    simp only [hq]
    rw [← cfc_mul (f m) (f n) b (hfc m) (hfc n)]
    exact cfc_congr fun t _ => hmul hnm t
  have hqstar : ∀ n, star (q n) = q n := fun n => (cfc_predicate (f n) b).star_eq
  have hsq : ∀ n m, n ≤ m →
      ‖toL2 (q m - q n)‖ ^ 2 ≤ (tr (q m)).re - (tr (q n)).re := fun n m hnm => by
    rcases hnm.eq_or_lt with rfl | hlt
    · simp
    rw [norm_toL2_sq, ← Complex.sub_re, ← map_sub]
    refine (Complex.le_def.1 (OrderHomClass.mono (tracePos M) ?_)).1
    rw [star_sub, hqstar, hqstar]
    simp only [hq]
    rw [← cfc_sub (f m) (f n) b (hfc m) (hfc n),
      ← cfc_mul (fun t => f m t - f n t) (fun t => f m t - f n t) b ((hfc m).sub (hfc n))
        ((hfc m).sub (hfc n))]
    refine cfc_mono (fun t _ => ?_) (((hfc m).sub (hfc n)).mul ((hfc m).sub (hfc n)))
      ((hfc m).sub (hfc n))
    have h0 : f n t ≤ f m t := by
      rw [← hmul hlt t]; exact mul_le_of_le_one_right (hf0 _ _) (hf1 _ _)
    nlinarith [hf1 m t, hf0 n t]
  have hmono : Monotone fun n => (tr (q n)).re := fun n m hnm => by
    have := hsq n m hnm
    nlinarith [sq_nonneg ‖toL2 (q m - q n)‖]
  have hbdd : BddAbove (Set.range fun n => (tr (q n)).re) := ⟨1, by
    rintro _ ⟨n, rfl⟩
    have h := (Complex.le_def.1 (OrderHomClass.mono (tracePos M)
      (cfc_le_one (f n) b fun t _ => hf1 n t))).1
    simpa [tr_one] using h⟩
  have hcau : CauchySeq fun n => toL2 (q n) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff'.1
      (tendsto_atTop_ciSup hmono hbdd).cauchySeq (ε ^ 2) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    have h := hK n hn
    rw [Real.dist_eq] at h
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ((hsq K n hn).trans_lt ((le_abs_self _).trans_lt h))
  obtain ⟨p, -, hlim⟩ := exists_tendsto_toL2 hqn hcau
  have hpq : ∀ n, p * q n = q n := fun n => toL2_injective <| tendsto_nhds_unique
    (tendsto_toL2_mul (y := fun _ => q n) (fun _ => hqn n) hlim tendsto_const_nhds)
    (tendsto_const_nhds.congr' (eventually_atTop.2
      ⟨n + 1, fun m hm => by simp only [hqmul (Nat.lt_of_succ_le hm)]⟩))
  have hpsa : star p = p := toL2_injective <| tendsto_nhds_unique (tendsto_toL2_star hlim)
    (by simpa [hqstar] using hlim)
  have hproj : IsStarProjection p := ⟨toL2_injective <| tendsto_nhds_unique
    (tendsto_toL2_mul (x := fun _ => p) hqn tendsto_const_nhds hlim)
    (by simpa [hpq] using hlim), hpsa⟩
  have hcomm : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ b) → Commute p (cfc g b) := fun g hg =>
    toL2_injective <| tendsto_nhds_unique
      (tendsto_toL2_mul (y := fun _ => cfc g b) (fun _ => le_rfl) hlim tendsto_const_nhds)
      ((tendsto_toL2_mul (x := fun _ => cfc g b) hqn tendsto_const_nhds hlim).congr fun n => by
        simp only [hq]
        rw [← cfc_mul g (f n) b hg (hfc n), ← cfc_mul (f n) g b (hfc n) hg]
        simp only [mul_comm])
  set g : ℝ → ℝ := fun t => (Real.sqrt (max t (δ ^ 2)))⁻¹ with hg
  have hgpos : ∀ t : ℝ, 0 < Real.sqrt (max t (δ ^ 2)) := fun t =>
    Real.sqrt_pos.2 (lt_max_of_lt_right (by positivity))
  have hgc : ContinuousOn g (spectrum ℝ b) :=
    ContinuousOn.inv₀ (by fun_prop) fun t _ => (hgpos t).ne'
  have hgnorm : ‖cfc g b‖ ≤ δ⁻¹ := norm_cfc_le (inv_nonneg.2 hδ.le) fun t _ => by
    rw [Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine inv_anti₀ hδ ?_
    calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_max_right _ _)
  have hid : ContinuousOn (fun t : ℝ => t) (spectrum ℝ b) := continuousOn_id
  set k : ℝ → ℝ := fun t => g t * t * g t with hk
  have hkc : ContinuousOn k (spectrum ℝ b) := (hgc.mul hid).mul hgc
  have hsand : cfc g b * b * cfc g b = cfc k b := by
    rw [hk, cfc_mul (fun t => g t * t) g b (hgc.mul hid) hgc, cfc_mul g (fun t => t) b hgc hid,
      cfc_id' ℝ b]
  have hkp : cfc k b * p = p := toL2_injective <| tendsto_nhds_unique
    (tendsto_toL2_mul (x := fun _ => cfc k b) hqn tendsto_const_nhds hlim)
    (hlim.congr fun n => by
      simp only [hq]
      rw [← cfc_mul k (f n) b hkc (hfc n)]
      refine congrArg toL2 (cfc_congr fun t _ => ?_)
      rcases eq_or_ne (f n t) 0 with h | h
      · simp [h]
      · have ht : δ ^ 2 < t := by
          by_contra h4
          nlinarith [hfpos n t h, pow_pos (two_pos (α := ℝ)) n, not_lt.1 h4]
        have hs : Real.sqrt (max t (δ ^ 2)) * Real.sqrt (max t (δ ^ 2)) = t := by
          rw [max_eq_left ht.le, Real.mul_self_sqrt ((sq_nonneg δ).trans ht.le)]
        simp only [hk, hg]
        have hne : Real.sqrt (max t (δ ^ 2)) ≠ 0 := (hgpos t).ne'
        field_simp
        rw [sq, hs])
  refine ⟨p, cfc g b * p, hproj, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [star_mul, star_mul, hpsa, (cfc_predicate g b).star_eq]
    calc p * cfc g b * star x * (x * (cfc g b * p)) = p * (cfc g b * b * cfc g b) * p := by
          simp only [hb, mul_assoc]
      _ = p := by rw [hsand, mul_assoc, hkp, hproj.isIdempotentElem.eq]
  · rw [mul_assoc, mul_assoc, hproj.isIdempotentElem.eq]
  · simpa [cfc_id' ℝ b] using hcomm _ hid
  · have hb' : r * b = b := by rw [hb, ← mul_assoc, hr]
    have h1 : b * (cfc (fun t => g t * g t) b * p) = p := by
      rw [← mul_assoc]
      nth_rw 1 [← cfc_id' ℝ b]
      rw [← cfc_mul (fun t => t) (fun t => g t * g t) b hid (hgc.mul hgc)]
      refine Eq.trans ?_ hkp
      congr 1
      exact cfc_congr fun t _ => by simp only [hk]; ring
    calc r * p = r * b * (cfc (fun t => g t * g t) b * p) := by rw [mul_assoc, h1]
      _ = p := by rw [hb', h1]
  · refine le_of_pow_le_pow_left₀ two_ne_zero hδ.le ?_
    rw [sq ‖x * (1 - p)‖, ← CStarRing.norm_star_mul_self]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / ε) (one_lt_two (α := ℝ))
    have h1 : (1 - p) * (1 - q n) = 1 - p := by
      rw [mul_sub, mul_one, sub_mul 1 p (q n), one_mul, hpq, sub_self, sub_zero]
    have h2 : star (x * (1 - p)) * (x * (1 - p)) = (1 - p) * ((1 - q n) * b) * (1 - p) := by
      rw [star_mul, star_sub, star_one, hpsa, ← mul_assoc (1 - p) (1 - q n) b, h1, hb]
      simp only [mul_assoc]
    have h3 : ‖(1 - q n) * b‖ ≤ δ ^ 2 + ε := by
      rw [show (1 - q n) * b = cfc (fun t => (1 - f n t) * t) b by
        rw [cfc_mul (fun t => 1 - f n t) (fun t => t) b (continuousOn_const.sub (hfc n)) hid,
          cfc_sub (fun _ => 1) (f n) b continuousOn_const (hfc n), cfc_const_one ℝ b,
          cfc_id' ℝ b]]
      refine norm_cfc_le (by positivity) fun t ht => ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hb0 ht
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 (hf1 _ _)) ht0)]
      rcases le_or_gt t (δ ^ 2 + ε) with h | h
      · nlinarith [hf0 n t]
      · have h' : f n t = 1 := le_antisymm (hf1 _ _) (le_min le_rfl (le_max_of_le_right (by
          rw [div_lt_iff₀ hε] at hn
          nlinarith [mul_le_mul_of_nonneg_left (show ε ≤ t - δ ^ 2 by linarith)
            (pow_pos (two_pos (α := ℝ)) n).le])))
        rw [h', sub_self, zero_mul]
        positivity
    rw [h2]
    have h4 : ‖1 - p‖ ≤ 1 := hproj.one_sub.norm_le
    calc ‖(1 - p) * ((1 - q n) * b) * (1 - p)‖ ≤ ‖1 - p‖ * ‖(1 - q n) * b‖ * ‖1 - p‖ :=
          norm_mul₃_le
      _ ≤ 1 * (δ ^ 2 + ε) * 1 := by gcongr
      _ = _ := by ring
  · have h : ‖toL2 (x * (cfc g b * p))‖ ≤ ‖toL2 x‖ * δ⁻¹ := by
      refine (norm_toL2_mul_le' _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      calc ‖cfc g b * p‖ ≤ ‖cfc g b‖ * ‖p‖ := norm_mul_le _ _
        _ ≤ δ⁻¹ * 1 := by gcongr; exact hproj.norm_le
        _ = _ := mul_one _
    have heq : ‖toL2 (x * (cfc g b * p))‖ = ‖toL2 p‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toL2_sq, norm_toL2_sq, hpsa,
        hproj.isIdempotentElem.eq]
      congr 2
      rw [star_mul, star_mul, hpsa, (cfc_predicate g b).star_eq]
      calc p * cfc g b * star x * (x * (cfc g b * p)) = p * (cfc g b * b * cfc g b) * p := by
            simp only [hb, mul_assoc]
        _ = p := by rw [hsand, mul_assoc, hkp, hproj.isIdempotentElem.eq]
    rw [heq] at h
    calc δ * ‖toL2 p‖ ≤ δ * (‖toL2 x‖ * δ⁻¹) := by gcongr
      _ = ‖toL2 x‖ := by field_simp
  · have hgsub : ContinuousOn (fun t => g t - 1) (spectrum ℝ b) := hgc.sub continuousOn_const
    have hstep : ∀ n, ‖toL2 ((x * (cfc g b - 1)) * q n)‖ ≤ ‖toL2 ((1 - b) * q n)‖ := fun n => by
      have e1 : cfc g b - 1 = cfc (fun t => g t - 1) b := by
        rw [cfc_sub g (fun _ => 1) b hgc continuousOn_const, cfc_const_one ℝ b]
      have e2 : 1 - b = cfc (fun t : ℝ => 1 - t) b := by
        rw [cfc_sub (fun _ => 1) (fun t => t) b continuousOn_const hid, cfc_const_one ℝ b,
          cfc_id' ℝ b]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      have hcs : ∀ G : ℝ → ℝ, star (cfc G b) = cfc G b := fun G => (cfc_predicate G b).star_eq
      rw [norm_toL2_sq, norm_toL2_sq, e1, e2]
      simp only [star_mul, hqstar, hcs]
      simp only [hq]
      have hreorg : ∀ F D : M, F * (D * star x) * (x * D * F) = F * D * b * (D * F) :=
        fun F D => by simp only [hb, mul_assoc]
      rw [hreorg]
      nth_rw 3 [← cfc_id' ℝ b]
      rw [← cfc_mul (f n) (fun t => g t - 1) b (hfc n) hgsub,
        ← cfc_mul (fun t => g t - 1) (f n) b hgsub (hfc n),
        ← cfc_mul (fun t => f n t * (g t - 1)) (fun t => t) b ((hfc n).mul hgsub) hid,
        ← cfc_mul (fun t => f n t * (g t - 1) * t) (fun t => (g t - 1) * f n t) b
          (((hfc n).mul hgsub).mul hid) (hgsub.mul (hfc n)),
        ← cfc_mul (f n) (fun t => 1 - t) b (hfc n) (continuousOn_const.sub hid),
        ← cfc_mul (fun t => 1 - t) (f n) b (continuousOn_const.sub hid) (hfc n),
        ← cfc_mul (fun t => f n t * (1 - t)) (fun t => (1 - t) * f n t) b
          ((hfc n).mul (continuousOn_const.sub hid))
          ((continuousOn_const.sub hid).mul (hfc n))]
      refine (Complex.le_def.1 (OrderHomClass.mono (tracePos M) (cfc_mono (fun t ht => ?_)
        ((((hfc n).mul hgsub).mul hid).mul (hgsub.mul (hfc n)))
        (((hfc n).mul (continuousOn_const.sub hid)).mul
          ((continuousOn_const.sub hid).mul (hfc n)))))).1
      rcases eq_or_ne (f n t) 0 with h | h
      · simp [h]
      · have ht' : δ ^ 2 < t := by
          by_contra h4
          nlinarith [hfpos n t h, pow_pos (two_pos (α := ℝ)) n, not_lt.1 h4]
        have ht0 : 0 ≤ t := (sq_nonneg δ).trans ht'.le
        obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = t :=
          ⟨Real.sqrt t, Real.sqrt_pos.2 ((sq_pos_of_pos hδ).trans ht'), Real.sq_sqrt ht0⟩
        have hg' : g (r ^ 2) = r⁻¹ := by
          simp only [hg, max_eq_left ht'.le, Real.sqrt_sq hr.le]
        have h1 : (g (r ^ 2) - 1) * r = 1 - r := by rw [hg', sub_mul, one_mul,
            inv_mul_cancel₀ hr.ne']
        have h2 : (1 - r) ^ 2 ≤ (1 - r ^ 2) ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg (1 - r)) (mul_nonneg hr.le (show 0 ≤ 2 + r by linarith))]
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (f n (r ^ 2)))
        rw [← h1] at h3
        simp only [Pi.mul_apply, Pi.sub_apply]
        linarith
    have hl := fun a : M => ((leftMul a).continuous.tendsto _).comp hlim
    have h := le_of_tendsto_of_tendsto ((hl (x * (cfc g b - 1))).norm) ((hl (1 - b)).norm)
      (Eventually.of_forall fun n => by
        simpa only [Function.comp_apply, leftMul_toL2] using hstep n)
    rw [leftMul_toL2, leftMul_toL2, mul_assoc, sub_mul, one_mul, mul_sub] at h
    exact h

variable [IIOneFactor M]

/-- Averages of the unitary conjugates of `x` tend to `tr x` in the norm of the trace. -/
theorem exists_seq_conj_average (x : M) :
    ∃ y : ℕ → M, (∀ n, y n ∈ convexHull ℝ ((fun u => u * x * star u) '' (unitary M : Set M))) ∧
      Tendsto (fun n => toL2 (y n)) atTop (𝓝 (toL2 (tr x • (1 : M)))) := by
  obtain ⟨R, hR, hlim⟩ := exists_seq_tendsto_average (Q := rightMul x) fun a =>
    (leftMul_comp_rightMul a x).symm
  have hsub : (fun T : L2 M →L[ℂ] L2 M => T (toL2 1)) '' averages (rightMul x) ⊆
      toL2 '' convexHull ℝ ((fun u => u * x * star u) '' (unitary M : Set M)) := by
    rw [averages, show (fun T : L2 M →L[ℂ] L2 M => T (toL2 1)) =
        ((ContinuousLinearMap.apply ℂ (L2 M) (toL2 (1 : M))).toLinearMap.restrictScalars ℝ)
        from rfl,
      LinearMap.image_convexHull, show (toL2 : M → L2 M) =
        ((toL2 : M →ₗ[ℂ] L2 M).restrictScalars ℝ) from rfl, LinearMap.image_convexHull]
    refine convexHull_mono ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
    simp [rightConj_apply, mul_assoc]
  choose y hy hyR using fun n => hsub ⟨R n, hR n, rfl⟩
  refine ⟨y, hy, ?_⟩
  have h := hlim (toL2 1)
  simp only [rightMul_toL2, one_mul, inner_toL2, star_one] at h
  rw [map_smul]
  exact h.congr fun n => (hyR n).symm

/-- In a factor two nonzero projections have a nonzero corner. -/
theorem exists_mul_mul_ne_zero {p q : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    ∃ y, q * y * p ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨y, hy, hlim⟩ := exists_seq_conj_average p
  have hzero : ∀ z ∈ convexHull ℝ ((fun u => u * p * star u) '' (unitary M : Set M)),
      q * z = 0 := by
    refine fun z hz => convexHull_min (t := {z | q * z = 0}) ?_ ?_ hz
    · rintro _ ⟨u, -, rfl⟩
      show q * (u * p * star u) = 0
      rw [← mul_assoc, ← mul_assoc, h u, zero_mul]
    · intro a ha b hb s t _ _ _
      show q * (s • a + t • b) = 0
      rw [mul_add, mul_smul_comm, mul_smul_comm, show q * a = 0 from ha, show q * b = 0 from hb,
        smul_zero, smul_zero, add_zero]
  have h1 : toL2 (q * (tr p • (1 : M))) = 0 := by
    have h2 := ((leftMul q).continuous.tendsto _).comp hlim
    rw [leftMul_toL2] at h2
    exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => by
      simp [hzero _ (hy n)])
  have h3 : tr p ≠ 0 := by
    have := tr_star_mul_self_pos p hp0
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at this
    exact this.ne'
  rw [← map_zero toL2, mul_smul_comm, mul_one] at h1
  exact hq0 ((smul_eq_zero.1 (toL2_injective h1)).resolve_left h3)

/-- The partial isometries from part of `p` into `q`. -/
def comparisons (p q : M) : Set M :=
  {v | IsStarProjection (star v * v) ∧ v * (star v * v) = v ∧ v * p = v ∧ q * v = v}

omit [FiniteVonNeumannAlgebra M] [IIOneFactor M] in
theorem mul_eq_of_conjugate_eq {p r : M} (hp : IsStarProjection p) (hr : IsStarProjection r)
    (h : r * p * r = r) : p * r = r := by
  have h0 : (1 - p) * r = 0 := by
    refine CStarRing.star_mul_self_eq_zero_iff _ |>.1 ?_
    rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq, mul_assoc,
      ← mul_assoc (1 - p) (1 - p) r, hp.one_sub.isIdempotentElem.eq, ← mul_assoc, mul_sub, mul_one,
      sub_mul, hr.isIdempotentElem.eq, h, sub_self]
  rw [sub_mul, one_mul, sub_eq_zero] at h0
  exact h0.symm

omit [IIOneFactor M] in
/-- An extension `w` of `v` is further from it by what the trace grows. -/
theorem norm_sub_sq_of_extends {p q v w : M} (hv : v ∈ comparisons p q) (hw : w ∈ comparisons p q)
    (h : w * (star v * v) = v) :
    (star w * w) * (star v * v) = star v * v ∧
      ‖toL2 (w - v)‖ ^ 2 = (tr (star w * w)).re - (tr (star v * v)).re := by
  have h1 : star v * v * (star w * w) * (star v * v) = star v * v := by
    calc _ = star (w * (star v * v)) * (w * (star v * v)) := by
          rw [star_mul w, hv.1.isSelfAdjoint.star_eq]; simp only [mul_assoc]
      _ = _ := by rw [h]
  have h2 := mul_eq_of_conjugate_eq hw.1 hv.1 h1
  refine ⟨h2, ?_⟩
  have h3 : star w * v = star v * v := by
    calc star w * v = star w * (w * (star v * v)) := by rw [h]
      _ = _ := by rw [← mul_assoc, h2]
  have h4 : star v * w = star v * v := by
    have := congrArg star h3
    simpa using this
  rw [norm_toL2_sq, star_sub, sub_mul, mul_sub, mul_sub, h3, h4, sub_self, sub_zero, map_sub,
    Complex.sub_re]

/-- Comparison: a projection of smaller trace is equivalent to a subprojection. -/
theorem exists_partialIsometry_of_tr_le {p q : M} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hle : (tr p).re ≤ (tr q).re) :
    ∃ v, star v * v = p ∧ v * p = v ∧ q * v = v := by
  set S := comparisons p q with hS
  set τ : M → ℝ := fun v => (tr (star v * v)).re with hτ
  have h0 : (0 : M) ∈ S := ⟨by simp [IsStarProjection.zero], by simp, by simp, by simp⟩
  have hτle : ∀ v ∈ S, τ v ≤ 1 := fun v hv => by
    have h := (Complex.le_def.1 (OrderHomClass.mono (tracePos M) hv.1.le_one)).1
    simpa [hτ, tr_one] using h
  have hstep : ∀ (k : ℕ) (v : S), ∃ w : S, (w : M) * (star (v : M) * v) = v ∧
      ∀ w' ∈ S, w' * (star (v : M) * v) = v → τ w' ≤ τ w + 1 / ((k : ℝ) + 1) := by
    intro k v
    set E := τ '' {w | w ∈ S ∧ w * (star (v : M) * v) = v}
    have hne : E.Nonempty := ⟨_, v, ⟨v.2, v.2.2.1⟩, rfl⟩
    have hbd : BddAbove E := ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hτle w hw.1⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup hne (sub_lt_self (sSup E) (show (0 : ℝ) < 1 / (k + 1) by positivity))
    exact ⟨⟨w, hw.1⟩, hw.2, fun w' h1 h2 => by
      linarith [le_csSup hbd (show τ w' ∈ E from ⟨w', ⟨h1, h2⟩, rfl⟩)]⟩
  choose next hext hmax using hstep
  set V : ℕ → S := fun n => Nat.rec ⟨0, h0⟩ next n with hV
  have hVsucc : ∀ n, V (n + 1) = next n (V n) := fun n => rfl
  have hchain : ∀ n m, n ≤ m → (V m : M) * (star (V n : M) * V n) = V n := fun n m hnm => by
    induction m, hnm using Nat.le_induction with
    | base => exact (V n).2.2.1
    | succ m _ ih =>
      have h1 := hext m (V m)
      rw [← hVsucc] at h1
      have h2 := (norm_sub_sq_of_extends (V n).2 (V m).2 ih).1
      rw [← h2, ← mul_assoc, h1, ih]
  have hVn : ∀ n, ‖(V n : M)‖ ≤ 1 := fun n => by
    have h := (V n).2.1.norm_le
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith [norm_nonneg (V n : M)]
  have hmono : Monotone fun n => τ (V n) := fun n m hnm => by
    have h := (norm_sub_sq_of_extends (V n).2 (V m).2 (hchain n m hnm)).2
    show τ (V n) ≤ τ (V m)
    simp only [hτ]
    nlinarith [sq_nonneg ‖toL2 ((V m : M) - V n)‖]
  have hbdd : BddAbove (Set.range fun n => τ (V n)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hτle _ (V n).2⟩
  have hcau : CauchySeq fun n => toL2 (V n : M) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff'.1
      (tendsto_atTop_ciSup hmono hbdd).cauchySeq (ε ^ 2) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    have h := hK n hn
    rw [Real.dist_eq] at h
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [(norm_sub_sq_of_extends (V K).2 (V n).2 (hchain K n hn)).2]
    exact (le_abs_self _).trans_lt h
  obtain ⟨v, -, hlim⟩ := exists_tendsto_toL2 hVn hcau
  have hP : Tendsto (fun n => toL2 (star (V n : M) * V n)) atTop (𝓝 (toL2 (star v * v))) :=
    tendsto_toL2_mul hVn (tendsto_toL2_star hlim) hlim
  have hPn : ∀ n, ‖star (V n : M) * V n‖ ≤ 1 := fun n => (V n).2.1.norm_le
  have hPproj : IsStarProjection (star v * v) := ⟨toL2_injective <| tendsto_nhds_unique
    (tendsto_toL2_mul hPn hP hP)
    (hP.congr fun n => by rw [(V n).2.1.isIdempotentElem.eq]),
    IsSelfAdjoint.star_mul_self v⟩
  have hvS : v ∈ S := ⟨hPproj,
    toL2_injective <| tendsto_nhds_unique (tendsto_toL2_mul hPn hlim hP)
      (hlim.congr fun n => by rw [(V n).2.2.1]),
    toL2_injective <| tendsto_nhds_unique
      (tendsto_toL2_mul (y := fun _ => p) (fun _ => le_rfl) hlim tendsto_const_nhds)
      (hlim.congr fun n => by rw [(V n).2.2.2.1]),
    toL2_injective <| tendsto_nhds_unique
      (tendsto_toL2_mul (x := fun _ => q) hVn tendsto_const_nhds hlim)
      (hlim.congr fun n => by rw [(V n).2.2.2.2])⟩
  have hvext : ∀ n, v * (star (V n : M) * V n) = V n := fun n => toL2_injective <|
    tendsto_nhds_unique
      (tendsto_toL2_mul (y := fun _ => star (V n : M) * V n) (fun _ => hPn n) hlim
        tendsto_const_nhds)
      (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm => by simp only [hchain n m hm]⟩))
  refine ⟨v, ?_, hvS.2.2.1, hvS.2.2.2⟩
  by_contra hne
  -- the remainders
  have hQ : IsStarProjection (v * star v) := ⟨by
    show v * star v * (v * star v) = v * star v
    rw [← mul_assoc, mul_assoc v (star v) v, hvS.2.1], IsSelfAdjoint.mul_star_self v⟩
  have hQq : q * (v * star v) = v * star v := by rw [← mul_assoc, hvS.2.2.2]
  have hPp : star v * v * p = star v * v := by rw [mul_assoc, hvS.2.2.1]
  have hPp' : p * (star v * v) = star v * v := by
    have := congrArg star hPp
    simpa [hp.isSelfAdjoint.star_eq] using this
  have hp' : IsStarProjection (p - star v * v) := hPproj.sub_of_mul_eq_left hp hPp
  have hQq' : v * star v * q = v * star v := by
    have := congrArg star hQq
    simpa [hq.isSelfAdjoint.star_eq] using this
  have hq' : IsStarProjection (q - v * star v) := hQ.sub_of_mul_eq_left hq hQq'
  have hp0 : p - star v * v ≠ 0 := fun h => hne (sub_eq_zero.1 h).symm
  have hq0 : q - v * star v ≠ 0 := fun h => by
    have h1 : (tr q).re = τ v := by rw [sub_eq_zero.1 h, tr_mul_comm]
    have h2 : τ v < (tr p).re := by
      have := (Complex.lt_def.1 (tr_star_mul_self_pos _ hp0)).1
      rw [hp'.isSelfAdjoint.star_eq, hp'.isIdempotentElem.eq, map_sub, Complex.sub_re,
        Complex.zero_re] at this
      simp only [hτ]
      linarith
    linarith
  obtain ⟨y, hy⟩ := exists_mul_mul_ne_zero hp' hp0 hq0
  set x := (q - v * star v) * y * (p - star v * v) with hx
  obtain ⟨e, z, he, hze, hzee, -, hdom, hcut, -⟩ :=
    exists_isStarProjection_cut x (δ := ‖x‖ / 2) (half_pos (norm_pos_iff.2 hy))
  set w := x * z with hw
  have he0 : e ≠ 0 := fun h => by
    rw [h, sub_zero, mul_one] at hcut
    linarith [norm_pos_iff.2 hy]
  have hleft : (q - v * star v) * w = w := by
    rw [hw, hx, ← mul_assoc, ← mul_assoc, ← mul_assoc, hq'.isIdempotentElem.eq]
  have hxp : x * (p - star v * v) = x := by rw [hx, mul_assoc, hp'.isIdempotentElem.eq]
  have hright : w * (p - star v * v) = w := by
    have h1 := congrArg star hxp
    rw [star_mul, hp'.isSelfAdjoint.star_eq] at h1
    have h2 := congrArg star (hdom _ h1)
    rw [star_mul, hp'.isSelfAdjoint.star_eq, he.isSelfAdjoint.star_eq] at h2
    nth_rw 1 [← hzee]
    rw [mul_assoc, h2, hzee]
  have hvw : star v * w = 0 := by
    rw [← hleft, ← mul_assoc, mul_sub, ← mul_assoc (star v) v,
      show star v * q = star v by
        have := congrArg star hvS.2.2.2
        simpa [hq.isSelfAdjoint.star_eq] using this,
      show star v * v * star v = star v by
        have := congrArg star hvS.2.1
        simpa [mul_assoc] using this, sub_self, zero_mul]
  have hwv : star w * v = 0 := by
    have := congrArg star hvw
    simpa using this
  have hsum : star (v + w) * (v + w) = star v * v + e := by
    rw [star_add, add_mul, mul_add, mul_add, hvw, hwv, hze, add_zero, zero_add]
  have hPe : star v * v * e = 0 := by
    have hsw := congrArg star hright
    rw [star_mul, hp'.isSelfAdjoint.star_eq] at hsw
    rw [← hze, ← mul_assoc, ← hsw, ← mul_assoc (star v * v), mul_sub, hPp,
      hPproj.isIdempotentElem.eq, sub_self,
      zero_mul, zero_mul]
  have heP : e * (star v * v) = 0 := by
    have := congrArg star hPe
    simpa [he.isSelfAdjoint.star_eq] using this
  have hwP : w * (star v * v) = 0 := by
    rw [← hzee, mul_assoc, heP, mul_zero]
  have hS' : v + w ∈ S := by
    refine ⟨hsum ▸ hPproj.add he hPe, ?_, ?_, ?_⟩
    · rw [hsum, add_mul, mul_add, mul_add, hvS.2.1, hwP, zero_add, hw, hzee,
        show v * e = 0 by rw [← hvS.2.1, mul_assoc, hPe, mul_zero], add_zero]
    · rw [add_mul, hvS.2.2.1, ← hright, mul_assoc, sub_mul, hp.isIdempotentElem.eq, hPp]
    · rw [mul_add, hvS.2.2.2, ← hleft, ← mul_assoc, mul_sub, hq.isIdempotentElem.eq, hQq]
  have hbig : ∀ k : ℕ, τ (v + w) ≤ τ (V (k + 1)) + 1 / ((k : ℝ) + 1) := fun k => by
    rw [hVsucc]
    refine hmax k (V k) _ hS' ?_
    have h1 : star v * v * (star (V k : M) * V k) = star (V k : M) * V k :=
      (norm_sub_sq_of_extends (V k).2 hvS (hvext k)).1
    rw [add_mul, hvext, ← h1, ← mul_assoc w, hwP, zero_mul, add_zero]
  have h1 : τ (v + w) = τ v + (tr e).re := by
    simp only [hτ]
    rw [hsum, map_add, Complex.add_re]
  have h2 : 0 < (tr e).re := by
    have := (Complex.lt_def.1 (tr_star_mul_self_pos e he0)).1
    rwa [he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq] at this
  have h3 : ∀ n, τ (V n) ≤ τ v := fun n => by
    have h := (norm_sub_sq_of_extends (V n).2 hvS (hvext n)).2
    simp only [hτ]
    nlinarith [sq_nonneg ‖toL2 (v - (V n : M))‖]
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt h2
  linarith [hbig k, h3 (k + 1)]

section functional

variable (φ : M →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ φ (star a * a)) (hone : φ 1 = 1)
  (hcomm : ∀ a b, φ (a * b) = φ (b * a))

omit [FiniteVonNeumannAlgebra M] [IIOneFactor M] in
include hpos in
theorem mono_of_positive {a b : M} (h : a ≤ b) : (φ a).re ≤ (φ b).re := by
  have h0 : ∀ c : M, 0 ≤ c → 0 ≤ φ c := fun c hc => by
    rw [StarOrderedRing.nonneg_iff] at hc
    induction hc using AddSubmonoid.closure_induction with
    | mem y hy => obtain ⟨s, rfl⟩ := hy; exact hpos s
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_nonneg hy hz
  have := (Complex.le_def.1 (h0 _ (sub_nonneg.2 h))).1
  simpa using this

omit [FiniteVonNeumannAlgebra M] [IIOneFactor M] in
include hpos hone in
theorem norm_sq_le_of_positive (d : M) : ‖φ d‖ ^ 2 ≤ (φ (star d * d)).re := by
  have key : ∀ c : ℂ, 0 ≤ φ (star d * d) + c * φ (star d) + conj c * φ d + conj c * c := fun c => by
    have := hpos (d + c • 1)
    simp only [star_add, star_smul, star_one, add_mul, mul_add, map_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, map_smul, hone, smul_eq_mul, RCLike.star_def] at this
    refine this.trans_eq ?_
    ring
  have h1 := (Complex.le_def.1 (key (-φ d))).2
  have h2 := (Complex.le_def.1 (key 1)).2
  have h3 := (Complex.le_def.1 (key Complex.I)).2
  have h0 := (Complex.le_def.1 (hpos d)).2
  have hstar : φ (star d) = conj (φ d) := by
    simp at h2 h3 h0
    apply Complex.ext <;> simp <;> linarith
  have h4 := (Complex.le_def.1 (key (-φ d))).1
  rw [hstar] at h4
  simp [Complex.mul_re] at h4
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linarith

include hpos hone hcomm in
/-- A positive tracial functional is at most `1 / n` at a projection of trace at most `1 / n`. -/
theorem tracial_le_of_tr_le {p : M} (hp : IsStarProjection p) {n : ℕ}
    (hn : (n : ℝ) * (tr p).re ≤ 1) : (n : ℝ) * (φ p).re ≤ 1 := by
  suffices h : ∀ k ≤ n, ∃ r : M, IsStarProjection r ∧ (tr r).re = k * (tr p).re ∧
      (φ r).re = k * (φ p).re by
    obtain ⟨r, hr, -, hφ⟩ := h n le_rfl
    have := mono_of_positive φ hpos hr.le_one
    simpa [hone, hφ] using this
  intro k hk
  induction k with
  | zero => exact ⟨0, IsStarProjection.zero _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr, htr, hφ⟩ := ih (Nat.le_of_succ_le hk)
    have hle : (tr p).re ≤ (tr (1 - r)).re := by
      rw [map_sub, tr_one, Complex.sub_re, Complex.one_re, htr]
      have h0 : 0 ≤ (tr p).re := (tr_re_isStarProjection hp).symm ▸ sq_nonneg _
      have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
      push_cast at this
      nlinarith
    obtain ⟨v, hv, hvp, hqv⟩ := exists_partialIsometry_of_tr_le hp hr.one_sub hle
    have hQ : IsStarProjection (v * star v) := ⟨by
      show v * star v * (v * star v) = v * star v
      rw [← mul_assoc, mul_assoc v (star v) v, hv, hvp], IsSelfAdjoint.mul_star_self v⟩
    have hrQ : r * (v * star v) = 0 := by
      rw [← hqv, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, hr.isIdempotentElem.eq, sub_self,
        zero_mul, zero_mul]
    refine ⟨r + v * star v, hr.add hQ hrQ, ?_, ?_⟩
    · rw [map_add, tr_mul_comm v, hv, Complex.add_re, htr]; push_cast; ring
    · rw [map_add, hcomm v, hv, Complex.add_re, hφ]; push_cast; ring

omit [IIOneFactor M] in
include hpos hone in
theorem re_apply_star_mul_self_le (d : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p, IsStarProjection p ∧ δ * ‖toL2 p‖ ≤ ‖toL2 d‖ ∧
      (φ (star d * d)).re ≤ δ ^ 2 + ‖d‖ ^ 2 * (φ p).re := by
  obtain ⟨p, z, hp, -, -, hc, -, hcut, hsmall, -⟩ := exists_isStarProjection_cut d hδ
  refine ⟨p, hp, hsmall, ?_⟩
  have hsplit : star d * d = star (d * (1 - p)) * (d * (1 - p)) + star p * (star d * d) * p := by
    simp only [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq]
    have e1 : p * (star d * d) * p = p * (star d * d) := by
      rw [mul_assoc, ← hc.eq, ← mul_assoc, hp.isIdempotentElem.eq]
    have e2 : (1 - p) * star d * (d * (1 - p)) = star d * d - p * (star d * d) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      rw [show p * star d * (d * p) = p * (star d * d) from by
          rw [← e1]; simp only [mul_assoc],
        show star d * (d * p) = p * (star d * d) from by rw [← mul_assoc, hc.eq],
        show p * star d * d = p * (star d * d) from mul_assoc _ _ _, sub_self, sub_zero]
    rw [e1, e2, sub_add_cancel]
  have hpp := mono_of_positive φ hpos (star_left_conjugate_le_conjugate
    (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := d)) p)
  have hres := mono_of_positive φ hpos
    (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := d * (1 - p)))
  simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
    LinearMap.map_smul_of_tower, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, hone,
    Complex.real_smul, Complex.re_ofReal_mul] at hpp hres
  rw [hsplit, map_add, Complex.add_re, hp.isSelfAdjoint.star_eq]
  refine add_le_add (hres.trans ?_) hpp
  simpa [hone, ← Complex.ofReal_pow] using pow_le_pow_left₀ (norm_nonneg _) hcut 2

include hpos hone hcomm in
/-- The trace is the only normalised positive tracial functional of a II₁ factor. -/
theorem eq_tr_of_tracial : φ = tr := by
  refine LinearMap.ext fun x => sub_eq_zero.1 (norm_eq_zero.1 ?_)
  obtain ⟨y, hy, hlim⟩ := exists_seq_conj_average x
  have hball : ∀ n, ‖y n‖ ≤ ‖x‖ ∧ φ (y n) = φ x := fun n => by
    refine convexHull_min (t := Metric.closedBall 0 ‖x‖ ∩ {z | φ z = φ x}) ?_
      ((convex_closedBall _ _).inter ?_) (hy n) |> fun h => ⟨mem_closedBall_zero_iff.1 h.1, h.2⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
          CStarRing.norm_mem_unitary_mul _ hu]
      · show φ (u * x * star u) = φ x
        rw [hcomm, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
    · intro a ha b hb s t _ _ hst
      show φ (s • a + t • b) = φ x
      rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
        show φ a = φ x from ha, show φ b = φ x from hb, ← add_smul, hst, one_smul]
  set d : ℕ → M := fun n => y n - tr x • 1
  have hd : ∀ n, φ (d n) = φ x - tr x := fun n => by simp [d, (hball n).2, hone]
  have hd0 : Tendsto (fun n => ‖toL2 (d n)‖) atTop (𝓝 0) := by
    simpa [d, map_sub] using tendsto_iff_norm_sub_tendsto_zero.1 hlim
  set C := ‖x‖ + ‖tr x • (1 : M)‖ with hC
  have hdC : ∀ n, ‖d n‖ ≤ C := fun n => (norm_sub_le _ _).trans (add_le_add (hball n).1 le_rfl)
  refine (sq_eq_zero_iff).1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (sq_nonneg _))
  set δ := Real.sqrt (ε / 2)
  have hδ : 0 < δ := Real.sqrt_pos.2 (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C ^ 2 / ε)
  have hev : ∀ᶠ n in atTop, ((N : ℝ) + 1) * (‖toL2 (d n)‖ / δ) ^ 2 < 1 :=
    (((hd0.div_const δ).pow 2).const_mul ((N : ℝ) + 1)).eventually_lt_const (by simp)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨p, hp, hsmall, hbd⟩ := re_apply_star_mul_self_le φ hpos hone (d n) hδ
  have htp : ((N + 1 : ℕ) : ℝ) * (tr p).re ≤ 1 := by
    rw [tr_re_isStarProjection hp]
    push_cast
    refine le_trans ?_ hn.le
    gcongr
    rw [le_div_iff₀ hδ, mul_comm]
    exact hsmall
  have hφp := tracial_le_of_tr_le φ hpos hone hcomm hp htp
  have hφ0 : 0 ≤ (φ p).re := by
    have := (Complex.le_def.1 (hpos p)).1
    rwa [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at this
  rw [zero_add, ← hd n]
  refine (norm_sq_le_of_positive φ hpos hone (d n)).trans (hbd.trans ?_)
  have h1 : ‖d n‖ ^ 2 * (φ p).re ≤ ε / 2 := by
    rw [div_lt_iff₀ hε] at hN
    push_cast at hφp
    have := pow_le_pow_left₀ (norm_nonneg _) (hdC n) 2
    nlinarith [mul_nonneg (sub_nonneg.2 this) hφ0,
      mul_le_mul_of_nonneg_right hN.le hφ0]
  rw [Real.sq_sqrt (half_pos hε).le]
  linarith

end functional

end Canon.FiniteVonNeumannAlgebra
