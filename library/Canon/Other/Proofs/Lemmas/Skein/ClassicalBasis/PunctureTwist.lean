import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureProfile
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureStraight

/-!
# Twisting equally spaced rays at a puncture

A diagram without crossings with straight equally spaced pieces at a puncture is isotopic to the
diagram in which each of these rays is replaced by one that starts along a neighbouring ray, turns
onto a circle round the puncture and leaves it by its own ray.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {ε η a R σ θ s u τ : ℝ} {δ : ℤ}

/-- The radius along a strand that turns from a ray onto the circle of radius `ε` and leaves it
by the ray at the angle `a`. -/
def twistRadius (ε η a τ : ℝ) : ℝ := ε + τ - twistAngle η a τ

/-- The parameter on the twisted strand of the point `u` of a ray of speed `σ`. -/
def twistParam (ε a R σ u : ℝ) : ℝ := σ * u - ε + a * smoothTransition (2 * (σ * u) / R)

/-- The path that at the time zero is the ray of speed `σ` at the angle `θ` and at the time one
starts along the ray at the angle `θ - δ * a`, turns onto the circle and ends along the first. -/
def twistPath (ε η a R σ θ : ℝ) (δ : ℤ) (s u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarPlane ((1 - smoothTransition s) * (σ * u) +
      smoothTransition s * twistRadius ε η a (twistParam ε a R σ u))
    (θ + δ * smoothTransition s * (twistAngle η a (twistParam ε a R σ u) - a))

lemma twistParam_zero : twistParam ε a R σ 0 = -ε := by simp [twistParam, smoothTransition.zero]

lemma contDiff_twistPath :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => twistPath ε η a R σ θ δ q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => twistParam ε a R σ q.2 :=
    ((contDiff_const.mul contDiff_snd).sub contDiff_const).add (contDiff_const.mul
      (smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_const.mul contDiff_snd)).div_const R)))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  exact contDiff_polarPlane (((contDiff_const.sub h2).mul (contDiff_const.mul contDiff_snd)).add
      (h2.mul ((contDiff_const.add h1).sub (contDiff_twistAngle.comp h1))))
    (contDiff_const.add ((contDiff_const.mul h2).mul
      ((contDiff_twistAngle.comp h1).sub contDiff_const)))

lemma twistPath_time_zero : twistPath ε η a R σ θ δ 0 u = polarPlane (σ * u) θ := by
  simp [twistPath, smoothTransition.zero]

section Profile

variable (hη : 0 < η) (ha : 2 * η ≤ a)
include hη ha

/-- The radius is that of the circle or less before the middle. -/
lemma twistRadius_le_of_le (h : τ ≤ a / 2) : twistRadius ε η a τ ≤ ε := by
  have h' := mul_le_mul_of_nonneg_left (le_turnProfile (τ / η)) hη.le
  rw [mul_div_cancel₀ _ hη.ne'] at h'
  rw [twistRadius, twistAngle_of_le hη ha h]
  linarith

/-- Near the second ray the radius is close to that of the circle. -/
lemma twistRadius_le (r : ℝ) (hr : ε ≤ r) (h : τ ≤ a + (r - ε)) :
    twistRadius ε η a τ ≤ max r (ε + η) := by
  rcases le_total τ (a / 2) with h₁ | h₁
  · exact le_max_of_le_left ((twistRadius_le_of_le hη ha h₁).trans hr)
  rcases le_or_gt (a + η / 2) τ with h' | h'
  · rw [twistRadius, twistAngle_eq_right hη ha h']
    exact le_max_of_le_left (by linarith)
  · refine le_max_of_le_right ?_
    rw [twistRadius, twistAngle_of_ge hη ha h₁,
      show (a - τ) / η = -((τ - a) / η) by ring, turnProfile_neg, mul_sub,
      mul_div_cancel₀ _ hη.ne']
    have : (τ - a) / η < 1 := by rw [div_lt_iff₀ hη]; linarith
    nlinarith [turnProfile_lt_one this]

variable (hε : η < ε)
include hε

/-- The strand does not return to the puncture. -/
lemma twistRadius_pos (h : -ε < τ) : 0 < twistRadius ε η a τ := by
  rcases le_total τ (a / 2) with h₁ | h₁
  · rw [twistRadius, twistAngle_of_le hη ha h₁]
    rcases le_or_gt (τ / η) (-(1 / 2)) with h' | h'
    · rw [turnProfile_eq_zero h', mul_zero]
      linarith
    · have e : η * turnProfile (τ / η) = η * turnProfile (-(τ / η)) + τ := by
        rw [turnProfile_neg, mul_sub, mul_div_cancel₀ _ hη.ne', sub_add_cancel]
      rw [e]
      nlinarith [turnProfile_lt_one (x := -(τ / η)) (by linarith)]
  · rw [twistRadius, twistAngle_of_ge hη ha h₁]
    have := mul_le_mul_of_nonneg_left (le_turnProfile ((a - τ) / η)) hη.le
    rw [mul_div_cancel₀ _ hη.ne'] at this
    linarith

lemma twistAngle_neg_radius : twistAngle η a (-ε) = 0 :=
  twistAngle_eq_zero hη ha (by linarith)

lemma twistPath_zero : twistPath ε η a R σ θ δ s 0 = 0 := by
  simp [twistPath, twistRadius, twistParam_zero, twistAngle_neg_radius hη ha hε]

variable (hR : ε + η < R / 2)
include hR

/-- Far from the puncture the path stays on its ray. -/
lemma twistPath_eq_of_le (h : R / 2 ≤ σ * u) :
    twistPath ε η a R σ θ δ s u = polarPlane (σ * u) θ := by
  have h1 : smoothTransition (2 * (σ * u) / R) = 1 :=
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hΘ : twistAngle η a (twistParam ε a R σ u) = a :=
    twistAngle_eq_right hη ha (by rw [twistParam, h1]; linarith)
  rw [twistPath, twistRadius, hΘ, twistParam, h1]
  congr 1 <;> ring

omit hη ha hε in
/-- The parameter moves at least as fast as the ray. -/
lemma exists_hasDerivAt_twistParam (hσ : 0 < σ) (ha0 : 0 ≤ a) (hε0 : 0 < ε + η) :
    ∃ d, σ ≤ d ∧ HasDerivAt (twistParam ε a R σ) d u := by
  refine ⟨σ + a * (deriv smoothTransition (2 * (σ * u) / R) * (2 * σ / R)), ?_, ?_⟩
  · have := mul_nonneg ha0 (mul_nonneg
      (smoothTransition.monotone.deriv_nonneg (x := 2 * (σ * u) / R))
      (div_nonneg (mul_nonneg two_pos.le hσ.le) (show 0 ≤ R by linarith)))
    linarith
  · have h1 : HasDerivAt (fun x => σ * x) σ u := by
      simpa using (hasDerivAt_id u).const_mul σ
    exact (h1.sub_const ε).add
      (((smoothTransition.contDiff.differentiable (n := 1) (by simp) _).hasDerivAt.comp u
        ((h1.const_mul 2).div_const R)).const_mul a)

lemma strictMono_twistParam (hσ : 0 < σ) : StrictMono (twistParam ε a R σ) :=
  strictMono_of_deriv_pos fun u => by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_twistParam (a := a) (u := u) hR hσ
      (by linarith) (by linarith)
    rw [hd'.deriv]
    linarith

lemma twistPath_radius_pos (hσ : 0 < σ) (hu : 0 < u) :
    0 < (1 - smoothTransition s) * (σ * u) +
      smoothTransition s * twistRadius ε η a (twistParam ε a R σ u) := by
  have h1 := twistRadius_pos hη ha hε
    (twistParam_zero (ε := ε) (a := a) (R := R) (σ := σ) ▸
      strictMono_twistParam hη ha hε hR hσ hu)
  rcases (smoothTransition.nonneg s).eq_or_lt with h | h
  · rw [← h]
    nlinarith
  · nlinarith [mul_pos h h1, mul_nonneg (sub_nonneg.2 (smoothTransition.le_one s))
      (mul_pos hσ hu).le]

/-- Inside the ball the path stays inside. -/
lemma norm_twistPath_lt (hσ : 0 < σ) (hu : 0 ≤ u) (h : σ * u < R) :
    ‖twistPath ε η a R σ θ δ s u‖ < R := by
  rcases hu.eq_or_lt with h0 | h0
  · simp only [← h0, twistPath_zero hη ha hε, norm_zero]
    linarith
  have h1 : twistRadius ε η a (twistParam ε a R σ u) < R := by
    have hT := smoothTransition.le_one (2 * (σ * u) / R)
    rcases le_or_gt (σ * u) ε with h' | h'
    · refine (twistRadius_le hη ha ε le_rfl ?_).trans_lt (max_lt (by linarith) (by linarith))
      rw [twistParam]
      nlinarith
    · refine (twistRadius_le hη ha (σ * u) h'.le ?_).trans_lt (max_lt h (by linarith))
      rw [twistParam]
      nlinarith
  rw [twistPath, norm_polarPlane, abs_of_pos (twistPath_radius_pos hη ha hε hR hσ h0)]
  rcases (smoothTransition.le_one s).eq_or_lt with h2 | h2
  · rw [h2]
    linarith
  · nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 h2),
      mul_le_mul_of_nonneg_left h1.le (smoothTransition.nonneg s)]

/-- The velocity of the path: its radial part is positive at the start and where the angle stands
still. -/
lemma exists_hasDerivWithinAt_twistPath (hσ : 0 < σ) (hδ : δ ≠ 0) (I : Set ℝ) :
    ∃ r' φ', HasDerivWithinAt (twistPath ε η a R σ θ δ s)
      (polarPlane r' (θ + δ * smoothTransition s * (twistAngle η a (twistParam ε a R σ u) - a)) +
        polarPlane (((1 - smoothTransition s) * (σ * u) +
            smoothTransition s * twistRadius ε η a (twistParam ε a R σ u)) * φ')
          (θ + δ * smoothTransition s * (twistAngle η a (twistParam ε a R σ u) - a) + π / 2))
      I u ∧ (φ' = 0 → 0 < r') ∧ (u = 0 → 0 < r') := by
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_twistParam (u := u) hR hσ
    (show 0 ≤ a by linarith) (show 0 < ε + η by linarith)
  have hΘd := ((contDiff_twistAngle (η := η) (a := a)).differentiable (by simp)
    (twistParam ε a R σ u)).hasDerivAt.comp u hd'
  have h1 : HasDerivAt (fun x => σ * x) σ u := by simpa using (hasDerivAt_id u).const_mul σ
  have hρd := (hd'.const_add ε).sub hΘd
  have hr := (h1.const_mul (1 - smoothTransition s)).add (hρd.const_mul (smoothTransition s))
  have hφ := ((hΘd.sub_const a).const_mul ((δ : ℝ) * smoothTransition s)).const_add θ
  have h0T := smoothTransition.nonneg s
  have hT1 := smoothTransition.le_one s
  have hpos : deriv (twistAngle η a) (twistParam ε a R σ u) = 0 →
      0 < (1 - smoothTransition s) * σ + smoothTransition s *
        (d - deriv (twistAngle η a) (twistParam ε a R σ u) * d) := fun h => by
    rw [h]
    nlinarith
  refine ⟨_, _, hasDerivWithinAt_polarPlane hr.hasDerivWithinAt hφ.hasDerivWithinAt,
    fun h => ?_, fun h => ?_⟩
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (Int.cast_ne_zero.2 hδ)
      · simp [h, hσ]
    · exact hpos ((mul_eq_zero.1 h).resolve_right (hσ.trans_le hd).ne')
  · refine hpos ?_
    rw [h, twistParam_zero, (show twistAngle η a =ᶠ[𝓝 (-ε)] fun _ => (0 : ℝ) from
      eventually_of_mem (Iio_mem_nhds (show -ε < -(η / 2) by linarith)) fun t ht =>
        twistAngle_eq_zero hη ha (mem_Iio.1 ht).le).deriv_eq, deriv_const]

omit hε hR in
/-- Two twisted rays which meet are one: an angle determines a ray unless it is that of a ray,
and then the radii differ. -/
lemma twistPath_ray_unique {T x x' : ℝ} (hT : 0 ≤ T ∧ T ≤ 1) {n : ℤ}
    (hn : (n : ℝ) * a = T * (twistAngle η a x - twistAngle η a x'))
    (hne : T = 1 → twistRadius ε η a x = twistRadius ε η a x') : n = 0 := by
  have b := twistAngle_mem_Icc (τ := x) hη ha
  have b' := twistAngle_mem_Icc (τ := x') hη ha
  have ha0 : 0 < a := by linarith
  have h1 : -1 ≤ n := by
    have : ((-1 : ℤ) : ℝ) ≤ n := by
      refine le_of_mul_le_mul_right ?_ ha0
      push_cast
      nlinarith [b.1, b'.2, b.2, b'.1]
    exact_mod_cast this
  have h2 : n ≤ 1 := by
    have : (n : ℝ) ≤ ((1 : ℤ) : ℝ) := by
      refine le_of_mul_le_mul_right ?_ ha0
      push_cast
      nlinarith [b.2, b'.1, b.1, b'.2]
    exact_mod_cast this
  have apart : ∀ y y', twistAngle η a y = 0 → twistAngle η a y' = a →
      twistRadius ε η a y ≠ twistRadius ε η a y' := fun y y' h0 hA h => by
    have := neg_of_twistAngle_eq_zero hη ha h0
    have := lt_of_twistAngle_eq_right hη ha hA
    simp only [twistRadius, h0, hA] at h
    linarith
  by_contra hn0
  obtain rfl | rfl : n = -1 ∨ n = 1 := by omega
  · push_cast at hn
    have : T = 1 := by nlinarith [b.1, b'.2]
    rw [this, one_mul] at hn
    exact apart x x' (by linarith [b.1, b'.2]) (by linarith [b.1, b'.2]) (hne this)
  · push_cast at hn
    have : T = 1 := by nlinarith [b.2, b'.1]
    rw [this, one_mul] at hn
    exact apart x' x (by linarith [b.2, b'.1]) (by linarith [b.2, b'.1]) (hne this).symm

/-- A twisted ray is injective. -/
lemma twistPath_injective (hσ : 0 < σ) {u' : ℝ}
    (hr : (1 - smoothTransition s) * (σ * u) +
        smoothTransition s * twistRadius ε η a (twistParam ε a R σ u) =
      (1 - smoothTransition s) * (σ * u') +
        smoothTransition s * twistRadius ε η a (twistParam ε a R σ u'))
    (hφ : smoothTransition s *
      (twistAngle η a (twistParam ε a R σ u) - twistAngle η a (twistParam ε a R σ u')) = 0) :
    u = u' := by
  wlog hlt : u < u' generalizing u u'
  · rcases (not_lt.1 hlt).eq_or_lt with h | h
    · exact h.symm
    · exact (this hr.symm (by linarith) h).symm
  exfalso
  have h1 := mul_lt_mul_of_pos_left hlt hσ
  have h2 := strictMono_twistParam hη ha hε hR hσ hlt
  simp only [twistRadius] at hr
  rcases (smoothTransition.nonneg s).eq_or_lt with h | h
  · rw [← h] at hr
    linarith
  · nlinarith [mul_pos h (sub_pos.2 h2),
      mul_nonneg (sub_nonneg.2 (smoothTransition.le_one s)) (sub_pos.2 h1).le]

end Profile

namespace CurveDiagram

variable {S : MarkedSurface} {D : CurveDiagram S} {Q : PunctureChart S}

/-- An integer multiple of `m` between two indices is zero. -/
lemma eq_of_sub_eq_mul {m : ℕ} {j j' : Fin m} {k : ℤ}
    (h : ((j' : ℕ) : ℤ) - (j : ℕ) - k * m = 0) : j = j' ∧ k = 0 := by
  have := j.2
  have := j'.2
  have a1 : k < 1 := lt_of_mul_lt_mul_right (a := (m : ℤ)) (by omega) (by omega)
  have a2 : (-1 : ℤ) < k := lt_of_mul_lt_mul_right (a := (m : ℤ)) (by omega) (by omega)
  obtain rfl : k = 0 := by omega
  exact ⟨Fin.ext (by omega), rfl⟩

/-- Twisting gives a move of the ends at the puncture. -/
lemma IsStraight.isEndMove_twist {m : ℕ} {eq : Fin m ≃ D.EndsAt (Q.toFun 0)}
    {ℓ σ : D.EndsAt (Q.toFun 0) → ℝ} {a : ℝ}
    (hst : D.IsStraight Q R ℓ σ fun e => 2 * π * (eq.symm e : ℕ) / m)
    (hm : (m : ℝ) * a = 2 * π) (hδ : δ = 1 ∨ δ = -1) (hη : 0 < η) (ha : 2 * η ≤ a)
    (hε : η < ε) (hR : ε + η < R / 2) :
    D.IsEndMove Q R ℓ fun e s u => twistPath ε η a R (σ e) ((eq.symm e : ℕ) * a) δ s u := by
  have P := hst.toHasEndPieces
  have hδ2 : (δ : ℝ) * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hδ0 : δ ≠ 0 := by omega
  have hmR : (m : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at hm; linarith [pi_pos]
  have hpath : ∀ e, ∀ u ∈ Icc 0 (ℓ e),
      D.endPath Q e u = polarPlane (σ e * u) ((eq.symm e : ℕ) * a) := fun e u hu => by
    rw [hst.endPath_eq e u hu]
    congr 1
    rw [← hm]
    field_simp
  refine ⟨fun e => contDiff_twistPath.contDiffOn, fun e u hu => ?_,
    fun e s => twistPath_zero hη ha hε, fun e => ?_, fun e s u hu => ?_, fun e s u hu => ?_,
    fun e e' s u hu u' hu' h => ?_, fun e e' hne s c hc => ?_⟩
  · rw [hpath e u hu, ← twistPath_time_zero (ε := ε) (η := η) (a := a) (R := R) (δ := δ)]
  · refine ⟨ℓ e / 3, by linarith [P.pos e], fun s u hu => ?_⟩
    rw [hpath e u hu.1]
    refine twistPath_eq_of_le hη ha hε hR ?_
    nlinarith [mem_Ioi.1 hu.2, hst.radius e, hst.speed_pos e]
  · rcases lt_or_ge (σ e * u) R with h | h
    · exact .inl (norm_twistPath_lt hη ha hε hR (hst.speed_pos e) hu.1 h)
    · refine .inr ?_
      rw [hpath e u hu]
      exact twistPath_eq_of_le hη ha hε hR (by linarith)
  · obtain ⟨r', φ', h, hpos, hpos0⟩ := exists_hasDerivWithinAt_twistPath
      (θ := (eq.symm e : ℕ) * a) (s := s) (u := u) hη ha hε hR (hst.speed_pos e) hδ0 (Icc 0 (ℓ e))
    rw [h.derivWithin (uniqueDiffOn_Icc (P.pos e) u hu)]
    refine polarPlane_velocity_ne_zero ?_
    by_cases h0 : u = 0
    · exact .inl (hpos0 h0).ne'
    by_cases hφ0 : φ' = 0
    · exact .inl (hpos hφ0).ne'
    · exact .inr (mul_ne_zero (twistPath_radius_pos hη ha hε hR (hst.speed_pos e)
        (hu.1.lt_of_ne' h0)).ne' hφ0)
  · have hσ := hst.speed_pos e
    have hσ' := hst.speed_pos e'
    rcases hu.1.eq_or_lt with h0 | h0
    · refine .inl ⟨h0.symm, ?_⟩
      by_contra h0'
      have := congrArg (‖·‖) h
      simp only [← h0, twistPath_zero hη ha hε, norm_zero] at this
      rw [twistPath, norm_polarPlane] at this
      exact (abs_pos.2 (twistPath_radius_pos hη ha hε hR hσ' (hu'.1.lt_of_ne' h0')).ne').ne this
    rcases hu'.1.eq_or_lt with h0' | h0'
    · have := congrArg (‖·‖) h
      simp only [← h0', twistPath_zero hη ha hε, norm_zero] at this
      rw [twistPath, norm_polarPlane] at this
      exact absurd this (abs_pos.2 (twistPath_radius_pos hη ha hε hR hσ h0).ne').ne'
    simp only [twistPath] at h
    obtain ⟨hr, k, hk⟩ := (polarPlane_eq_iff (twistPath_radius_pos hη ha hε hR hσ h0)
      (twistPath_radius_pos hη ha hε hR hσ' h0').le).1 h
    obtain ⟨j, rfl⟩ := eq.surjective e
    obtain ⟨j', rfl⟩ := eq.surjective e'
    simp only [Equiv.symm_apply_apply, ← hm] at hk
    set T := smoothTransition s
    set x := twistParam ε a R (σ (eq j)) u
    set x' := twistParam ε a R (σ (eq j')) u'
    have hn := twistPath_ray_unique (T := T) (x := x) (x' := x') (ε := ε) hη ha
      ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
      (n := δ * (((j' : ℕ) : ℤ) - (j : ℕ) - k * m))
      (by
        push_cast
        linear_combination (δ : ℝ) * hk -
          T * (twistAngle η a x' - twistAngle η a x) * hδ2)
      (fun h1 => by simpa [h1] using hr)
    obtain ⟨rfl, rfl⟩ := eq_of_sub_eq_mul ((mul_eq_zero.1 hn).resolve_left hδ0)
    refine .inr ⟨rfl, twistPath_injective hη ha hε hR hσ hr ?_⟩
    push_cast at hk
    linear_combination -(δ : ℝ) * hk +
      (T * (twistAngle η a x' - twistAngle η a x)) * hδ2
  · obtain ⟨r₁, φ₁, h₁, -, hp₁⟩ := exists_hasDerivWithinAt_twistPath
      (θ := (eq.symm e : ℕ) * a) (s := s) (u := 0) hη ha hε hR (hst.speed_pos e) hδ0 (Icc 0 (ℓ e))
    obtain ⟨r₂, φ₂, h₂, -, hp₂⟩ := exists_hasDerivWithinAt_twistPath
      (θ := (eq.symm e' : ℕ) * a) (s := s) (u := 0) hη ha hε hR (hst.speed_pos e') hδ0
      (Icc 0 (ℓ e'))
    rw [h₁.derivWithin (uniqueDiffOn_Icc (P.pos e) 0 (left_mem_Icc.2 (P.pos e).le)),
      h₂.derivWithin (uniqueDiffOn_Icc (P.pos e') 0 (left_mem_Icc.2 (P.pos e').le))]
    simp only [twistRadius, twistParam_zero, twistAngle_neg_radius hη ha hε, mul_zero, sub_zero,
      add_neg_cancel, zero_mul, polarPlane_zero, add_zero, smul_polarPlane]
    intro h
    obtain ⟨-, k, hk⟩ := (polarPlane_eq_iff (hp₁ rfl) (mul_pos hc (hp₂ rfl)).le).1 h
    obtain ⟨j, rfl⟩ := eq.surjective e
    obtain ⟨j', rfl⟩ := eq.surjective e'
    simp only [Equiv.symm_apply_apply, ← hm] at hk
    have hjk : ((((j' : ℕ) : ℤ) - (j : ℕ) - k * m : ℤ) : ℝ) * a = 0 := by
      push_cast
      linear_combination hk
    obtain ⟨rfl, -⟩ := eq_of_sub_eq_mul
      (Int.cast_eq_zero.1 ((mul_eq_zero.1 hjk).resolve_right (by linarith)))
    exact hne rfl

/-- **A twist of equally spaced rays is an isotopy.** -/
theorem IsStraight.exists_twist {m : ℕ} {eq : Fin m ≃ D.EndsAt (Q.toFun 0)}
    {ℓ σ : D.EndsAt (Q.toFun 0) → ℝ} {a : ℝ}
    (hst : D.IsStraight Q R ℓ σ fun e => 2 * π * (eq.symm e : ℕ) / m) (hD : D.IsCrossingless)
    (hm : (m : ℝ) * a = 2 * π) (hδ : δ = 1 ∨ δ = -1) (hη : 0 < η) (ha : 2 * η ≤ a)
    (hε : η < ε) (hR : ε + η < R / 2) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.IsCrossingless ∧
      D'.image = D.image \ Q.toFun '' Metric.ball 0 R ∪
        ⋃ k : ℤ, (fun τ => Q.polar (twistRadius ε η a τ)
          (k * a + δ * (twistAngle η a τ - a))) '' Ico (-ε) (a + R - ε) := by
  have P := hst.toHasEndPieces
  have M := hst.isEndMove_twist hm hδ hη ha hε hR
  refine ⟨movedDiagram P M hD 1, isIsotopic_movedDiagram P M hD,
    isCrossingless_movedDiagram P M hD 1, ?_⟩
  rw [image_movedDiagram P M hD 1 fun e u hu => ?_]
  swap
  · rw [hst.endPath_eq e u (Ico_subset_Icc_self hu), norm_polarPlane,
      abs_of_nonneg (mul_nonneg (hst.speed_pos e).le hu.1), ← hst.radius e]
    exact mul_lt_mul_of_pos_left hu.2 (hst.speed_pos e)
  congr 1
  have hz1 : ∀ e u, Q.toFun (twistPath ε η a R (σ e) ((eq.symm e : ℕ) * a) δ 1 u) =
      Q.polar (twistRadius ε η a (twistParam ε a R (σ e) u))
        ((eq.symm e : ℕ) * a + δ * (twistAngle η a (twistParam ε a R (σ e) u) - a)) :=
    fun e u => by simp [twistPath, PunctureChart.polar, smoothTransition.one]
  -- the parameters of the pieces fill the twisted rays
  have hrange : ∀ e, twistParam ε a R (σ e) '' Ico 0 (ℓ e) = Ico (-ε) (a + R - ε) := fun e => by
    have hℓ : twistParam ε a R (σ e) (ℓ e) = a + R - ε := by
      rw [twistParam, hst.radius e, smoothTransition.one_of_one_le (x := 2 * R / R)
        (by rw [le_div_iff₀ (by linarith)]; linarith)]
      ring
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have hmono := strictMono_twistParam hη ha hε hR (hst.speed_pos e)
      exact ⟨twistParam_zero (ε := ε) (a := a) (R := R) ▸ hmono.monotone hu.1, hℓ ▸ hmono hu.2⟩
    · rw [← twistParam_zero (ε := ε) (a := a) (R := R) (σ := σ e), ← hℓ]
      refine intermediate_value_Ico (P.pos e).le fun u _ => ?_
      obtain ⟨d, -, hd⟩ := exists_hasDerivAt_twistParam (u := u) hR (hst.speed_pos e)
        (show 0 ≤ a by linarith) (show 0 < ε + η by linarith)
      exact hd.continuousAt.continuousWithinAt
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hm
    linarith [pi_pos]
  ext x
  simp only [mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨e, u, hu, rfl⟩
    exact ⟨(eq.symm e : ℕ), _, (hrange e).le ⟨u, hu, rfl⟩, by rw [hz1]; push_cast; rfl⟩
  · rintro ⟨k, t, ht, rfl⟩
    set j : Fin m := ⟨(k % m).toNat, by
      have := Int.emod_lt_of_pos k (show (0 : ℤ) < m by omega)
      have := Int.emod_nonneg k (show (m : ℤ) ≠ 0 by omega)
      omega⟩ with hj'
    have hj : ((j : ℕ) : ℤ) = k % m := by
      simp [hj', Int.toNat_of_nonneg (Int.emod_nonneg k (show (m : ℤ) ≠ 0 by omega))]
    obtain ⟨u, hu, rfl⟩ := (hrange (eq j)).ge ht
    refine ⟨eq j, u, hu, ?_⟩
    have hk : ((j : ℕ) : ℝ) + (k / (m : ℤ) : ℤ) * m = k := by
      have h := Int.emod_add_mul_ediv k m
      rw [← hj, mul_comm] at h
      exact_mod_cast h
    rw [hz1, Equiv.symm_apply_apply, PunctureChart.polar, PunctureChart.polar,
      ← polarPlane_add_int_mul _ _ (k / (m : ℤ))]
    congr 2
    rw [← hm, ← hk]
    ring

end CurveDiagram

end Canon.MarkedSurface

end
