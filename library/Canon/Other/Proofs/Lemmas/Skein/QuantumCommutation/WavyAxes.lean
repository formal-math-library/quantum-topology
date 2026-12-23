import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Smoothings
import Canon.Other.Proofs.Lemmas.Skein.ThreadedSkein

/-!
# The mixed smoothings commute with both axes

Where a crossing is smoothed one way and the other crossing the other way, each axis can be pushed
off the smoothed link by a wave that vanishes at both crossings with opposite slopes.
-/

noncomputable section

open Real Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon.QuantumCommutation

open Skein Skein.Torus

/-- An axis with a wave of amplitude `ε`: along the first axis, or along the second if `b`. -/
def wavyPath (b : Bool) (ε t : ℝ) : ℝ × ℝ :=
  if b then (ε * sin (2 * π * t), 4 * π * t) else (4 * π * t, ε * sin (2 * π * t))

lemma contDiff_wavyPath (b : Bool) : ContDiff ℝ ∞ fun p : ℝ × ℝ => wavyPath b p.1 p.2 := by
  cases b <;> simp only [wavyPath, if_true, if_false, Bool.false_eq_true] <;> fun_prop

lemma abs_wave_le {ε : ℝ} (hε : |ε| ≤ 1 / 4) (t : ℝ) : |ε * sin (2 * π * t)| ≤ 1 / 4 := by
  rw [abs_mul]
  nlinarith [abs_sin_le_one (2 * π * t), abs_nonneg ε, abs_nonneg (sin (2 * π * t))]

theorem isPillowPath_wavyPath (b : Bool) {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    IsPillowPath (wavyPath b ε) := by
  have hπ := Real.pi_gt_three
  have hw := fun t => abs_le.1 (abs_wave_le hε t)
  refine ⟨(contDiff_wavyPath b).comp (contDiff_const.prodMk contDiff_id), fun t => ?_, fun t => ?_,
    fun s t => ?_, fun t h0 => ?_⟩
  · rw [mem_pillowDomain_iff]
    have hno : ∀ m : ℤ, ε * sin (2 * π * t) ≠ (2 * m + 1) * π := fun m e => by
      obtain ⟨h₁, h₂⟩ := hw t
      rw [e] at h₁ h₂
      have := eq_zero_of_abs_mul_lt Real.pi_pos (k := 2 * m + 1)
        (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
      omega
    cases b <;> simp only [wavyPath, if_true, if_false, Bool.false_eq_true]
    exacts [fun m n h => hno n h.2, fun m n h => hno m h.1]
  · have hs : sin (2 * π * (t + 1)) = sin (2 * π * t) := by
      rw [mul_add, mul_one, sin_add_two_pi]
    cases b <;> simp only [wavyPath, if_true, if_false, Bool.false_eq_true, hs]
    exacts [⟨1, 0, .inl ⟨by push_cast; ring, by simp⟩⟩, ⟨0, 1, .inl ⟨by simp, by push_cast; ring⟩⟩]
  · have hfar : ∀ n : ℤ,
        ε * sin (2 * π * s) ≠ 2 * π - ε * sin (2 * π * t) + n * (4 * π) := fun n e => by
      obtain ⟨h₁, h₂⟩ := hw s
      obtain ⟨h₃, h₄⟩ := hw t
      have := eq_zero_of_abs_mul_lt Real.two_pi_pos (k := 1 + 2 * n)
        (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
      omega
    have hlong : ∀ n : ℤ, 4 * π * s = 4 * π * t + n * (4 * π) → ∃ k : ℤ, t = s + k := fun n e =>
      ⟨-n, mul_left_cancel₀ (a := 4 * π) (by positivity) (by push_cast; linarith)⟩
    rintro ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;> cases b <;>
      simp only [wavyPath, if_true, if_false, Bool.false_eq_true] at h₁ h₂
    exacts [hlong m h₁, hlong n h₂, (hfar n h₂).elim, (hfar m h₁).elim]
  · have hV : HasDerivAt (wavyPath b ε) 0 t := h0 ▸
      (((contDiff_wavyPath b).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        t).hasDerivAt
    have h₄ : HasDerivAt (fun u : ℝ => 4 * π * u) 0 t := by
      cases b
      · refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
            hV).congr_of_eventuallyEq
          (.of_forall fun u => ?_)
        simp [wavyPath]
      · refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
            hV).congr_of_eventuallyEq
          (.of_forall fun u => ?_)
        simp [wavyPath]
    simpa [pi_ne_zero] using h₄.unique ((hasDerivAt_id t).const_mul (4 * π))

lemma sin_add_int_mul_pi_of_zero_or_one {k : ℤ} (hk : k = 0 ∨ k = 1) (x : ℝ) :
    sin (k * π + x) = (if k = 0 then 1 else -1) * sin x := by
  rcases hk with rfl | rfl <;> simp [sin_add_pi, add_comm π]

/-- A wave that leaves a crossing towards the inside of the corners kept by a smoothing misses
that smoothing. -/
lemma notMem_slopeModel_of_wave {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox)
    (h : p 1 = σ * c * sin (p 0 / 8) ∨ p 0 = σ * c * sin (p 1 / 8)) : p ∉ slopeModel σ := by
  rintro ⟨he, -⟩
  have hsin : ∀ x : ℝ, |x| < 1 → 0 ≤ x * sin (x / 8) ∧ (sin (x / 8) = 0 → x = 0) := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    have h3 := Real.pi_gt_three
    rcases lt_trichotomy x 0 with hx' | rfl | hx'
    · have := sin_neg_of_neg_of_neg_pi_lt (x := x / 8) (by linarith) (by linarith)
      exact ⟨(mul_pos_of_neg_of_neg hx' this).le, fun e => absurd e this.ne⟩
    · simp
    · have := sin_pos_of_pos_of_lt_pi (x := x / 8) (by linarith) (by linarith)
      exact ⟨(mul_pos hx' this).le, fun e => absurd e this.ne'⟩
  obtain ⟨hs₀, hz₀⟩ := hsin (p 0) (hp 0)
  obtain ⟨hs₁, hz₁⟩ := hsin (p 1) (hp 1)
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hnon : 0 ≤ p 0 * (σ * p 1) ∧ (p 0 * (σ * p 1) = 0 → p 0 = 0 ∧ p 1 = 0) := by
    rcases h with h | h
    · have e : p 0 * (σ * p 1) = c * (p 0 * sin (p 0 / 8)) := by
        rw [h]; linear_combination (c * p 0 * sin (p 0 / 8)) * hσ'
      refine ⟨e ▸ mul_nonneg hc.le hs₀, fun e₀ => ?_⟩
      rw [e] at e₀
      have h0 : p 0 = 0 := by
        rcases mul_eq_zero.1 ((mul_eq_zero.1 e₀).resolve_left hc.ne') with h' | h'
        exacts [h', hz₀ h']
      exact ⟨h0, by simp [h, h0]⟩
    · have e : p 0 * (σ * p 1) = c * (p 1 * sin (p 1 / 8)) := by
        rw [h]; linear_combination (c * p 1 * sin (p 1 / 8)) * hσ'
      refine ⟨e ▸ mul_nonneg hc.le hs₁, fun e₀ => ?_⟩
      rw [e] at e₀
      have h1 : p 1 = 0 := by
        rcases mul_eq_zero.1 ((mul_eq_zero.1 e₀).resolve_left hc.ne') with h' | h'
        exacts [h', hz₁ h']
      exact ⟨by simp [h, h1], h1⟩
  have hb := bend_nonneg ((p 0 + σ * p 1) ^ 2)
  have he₀ : p 0 * (σ * p 1) = 0 := le_antisymm (by linarith) hnon.1
  obtain ⟨h0, h1⟩ := hnon.2 he₀
  rw [h0, h1] at he
  have hb0 := bend_pos (s := (0 : ℝ)) (by norm_num)
  simp at he
  linarith

/-- A window point over the wave lies on a line through the vertex, of the slope given by the
sign of the wave and the parity of the vertex. -/
lemma wave_local {b : Bool} {ε : ℝ} (hε : |ε| ≤ 1 / 4) {k : ℤ} (hk : k = 0 ∨ k = 1)
    {x y t : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    (h : PillowRel (k * (2 * π) + x * modelScale, ((0 : ℤ) : ℝ) * (2 * π) + y * modelScale)
      (wavyPath b ε t)) :
    y = (if k = 0 then 1 else -1) * (4 * ε) * sin (x / 8) ∨
      x = (if k = 0 then 1 else -1) * (4 * ε) * sin (y / 8) := by
  have hπ := Real.pi_gt_three
  obtain ⟨hw₁, hw₂⟩ := abs_le.1 (abs_wave_le hε t)
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  obtain ⟨hy₁, hy₂⟩ := abs_lt.1 hy
  obtain ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h <;> cases b <;>
    simp only [wavyPath, if_true, if_false, Bool.false_eq_true, modelScale, Int.cast_zero,
      zero_mul, zero_add] at h₁ h₂
  · have hn : n = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 4 * π)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    subst hn
    have e : sin (2 * π * t) = (if k = 0 then 1 else -1) * sin (x / 8) := by
      rw [← sin_add_int_mul_pi_of_zero_or_one hk,
        show 2 * π * t = k * π + x / 8 + ((-m : ℤ) : ℝ) * (2 * π) by push_cast; linarith,
        sin_add_int_mul_two_pi]
    left
    push_cast at h₂
    linear_combination 4 * h₂ + 4 * ε * e
  · have e0 : (k - 2 * m : ℤ) = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 2 * π)
      (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    obtain rfl : k = 0 := by omega
    obtain rfl : m = 0 := by omega
    have e : sin (2 * π * t) = sin (y / 8) := by
      rw [show 2 * π * t = y / 8 + ((-n : ℤ) : ℝ) * (2 * π) by push_cast; linarith,
        sin_add_int_mul_two_pi]
    right
    push_cast at h₁
    simp only [if_true]
    linear_combination 4 * h₁ + 4 * ε * e
  · exfalso
    have := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 2 * π) (k := 1 + 2 * n)
      (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    omega
  · have e0 : (1 - k + 2 * m : ℤ) = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 2 * π)
      (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    obtain rfl : k = 1 := by omega
    obtain rfl : m = 0 := by omega
    have e : sin (2 * π * t) = sin (y / 8) := by
      rw [show 2 * π * t = π - y / 8 + (n : ℝ) * (2 * π) by linarith,
        sin_add_int_mul_two_pi, sin_pi_sub]
    right
    push_cast at h₁
    rw [if_neg (by norm_num)]
    linear_combination 4 * h₁ - 4 * ε * e

/-- A wave that meets the grid does so in a window at a vertex. -/
lemma isNearVertex_of_wave {b : Bool} {ε : ℝ} (hε : |ε| ≤ 1 / 4) (hε₀ : ε ≠ 0) {t : ℝ}
    (h : IsGridPoint (wavyPath b ε t)) : IsNearVertex (wavyPath b ε t) := by
  obtain ⟨hw₁, hw₂⟩ := abs_le.1 (abs_wave_le hε t)
  have hπ := Real.pi_gt_three
  have hzero : ∀ n : ℤ, ε * sin (2 * π * t) = n * (2 * π) →
      ∃ m : ℤ, 4 * π * t = m * (2 * π) := fun n e => by
    have hn : n = 0 := eq_zero_of_abs_mul_lt Real.two_pi_pos
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    subst hn
    obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 ((mul_eq_zero.1 (by simpa using e)).resolve_left hε₀)
    exact ⟨m, by linarith⟩
  have hsin : ∀ m : ℤ, 4 * π * t = m * (2 * π) → ε * sin (2 * π * t) = 0 := fun m e => by
    rw [show 2 * π * t = m * π by linarith, sin_int_mul_pi, mul_zero]
  cases b <;> simp only [wavyPath, if_true, if_false, Bool.false_eq_true] at h ⊢ <;>
    obtain ⟨n, hn⟩ | ⟨n, hn⟩ := h <;> simp only at hn
  · obtain ⟨m, hm⟩ := hzero n hn
    exact ⟨m, 0, by simp [hm], by simp [hsin m hm]⟩
  · exact ⟨n, 0, by simp [hn], by simp [hsin n hn]⟩
  · exact ⟨0, n, by simp [hsin n hn], by simp [hn]⟩
  · obtain ⟨m, hm⟩ := hzero n hn
    exact ⟨0, m, by simp [hsin m hm], by simp [hm]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {P : ℝ × ℝ → F}
  {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

namespace IsPillowMap

omit [T2Space F] in
/-- A mixed smoothing commutes with the axis pushed by the matching wave. -/
theorem commute_mixed_wave (hP : IsPillowMap o P) (R : Type*) [CommRing R] (A : Rˣ) (b : Bool)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : |σ / 8| ≤ 1 / 4)
    (hL : IsSmoothed P (slopeModel σ) (slopeModel (-σ)) L) :
    Commute (SkeinAlgebra.mk o R A (hP.curve (isPillowPath_wavyPath b hε)).flatLift)
      (SkeinAlgebra.mk o R A L) := by
  show _ * _ = _ * _
  rw [SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk]
  refine SkeinAlgebra.mk_eq_of_isIsotopic o R A (FramedLink.stack_comm_of_disjoint _ _ ?_)
  rw [SimpleClosedCurve.fst_image_flatLift, range_curve,
    IsSmoothed.image_eq_image hL slopeModel_height slopeModel_height, image_image,
    Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨v, hv, e⟩
  have hrel : PillowRel v (wavyPath b (σ / 8) t) :=
    (hP.eq_iff _ (smoothedSet_subset_pillowDomain hv) _
      ((isPillowPath_wavyPath b hε).mem t)).1 e
  have hσ₀ : σ / 8 ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  rcases hv with ⟨hg, hn⟩ | ⟨k, hk, p, ⟨hp, hpb⟩, rfl⟩
  · have hg' : IsGridPoint (wavyPath b (σ / 8) t) := by
      obtain ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hrel.symm
      · rcases hg with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact .inl ⟨i + 2 * n, by rw [h₂, hi]; push_cast; ring⟩
        · exact .inr ⟨i + 2 * m, by rw [h₁, hi]; push_cast; ring⟩
      · rcases hg with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact .inl ⟨1 - i + 2 * n, by rw [h₂, hi]; push_cast; ring⟩
        · exact .inr ⟨1 - i + 2 * m, by rw [h₁, hi]; push_cast; ring⟩
    exact hn ((isNearVertex_of_wave hε hσ₀ hg').of_rel hrel)
  · have h := wave_local hε hk (hpb 0) (hpb 1) hrel
    rcases hk with rfl | rfl
    · refine notMem_slopeModel_of_wave hσ (c := 1 / 2) (by norm_num) hpb ?_
        (by simpa using hp)
      refine h.imp (fun e => ?_) fun e => ?_ <;> rw [e] <;> simp only [if_true] <;> ring
    · refine notMem_slopeModel_of_wave (σ := -σ) (by rcases hσ with rfl | rfl <;> simp)
        (c := 1 / 2) (by norm_num) hpb ?_ (by simpa using hp)
      refine h.imp (fun e => ?_) fun e => ?_ <;> rw [e, if_neg (by norm_num)] <;> ring

/-- A mixed smoothing commutes with both axes. -/
theorem commute_mixed (hP : IsPillowMap o P) (R : Type*) [CommRing R] (A : Rˣ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hL : IsSmoothed P (slopeModel σ) (slopeModel (-σ)) L) :
    Commute (SkeinAlgebra.mk o R A hP.axisCurve.flatLift) (SkeinAlgebra.mk o R A L) ∧
      Commute (SkeinAlgebra.mk o R A hP.crossCurve.flatLift) (SkeinAlgebra.mk o R A L) := by
  have hε : |σ / 8| ≤ 1 / 4 := by rcases hσ with rfl | rfl <;> norm_num
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, |u * (σ / 8)| ≤ 1 / 4 := fun u hu => by
    rw [abs_mul, abs_of_nonneg hu.1]
    nlinarith [mul_le_mul hu.2 hε (abs_nonneg _) zero_le_one]
  have hW : ∀ b : Bool, ContDiff ℝ ∞ fun p : ℝ × ℝ => wavyPath b (p.1 * (σ / 8)) p.2 := fun b =>
    (contDiff_wavyPath b).comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
  have key : ∀ (b : Bool) {V : ℝ → ℝ × ℝ} (hV : IsPillowPath V), wavyPath b 0 = V →
      Commute (SkeinAlgebra.mk o R A (hP.curve hV).flatLift) (SkeinAlgebra.mk o R A L) := by
    intro b V hV h0
    have h₁ := SkeinAlgebra.mk_eq_of_isIsotopic o R A (hP.curve_isIsotopic
      (W := fun p => wavyPath b (p.1 * (σ / 8)) p.2) (hW b)
      fun u hu => isPillowPath_wavyPath b (hfam u hu)).flatLift
    have h₂ := hP.commute_mixed_wave R A b hσ hε hL
    subst h0
    simp only [zero_mul, one_mul] at h₁
    rwa [← h₁] at h₂
  refine ⟨key false isPillowPath_axisLine (funext fun t => ?_),
    key true isPillowPath_crossLine (funext fun t => ?_)⟩ <;>
    simp [wavyPath, linePath, mul_comm]

end IsPillowMap

end Canon.QuantumCommutation
