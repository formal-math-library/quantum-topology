/-
Tests for the parallels of a framed knot.
-/
import Canon.Knot.FramedPushoff
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Links2.RadialCircle
import Canon.Published2.FramedCable.Parallel

/-!
# Tests for the parallels of a framed knot

* Every framed knot has a `k`-parallel for every small step, and only one for each step.
* The parallel with one component is the push-off `Knot.FramedLink.IsPushoff` of the library; the
  parallel without components is the empty link.
* The unit circle with a framing by vectors that point away from the centre has larger circles as
  parallels; with vectors that point to the centre, no parallel lies beyond the centre.
* The copies do not meet the knot, and in `ℝ³` any two of them have the self-linking number of the
  framed knot as their linking number.  For the plane circle with a field that turns around it,
  these numbers are not zero.
-/

namespace Published2.FramedCable.ParallelSanity

open scoped Manifold ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Knot.FramedLink F 1} {ε : ℝ}
  {k : ℕ}

/-! ### Existence and uniqueness -/

/-- **Existence**: every framed knot has a `k`-parallel for every small step. -/
theorem exists_isParallel (K : Knot.FramedLink F 1) (k : ℕ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C : Knot.FramedLink F k, IsParallel K ε C := by
  obtain ⟨ε₁, hε₁, hinj, hind⟩ := NormalBand.exists_pos_band (c := K.toFun) (v := K.framing)
    Real.two_pi_pos (fun i ↦ (K.toLink.contDiff i).of_le (by exact_mod_cast le_top))
    (fun i ↦ (K.contDiff_framing i).of_le (by exact_mod_cast le_top))
    (fun i ↦ K.toLink.periodic i) (fun i ↦ K.periodic_framing i)
    (fun i j s t h ↦ K.toLink.injective h)
    (fun i t ↦ (LinearIndependent.pair_iff' (K.toLink.deriv_ne_zero i t)).2
      fun a h ↦ K.not_tangent i t a h.symm)
  have hk : (0 : ℝ) < k + 1 := by positivity
  refine ⟨ε₁ / (k + 1), by positivity, fun ε hε hle ↦ ?_⟩
  have hband {a : ℝ} (ha : a ∈ Set.Icc 0 (k * ε)) : |a| ≤ ε₁ := by
    rw [abs_of_nonneg ha.1]
    have := (le_div_iff₀ hk).1 hle
    nlinarith [ha.2]
  have hlev (j : Fin k) : ((j : ℝ) + 1) * ε ∈ Set.Icc 0 (k * ε) :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast j.2) hε.le⟩
  have hd (j : Fin k) (t : ℝ) :
      deriv (fun t ↦ K.toFun 0 t + (((j : ℝ) + 1) * ε) • K.framing 0 t) t =
        deriv (K.toFun 0) t + (((j : ℝ) + 1) * ε) • deriv (K.framing 0) t :=
    (((K.toLink.contDiff 0).differentiable (by simp) t).hasDerivAt.add
      (((K.contDiff_framing 0).differentiable (by simp) t).hasDerivAt.const_smul _)).deriv
  refine ⟨Knot.FramedLink.ofContDiff
    (fun j t ↦ K.toFun 0 t + (((j : ℝ) + 1) * ε) • K.framing 0 t) (fun _ ↦ K.framing 0)
    (fun j ↦ (K.toLink.contDiff 0).add ((K.contDiff_framing 0).const_smul _))
    (fun j t ↦ ?_) (fun j t ↦ ?_) (fun i j s t h ↦ ?_) (fun _ ↦ K.contDiff_framing 0)
    (fun _ ↦ K.periodic_framing 0) (fun j t c h ↦ ?_), hε, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun ha hb s t h ↦ (hinj 0 0 s t _ _ (hband ha) (hband hb) h).2⟩
  · show K.toFun 0 (t + 2 * Real.pi) + _ • K.framing 0 (t + 2 * Real.pi) = _
    rw [K.toLink.periodic 0 t, K.periodic_framing 0 t]
  · rw [hd]
    simpa using (hind 0 t _ (hband (hlev j))).ne_zero 0
  · obtain ⟨-, hl, hm⟩ := hinj 0 0 s t _ _ (hband (hlev i)) (hband (hlev j)) h
    refine ⟨Fin.ext ?_, hm⟩
    exact_mod_cast add_right_cancel (mul_right_cancel₀ hε.ne' hl)
  · rw [hd] at h
    exact (LinearIndependent.pair_iff'
      (by simpa using (hind 0 t _ (hband (hlev j))).ne_zero 0)).1
        (hind 0 t _ (hband (hlev j))) c h.symm

/-- **Uniqueness**: the knot and the step determine the parallel. -/
theorem eq_of_isParallel {C C' : Knot.FramedLink F k} (h : IsParallel K ε C)
    (h' : IsParallel K ε C') : C = C' :=
  Knot.FramedLink.ext' (fun j t ↦ by rw [h.apply_eq, h'.apply_eq])
    (fun j t ↦ by rw [h.framing_eq, h'.framing_eq])

/-- The copies do not meet the knot. -/
theorem apply_ne_of_isParallel {C : Knot.FramedLink F k} (h : IsParallel K ε C) (j : Fin k)
    (s t : ℝ) : C.toFun j s ≠ K.toFun 0 t := fun e ↦ by
  have hε := h.pos
  have := (h.band_injective (a := (j + 1) * ε) (b := 0)
    ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast j.2) hε.le⟩
    ⟨le_rfl, by positivity⟩ (s := s) (t := t) (by rw [← h.apply_eq, e, zero_smul, add_zero])).1
  exact absurd this (by positivity)

/-! ### Few components -/

/-- The `0`-parallel of a framed knot is the empty link. -/
theorem isParallel_zero (hε : 0 < ε) (C : Knot.FramedLink F 0) : IsParallel K ε C where
  pos := hε
  apply_eq j := j.elim0
  framing_eq j := j.elim0
  band_injective ha hb s t h := by
    obtain rfl : _ = (0 : ℝ) := le_antisymm (by simpa using ha.2) ha.1
    obtain rfl : _ = (0 : ℝ) := le_antisymm (by simpa using hb.2) hb.1
    exact ⟨rfl, (K.toLink.injective (i := 0) (j := 0) (by simpa using h)).2⟩

/-- For a field of unit vectors in `ℝ³`, the parallel with one component is the push-off of the
library. -/
theorem isParallel_one_iff {K C : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, ‖K.framing 0 t‖ = 1) (hC : C.framing = K.framing) :
    IsParallel K ε C ↔ K.IsPushoff ε C.toLink := by
  have e (a t : ℝ) : K.shiftPoint a t = K.toFun 0 t + a • K.framing 0 t := by
    rw [Knot.FramedLink.shiftPoint, hK, div_one]
  refine ⟨fun h ↦ ⟨h.pos, fun t ↦ ?_, fun a ha b hb s t hst ↦ ?_⟩, fun h ↦ ⟨h.1, fun j t ↦ ?_,
    fun j t ↦ ?_, fun ha hb s t hst ↦ ?_⟩⟩
  · rw [e]
    simpa using h.apply_eq 0 t
  · rw [e, e] at hst
    exact h.band_injective (by simpa using ha) (by simpa using hb) hst
  · obtain rfl := Subsingleton.elim j 0
    simpa [e] using h.2.1 t
  · obtain rfl := Subsingleton.elim j 0
    rw [hC]
  · exact h.2.2 _ (by simpa using ha) _ (by simpa using hb) s t (by rw [e, e, hst])

/-! ### Circles -/

open Published2.Links in
/-- The parallel of the unit circle with the framing by outward unit vectors is the circle with the
radius `1 + ε`. -/
theorem isParallel_radialCircle (hε : 0 < ε) (h : 1 + ε ≠ 0) :
    IsParallel (radialCircle 1 1 one_ne_zero one_ne_zero) ε
      (radialCircle (1 + ε) 1 h one_ne_zero) where
  pos := hε
  apply_eq j t := by
    obtain rfl := Subsingleton.elim j 0
    simp [radialCircle_apply, radialCircle_framing, add_smul]
  framing_eq _ _ := rfl
  band_injective {a b} ha hb {s t} e := by
    have e₁ : (1 + a) • Knot.unknot 0 s = (1 + b) • Knot.unknot 0 t := by
      simpa [radialCircle_apply, radialCircle_framing, add_smul] using e
    have e₂ : 1 + a = 1 + b := by
      simpa [norm_smul, norm_unknot, abs_of_pos (add_pos_of_pos_of_nonneg one_pos ha.1),
        abs_of_pos (add_pos_of_pos_of_nonneg one_pos hb.1)] using congrArg norm e₁
    rw [← e₂] at e₁
    exact ⟨add_left_cancel e₂, (Knot.unknot.injective
      (smul_right_injective _ (add_pos_of_pos_of_nonneg one_pos ha.1).ne' e₁)).2⟩

open Published2.Links in
/-- With the framing by inward unit vectors, the circle beyond the centre is no parallel: the band
to it would pass through the centre. -/
theorem not_isParallel_radialCircle (h : (-1 : ℝ) ≠ 0) :
    ¬ IsParallel (radialCircle 1 (-1) one_ne_zero h) 2 (radialCircle (-1) (-1) h h) := fun H ↦ by
  obtain ⟨-, m, hm⟩ := H.band_injective (a := 1) (b := 1) (s := 1) (t := 0)
    ⟨zero_le_one, by norm_num⟩ ⟨zero_le_one, by norm_num⟩
    (by simp [radialCircle_apply, radialCircle_framing])
  have hπ := Real.pi_gt_three
  rcases lt_trichotomy m 0 with h₀ | rfl | h₀
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h₀
    nlinarith
  · norm_num at hm
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h₀
    nlinarith

/-! ### Linking numbers -/

/-- Two different levels of the band of a parallel can be moved to the knot and a level near it. -/
private theorem linkingIntegral_levels {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {C : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} (h : IsParallel K ε C) {i j : Fin k}
    (hij : i < j) {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ ε) :
    Knot.linkingIntegral (C.toFun i) (C.toFun j) =
      Knot.linkingIntegral (K.toFun 0) (fun t ↦ K.toFun 0 t + δ • K.framing 0 t) := by
  have hε := h.pos
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hK : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ K.toFun 0 p.2 :=
    ((K.toLink.contDiff 0).of_le ENat.LEInfty.out).comp contDiff_snd
  have hv : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ K.framing 0 p.2 :=
    ((K.contDiff_framing 0).of_le ENat.LEInfty.out).comp contDiff_snd
  have hper (a : ℝ) : Function.Periodic (fun t ↦ K.toFun 0 t + a • K.framing 0 t)
      (2 * Real.pi) := fun t ↦ by
    simp only [K.periodic_framing 0 t]
    rw [show K.toFun 0 (t + 2 * Real.pi) = K.toFun 0 t from K.toLink.periodic 0 t]
  have key := Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s ↦ K.toFun 0 s +
      ((1 - Real.smoothTransition u) * ((i + 1) * ε)) • K.framing 0 s)
    (g₂ := fun u t ↦ K.toFun 0 t +
      ((1 - Real.smoothTransition u) * ((j + 1) * ε) + Real.smoothTransition u * δ) •
        K.framing 0 t)
    (hK.add (((contDiff_const.sub hσ).mul contDiff_const).smul hv))
    (hK.add ((((contDiff_const.sub hσ).mul contDiff_const).add (hσ.mul contDiff_const)).smul hv))
    (fun u ↦ hper _) (fun u ↦ hper _) (fun u s t e ↦ ?_) 0 1
  · simpa [← h.apply_eq] using key
  · have h₀ := Real.smoothTransition.nonneg u
    have h₁ := Real.smoothTransition.le_one u
    have hi : ((i : ℝ) + 1) * ε < (j + 1) * ε :=
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) hε
    have hj : ((j : ℝ) + 1) * ε ≤ k * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast j.2) hε.le
    have hi₀ : 0 < ((i : ℝ) + 1) * ε := by positivity
    have hδ' : δ ≤ k * ε := hle.trans (le_trans (by nlinarith [(j : ℕ).cast_nonneg (α := ℝ)]) hj)
    refine absurd (h.band_injective ⟨?_, ?_⟩ ⟨?_, ?_⟩ e).1 (ne_of_lt ?_)
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · rcases h₁.lt_or_eq with h₁ | h₁
      · nlinarith
      · rw [h₁]
        linarith

/-- **Linking numbers**: any two copies of a framed knot in `ℝ³` have the self-linking number of the
framed knot as their linking number. -/
theorem linkingNumber_of_isParallel {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {C : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} (h : IsParallel K ε C) {z : ℤ}
    (hz : K.IsSelfLinkingNumber z) {i j : Fin k} (hij : i ≠ j) :
    C.toLink.linkingNumber i j = z := by
  wlog hlt : i < j generalizing i j
  · rw [Knot.Link.linkingNumber_symm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨ε₀, hε₀, hP⟩ := hz
  obtain ⟨P, hP₀, hP₁, rfl⟩ := hP (min ε₀ ε) (lt_min hε₀ h.pos) (min_le_left _ _)
  have e := linkingIntegral_levels h hlt (lt_min hε₀ h.pos) (min_le_right _ _)
  rw [← hP₁, ← hP₀, P.linkingIntegral_eq_four_pi_mul_linkingNumber (by decide),
    show C.toFun i = C.toLink i from rfl, show C.toFun j = C.toLink j from rfl,
    C.toLink.linkingIntegral_eq_four_pi_mul_linkingNumber hij] at e
  exact_mod_cast mul_left_cancel₀ (by positivity) e

/-- The parallels of the plane circle depend on its framing: for every integer `m` there is a
framing for which the two components of the `2`-parallel have the linking number `m`. -/
theorem exists_isParallel_circle (m : ℤ) :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ)
      (C : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2),
      K.toLink = Knot.unknot ∧ IsParallel K ε C ∧ C.toLink.linkingNumber 0 1 = m := by
  obtain ⟨K, hK, hv⟩ := Knot.FramedLink.exists_unknot_twisted (-m)
  obtain ⟨ε₀, hε₀, h₀⟩ := Knot.FramedLink.exists_pos_forall_linkingIntegral_pushoff_unknot (-m) hK hv
  obtain ⟨ε₁, hε₁, h₁⟩ := K.exists_pos_forall_link_pushoff 0 (z := m) hε₀ (by simpa using h₀)
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_isParallel K 2
  obtain ⟨C, hC⟩ := h₂ ε₂ hε₂ le_rfl
  exact ⟨K, ε₂, C, hK, hC, linkingNumber_of_isParallel hC ⟨ε₁, hε₁, h₁⟩ (by decide)⟩

end Published2.FramedCable.ParallelSanity
