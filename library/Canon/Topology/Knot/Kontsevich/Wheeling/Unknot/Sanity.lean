import Canon.Topology.Knot.Kontsevich.Wheeling.Unknot
import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations
import Canon.Topology.Knot.Kontsevich.FramedTangle
import Canon.Lemmas.Kontsevich.HumpFraming

noncomputable section

open Set Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

namespace FramedTangle

/-- The frame of `O` is the constant `(0, 1, 0)` along its circle: the
blackboard framing of a curve in the plane `y = 0`, framing number `0`, and no other frame.
Catalogue: qt-con-zero-framed-hump-as-a-framed-knot. -/
theorem zeroFramedHump_frame (c : TangleSkeleton.Component 𝕎) (θ : ℝ) :
    zeroFramedHump.frame c θ = !₂[0, 1, 0] := by
  rcases c with i | j
  · rfl
  · exact j.elim0

/-- The point of `O` at the parameter `0` is `(3, 0, 5/2)`: the point `(1, 0, 1/2)` of the hump
`(cos θ, 0, sin θ + cos² θ - 1/2)`, translated by `(2, 0, 2)`.
Catalogue: qt-con-zero-framed-hump-as-a-framed-knot. -/
theorem zeroFramedHump_curve_zero : zeroFramedHump.curve (.inl ⟨0, Nat.one_pos⟩) 0 =
    !₂[3, 0, 5 / 2] := by
  show (!₂[(Circle.exp 0 : ℂ).re, 0,
      (Circle.exp 0 : ℂ).im + (Circle.exp 0 : ℂ).re * (Circle.exp 0 : ℂ).re - 1 / 2] +
      !₂[2, 0, 2] : ℝ³) = !₂[3, 0, 5 / 2]
  rw [Circle.exp_zero, Circle.coe_one, Complex.one_re, Complex.one_im]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- The height along `O` has exactly two local maxima on a turn, at `θ = π/6` and `θ = 5π/6` (the
hump's two humps): `FramedTangle.finalFramedKontsevichIntegral` sums `Z^fr(H)⁻¹` in twice, so the
value of the intended statement is `Z^fr(H)⁻¹`, the source's `I(O)`.
Catalogue: qt-con-zero-framed-hump-as-a-framed-knot. -/
theorem zeroFramedHump_maxCount : zeroFramedHump.maxCount (.inl ⟨0, Nat.one_pos⟩) = 2 := by
  have hh : (fun s => zeroFramedHump.curve (.inl ⟨0, Nat.one_pos⟩) s 2) =
      fun s => sin s + cos s * cos s - 1 / 2 + 2 := by
    funext s
    show (ParametrizedKnot.hump (Circle.exp s) + !₂[2, 0, 2] : ℝ³) 2 = _
    rw [PiLp.add_apply]
    show (Circle.exp s : ℂ).im + (Circle.exp s : ℂ).re * (Circle.exp s : ℂ).re - 1 / 2 + 2 = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hd1 : deriv (fun s => sin s + cos s * cos s - 1 / 2 + 2) =
      fun s => cos s - 2 * sin s * cos s := by
    funext s
    exact ((((hasDerivAt_sin s).add ((hasDerivAt_cos s).mul (hasDerivAt_cos s))).sub_const
      (1 / 2)).add_const 2).deriv.trans (by ring)
  have hd2 : deriv (fun s => cos s - 2 * sin s * cos s) =
      fun s => -sin s - 2 * (cos s * cos s - sin s * sin s) := by
    funext s
    exact ((hasDerivAt_cos s).sub (((hasDerivAt_sin s).const_mul 2).mul
      (hasDerivAt_cos s))).deriv.trans (by ring)
  have key : ∀ s, sin s = 1 / 2 →
      cos s - 2 * sin s * cos s = 0 ∧ -sin s - 2 * (cos s * cos s - sin s * sin s) < 0 :=
    fun s hs => by
      have hc := sin_sq_add_cos_sq s
      rw [hs] at hc ⊢
      constructor <;> nlinarith
  have hne : π / 6 ≠ 5 * π / 6 := by intro h; linarith [pi_pos]
  have e : ∀ {A : Set ℝ}, A = {π / 6, 5 * π / 6} → A.ncard = 2 := fun h => h ▸ ncard_pair hne
  rw [Tangle.maxCount, hh, hd1, hd2]
  refine e ?_
  ext s
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  change (s ∈ Ico 0 (2 * π) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨h0, h2π⟩, h1, h2⟩
    have hs : sin (π / 6) = sin s := by
      rw [sin_pi_div_six]
      have hc : cos s * (1 - 2 * sin s) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 hc with hc | hc
      · nlinarith [sin_sq_add_cos_sq s, sin_le_one s]
      · linarith
    obtain ⟨k, hk | hk⟩ := sin_eq_sin_iff.1 hs <;> subst hk
    · have k1 : (-1 : ℝ) < k := by nlinarith [pi_pos]
      have k2 : (k : ℝ) < 1 := by nlinarith [pi_pos]
      obtain rfl : k = 0 := by
        have k1' : (-1 : ℤ) < k := by exact_mod_cast k1
        have k2' : k < 1 := by exact_mod_cast k2
        omega
      left; rw [Int.cast_zero]; ring
    · have k1 : (-1 : ℝ) < k := by nlinarith [pi_pos]
      have k2 : (k : ℝ) < 1 := by nlinarith [pi_pos]
      obtain rfl : k = 0 := by
        have k1' : (-1 : ℤ) < k := by exact_mod_cast k1
        have k2' : k < 1 := by exact_mod_cast k2
        omega
      right; rw [Int.cast_zero]; ring
  · rintro (rfl | rfl)
    · exact ⟨⟨by positivity, by linarith [pi_pos]⟩, key _ sin_pi_div_six⟩
    · refine ⟨⟨by positivity, by linarith [pi_pos]⟩, key _ ?_⟩
      rw [show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]

/-- The skeleton `𝕎` of `O` (one circle, no arcs) is `X(0, 1) = TangleSkeleton.linesCircles 0 1`,
the skeleton of `zeroFramedHumpIntegral`; the two
`ends` are different expressions of the one equivalence `Fin 0 × Bool ≃ Fin 0 ⊕ Fin 0`, so the
equality is proved, not `rfl`, and `O` is read on `X(0, 1)` by a cast along it.
Catalogue: qt-con-zero-framed-hump-as-a-framed-knot. -/
theorem withCircles_twist_zero_one : 𝕎 = TangleSkeleton.linesCircles 0 1 := by
  show TangleSkeleton.mk 1 0 0 0 _ = TangleSkeleton.mk 1 0 0 0 _
  refine congrArg (TangleSkeleton.mk 1 0 0 0) ?_
  exact Equiv.ext fun p => p.1.elim0

/-- The curve of `O` in coordinates: `θ ↦ (cos θ + 2, 0, sin θ + cos² θ + 3/2)`. -/
theorem zeroFramedHump_curve_eq (θ : ℝ) :
    zeroFramedHump.curve (.inl ⟨0, Nat.one_pos⟩) θ =
      !₂[cos θ + 2, 0, sin θ + cos θ * cos θ - 1 / 2 + 2] := by
  show (!₂[(Circle.exp θ : ℂ).re, 0,
      (Circle.exp θ : ℂ).im + (Circle.exp θ : ℂ).re * (Circle.exp θ : ℂ).re - 1 / 2] +
      !₂[2, 0, 2] : ℝ³) = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ext i
  fin_cases i <;> simp

/-- `O` lies in the vertical plane `y = 0`. -/
theorem zeroFramedHump_curve_y (c : TangleSkeleton.Component 𝕎) (θ : ℝ) :
    zeroFramedHump.curve c θ 1 = 0 := by
  rcases c with i | j
  · obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    rw [zeroFramedHump_curve_eq]
    simp
  · exact j.elim0

/-- The heights along `O` stay in `[1/2, 11/4]`, away from the lower line `z = 0` and from the
upper line `z = 3` of its box. -/
theorem zeroFramedHump_height_mem (θ : ℝ) :
    zeroFramedHump.curve (.inl ⟨0, Nat.one_pos⟩) θ 2 ∈ Icc (1 / 2 : ℝ) (11 / 4) := by
  rw [zeroFramedHump_curve_eq]
  have h := sin_sq_add_cos_sq θ
  simp only [mem_Icc]
  constructor
  · show (1 / 2 : ℝ) ≤ sin θ + cos θ * cos θ - 1 / 2 + 2
    nlinarith [sin_le_one θ, neg_one_le_sin θ, sq_nonneg (cos θ)]
  · show sin θ + cos θ * cos θ - 1 / 2 + 2 ≤ (11 / 4 : ℝ)
    nlinarith [sq_nonneg (sin θ - 1 / 2)]

/-- The lowest height `1/2` is attained, at `θ = 3π/2`, and the greatest `11/4`, at `θ = π/6`. -/
theorem zeroFramedHump_height_extremes :
    zeroFramedHump.curve (.inl ⟨0, Nat.one_pos⟩) (3 * π / 2) 2 = 1 / 2 ∧
      zeroFramedHump.curve (.inl ⟨0, Nat.one_pos⟩) (π / 6) 2 = 11 / 4 := by
  rw [zeroFramedHump_curve_eq, zeroFramedHump_curve_eq]
  have h1 : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  have h2 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  constructor
  · show sin (3 * π / 2) + cos (3 * π / 2) * cos (3 * π / 2) - 1 / 2 + 2 = 1 / 2
    rw [h1, h2]; norm_num
  · show sin (π / 6) + cos (π / 6) * cos (π / 6) - 1 / 2 + 2 = 11 / 4
    rw [sin_pi_div_six, cos_pi_div_six]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith

/-- The height along `O` has exactly four critical points on a turn, at `θ = π/6, π/2, 5π/6`
and `3π/2`: the two local maxima and the two local minima of the hump. -/
theorem zeroFramedHump_criticalCount :
    zeroFramedHump.criticalCount (.inl ⟨0, Nat.one_pos⟩) = 4 := by
  have hh : (fun s => zeroFramedHump.curve (.inl ⟨0, Nat.one_pos⟩) s 2) =
      fun s => sin s + cos s * cos s - 1 / 2 + 2 := by
    funext s
    show (ParametrizedKnot.hump (Circle.exp s) + !₂[2, 0, 2] : ℝ³) 2 = _
    rw [PiLp.add_apply]
    show (Circle.exp s : ℂ).im + (Circle.exp s : ℂ).re * (Circle.exp s : ℂ).re - 1 / 2 + 2 = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hd1 : deriv (fun s => sin s + cos s * cos s - 1 / 2 + 2) =
      fun s => cos s - 2 * sin s * cos s := by
    funext s
    exact ((((hasDerivAt_sin s).add ((hasDerivAt_cos s).mul (hasDerivAt_cos s))).sub_const
      (1 / 2)).add_const 2).deriv.trans (by ring)
  have e : ∀ {A : Set ℝ}, A = (({π / 6, π / 2, 5 * π / 6, 3 * π / 2} : Finset ℝ) : Set ℝ) →
      A.ncard = 4 := fun h => by
    have hπ := pi_pos
    have h1 : π / 6 ∉ ({π / 2, 5 * π / 6, 3 * π / 2} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by linarith, fun h => by linarith, fun h => by linarith⟩
    have h2 : π / 2 ∉ ({5 * π / 6, 3 * π / 2} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    have h3 : 5 * π / 6 ≠ 3 * π / 2 := fun h => by linarith
    rw [h, ncard_coe_finset, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_pair h3]
  unfold Tangle.criticalCount
  rw [hh, hd1]
  refine e ?_
  ext s
  simp only [mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff]
  change (s ∈ Ico 0 (2 * π) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨h0, h2π⟩, h1⟩
    have hc : cos s * (1 - 2 * sin s) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 hc with hc | hc
    · obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 hc
      subst hk
      have k1 : (-1 : ℝ) < k := by nlinarith [pi_pos]
      have k2 : (k : ℝ) < 2 := by nlinarith [pi_pos]
      have k1' : (-1 : ℤ) < k := by exact_mod_cast k1
      have k2' : k < 2 := by exact_mod_cast k2
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · right; left; push_cast; ring
      · right; right; right; push_cast; ring
    · have hs : sin (π / 6) = sin s := by
        rw [sin_pi_div_six]; linarith
      obtain ⟨k, hk | hk⟩ := sin_eq_sin_iff.1 hs <;> subst hk
      · have k1 : (-1 : ℝ) < k := by nlinarith [pi_pos]
        have k2 : (k : ℝ) < 1 := by nlinarith [pi_pos]
        obtain rfl : k = 0 := by
          have k1' : (-1 : ℤ) < k := by exact_mod_cast k1
          have k2' : k < 1 := by exact_mod_cast k2
          omega
        left; rw [Int.cast_zero]; ring
      · have k1 : (-1 : ℝ) < k := by nlinarith [pi_pos]
        have k2 : (k : ℝ) < 1 := by nlinarith [pi_pos]
        obtain rfl : k = 0 := by
          have k1' : (-1 : ℤ) < k := by exact_mod_cast k1
          have k2' : k < 1 := by exact_mod_cast k2
          omega
        right; right; left; rw [Int.cast_zero]; ring
  · have hπ := pi_pos
    have s6 : sin (5 * π / 6) = 1 / 2 := by
      rw [show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]
    have c32 : cos (3 * π / 2) = 0 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨by positivity, by linarith⟩, by rw [sin_pi_div_six]; ring⟩
    · exact ⟨⟨by positivity, by linarith⟩, by rw [cos_pi_div_two]; ring⟩
    · exact ⟨⟨by positivity, by linarith⟩, by rw [s6]; ring⟩
    · exact ⟨⟨by positivity, by linarith⟩, by rw [c32]; ring⟩


/-- The circle of `O` at the point `z` is `(re z + 2, 0, im z + (re z)² - 1/2 + 2)`: the hump
translated by `(2, 0, 2)`, in the plane `y = 0`.
Catalogue: qt-con-zero-framed-hump-as-a-framed-knot. -/
theorem zeroFramedHump_circ_apply (z : Circle) :
    zeroFramedHump.circ ⟨0, Nat.one_pos⟩ z =
      !₂[(z : ℂ).re + 2, 0, (z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2 + 2] := by
  show (!₂[(z : ℂ).re, 0, (z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2] + !₂[2, 0, 2] :
    ℝ³) = _
  ext i
  fin_cases i <;> simp

/-- The tangent of `O` has `y`-coordinate `0` at every parameter: the curve lies in the plane
`y = 0`, to which the frame `(0, 1, 0)` is normal.
Catalogue: qt-con-zero-framed-hump-as-a-framed-knot. -/
theorem zeroFramedHump_deriv_one (t : ℝ) :
    deriv (fun t => zeroFramedHump.circ ⟨0, Nat.one_pos⟩ (Circle.exp t)) t 1 = 0 := by
  have d := (PiLp.hasFDerivAt_apply 2 _ 1).comp_hasDerivAt t
    ((zeroFramedHump.circ_contDiff ⟨0, Nat.one_pos⟩).differentiable (by simp) t).hasDerivAt
  have hc : ((fun x : ℝ³ => x 1) ∘ fun t => zeroFramedHump.circ ⟨0, Nat.one_pos⟩
      (Circle.exp t)) = fun _ => (0 : ℝ) := by
    funext s
    simp only [Function.comp_apply, zeroFramedHump_circ_apply]
    simp
  rw [hc] at d
  exact ((hasDerivAt_const t (0 : ℝ)).unique d).symm

/-- `O` is zero-framed: the band swept by the circle of `O` along its own frame, from `-1/2` to
`1/2` times the frame, is a knotted band whose self-linking number is `0`. The flat disk
`w ↦ (re w + 2, 0, im w + (re w)² - 1/2 + 2)` spans the core and misses the push-off, which lies
in the plane `y = 1/2`.
See more: cdm-vassiliev-book, §1.8.1 (`n`-framing); §2.2.3 (self-linking number); §11.4 (the
zero-framed unknot `O`).
Catalogue: qt-con-zero-framed-hump-as-a-framed-knot. -/
theorem zeroFramedHump_isSelfLinkingNumber_zero :
    ∃ b : KnottedBand, (∀ z u, b.toFun (z, u) = zeroFramedHump.circ ⟨0, Nat.one_pos⟩ z +
      (u - 1 / 2) • zeroFramedHump.circFrame ⟨0, Nat.one_pos⟩ z) ∧ b.IsSelfLinkingNumber 0 := by
  have hF : ∀ (z : Circle) (u : ℝ), zeroFramedHump.circ ⟨0, Nat.one_pos⟩ z +
      (u - 1 / 2) • zeroFramedHump.circFrame ⟨0, Nat.one_pos⟩ z =
      !₂[(z : ℂ).re + 2, u - 1 / 2, (z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2 + 2] := by
    intro z u
    rw [zeroFramedHump_circ_apply]
    show _ + (u - 1 / 2) • (!₂[0, 1, 0] : ℝ³) = _
    ext i
    fin_cases i <;> simp
  have hb : ∃ b : KnottedBand, ∀ z u, b.toFun (z, u) = zeroFramedHump.circ ⟨0, Nat.one_pos⟩ z +
      (u - 1 / 2) • zeroFramedHump.circFrame ⟨0, Nat.one_pos⟩ z := by
    refine ⟨⟨fun p => zeroFramedHump.circ ⟨0, Nat.one_pos⟩ p.1 +
        (p.2 - 1 / 2) • zeroFramedHump.circFrame ⟨0, Nat.one_pos⟩ p.1, ?_, ?_, ?_⟩,
      fun _ _ => rfl⟩
    · exact ((zeroFramedHump.circ_contDiff ⟨0, Nat.one_pos⟩).comp contDiff_fst).add
        ((contDiff_snd.sub contDiff_const).smul
          ((zeroFramedHump.circFrame_contDiff ⟨0, Nat.one_pos⟩).comp contDiff_fst))
    · rintro ⟨z, u⟩ - ⟨z', u'⟩ - h
      have h' := (hF z u).symm.trans (h.trans (hF z' u'))
      have h0 := congrArg (· 0) h'; have h1 := congrArg (· 1) h'; have h2 := congrArg (· 2) h'
      simp at h0 h1 h2
      refine Prod.ext (Circle.ext (Complex.ext h0 ?_)) h1
      rw [h0] at h2
      linarith
    · intro t u _
      have hv := zeroFramedHump_deriv_one t
      have hne := zeroFramedHump.circ_deriv_ne_zero ⟨0, Nat.one_pos⟩ t
      show LinearIndependent ℝ ![deriv (fun t => zeroFramedHump.circ ⟨0, Nat.one_pos⟩
          (Circle.exp t) + (u - 1 / 2) • (!₂[0, 1, 0] : ℝ³)) t,
        deriv (fun u => zeroFramedHump.circ ⟨0, Nat.one_pos⟩ (Circle.exp t) +
          (u - 1 / 2) • (!₂[0, 1, 0] : ℝ³)) u]
      have hdu := ((((hasDerivAt_id' u).sub_const (1 / 2 : ℝ)).smul_const
        (!₂[0, 1, 0] : ℝ³)).const_add (zeroFramedHump.circ ⟨0, Nat.one_pos⟩
          (Circle.exp t))).deriv
      rw [deriv_add_const, hdu, one_smul, LinearIndependent.pair_iff]
      intro a c hac
      have e1 := congrArg (· 1) hac
      simp [hv] at e1
      rw [e1, zero_smul, add_zero, smul_eq_zero] at hac
      exact ⟨hac.resolve_right hne, e1⟩
  obtain ⟨b, hb⟩ := hb
  refine ⟨b, hb, ?_⟩
  have hcore : ∀ z, b.core z = !₂[(z : ℂ).re + 2, 1 / 2 - 1 / 2,
      (z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2 + 2] :=
    fun z => (hb z (1 / 2)).trans (hF z (1 / 2))
  have hpush : ∀ z, b.pushoff z = !₂[(z : ℂ).re + 2, 1 - 1 / 2,
      (z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2 + 2] :=
    fun z => (hb z 1).trans (hF z 1)
  let A : ℂ →L[ℝ] ℝ³ := Complex.reCLM.smulRight (!₂[1, 0, 0] : ℝ³) +
    Complex.imCLM.smulRight (!₂[0, 0, 1] : ℝ³)
  have hA : ∀ w : ℂ, A w + (w.re * w.re) • (!₂[0, 0, 1] : ℝ³) + !₂[2, 0, 3 / 2] =
      !₂[w.re + 2, 0, w.im + w.re * w.re - 1 / 2 + 2] := by
    intro w
    ext i
    fin_cases i <;> simp [A]
    ring
  have hfd : ∀ w : ℂ, HasFDerivAt (fun w : ℂ => A w + (w.re * w.re) • (!₂[0, 0, 1] : ℝ³) +
      !₂[2, 0, 3 / 2]) (A + (w.re • Complex.reCLM + w.re • Complex.reCLM).smulRight
        (!₂[0, 0, 1] : ℝ³)) w := fun w =>
    (A.hasFDerivAt.add ((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).smul_const
      _)).add_const _
  let D : b.core.SpanningDisk :=
    { toFun := fun w => A w + (w.re * w.re) • (!₂[0, 0, 1] : ℝ³) + !₂[2, 0, 3 / 2]
      contDiff' := (A.contDiff.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).smul
        contDiff_const)).add contDiff_const
      injective_fderiv' := fun w _ p q hpq => by
        rw [(hfd w).fderiv] at hpq
        have h0 := congrArg (· 0) hpq; have h2 := congrArg (· 2) hpq
        simp [A] at h0 h2
        exact Complex.ext h0 (by rw [h0] at h2; linarith)
      boundary' := fun z => by
        rw [hA, hcore]
        norm_num }
  have hempty : D.intersections b.pushoff = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨-, z, hz⟩
    have h1 := congrArg (· 1) ((hpush z).symm.trans (hz.trans (hA w)))
    norm_num at h1
  refine ⟨Set.disjoint_left.2 ?_, D, ⟨by rw [hempty]; exact finite_empty, by rw [hempty]; simp⟩,
    by rw [ParametrizedKnot.SpanningDisk.intersectionNumber, hempty, finsum_mem_empty]⟩
  rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
  have h1 := congrArg (· 1) ((hpush z').symm.trans (hz'.trans (hcore z)))
  norm_num at h1

/-- `O` is an unknot: its circle, as a parametrized knot, is isotopic to the plane circle
`(cos t, sin t, 0)`, through the knots `z ↦ (re z + 2c, s im z, c (im z + (re z)² - 1/2) + 2c)`,
`(s, c) = (sin (πu/2), cos (πu/2))`, each an embedding since `s² + c² = 1`.
See more: cdm-vassiliev-book, 1.2.4 (unknot); §11.4 (the zero-framed unknot `O`).
Catalogue: qt-con-zero-framed-hump-as-a-framed-knot. -/
theorem zeroFramedHump_isUnknot :
    ∃ K : ParametrizedKnot, (∀ z, K z = zeroFramedHump.circ ⟨0, Nat.one_pos⟩ z) ∧
      K.IsUnknot := by
  have fam : ∀ s c : ℝ, s ^ 2 + c ^ 2 = 1 → ∃ K : ParametrizedKnot, ∀ z : Circle,
      K z = !₂[(z : ℂ).re + 2 * c, s * (z : ℂ).im,
        c * ((z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2) + 2 * c] := by
    intro s c hsc
    refine ⟨⟨fun z => !₂[(z : ℂ).re + 2 * c, s * (z : ℂ).im,
        c * ((z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2) + 2 * c], fun z w h => ?_, ?_,
      fun t => ?_⟩, fun _ => rfl⟩
    · have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h; have h2 := congrArg (· 2) h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
      have hre : (z : ℂ).re = (w : ℂ).re := by linarith
      rw [hre] at h2
      have hs : s * ((z : ℂ).im - (w : ℂ).im) = 0 := by linear_combination h1
      have hc : c * ((z : ℂ).im - (w : ℂ).im) = 0 := by linear_combination h2
      have him : (z : ℂ).im = (w : ℂ).im := by
        have : (z : ℂ).im - (w : ℂ).im = 0 := by
          linear_combination s * hs + c * hc - ((z : ℂ).im - (w : ℂ).im) * hsc
        linarith
      exact Circle.ext (Complex.ext hre him)
    · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      exact contDiff_euclidean.2 fun i => by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
    · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hd : HasDerivAt (fun t => ![cos t + 2 * c, s * sin t,
          c * (sin t + cos t * cos t - 1 / 2) + 2 * c])
          ![-sin t, s * cos t, c * (cos t + (-sin t * cos t + cos t * -sin t))] t :=
        hasDerivAt_pi.2 fun i => by
          fin_cases i
          exacts [(hasDerivAt_cos t).add_const _, (hasDerivAt_sin t).const_mul s,
            ((((hasDerivAt_sin t).add ((hasDerivAt_cos t).mul (hasDerivAt_cos t))).sub_const
              _).const_mul c).add_const _]
      have hd' : HasDerivAt (fun t => !₂[cos t + 2 * c, s * sin t,
          c * (sin t + cos t * cos t - 1 / 2) + 2 * c])
          !₂[-sin t, s * cos t, c * (cos t + (-sin t * cos t + cos t * -sin t))] t :=
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
      rw [hd'.deriv]
      intro h
      have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h; have h2 := congrArg (· 2) h
      simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, neg_eq_zero] at h0 h1 h2
      rw [h0] at h2
      have hc2 : cos t ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq t]
      nlinarith [sq_nonneg (s * cos t), sq_nonneg (c * cos t)]
  choose K hK using fun u : ℝ => fam (sin (π * u / 2)) (cos (π * u / 2)) (sin_sq_add_cos_sq _)
  refine ⟨K 0, fun z => ?_, ⟨univ, K, ⟨ordConnected_univ, ?_⟩, 0, mem_univ _, rfl⟩, 1,
    mem_univ _, ?_⟩
  · rw [hK, zeroFramedHump_circ_apply]
    simp
  · apply ContDiff.contDiffOn
    have e : (fun p : ℝ × ℝ => K p.1 (Circle.exp p.2)) = fun p : ℝ × ℝ =>
        !₂[cos p.2 + 2 * cos (π * p.1 / 2), sin (π * p.1 / 2) * sin p.2,
          cos (π * p.1 / 2) * (sin p.2 + cos p.2 * cos p.2 - 1 / 2) +
            2 * cos (π * p.1 / 2)] := by
      funext p
      rw [hK, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [e]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  · refine DFunLike.ext _ _ fun z => ?_
    rw [hK]
    show _ = (!₂[(z : ℂ).re, (z : ℂ).im, 0] : ℝ³)
    ext i
    fin_cases i <;> simp

/-- The framing number of `O` is `0`, by Gauss: the Gauss linking integral over one turn of the
curve of `O` with its push-off by any `ε > 0` along the frame vanishes (the integral is `4π`
times the linking number of the two curves, written in the coordinates `(x, y, z)`). Along a
frame that makes one full turn about the hump the small push-offs give `-4π`
(`Kontsevich.exists_gaussLinking_hump_fullTurn`).
Catalogue: qt-con-zero-framed-hump-as-a-framed-knot. -/
theorem zeroFramedHump_gaussLinking_pushOff (ε : ℝ) (hε : 0 < ε) :
    GaussLinking.gaussLinking (2 * π)
      (fun θ => Kontsevich.coords3 (zeroFramedHump.curve (.inl ⟨0, Nat.one_pos⟩) θ))
      (fun θ => Kontsevich.coords3 (zeroFramedHump.curve (.inl ⟨0, Nat.one_pos⟩) θ +
        ε • zeroFramedHump.frame (.inl ⟨0, Nat.one_pos⟩) θ)) = 0 := by
  have e : zeroFramedHump.curve (.inl ⟨0, Nat.one_pos⟩) =
      fun θ => Kontsevich.humpCurve θ + !₂[2, 0, 2] := by
    funext θ
    rw [zeroFramedHump_curve_eq]
    ext i
    fin_cases i <;> simp [Kontsevich.humpCurve, Kontsevich.humpHeight]
    ring
  rw [e]
  exact Kontsevich.gaussLinking_pushOff_of_planar
    (contDiff_infty.1 (Kontsevich.contDiff_humpCurve.add contDiff_const) 2)
    (fun θ => by simp only [Kontsevich.periodic_humpCurve θ]) (y₀ := 0)
    (fun θ => by simp [Kontsevich.humpCurve]) hε

end FramedTangle

end
