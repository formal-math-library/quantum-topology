import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsReading
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.OuterArc

/-!
# The square and the free ends of the net of the shell

The square of the net in the shell, read in space, is an embedded square in the slice, and the
free ends of its arcs are those of the round pants, left in the same directions.

## Main definitions

* `Canon.PantsShell.netPlace`: the places of the arcs on the square.

## Main results

* `Canon.PantsShell.netArc_free`, `Canon.PantsShell.netSquare_mem_slice`
-/

noncomputable section

open Set Function Complex
open scoped ContDiff ComplexConjugate

namespace Canon.PantsShell

open RoundPants (slice slot slots slotPort sphereCentre core speed coreX coreZ speedX speedZ)

/-- The places of the six arcs on the square. -/
def netPlace : Fin 6 → ℝ × ℝ := ![0, 0, 0, (1 / 2, 0), (2 / 3, 1), (1 / 3, 1)]

theorem netPlace_four : netPlace 4 = (2 / 3, 1) := rfl

theorem netPlace_five : netPlace 5 = (1 / 3, 1) := rfl

/-- The speeds in lane and height are read off a velocity in the shell. -/
theorem eq_zero_of_add_mul_dir {a b u : ℝ}
    (h : (a : ℂ) + b * (2 * I / (1 + (u : ℂ) ^ 2)) = 0) : a = 0 ∧ b = 0 := by
  have hu : (0 : ℝ) < 1 + u ^ 2 := by positivity
  rw [show (2 * I / (1 + (u : ℂ) ^ 2) : ℂ) = (2 / (1 + u ^ 2) : ℝ) * I by push_cast; ring,
    ← mul_assoc, ← ofReal_mul] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, zero_re] at hr
  rw [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, zero_im] at hi
  exact ⟨hr, (mul_eq_zero.1 hi).resolve_right (div_ne_zero two_ne_zero hu.ne')⟩

/-! ### The square -/

theorem contDiff_boundedId : ContDiff ℝ ∞ boundedId :=
  (contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)))).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem boundedId_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : boundedId x = x := by
  simp [boundedId, Real.smoothTransition.zero_of_nonpos (show x - 1 ≤ 0 by linarith [hx.2]),
    Real.smoothTransition.zero_of_nonpos (show -x ≤ 0 by linarith [hx.1])]

theorem boundedId_mem (x : ℝ) : boundedId x ∈ Icc (-1 : ℝ) 2 := by
  have a0 := Real.smoothTransition.nonneg (x - 1)
  have a1 := Real.smoothTransition.le_one (x - 1)
  have b0 := Real.smoothTransition.nonneg (-x)
  have b1 := Real.smoothTransition.le_one (-x)
  rcases le_or_gt x (-1) with h | h
  · simp [boundedId, Real.smoothTransition.one_of_one_le (show 1 ≤ -x by linarith)]
  rcases le_or_gt 2 x with h' | h'
  · simp [boundedId, Real.smoothTransition.one_of_one_le (show 1 ≤ x - 1 by linarith)]
  have k : (1 - Real.smoothTransition (x - 1)) * (1 - Real.smoothTransition (-x)) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by linarith) (by linarith), mul_le_one₀ (by linarith) (by linarith) (by linarith)⟩
  rw [boundedId, mul_assoc]
  constructor <;> nlinarith [k.1, k.2]

theorem hasDerivAt_boundedId {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt boundedId 1 x := by
  have hS : ∀ {y}, y ≤ 0 → HasDerivAt Real.smoothTransition 0 y := fun {y} hy ↦ by
    rw [← deriv_smoothTransition_eq_zero (.inl hy)]
    exact (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero y).hasDerivAt
  have h1 := (hS (show x - 1 ≤ 0 by linarith [hx.2])).comp x ((hasDerivAt_id' x).sub_const 1)
  have h2 := (hS (show -x ≤ 0 by linarith [hx.1])).comp x (hasDerivAt_neg x)
  refine (((hasDerivAt_id' x).mul (h1.const_sub 1)).mul (h2.const_sub 1)).congr_deriv ?_
  simp [Real.smoothTransition.zero_of_nonpos (show x - 1 ≤ 0 by linarith [hx.2]),
    Real.smoothTransition.zero_of_nonpos (show -x ≤ 0 by linarith [hx.1])]

/-- The lane and the height of a point of the square. -/
theorem shellSquare_of_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    shellSquare p = planePos (19 / 10 - 3 / 10 * p.1) (-3 / 10 + 1 / 5 * p.2) := by
  rw [shellSquare, boundedId_of_mem ⟨hp.1.1, hp.2.1⟩, boundedId_of_mem ⟨hp.1.2, hp.2.2⟩]

theorem contDiff_shellSquare : ContDiff ℝ ∞ shellSquare :=
  contDiff_planePos (contDiff_const.sub (contDiff_const.mul (contDiff_boundedId.comp contDiff_fst)))
    (contDiff_const.add (contDiff_const.mul (contDiff_boundedId.comp contDiff_snd)))

theorem im_shellSquare_pos (p : ℝ × ℝ) : 0 < (shellSquare p).im :=
  im_planePos_pos (by linarith [(boundedId_mem p.1).2]) _

theorem contDiff_netSquare : ContDiff ℝ ∞ netSquare :=
  contDiff_ofShellSlice_comp contDiff_shellSquare im_shellSquare_pos

/-- The whole extended square is in the slice. -/
theorem netSquare_mem_slice (p : ℝ × ℝ) : netSquare p ∈ slice := by
  obtain ⟨a, b⟩ := boundedId_mem p.1
  obtain ⟨c, d⟩ := boundedId_mem p.2
  have := sphereHeight_mem.1
  exact mem_slice_of_lane ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

theorem fderiv_netSquare {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (v : ℝ × ℝ) :
    fderiv ℝ netSquare p v = 2 * √3 / (shellSquare p + 1) ^ 2 *
      (((1 / 5 * v.2 : ℝ) + (-(3 / 10 * v.1) : ℝ) *
        (2 * I / (1 + (19 / 10 - 3 / 10 * p.1 : ℝ) ^ 2))) * shellSquare p) := by
  have hline : ∀ c d : ℝ, HasDerivAt (fun s : ℝ ↦ c + s • d) d 0 := fun c d ↦
    (((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add c).congr_deriv (one_mul d)
  have hb : ∀ c d : ℝ, c ∈ Icc (0 : ℝ) 1 → HasDerivAt (fun s : ℝ ↦ boundedId (c + s • d)) d 0 :=
    fun c d hc ↦ by
      have := (show HasDerivAt boundedId 1 (c + (0 : ℝ) • d) by simpa using hasDerivAt_boundedId hc)
      exact (this.comp (0 : ℝ) (hline c d)).congr_deriv (one_mul d)
  have h1 : HasDerivAt (fun s : ℝ ↦ 19 / 10 - 3 / 10 * boundedId (p + s • v).1)
      (-(3 / 10 * v.1)) 0 :=
    ((hb p.1 v.1 ⟨hp.1.1, hp.2.1⟩).const_mul (3 / 10)).const_sub (19 / 10)
  have h2 : HasDerivAt (fun s : ℝ ↦ -3 / 10 + 1 / 5 * boundedId (p + s • v).2) (1 / 5 * v.2) 0 :=
    ((hb p.2 v.2 ⟨hp.1.2, hp.2.2⟩).const_mul (1 / 5)).const_add (-3 / 10)
  have h3 : HasDerivAt (fun s : ℝ ↦ netSquare (p + s • v)) _ 0 :=
    hasDerivAt_ofShellSlice_comp (hasDerivAt_planePos h1 h2) (im_shellSquare_pos _)
  refine (((contDiff_netSquare.differentiable (by simp) p).hasFDerivAt.hasLineDerivAt v).unique
    h3).trans ?_
  simp [shellSquare, boundedId_of_mem ⟨hp.1.1, hp.2.1⟩]

theorem injective_fderiv_netSquare {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    Injective (fderiv ℝ netSquare p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hne : shellSquare p + 1 ≠ 0 := fun e ↦
    (im_shellSquare_pos p).ne' (by simpa using congrArg Complex.im e)
  rw [fderiv_netSquare hp] at hv
  have hc : (2 * √3 / (shellSquare p + 1) ^ 2 : ℂ) ≠ 0 := by
    simp [hne]
  have h := (mul_eq_zero.1 ((mul_eq_zero.1 hv).resolve_left hc)).resolve_right
    (planePos_ne_zero _ _)
  obtain ⟨h₁, h₂⟩ := eq_zero_of_add_mul_dir h
  exact Prod.ext (by simpa using h₂) (by simpa using h₁)

theorem injOn_netSquare : InjOn netSquare (Icc 0 1) := fun p hp q hq h ↦ by
  have e := injOn_ofShellSlice (im_shellSquare_pos p) (im_shellSquare_pos q) h
  rw [shellSquare_of_mem hp, shellSquare_of_mem hq] at e
  obtain ⟨e1, e2⟩ := (planePos_inj (by linarith [hp.2.1, show (1 : ℝ × ℝ).1 = 1 from rfl])
    (by linarith [hq.2.1, show (1 : ℝ × ℝ).1 = 1 from rfl])).1 e
  exact Prod.ext (by linarith) (by linarith)

/-! ### The arcs -/

theorem bend_mem (t : ℝ) : bend t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem middleLane_mem : middleLane ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := sqrt_three_mem
  unfold middleLane
  constructor <;> linarith

theorem leftLane_ge (t : ℝ) : 29 / 20 ≤ leftLane t := by
  have := Real.smoothTransition.le_one (3 * t)
  have := Real.smoothTransition.nonneg (4 * t - 8 / 3)
  have : 0 ≤ legLane - 29 / 20 := by unfold legLane; linarith [sqrt_three_mem.1]
  unfold leftLane
  nlinarith

theorem leftLane_le (t : ℝ) : leftLane t ≤ legLane ∧ (t ≤ 2 / 3 → leftLane t ≤ 17 / 10) := by
  have := sqrt_three_mem.1
  have h0 := Real.smoothTransition.nonneg (3 * t)
  have h1 := Real.smoothTransition.le_one (4 * t - 8 / 3)
  have key : t ≤ 2 / 3 → leftLane t ≤ 17 / 10 := fun ht ↦ by
    rw [leftLane, Real.smoothTransition.zero_of_nonpos (show 4 * t - 8 / 3 ≤ 0 by linarith)]
    linarith
  refine ⟨?_, key⟩
  rcases le_or_gt t (2 / 3) with ht | ht
  · have := key ht
    unfold legLane
    linarith
  · rw [leftLane, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t by linarith)]
    unfold legLane
    nlinarith

theorem rightLane_mem (t : ℝ) :
    9 / 5 + (legLane - 9 / 5) * bend t ∈ Icc legLane (9 / 5 : ℝ) := by
  obtain ⟨a, b⟩ := bend_mem t
  have := sqrt_three_mem.2
  unfold legLane
  constructor <;> nlinarith

theorem legLane_mem : legLane ∈ Ioo (0 : ℝ) (23 / 10) := by
  obtain ⟨h₁, h₂⟩ := sqrt_three_mem
  unfold legLane
  constructor <;> linarith

theorem shellArc_zero_apply (t : ℝ) :
    shellArc 0 t = (conj (rightOuter (1 - t)))⁻¹ := rfl

theorem shellArc_zero_eq (t : ℝ) :
    shellArc 0 t = rightOuter (1 - t) / (normSq (rightOuter (1 - t)) : ℂ) := by
  have hne : rightOuter (1 - t) ≠ 0 := fun e ↦ (im_rightOuter_pos _).ne' (by rw [e]; rfl)
  rw [shellArc_zero_apply, normSq_eq_conj_mul_self]
  field_simp

theorem im_shellArc_pos {i : Fin 6} (hi : i ≠ 3) (t : ℝ) : 0 < (shellArc i t).im := by
  have := legLane_mem.1
  obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i
  · rw [shellArc_zero_eq, div_ofReal_im]
    exact div_pos (im_rightOuter_pos _) (normSq_pos.2 fun e ↦ (im_rightOuter_pos _).ne' (by
      rw [e]; rfl))
  · exact im_planePos_pos middleLane_mem.1 _
  · exact im_rightOuter_pos t
  · exact absurd rfl hi
  · exact im_planePos_pos (by linarith [leftLane_ge t]) _
  · exact im_planePos_pos (by linarith [(rightLane_mem t).1]) _

theorem contDiff_shellArc (i : Fin 6) : ContDiff ℝ ∞ (shellArc i) := by
  have hb := contDiff_bend_shell
  obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i
  · have h : ContDiff ℝ ∞ fun t ↦ conj (rightOuter (1 - t)) :=
      conjCLE.contDiff.comp (contDiff_rightOuter.comp (contDiff_const.sub contDiff_id))
    exact h.inv fun t e ↦ (im_rightOuter_pos (1 - t)).ne' (by
      simpa using congrArg Complex.im e)
  · exact contDiff_planePos contDiff_const (by fun_prop)
  · exact contDiff_rightOuter
  · exact contDiff_const
  · refine contDiff_planePos ?_ (by show ContDiff ℝ ∞ leftHeight; unfold leftHeight; fun_prop)
    exact (contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (by fun_prop)))).add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))
  · exact contDiff_planePos (contDiff_const.add (contDiff_const.mul hb)) (by fun_prop)

theorem contDiff_netArc {i : Fin 6} (hi : i ≠ 3) : ContDiff ℝ ∞ (netArc i) :=
  contDiff_ofShellSlice_comp (contDiff_shellArc i) (im_shellArc_pos hi)

theorem hasDerivAt_netArc {i : Fin 6} (hi : i ≠ 3) {t : ℝ} {d : ℂ}
    (hd : HasDerivAt (shellArc i) d t) :
    HasDerivAt (netArc i) (2 * √3 / (shellArc i t + 1) ^ 2 * d) t :=
  hasDerivAt_ofShellSlice_comp hd (im_shellArc_pos hi t)

/-- The left outer arc is the mirror image of the right one. -/
theorem netArc_zero_eq (t : ℝ) : netArc 0 t = -conj (netArc 2 (1 - t)) := by
  show ofShellSlice (shellArc 0 t) = -conj (ofShellSlice (rightOuter (1 - t)))
  have hne : conj (rightOuter (1 - t)) ≠ 0 := fun e ↦
    (im_rightOuter_pos (1 - t)).ne' (by simpa using congrArg Complex.im e)
  have h1 : conj (rightOuter (1 - t)) + 1 ≠ 0 := fun e ↦
    (im_rightOuter_pos (1 - t)).ne' (by simpa using congrArg Complex.im e)
  rw [shellArc_zero_apply, ofShellSlice, ofShellSlice, map_div₀, map_mul, map_sub, map_add,
    map_one, conj_ofReal]
  generalize conj (rightOuter (1 - t)) = c at hne h1 ⊢
  rw [show c⁻¹ - 1 = (1 - c) / c by field_simp, show c⁻¹ + 1 = (c + 1) / c by field_simp; ring]
  field_simp
  ring

theorem deriv_netArc_zero (t : ℝ) : deriv (netArc 0) t = conj (deriv (netArc 2) (1 - t)) := by
  have h := ((contDiff_netArc (i := 2) (by decide)).differentiable (by simp) (1 - t)).hasDerivAt
  have h' := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
    (h.scomp t ((hasDerivAt_id' t).const_sub 1))
  have h'' : HasDerivAt (fun s ↦ -conj (netArc 2 (1 - s))) _ t := h'.neg
  rw [show netArc 0 = fun s ↦ -conj (netArc 2 (1 - s)) from funext netArc_zero_eq, h''.deriv]
  simp

theorem hasDerivAt_lane_one (t : ℝ) :
    HasDerivAt (shellArc 1) (((2 * sphereHeight : ℝ) : ℂ) * shellArc 1 t) t := by
  refine (hasDerivAt_planePos (hasDerivAt_const t middleLane)
    (((hasDerivAt_id' t).const_mul (2 * sphereHeight)).const_add (-sphereHeight))).congr_deriv ?_
  simp [shellArc]

theorem hasDerivAt_leftHeight (t : ℝ) :
    HasDerivAt leftHeight (1 - 2 * (9 / 10 + sphereHeight) * t) t :=
  (((hasDerivAt_id' t).const_add (-1 / 10)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (9 / 10 + sphereHeight))).congr_deriv (by norm_num; ring)

theorem hasDerivAt_leftLane (t : ℝ) :
    HasDerivAt leftLane (-(1 / 4 * (deriv Real.smoothTransition (3 * t) * 3)) +
      (legLane - 29 / 20) * (deriv Real.smoothTransition (4 * t - 8 / 3) * 4)) t := by
  have hS : ∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y := fun y ↦
    (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero y).hasDerivAt
  exact ((((hS _).comp t ((hasDerivAt_id' t).const_mul 3)).const_mul (1 / 4)).const_sub
    (17 / 10)).add (((hS _).comp t (((hasDerivAt_id' t).const_mul 4).sub_const (8 / 3))).const_mul
      (legLane - 29 / 20)) |>.congr_deriv (by ring)

/-- At its two ends the leg to the left sphere follows its lane. -/
theorem hasDerivAt_lane_four {t : ℝ} (ht : t = 0 ∨ t = 1) :
    HasDerivAt (shellArc 4)
      (((1 - 2 * (9 / 10 + sphereHeight) * t : ℝ) : ℂ) * shellArc 4 t) t := by
  refine (hasDerivAt_planePos (hasDerivAt_leftLane t) (hasDerivAt_leftHeight t)).congr_deriv ?_
  have h0 : deriv Real.smoothTransition (3 * t) = 0 :=
    deriv_smoothTransition_eq_zero (ht.imp (fun h ↦ by simp [h]) fun h ↦ by norm_num [h])
  have h1 : deriv Real.smoothTransition (4 * t - 8 / 3) = 0 :=
    deriv_smoothTransition_eq_zero (ht.imp (fun h ↦ by norm_num [h]) fun h ↦ by norm_num [h])
  simp [shellArc, h0, h1]

/-- At its two ends the leg to the right sphere follows its lane. -/
theorem hasDerivAt_lane_five {t : ℝ} (ht : t = 0 ∨ t = 1) :
    HasDerivAt (shellArc 5) (((sphereHeight + 1 / 10 : ℝ) : ℂ) * shellArc 5 t) t := by
  have hb := hasDerivAt_bend_of_flat (t := t)
    (ht.imp (fun h ↦ by norm_num [h]) fun h ↦ by norm_num [h])
  refine (hasDerivAt_planePos ((hb.const_mul (legLane - 9 / 5)).const_add (9 / 5))
    (((hasDerivAt_id' t).const_mul (sphereHeight + 1 / 10)).const_add (-1 / 10))).congr_deriv ?_
  simp [shellArc]

theorem hasDerivAt_height_five (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (shellArc 5) (((sphereHeight + 1 / 10 : ℝ) +
      (d : ℂ) * (2 * I / (1 + (9 / 5 + (legLane - 9 / 5) * bend t : ℝ) ^ 2))) * shellArc 5 t) t :=
  ⟨(legLane - 9 / 5) * deriv bend t, (hasDerivAt_planePos
    (((contDiff_bend_shell.differentiable (by simp) t).hasDerivAt.const_mul
      (legLane - 9 / 5)).const_add (9 / 5))
    (((hasDerivAt_id' t).const_mul (sphereHeight + 1 / 10)).const_add (-1 / 10))).congr_deriv
      (by simp [shellArc])⟩

/-- An arc along its lane, that is along a ray, goes along a radius in space. -/
theorem deriv_netArc_of_ray {i : Fin 6} (hi : i ≠ 3) {t s : ℝ} {q : ℂ} (hq : netArc i t = q)
    (hd : HasDerivAt (shellArc i) ((s : ℂ) * shellArc i t) t) :
    deriv (netArc i) t = (s / (2 * √3) : ℝ) * (3 - q ^ 2) := by
  have hne : shellArc i t + 1 ≠ 0 := fun e ↦
    (im_shellArc_pos hi t).ne' (by simpa using congrArg Complex.im e)
  have h3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt_three_sq
  have hs : (√3 : ℂ) ≠ 0 := by simp
  rw [(hasDerivAt_netArc hi hd).deriv, ← hq]
  show _ = _ * (3 - (√3 * (shellArc i t - 1) / (shellArc i t + 1)) ^ 2)
  push_cast
  field_simp
  linear_combination (s : ℂ) * ((shellArc i t + 1) ^ 2) * h3

/-! ### The free ends -/

theorem netArc_eq {i : Fin 6} (hi : i ≠ 3) {t : ℝ} {q : ℂ}
    (h : √3 * (shellArc i t - 1) = q * (shellArc i t + 1)) : netArc i t = q := by
  have hne : shellArc i t + 1 ≠ 0 := fun e ↦
    (im_shellArc_pos hi t).ne' (by simpa using congrArg Complex.im e)
  exact (div_eq_iff hne).2 h

private theorem middle_end {w e : ℝ} (h : Real.exp w = e) :
    planePos middleLane w = (e / 2 : ℝ) * (1 + √3 * I) := by
  have h3 := sqrt_three_sq
  apply Complex.ext
  · rw [planePos_re, h]; simp [middleLane, div_pow, h3]; ring
  · rw [planePos_im, h]; simp [middleLane, div_pow, h3]; ring

private theorem leg_end {w e : ℝ} (h : Real.exp w = e) :
    planePos legLane w = (e / 2 : ℝ) * (-1 + √3 * I) := by
  have h3 := sqrt_three_sq
  apply Complex.ext
  · rw [planePos_re, h]; simp [legLane, h3]; ring
  · rw [planePos_im, h]; simp [legLane, h3]; ring

theorem leftLane_zero : leftLane 0 = 17 / 10 := by
  simp [leftLane, Real.smoothTransition.zero_of_nonpos (show -(8 / 3 : ℝ) ≤ 0 by norm_num)]

theorem shellArc_four_one : shellArc 4 1 = planePos legLane (-sphereHeight) := by
  show planePos (leftLane 1) (leftHeight 1) = _
  congr 1
  · rw [leftLane, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 * 1 by norm_num),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * 1 - 8 / 3 by norm_num)]
    ring
  · simp [leftHeight]; ring

theorem shellArc_five_one : shellArc 5 1 = planePos legLane sphereHeight := by
  show planePos (9 / 5 + (legLane - 9 / 5) * bend 1) (-1 / 10 + (sphereHeight + 1 / 10) * 1) = _
  congr 1
  · rw [bend_of_ge (by norm_num)]; ring
  · ring

/-- The ends of the middle arc and the legs, with their directions. -/
theorem netArc_lane_end :
    (netArc 1 0 = ⟨-6 / 5, 3 / 5⟩ ∧ netArc 1 1 = ⟨6 / 5, 3 / 5⟩) ∧
      netArc 4 1 = ⟨-2, 1⟩ ∧ netArc 5 1 = ⟨2, 1⟩ := by
  have h3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt_three_sq
  have hI := I_sq
  refine ⟨⟨netArc_eq (by decide) ?_, netArc_eq (by decide) ?_⟩,
    netArc_eq (by decide) ?_, netArc_eq (by decide) ?_⟩
  · show √3 * (planePos middleLane (-sphereHeight + 2 * sphereHeight * 0) - 1) =
      _ * (planePos middleLane (-sphereHeight + 2 * sphereHeight * 0) + 1)
    rw [mul_zero, add_zero, middle_end exp_neg_sphereHeight, mk_eq_add_mul_I]
    have hs := sqrt_three_sq
    apply Complex.ext <;> simp <;> grind
  · show √3 * (planePos middleLane (-sphereHeight + 2 * sphereHeight * 1) - 1) =
      _ * (planePos middleLane (-sphereHeight + 2 * sphereHeight * 1) + 1)
    rw [show -sphereHeight + 2 * sphereHeight * 1 = sphereHeight by ring,
      middle_end exp_sphereHeight, mk_eq_add_mul_I]
    have hs := sqrt_three_sq
    apply Complex.ext <;> simp <;> grind
  · rw [shellArc_four_one, leg_end exp_neg_sphereHeight, mk_eq_add_mul_I]
    have hs := sqrt_three_sq
    apply Complex.ext <;> simp <;> grind
  · rw [shellArc_five_one, leg_end exp_sphereHeight, mk_eq_add_mul_I]
    have hs := sqrt_three_sq
    apply Complex.ext <;> simp <;> grind

/-- The ends of the right outer arc. -/
theorem netArc_outer_end :
    netArc 2 0 = ⟨14 / 5, 3 / 5⟩ ∧ netArc 2 1 = ⟨16 / 5, 12 / 5⟩ := by
  have hs := sqrt_three_sq
  refine ⟨netArc_eq (by decide) ?_, netArc_eq (by decide) ?_⟩
  · show √3 * (rightOuter 0 - 1) = _ * (rightOuter 0 + 1)
    rw [rightOuter_zero, outerHeight_zero, mk_eq_add_mul_I]
    apply Complex.ext <;> simp <;> grind
  · show √3 * (rightOuter 1 - 1) = _ * (rightOuter 1 + 1)
    have hd : (95 - 32 * √3 : ℝ) ≠ 0 := by linarith [sqrt_three_mem.2]
    have key : √3 * ((-65 + 24 * √3 * I) - ((95 - 32 * √3 : ℝ) : ℂ)) =
        (⟨16 / 5, 12 / 5⟩ : ℂ) * ((-65 + 24 * √3 * I) + ((95 - 32 * √3 : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp <;> linarith [sqrt_three_sq]
    rw [rightOuter_one]
    have hd' : ((95 - 32 * √3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hd
    field_simp
    linear_combination key

/-- The outer arc leaves the right sphere and meets the large one along the radii. -/
theorem deriv_netArc_outer :
    (∃ a : ℝ, 0 < a ∧ deriv (netArc 2) 0 = a • (⟨2 / 5, 3 / 10⟩ : ℂ)) ∧
      ∃ a : ℝ, 0 < a ∧ deriv (netArc 2) 1 = a • (⟨2 / 5, 3 / 10⟩ : ℂ) := by
  have hd : (0 : ℝ) < 95 - 32 * √3 := by linarith [sqrt_three_mem.2]
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, h⟩ := hasDerivAt_rightOuter_zero
    refine ⟨-(s / (2 * √3) * (56 / 5)), neg_pos.2 (mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos hs (by positivity)) (by norm_num)), ?_⟩
    rw [deriv_netArc_of_ray (by decide) netArc_outer_end.1 h]
    apply Complex.ext <;> simp [pow_two] <;> ring
  · obtain ⟨h', hneg, h⟩ := hasDerivAt_rightOuter_one
    refine ⟨-(h' * (95 - 32 * √3) ^ 2) / (195 * √3),
      div_pos (neg_pos.2 (mul_neg_of_neg_of_pos hneg (by positivity))) (by positivity), ?_⟩
    rw [(hasDerivAt_netArc (i := 2) (by decide) h).deriv]
    show 2 * √3 / (rightOuter 1 + 1) ^ 2 * _ = _
    have hd' : ((95 - 32 * √3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
    have hne : (30 - 32 * √3 + 24 * √3 * I : ℂ) ≠ 0 := fun e ↦ by
      simpa using congrArg Complex.im e
    have hsum : rightOuter 1 + 1 =
        (30 - 32 * √3 + 24 * √3 * I) / ((95 - 32 * √3 : ℝ) : ℂ) := by
      rw [rightOuter_one, div_add_one hd']
      push_cast
      ring
    have hs3 : (√3 : ℂ) ≠ 0 := by simp
    -- The exact direction of the circle at its end on the large sphere.
    have hcircle : (40 * √3 - 76) / 39 + I =
        -((4 + 3 * I) * (30 - 32 * √3 + 24 * √3 * I) ^ 2) / (3900 * (√3 : ℂ) ^ 2) := by
      have hs := sqrt_three_sq
      rw [eq_div_iff (by simp)]
      apply Complex.ext <;> simp [pow_two] <;> grind
    rw [hsum, hcircle, Complex.real_smul, mk_eq_add_mul_I]
    generalize (30 - 32 * √3 + 24 * √3 * I : ℂ) = N at hne ⊢
    generalize (95 - 32 * √3 : ℝ) = D at hd' ⊢
    push_cast
    field_simp
    ring

/-- The free ends are those of the round pants, left in the same directions. -/
theorem netArc_free (δ : ℝ) {i : Fin 6} (hi : i ≠ 3) {b : Fin 2} (h : slotPort i ≠ some b) :
    netArc i (b : ℕ) = sliceCoord (core δ i (b : ℕ)) ∧ ∃ a : ℝ, 0 < a ∧
      deriv (netArc i) (b : ℕ) = a • sliceCoord (speed δ i (b : ℕ)) := by
  obtain ⟨⟨m₀, m₁⟩, l₁, r₁⟩ := netArc_lane_end
  obtain ⟨o₀, o₁⟩ := netArc_outer_end
  obtain ⟨⟨a₀, ha₀, d₀⟩, a₁, ha₁, d₁⟩ := deriv_netArc_outer
  have hH := sphereHeight_mem.1
  have h3 : 0 < √3 := by positivity
  have hp : ∀ s c : ℝ, 0 < s → 0 < c → 0 < s / (2 * √3) * c := fun s c hs hc ↦ by positivity
  obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i <;> fin_cases b <;>
    simp [slotPort] at h hi ⊢
  · refine ⟨?_, a₁, ha₁, ?_⟩
    · rw [netArc_zero_eq, sub_zero, o₁]
      apply Complex.ext <;> simp [core, coreX, coreZ] 
      norm_num
    · rw [deriv_netArc_zero, sub_zero, d₁]
      apply Complex.ext <;> simp [speed, speedX, speedZ]
  · refine ⟨?_, a₀, ha₀, ?_⟩
    · rw [netArc_zero_eq, sub_self, o₀]
      apply Complex.ext <;> simp [core, coreX, coreZ] <;> norm_num
    · rw [deriv_netArc_zero, sub_self, d₀]
      apply Complex.ext <;> simp [speed, speedX, speedZ]
  · refine ⟨?_, _, hp _ _ (show (0 : ℝ) < 2 * sphereHeight by linarith)
      (show (0 : ℝ) < 4 / 5 by norm_num), ?_⟩
    · rw [m₀]
      apply Complex.ext <;> simp [core, coreX, coreZ, RoundPants.bend]
    · rw [deriv_netArc_of_ray (by decide) m₀ (hasDerivAt_lane_one 0)]
      apply Complex.ext <;> simp [speed, speedX, speedZ, pow_two] <;> ring
  · refine ⟨?_, _, hp _ _ (show (0 : ℝ) < 2 * sphereHeight by linarith)
      (show (0 : ℝ) < 4 / 5 by norm_num), ?_⟩
    · rw [m₁]
      apply Complex.ext <;> simp [core, coreX, coreZ, RoundPants.bend] <;> norm_num
    · rw [deriv_netArc_of_ray (by decide) m₁ (hasDerivAt_lane_one 1)]
      apply Complex.ext <;> simp [speed, speedX, speedZ, pow_two] <;> ring
  · refine ⟨?_, a₀, ha₀, ?_⟩
    · rw [o₀]
      apply Complex.ext <;> simp [core, coreX, coreZ]
    · rw [d₀]
      apply Complex.ext <;> simp [speed, speedX, speedZ]
  · refine ⟨?_, a₁, ha₁, ?_⟩
    · rw [o₁]
      apply Complex.ext <;> simp [core, coreX, coreZ] <;> norm_num
    · rw [d₁]
      apply Complex.ext <;> simp [speed, speedX, speedZ]
  · refine ⟨?_, _, hp _ _ (show (0 : ℝ) < 2 * (9 / 10 + sphereHeight) * 1 - 1 by linarith)
      (show (0 : ℝ) < 16 / 5 by norm_num), ?_⟩
    · rw [l₁]
      apply Complex.ext <;> simp [core, coreX, coreZ, RoundPants.squareHalf] <;> ring
    · rw [deriv_netArc_of_ray (by decide) l₁ (hasDerivAt_lane_four (.inr rfl))]
      apply Complex.ext <;>
        simp [speed, speedX, speedZ, RoundPants.squareHalf, pow_two, -ofReal_div, -ofReal_mul,
          -ofReal_add, -ofReal_sub] <;> ring_nf
      simp
  · refine ⟨?_, _, hp _ _ (show (0 : ℝ) < sphereHeight + 1 / 10 by linarith)
      (show (0 : ℝ) < 16 / 5 by norm_num), ?_⟩
    · rw [r₁]
      apply Complex.ext <;> simp [core, coreX, coreZ, RoundPants.squareHalf] 
      norm_num
    · rw [deriv_netArc_of_ray (by decide) r₁ (hasDerivAt_lane_five (.inr rfl))]
      apply Complex.ext <;>
        simp [speed, speedX, speedZ, RoundPants.squareHalf, pow_two] <;> ring

end Canon.PantsShell

end
