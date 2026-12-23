import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Ring

/-!
# The ends of the arcs of the model graph

A run is vertical at its two ends, which are on the places of legs and points at the coupons.

## Main results

* `Canon.JohnsonModel.isPortOf_loop`, `Canon.JohnsonModel.isPortOf_rise`,
  `Canon.JohnsonModel.isPortOf_point`: where the runs end, vertically.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.JohnsonModel

universe u v

open StandardSurface (holeAbscissa)

variable {l : Layout} {κ : Type u}

namespace Layout

variable {i : ℕ} {h : ℝ}

lemma leg_eventuallyEq_lowerPort (hi : i ≤ l.pair) (hh : h < -(1 / 2)) (s : Bool) :
    l.leg i s =ᶠ[𝓝 h] fun _ => l.lowerPort i s := by
  filter_upwards [Iio_mem_nhds hh] with x hx
  have hx : x < -(1 / 2) := hx
  have hc := three_le_holeAbscissa i
  have hfar : 14 / 10 ≤ |x - holeAbscissa i| := le_abs.2 (.inr (by linarith))
  have hb : ∀ u, l.base i u x = l.lowerPort i u := fun u => by
    rw [l.base_of_le hi (by linarith), ramp_of_le (by norm_num) hx.le, mul_zero, add_zero]
  cases s with
  | false => exact (l.leftLeg_of_window_zero (le_trans (by norm_num) hfar)).trans (hb false)
  | true => exact (l.rightLeg_of_swing_zero hfar).trans (hb true)

lemma leg_eventuallyEq_middlePort (hh : holeAbscissa l.pair + 144 / 100 < h) (s : Bool) :
    l.leg l.pair s =ᶠ[𝓝 h] fun _ => middlePort s := by
  filter_upwards [Ioi_mem_nhds hh] with x hx
  have hx : holeAbscissa l.pair + 144 / 100 < x := hx
  have hc := three_le_holeAbscissa l.pair
  have hfar : 14 / 10 ≤ |x - holeAbscissa l.pair| := le_abs.2 (.inl (by linarith))
  have hb : ∀ u, l.base l.pair u x = middlePort u := fun u => by
    rw [l.base_pair_of_ge (by linarith),
      ramp_of_ge (show holeAbscissa l.pair + 141 / 100 < holeAbscissa l.pair + 144 / 100 by
        linarith) hx.le]
    ring
  cases s with
  | false => exact (l.leftLeg_of_window_zero (le_trans (by norm_num) hfar)).trans (hb false)
  | true => exact (l.rightLeg_of_swing_zero hfar).trans (hb true)

lemma leg_eventuallyEq_upperPort (hi : l.pair < i) (hh : h < holeAbscissa l.pair + 153 / 100)
    (s : Bool) : l.leg i s =ᶠ[𝓝 h] fun _ => l.upperPort i s := by
  filter_upwards [Iio_mem_nhds hh] with x hx
  have hx : x < holeAbscissa l.pair + 153 / 100 := hx
  have hc := holeAbscissa_add_three_le hi
  have hfar : 14 / 10 ≤ |x - holeAbscissa i| := le_abs.2 (.inr (by linarith))
  have hb : ∀ u, l.base i u x = l.upperPort i u := fun u => by
    rw [l.base_of_lt hi,
      ramp_of_le (show holeAbscissa l.pair + 153 / 100 < holeAbscissa l.pair + 158 / 100 by
        linarith) hx.le, mul_zero, add_zero]
  cases s with
  | false => exact (l.leftLeg_of_window_zero (le_trans (by norm_num) hfar)).trans (hb false)
  | true => exact (l.rightLeg_of_swing_zero hfar).trans (hb true)

/-- The place at which the arcs of hole `i` start, or end for the pair. -/
def startPort (l : Layout) (i : ℕ) (s : Bool) : ℝ :=
  if i ≤ l.pair then l.lowerPort i s else l.upperPort i s

/-- The height of the coupon at which the arcs of hole `i` start. -/
def startHeight (l : Layout) (i : ℕ) (m : Bool) : ℝ :=
  if i ≤ l.pair then lowerTop m else l.upperTop m

lemma leg_startHeight (i : ℕ) (s m : Bool) :
    l.leg i s =ᶠ[𝓝 (l.startHeight i m)] fun _ => l.startPort i s := by
  unfold startHeight startPort
  split_ifs with h
  · exact l.leg_eventuallyEq_lowerPort h (by linarith [(lowerTop_mem m).2]) s
  · exact l.leg_eventuallyEq_upperPort (not_le.1 h)
      (by linarith [(l.upperTop_mem m).2]) s

lemma leg_upperBottom (s m : Bool) :
    l.leg l.pair s =ᶠ[𝓝 (l.upperBottom m)] fun _ => middlePort s :=
  l.leg_eventuallyEq_middlePort (by linarith [(l.upperBottom_mem m).1]) s

end Layout

/-- The upward unit vector of the drawing. -/
abbrev upVector : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

lemma hasDerivAt_place {X : ℝ → ℝ} {h c : ℝ} (hX : X =ᶠ[𝓝 h] fun _ => c) (m : Bool) :
    HasDerivAt (fun h => place l m (X h) h) upVector h := by
  have e : (fun h => place l m (X h) h) =ᶠ[𝓝 h] fun x => place l m c 0 + x • upVector :=
    hX.mono fun x hx => by
      ext k
      fin_cases k <;> cases m <;> simp [place, hx]
  exact ((by simpa using ((hasDerivAt_id h).smul_const upVector).const_add (place l m c 0)) :
    HasDerivAt (fun x => place l m c 0 + x • upVector) upVector h).congr_of_eventuallyEq e

/-- The end `τ` of a run. -/
def runEnd (τ : Bool) : ℝ := bif τ then 1 else 0

/-- The end `τ` of the run of `e` is at the point `q`, a place on a top or bottom side of the end
`a`, and there the run is vertical in the direction that the side asks for. -/
def IsPortOf (C : Colouring l κ) (e : Arc l) (τ : Bool) (q : EuclideanSpace ℝ (Fin 3))
    (a : TangleEnd κ) (top : Bool) : Prop :=
  arcPath l e (runEnd τ) = q ∧ (a = bif τ == top then (arcEnd C e).flip else arcEnd C e) ∧
    ∃ r : ℝ, (bif τ == top then r < 0 else 0 < r) ∧
      deriv (arcPath l e) (runEnd τ) = r • upVector

lemma contDiff_leg_place {i : ℕ} (hi : i < l.genus) (s m : Bool) :
    ContDiff ℝ ∞ fun h => place l m (l.leg i s h) h :=
  contDiff_place l (l.contDiff_leg hi s) contDiff_id m

/-- The ends of a loop. -/
lemma isPortOf_loop (C : Colouring l κ) {i : Fin l.genus} (hne : i.1 ≠ l.pair) (m τ : Bool) :
    IsPortOf C (.inl (⟨i, hne⟩, m)) τ
      (place l m (l.startPort i τ) (l.startHeight i m))
      (bif m then (C.legEnd i τ).flip else C.legEnd i τ) true := by
  have ha : (if i.1 < l.pair then Layout.lowerTop m else l.upperTop m) = l.startHeight i m := by
    rcases lt_or_gt_of_ne hne with h | h <;>
      simp [Layout.startHeight, h, h.le, h.not_gt, h.not_ge]
  have haH : (1 / 10 : ℝ) ^ 2 ≤ Layout.loopTop i m - l.startHeight i m := by
    unfold Layout.startHeight
    split_ifs with h
    · linarith [(Layout.lowerTop_mem m).2, (Layout.loopTop_mem i m).1,
        Layout.three_le_holeAbscissa i]
    · linarith [(l.upperTop_mem m).2, (Layout.loopTop_mem i m).1,
        Layout.holeAbscissa_add_three_le (not_le.1 h)]
  have hd : ∀ s, deriv (fun h => place l m (l.leg i s h) h) (l.startHeight i m) = upVector :=
    fun s => (hasDerivAt_place (l.leg_startHeight i s m) m).deriv
  have hv : ∀ s, place l m (l.leg i s (l.startHeight i m)) (l.startHeight i m) =
      place l m (l.startPort i s) (l.startHeight i m) :=
    fun s => congrArg (fun X => place l m X _) (l.leg_startHeight i s m).eq_of_nhds
  have hflip : C.legEnd i true = (C.legEnd i false).flip := by simp [Colouring.legEnd, hne]
  have hpos : 0 < √(Layout.loopTop i m - l.startHeight i m) :=
    Real.sqrt_pos.2 (by linarith)
  cases τ with
  | false =>
    refine ⟨?_, ?_, 2 * √(Layout.loopTop i m - l.startHeight i m) *
      (√(Layout.loopTop i m - l.startHeight i m) + √(Layout.loopTop i m - l.startHeight i m)),
      by simp [hpos], ?_⟩
    · simp only [arcPath, ha, runEnd, cond_false]
      exact (arch_zero (by norm_num) haH).trans (hv false)
    · cases m <;> simp [arcEnd]
    · simp only [arcPath, ha, runEnd, cond_false]
      rw [deriv_arch_zero (contDiff_leg_place i.2 false m) (contDiff_leg_place i.2 true m)
        (by norm_num) haH, hd]
  | true =>
    refine ⟨?_, ?_, -(2 * √(Layout.loopTop i m - l.startHeight i m) *
      (√(Layout.loopTop i m - l.startHeight i m) + √(Layout.loopTop i m - l.startHeight i m))),
      by simp [hpos], ?_⟩
    · simp only [arcPath, ha, runEnd, cond_true]
      exact (arch_one (by norm_num) haH).trans (hv true)
    · cases m <;> simp [arcEnd, hflip]
    · simp only [arcPath, ha, runEnd, cond_true]
      rw [deriv_arch_one (contDiff_leg_place i.2 false m) (contDiff_leg_place i.2 true m)
        (by norm_num) haH, hd]

/-- The ends of a leg of the pair. -/
lemma isPortOf_rise (C : Colouring l κ) (s m τ : Bool) :
    IsPortOf C (.inr (.inl (s, m))) τ
      (bif τ then place l m (Layout.middlePort s) (l.upperBottom m)
        else place l m (l.lowerPort l.pair s) (Layout.lowerTop m))
      (bif m then (C.legEnd ⟨l.pair, l.pair_lt⟩ s).flip else C.legEnd ⟨l.pair, l.pair_lt⟩ s)
      (!τ) := by
  set d := l.upperBottom m - Layout.lowerTop m with hd
  have hd0 : 0 < d := by
    linarith [(Layout.lowerTop_mem m).2, (l.upperBottom_mem m).1,
      Layout.three_le_holeAbscissa l.pair]
  have haff : ∀ t, HasDerivAt (fun t => Layout.lowerTop m + d * t) d t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul d).const_add (Layout.lowerTop m)
  have e0 : l.leg l.pair s =ᶠ[𝓝 (Layout.lowerTop m)] fun _ => l.lowerPort l.pair s :=
    l.leg_eventuallyEq_lowerPort le_rfl (by linarith [(Layout.lowerTop_mem m).2]) s
  refine ⟨?_, ?_, d, ?_, ?_⟩
  · cases τ <;> simp only [runEnd, cond_false, cond_true, arcPath, mul_zero, add_zero, mul_one,
      add_sub_cancel]
    · exact congrArg (fun X => place l m X _) e0.eq_of_nhds
    · exact congrArg (fun X => place l m X _) (l.leg_upperBottom s m).eq_of_nhds
  · cases τ <;> simp [arcEnd]
  · cases τ <;> simp [hd0]
  · cases τ <;> simp only [runEnd, cond_false, cond_true]
    · exact ((hasDerivAt_place e0 m).scomp_of_eq 0 (haff 0) (by simp)).deriv
    · exact ((hasDerivAt_place (l.leg_upperBottom s m) m).scomp_of_eq 1 (haff 1)
        (by simp [hd])).deriv

/-- The ends of the arc through a point. -/
lemma isPortOf_point (C : Colouring l κ) (j : Fin l.points) (τ : Bool) :
    IsPortOf C (.inr (.inr j)) τ
      (place l τ (l.pointPort j) (Layout.lowerTop τ))
      (bif τ then (C.point j).flip else C.point j) true := by
  set f : ℝ → EuclideanSpace ℝ (Fin 3) := fun h => !₂[l.pointLeg j h, h, Layout.lift h]
  set f' : ℝ → EuclideanSpace ℝ (Fin 3) := fun h => place l true (l.pointLeg j h) h
  have hw : (0 : ℝ) < 1 / (4 * ((l.points : ℝ) + 1)) := by positivity
  have hwa : ∀ b, (1 / (4 * ((l.points : ℝ) + 1))) ^ 2 ≤ l.pointTop j - Layout.lowerTop b :=
    fun b => by
      linarith [Layout.pointSpot_sq_le (l := l), (Layout.pointTop_mem (l := l) j.2).1,
        (Layout.lowerTop_mem b).2]
  have hf : ContDiff ℝ ∞ f :=
    RibbonGraphExamples.contDiff_vec (l.contDiff_pointLeg j) contDiff_id Layout.contDiff_lift
  have hf' : ContDiff ℝ ∞ f' := contDiff_place l (l.contDiff_pointLeg j) contDiff_id true
  have hloc : ∀ b, ∀ᶠ x in 𝓝 (Layout.lowerTop b),
      l.pointLeg j x = l.pointPort j ∧ Layout.lift x = 0 := fun b => by
    filter_upwards [Iio_mem_nhds
      (show Layout.lowerTop b < -(1 / 2) by linarith [(Layout.lowerTop_mem b).2])] with x hx
    have hx : x < -(1 / 2) := hx
    exact ⟨by rw [Layout.pointLeg, ramp_of_le (by norm_num) hx.le, mul_zero, add_zero],
      Layout.lift_of_le (by linarith)⟩
  have hpos : ∀ b, 0 < √(l.pointTop j - Layout.lowerTop b) := fun b =>
    Real.sqrt_pos.2 (lt_of_lt_of_le (pow_pos hw 2) (hwa b))
  cases τ with
  | false =>
    have e : f =ᶠ[𝓝 (Layout.lowerTop false)] fun h => place l false (l.pointPort j) h :=
      (hloc false).mono fun x hx => by simp [f, place, hx.1, hx.2]
    refine ⟨(arch_zero (f' := f') hw (hwa false)).trans e.eq_of_nhds, rfl, 2 * √(l.pointTop j -
      Layout.lowerTop false) * (√(l.pointTop j - Layout.lowerTop false) +
        √(l.pointTop j - Layout.lowerTop true)), ?_, ?_⟩
    · have := hpos false
      have := hpos true
      simp
      positivity
    · show deriv (arch f f' _ _ _ _) 0 = _
      rw [deriv_arch_zero hf hf' hw (hwa false),
        ((hasDerivAt_place (X := fun _ => l.pointPort j) .rfl false).congr_of_eventuallyEq e).deriv]
  | true =>
    have e : (l.pointLeg j) =ᶠ[𝓝 (Layout.lowerTop true)] fun _ => l.pointPort j :=
      (hloc true).mono fun x hx => hx.1
    refine ⟨(arch_one (f := f) (f' := f') hw (hwa true)).trans
      (congrArg (fun X => place l true X (Layout.lowerTop true)) e.eq_of_nhds),
      rfl, -(2 * √(l.pointTop j - Layout.lowerTop true) *
        (√(l.pointTop j - Layout.lowerTop false) + √(l.pointTop j - Layout.lowerTop true))),
      ?_, ?_⟩
    · have := hpos false
      have := hpos true
      simp
      positivity
    · show deriv (arch f f' _ _ _ _) 1 = _
      rw [deriv_arch_one hf hf' hw (hwa true), (hasDerivAt_place e true).deriv]

variable (C : Colouring l κ)

lemma length_lowerEnds : C.lowerEnds.length = 2 * l.pair + 2 + l.points := by
  rw [Colouring.lowerEnds, List.length_append, List.length_ofFn, List.length_ofFn]

lemma length_upperEnds : C.upperEnds.length = 2 * (l.genus - 1 - l.pair) := by
  simp [Colouring.upperEnds]

/-- What is at an index of the lower coupon: a leg of a hole or a point. -/
lemma lowerEnds_cases (j : ℕ) (hj : j < C.lowerEnds.length) :
    (∃ (i : Fin l.genus) (s : Bool), i.1 ≤ l.pair ∧ C.lowerEnds[j] = C.legEnd i s ∧
      ((j : ℝ) + 1) = 2 * ((l.pair : ℝ) - i) + bit s + 1) ∨
    ∃ k : Fin l.points, C.lowerEnds[j] = C.point k ∧ j = 2 * l.pair + 2 + k := by
  rw [length_lowerEnds] at hj
  rcases lt_or_ge j (2 * l.pair + 2) with h | h
  · left
    refine ⟨⟨l.pair - j / 2, (Nat.sub_le _ _).trans_lt l.pair_lt⟩, j % 2 == 1, Nat.sub_le _ _,
      ?_, ?_⟩
    · simp only [Colouring.lowerEnds]
      rw [List.getElem_append_left (by rw [List.length_ofFn]; exact h), List.getElem_ofFn]
    · have h2 : j / 2 ≤ l.pair := by omega
      have hb : bit (j % 2 == 1) = ((j % 2 : ℕ) : ℝ) := by
        rcases Nat.mod_two_eq_zero_or_one j with e | e <;> simp [e]
      have he : ((j : ℝ)) = 2 * ((j / 2 : ℕ) : ℝ) + ((j % 2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod j 2).symm
      simp only [Nat.cast_sub h2, hb]
      linarith
  · right
    refine ⟨⟨j - (2 * l.pair + 2), by omega⟩, ?_, by simp only; omega⟩
    simp only [Colouring.lowerEnds]
    rw [List.getElem_append_right (by rw [List.length_ofFn]; exact h), List.getElem_ofFn]
    simp only [List.length_ofFn]

/-- What is at an index of the top of the upper coupon. -/
lemma upperEnds_cases (j : ℕ) (hj : j < C.upperEnds.length) :
    ∃ (i : Fin l.genus) (s : Bool), l.pair < i.1 ∧ C.upperEnds[j] = C.legEnd i s ∧
      ((j : ℝ) + 1) = 2 * ((l.genus : ℝ) - i) - 1 + bit s := by
  rw [length_upperEnds] at hj
  have hp := l.pair_lt
  refine ⟨⟨l.genus - 1 - j / 2, by omega⟩, j % 2 == 1, by simp only; omega, ?_, ?_⟩
  · simp [Colouring.upperEnds]
  · have h2 : j / 2 ≤ l.genus - 1 := by omega
    have hb : bit (j % 2 == 1) = ((j % 2 : ℕ) : ℝ) := by
      rcases Nat.mod_two_eq_zero_or_one j with e | e <;> simp [e]
    have he : ((j : ℝ)) = 2 * ((j / 2 : ℕ) : ℝ) + ((j % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod j 2).symm
    simp only [Nat.cast_sub h2, Nat.cast_sub (show 1 ≤ l.genus by omega), Nat.cast_one, hb]
    linarith

end Canon.JohnsonModel

end
