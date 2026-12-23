import Canon.Topology.Knot.Khovanov.Functor.Quantum

noncomputable section

open Set
open scoped ContDiff

namespace Khovanov

/-- The skeleton with no circle, no arc and no end. -/
def Tangle.emptySkeleton : TangleSkeleton where
  circles := 0
  arcs := 0
  top := 0
  bottom := 0
  ends := Equiv.equivOfIsEmpty _ _

/-- The empty tangle: no arcs, no circles, in the unit box. -/
def Tangle.empty : _root_.Tangle Tangle.emptySkeleton where
  width := 1
  height := 1
  width_pos := one_pos
  height_pos := one_pos
  circ i := i.elim0
  arc i := i.elim0
  circ_contDiff i := i.elim0
  arc_contDiff i := i.elim0
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero i := i.elim0
  injective := by rintro (⟨i, _⟩ | ⟨i, _⟩) <;> exact i.elim0
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono a := a.elim0
  bottomX_strictMono a := a.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem i := i.elim0
  arc_mem j := j.elim0

/-- The empty tangle's picture is `Vert_0 = ∅`. -/
theorem Tangle.image_empty :
    Tangle.empty.image = Tangle.vert Tangle.empty.bottomX Tangle.empty.height := by
  ext x
  simp only [_root_.Tangle.image, _root_.Tangle.toFun, Tangle.vert, Set.mem_range,
    Set.mem_iUnion]
  constructor
  · rintro ⟨⟨i, _⟩ | ⟨i, _⟩, _⟩ <;> exact i.elim0
  · rintro ⟨j, _⟩
    exact j.elim0

/-- The empty tangle is a `(0, 0)`-tangle. -/
theorem nonempty_evenTangle_zero_zero : Nonempty (EvenTangle 0 0) :=
  ⟨Tangle.mk ⟨rfl, rfl⟩ Tangle.empty⟩

/-- The cap is a `(0, 1)`-tangle: two bottom ends, no top end. -/
theorem nonempty_evenTangle_zero_one : Nonempty (EvenTangle 0 1) :=
  ⟨Tangle.mk ⟨rfl, rfl⟩ Tangle.cap⟩

/-- There is no tangle with one end: the ends of the arcs of a skeleton are an even number. -/
theorem isEmpty_tangle_one_zero : IsEmpty (Tangle 1 0) := by
  refine ⟨fun T => Quot.inductionOn T fun ⟨⟨X, hb, ht⟩, _⟩ => ?_⟩
  have h := Fintype.card_congr X.ends
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_sum, hb,
    ht] at h
  omega

/-- An `(m, n)`-tangle has `2n` bottom ends and `2m` top ends. -/
theorem evenTangle_eq (m n : ℕ) : EvenTangle m n = Tangle (2 * n) (2 * m) := rfl

end Khovanov

namespace Khovanov.Tangle

/-- A vertical strand contains its bottom end: `(1, 0, 0)` lies on the identity strand of height
`1` at `x = 1`. Catches a `Tangle.vert` whose strands omit their end points: no tangle picture
(which contains its ends) is then the picture of vertical strands, and the unit law `map_id` of
`J` holds vacuously for `k ≥ 1` (the empty tangle, `k = 0`, does not see the difference).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem bottom_mem_vert : !₂[(1 : ℝ), 0, 0] ∈ vert (fun _ : Fin 1 => (1 : ℝ)) 1 :=
  Set.mem_iUnion.2 ⟨0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

end Khovanov.Tangle

namespace Khovanov.Tangle

/-- No tangle class has one end, while the cup gives a class with two top ends on the cup's
skeleton: `Tangle.Rep 1 0` is empty and `Tangle.Rep 0 2` is not (rules out both the empty and
the one-point family). Catalogue: qt-def-even-tangle. -/
theorem rep_test :
    IsEmpty (Tangle.Rep 1 0) ∧ ∃ a : Tangle.Rep 0 2, a.1.1 = cupSkeleton := by
  refine ⟨⟨fun ⟨⟨X, hb, ht⟩, _⟩ => ?_⟩, ⟨⟨⟨cupSkeleton, rfl, rfl⟩, Quot.mk _ cup⟩, rfl⟩⟩
  have h := Fintype.card_congr X.ends
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_sum, hb,
    ht] at h
  omega

/-- The cup's class is a relabelling of itself (rules out the constant `False` relation; the
constant `True` relation is not excluded here). Catalogue: qt-def-even-tangle. -/
theorem relabel_test :
    Tangle.Relabel (⟨⟨cupSkeleton, rfl, rfl⟩, Quot.mk _ cup⟩ : Tangle.Rep 0 2)
      ⟨⟨cupSkeleton, rfl, rfl⟩, Quot.mk _ cup⟩ :=
  ⟨cup, cup, rfl, rfl, rfl⟩

/-- The empty tangle in the box of width `2` and height `1`. -/
def emptyWide : _root_.Tangle Tangle.emptySkeleton where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ i := i.elim0
  arc i := i.elim0
  circ_contDiff i := i.elim0
  arc_contDiff i := i.elim0
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero i := i.elim0
  injective := by rintro (⟨i, _⟩ | ⟨i, _⟩) <;> exact i.elim0
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono a := a.elim0
  bottomX_strictMono a := a.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem i := i.elim0
  arc_mem j := j.elim0

/-- Two empty unit boxes side by side are the empty box of width `2`, and not the empty box of
width `1` (rules out both the constant `True` and the constant `False` relation).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem isJuxt_test :
    IsJuxt Tangle.empty Tangle.empty emptyWide ∧
      ¬ IsJuxt Tangle.empty Tangle.empty Tangle.empty := by
  have he : ∀ T : _root_.Tangle Tangle.emptySkeleton, T.orientedImage = ∅ := fun T => by
    ext q
    simp only [_root_.Tangle.orientedImage, Set.mem_union, Set.mem_iUnion, Set.mem_empty_iff_false,
      iff_false]
    rintro (⟨i, _⟩ | ⟨j, _⟩)
    · exact i.elim0
    · exact j.elim0
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · show (2 : ℝ) = 1 + 1
    norm_num
  · simp only [he, Set.image_empty, Set.union_empty]
  · rintro ⟨-, -, h, -⟩
    change (1 : ℝ) = 1 + 1 at h
    norm_num at h

/-- The step `β` is `0` at `0`, `1/2` at `1/2` and `1` at `1` (rules out the zero function and
every constant). Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem step_test : step 0 = 0 ∧ step (1 / 2) = 1 / 2 ∧ step 1 = 1 := by
  refine ⟨Real.smoothTransition.zero_of_nonpos (by norm_num), ?_,
    Real.smoothTransition.one_of_one_le (by norm_num)⟩
  have h := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  simp only [step, Real.smoothTransition]
  rw [show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    div_eq_iff (by linarith)]
  ring

/-- `Tangle.step` is Mathlib's `Real.smoothTransition` rescaled from `[0, 1]` to `[1/3, 2/3]`:
`smoothTransition x = step ((x + 1) / 3)`, so `step` is `0` below `1/3` and `1` above `2/3`, as
the source's `β`. Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem smoothTransition_agreement :
    (∀ x, Real.smoothTransition x = step ((x + 1) / 3)) ∧ (∀ t ≤ 1 / 3, step t = 0) ∧
      ∀ t, 2 / 3 ≤ t → step t = 1 := by
  refine ⟨fun x => ?_, fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun t ht => Real.smoothTransition.one_of_one_le (by linarith)⟩
  simp only [step]
  congr 1
  ring

/-- The cup's arc ends at `(2, 0, 1)` and bottoms out at `(3/2, 0, 1/2)` (rules out the zero
point and the cap's arc, which ends at height `0`).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem turn_test :
    turn 1 1 1 (-2) 1 = !₂[2, 0, 1] ∧ turn 1 1 1 (-2) (1 / 2) = !₂[3 / 2, 0, 1 / 2] := by
  obtain ⟨-, h2, h3⟩ := step_test
  have h2' : step 2⁻¹ = 2⁻¹ := by simpa using h2
  constructor <;> ext i <;> fin_cases i <;>
    simp [turn, h2', h3] <;> norm_num

/-- The rising arc `slant 1 1 (-1)` crosses height `1/2` at `(3/2, -1/4, 1/2)`, in front of the
plane `y = 0` (rules out the zero point and the opposite side `y > 0`).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem slant_test : slant 1 1 (-1) (1 / 2) = !₂[3 / 2, -1 / 4, 1 / 2] := by
  obtain ⟨-, h2, -⟩ := step_test
  have h2' : step 2⁻¹ = 2⁻¹ := by simpa using h2
  ext i; fin_cases i <;> simp [slant, h2'] <;> norm_num

/-- The cup's skeleton has two top ends, no bottom end, and its arc runs from the top end `0` to
the top end `1`. Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem cupSkeleton_test :
    cupSkeleton.top = 2 ∧ cupSkeleton.bottom = 0 ∧
      cupSkeleton.ends (⟨0, Nat.one_pos⟩, false) = Sum.inl ⟨0, two_pos⟩ ∧
      cupSkeleton.ends (⟨0, Nat.one_pos⟩, true) = Sum.inl ⟨1, one_lt_two⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `turnTangle` on the cup's data is a tangle of width `3` whose arc bottoms out at
`(3/2, 0, 1/2)`. Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem turnTangle_test :
    (turnTangle cupSkeleton ⟨rfl, rfl, le_rfl, Nat.zero_le _⟩ (x₀ := 1) (d := 1) (t₀ := 1)
      (c := -2) one_ne_zero (by norm_num) (by norm_num)
      (fun s hs => ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩)
      cup.arc_end).arc ⟨0, Nat.one_pos⟩ (1 / 2) = !₂[3 / 2, 0, 1 / 2] :=
  turn_test.2

/-- The two strands of the crossing `slantTangle` at `ζ = -1` (the positive crossing) meet height
`1/2` at `(3/2, ∓1/4, 1/2)`: the arc `0` in front, the arc `1` behind.
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem slantTangle_test :
    (slantTangle (ζ := -1) (by norm_num) (by norm_num)).arc ⟨0, two_pos⟩ (1 / 2) =
        !₂[3 / 2, -1 / 4, 1 / 2] ∧
      (slantTangle (ζ := -1) (by norm_num) (by norm_num)).arc ⟨1, one_lt_two⟩ (1 / 2) =
        !₂[3 / 2, 1 / 4, 1 / 2] := by
  obtain ⟨-, h2, -⟩ := step_test
  have h2' : step 2⁻¹ = 2⁻¹ := by simpa using h2
  refine ⟨slant_test, ?_⟩
  show slant 2 (-1) (-(-1)) (1 / 2) = _
  ext i; fin_cases i <;> simp [slant, h2'] <;> norm_num

/-- The cup's arc ends at the top end `(2, 0, 1)` and bottoms out at `(3/2, 0, 1/2)` (a cap's
arc ends at height `0`). Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem cup_test :
    cup.arc ⟨0, Nat.one_pos⟩ 1 = !₂[2, 0, 1] ∧
      cup.arc ⟨0, Nat.one_pos⟩ (1 / 2) = !₂[3 / 2, 0, 1 / 2] :=
  turn_test

end Khovanov.Tangle

namespace Khovanov.Tangle

/-- The step `β` rises at speed `6` at `t = 1/2`: `smoothTransition'(1/2) = 2`, times `3`.
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem hasDerivAt_step_half : HasDerivAt step 6 (1 / 2) := by
  have hf : ∀ x : ℝ, 0 < x → HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
    intro x _
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
    simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X] at h
    exact h
  have e : (0 : ℝ) < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  have h1 := hf (1 / 2) (by norm_num)
  have h2 : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x)) ((1 / 2)⁻¹ ^ 2 *
      expNegInvGlue (1 / 2) * -1) (1 / 2) := by
    have := (hf (1 - 1 / 2) (by norm_num)).comp (1 / 2) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
    exact this
  have hq := h1.div (h1.add h2) (by
    show expNegInvGlue (1 / 2) + expNegInvGlue (1 - 1 / 2) ≠ 0
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; positivity)
  have hs : HasDerivAt (fun s : ℝ => 3 * s - 1) 3 (1 / 2) := by
    simpa only [mul_one] using ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 3).sub_const 1
  have hc := HasDerivAt.comp_of_eq (hh₂ := hq) (hh := hs) (hy := by norm_num)
  have hfun : (expNegInvGlue / (expNegInvGlue + fun x => expNegInvGlue (1 - x))) ∘
      (fun s : ℝ => 3 * s - 1) = step := funext fun _ => rfl
  rw [hfun] at hc
  refine hc.congr_deriv ?_
  show ((1 / 2)⁻¹ ^ 2 * expNegInvGlue (1 / 2) *
      (expNegInvGlue (1 / 2) + expNegInvGlue (1 - 1 / 2)) -
      expNegInvGlue (1 / 2) * ((1 / 2)⁻¹ ^ 2 * expNegInvGlue (1 / 2) +
        (1 / 2)⁻¹ ^ 2 * expNegInvGlue (1 / 2) * -1)) /
      (expNegInvGlue (1 / 2) + expNegInvGlue (1 - 1 / 2)) ^ 2 * 3 = (6 : ℝ)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  ring

/-- The height of `slant x₀ d ζ` is its parameter.
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem slant_height_eq_id (x₀ d ζ : ℝ) : (fun s => slant x₀ d ζ s 2) = id := by
  funext s
  simp only [slant, PiLp.toLp_apply, Matrix.cons_val, id_eq]

/-- The `x`-coordinate of `slant x₀ d ζ` moves at speed `6 d` at `s = 1/2`.
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem hasDerivAt_slant_xcoord_half (x₀ d ζ : ℝ) :
    HasDerivAt (fun s => slant x₀ d ζ s 0) (d * 6) (1 / 2) := by
  have h : (fun s => slant x₀ d ζ s 0) = fun s => x₀ + d * step s := by
    funext s
    simp only [slant, PiLp.toLp_apply, Matrix.cons_val_zero]
  rw [h]
  exact (hasDerivAt_step_half.const_mul d).const_add x₀

/-- `slant x₀ d ζ` at `s = 1/2` is the point `(x₀ + d/2, ζ/4, 1/2)`.
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem slant_half (x₀ d ζ : ℝ) :
    slant x₀ d ζ (1 / 2) 0 = x₀ + d / 2 ∧ slant x₀ d ζ (1 / 2) 1 = ζ / 4 ∧
      slant x₀ d ζ (1 / 2) 2 = 1 / 2 := by
  obtain ⟨-, h2, -⟩ := step_test
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [slant, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h2] <;>
    ring

/-- The positive crossing seen from `y = -∞` and projected to the `(x, z)`-plane (`x` to the
right, `z` up): its two arcs meet over `(3/2, 1/2)`, the arc `0` with the smaller `y` (over),
both arcs rise (height velocity `1`), and the sign of `det(over, under velocity)`, the
formula of `Khovanov.PlaneDiagram.crossingSign` (not named in the statement;
no `PlaneDiagram` is built, and the 0-resolution is not constructed here), is `+1`: velocities `(6, 1)`
over `(-6, 1)`.
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem crossingPos_crossingSign :
    crossingPos.arc ⟨0, two_pos⟩ (1 / 2) 0 = crossingPos.arc ⟨1, one_lt_two⟩ (1 / 2) 0 ∧
    crossingPos.arc ⟨0, two_pos⟩ (1 / 2) 2 = crossingPos.arc ⟨1, one_lt_two⟩ (1 / 2) 2 ∧
    crossingPos.arc ⟨0, two_pos⟩ (1 / 2) 1 < crossingPos.arc ⟨1, one_lt_two⟩ (1 / 2) 1 ∧
    deriv (fun s => crossingPos.arc ⟨0, two_pos⟩ s 2) (1 / 2) = 1 ∧
    deriv (fun s => crossingPos.arc ⟨1, one_lt_two⟩ s 2) (1 / 2) = 1 ∧
    SignType.sign
      (deriv (fun s => crossingPos.arc ⟨0, two_pos⟩ s 0) (1 / 2) *
          deriv (fun s => crossingPos.arc ⟨1, one_lt_two⟩ s 2) (1 / 2) -
        deriv (fun s => crossingPos.arc ⟨0, two_pos⟩ s 2) (1 / 2) *
          deriv (fun s => crossingPos.arc ⟨1, one_lt_two⟩ s 0) (1 / 2)) = 1 := by
  show slant 1 1 (-1) (1 / 2) 0 = slant 2 (-1) (-(-1)) (1 / 2) 0 ∧
    slant 1 1 (-1) (1 / 2) 2 = slant 2 (-1) (-(-1)) (1 / 2) 2 ∧
    slant 1 1 (-1) (1 / 2) 1 < slant 2 (-1) (-(-1)) (1 / 2) 1 ∧
    deriv (fun s => slant 1 1 (-1) s 2) (1 / 2) = 1 ∧
    deriv (fun s => slant 2 (-1) (-(-1)) s 2) (1 / 2) = 1 ∧
    SignType.sign
      (deriv (fun s => slant 1 1 (-1) s 0) (1 / 2) *
          deriv (fun s => slant 2 (-1) (-(-1)) s 2) (1 / 2) -
        deriv (fun s => slant 1 1 (-1) s 2) (1 / 2) *
          deriv (fun s => slant 2 (-1) (-(-1)) s 0) (1 / 2)) = 1
  obtain ⟨a0, a1, a2⟩ := slant_half 1 1 (-1)
  obtain ⟨b0, b1, b2⟩ := slant_half 2 (-1) (-(-1))
  rw [a0, a1, a2, b0, b1, b2, slant_height_eq_id, slant_height_eq_id, deriv_id,
    (hasDerivAt_slant_xcoord_half 1 1 (-1)).deriv,
    (hasDerivAt_slant_xcoord_half 2 (-1) (-(-1))).deriv]
  refine ⟨by norm_num, rfl, by norm_num, rfl, rfl, ?_⟩
  rw [sign_eq_one_iff]
  norm_num

/-- The negative crossing, projected as `crossingPos_crossingSign`: the arcs meet over
`(3/2, 1/2)`, now the arc `1` has the smaller `y` (over), both arcs rise, and the sign of
`det(over, under velocity)` is `-1`: velocities `(-6, 1)` over `(6, 1)`.
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem crossingNeg_crossingSign :
    crossingNeg.arc ⟨0, two_pos⟩ (1 / 2) 0 = crossingNeg.arc ⟨1, one_lt_two⟩ (1 / 2) 0 ∧
    crossingNeg.arc ⟨0, two_pos⟩ (1 / 2) 2 = crossingNeg.arc ⟨1, one_lt_two⟩ (1 / 2) 2 ∧
    crossingNeg.arc ⟨1, one_lt_two⟩ (1 / 2) 1 < crossingNeg.arc ⟨0, two_pos⟩ (1 / 2) 1 ∧
    deriv (fun s => crossingNeg.arc ⟨0, two_pos⟩ s 2) (1 / 2) = 1 ∧
    deriv (fun s => crossingNeg.arc ⟨1, one_lt_two⟩ s 2) (1 / 2) = 1 ∧
    SignType.sign
      (deriv (fun s => crossingNeg.arc ⟨1, one_lt_two⟩ s 0) (1 / 2) *
          deriv (fun s => crossingNeg.arc ⟨0, two_pos⟩ s 2) (1 / 2) -
        deriv (fun s => crossingNeg.arc ⟨1, one_lt_two⟩ s 2) (1 / 2) *
          deriv (fun s => crossingNeg.arc ⟨0, two_pos⟩ s 0) (1 / 2)) = -1 := by
  show slant 1 1 1 (1 / 2) 0 = slant 2 (-1) (-1) (1 / 2) 0 ∧
    slant 1 1 1 (1 / 2) 2 = slant 2 (-1) (-1) (1 / 2) 2 ∧
    slant 2 (-1) (-1) (1 / 2) 1 < slant 1 1 1 (1 / 2) 1 ∧
    deriv (fun s => slant 1 1 1 s 2) (1 / 2) = 1 ∧
    deriv (fun s => slant 2 (-1) (-1) s 2) (1 / 2) = 1 ∧
    SignType.sign
      (deriv (fun s => slant 2 (-1) (-1) s 0) (1 / 2) *
          deriv (fun s => slant 1 1 1 s 2) (1 / 2) -
        deriv (fun s => slant 2 (-1) (-1) s 2) (1 / 2) *
          deriv (fun s => slant 1 1 1 s 0) (1 / 2)) = -1
  obtain ⟨a0, a1, a2⟩ := slant_half 1 1 1
  obtain ⟨b0, b1, b2⟩ := slant_half 2 (-1) (-1)
  rw [a0, a1, a2, b0, b1, b2, slant_height_eq_id, slant_height_eq_id, deriv_id,
    (hasDerivAt_slant_xcoord_half 1 1 1).deriv, (hasDerivAt_slant_xcoord_half 2 (-1) (-1)).deriv]
  refine ⟨by norm_num, rfl, by norm_num, rfl, rfl, ?_⟩
  rw [sign_eq_neg_one_iff]
  norm_num

end Khovanov.Tangle

namespace Khovanov.Tangle

/-- For every slope `ζ ≠ 0`, `|ζ| ≤ 1`, the two arcs of `slantTangle` meet over `x = 3/2` at
`s = 1/2`; there the `y` of the arc `1` minus that of the arc `0` is `-ζ/2`; the arc `0` moves
right and the arc `1` moves left (`x`-velocities `6` and `-6`). So at `ζ = -1` (`crossingPos`)
the arc `0` is over, at `ζ = 1` (`crossingNeg`) the arc `1`. Arcs on one side of `y = 0`, or
run the same way, fail it.
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
theorem slantTangle_crossing {ζ : ℝ} (hζ : ζ ≠ 0) (hζ' : |ζ| ≤ 1) :
    let T := slantTangle hζ hζ'
    T.arc (0 : Fin 2) (1/2) 0 = T.arc (1 : Fin 2) (1/2) 0 ∧
    T.arc (1 : Fin 2) (1/2) 1 - T.arc (0 : Fin 2) (1/2) 1 = -ζ/2 ∧
    0 < deriv (fun s => T.arc (0 : Fin 2) s 0) (1/2) ∧
    deriv (fun s => T.arc (1 : Fin 2) s 0) (1/2) < 0 := by
  show slant 1 1 ζ (1/2) 0 = slant 2 (-1) (-ζ) (1/2) 0 ∧
    slant 2 (-1) (-ζ) (1/2) 1 - slant 1 1 ζ (1/2) 1 = -ζ/2 ∧
    0 < deriv (fun s => slant 1 1 ζ s 0) (1/2) ∧
    deriv (fun s => slant 2 (-1) (-ζ) s 0) (1/2) < 0
  obtain ⟨a0, a1, -⟩ := slant_half 1 1 ζ
  obtain ⟨b0, b1, -⟩ := slant_half 2 (-1) (-ζ)
  rw [a0, a1, b0, b1, (hasDerivAt_slant_xcoord_half 1 1 ζ).deriv,
    (hasDerivAt_slant_xcoord_half 2 (-1) (-ζ)).deriv]
  exact ⟨by norm_num, by ring, by norm_num, by norm_num⟩

end Khovanov.Tangle

end
