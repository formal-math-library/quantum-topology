import Canon.Lemmas.RibbonTangleFunctor.CrossingSign
import Canon.Lemmas.RibbonTangleFunctor.ElementaryTangles
import Canon.Models.TangleStacking.VerticalTangle
import Canon.Topology.Knot.RibbonTangle.Functor.Elementary

/-!
# Tests of the elementary ribbon tangles

Crossings, full twists, cups and caps exist for all letters and are unique up to isotopy. The sign
of a crossing is the usual one, a full twist turns once to the right, and cups and caps are flat.
-/

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor.ElementarySanity

open CrossingSign Real unitInterval

universe w

variable {Lab : Type w} {K L : RibbonTangle Lab} {ε : Bool} {x y : Lab × Bool}

/-! ### Crossings -/

/-- Example. Two letters have a crossing of each sign. -/
theorem exists_crossing (ε : Bool) (x y : Lab × Bool) :
    ∃ K : RibbonTangle Lab, IsCrossing K ε x y :=
  exists_isCrossing ε x y

/-- Property. It is unique up to isotopy. -/
theorem crossing_isotopic (hK : IsCrossing K ε x y) (hL : IsCrossing L ε x y) : K.Isotopic L :=
  IsDrawnBy.isotopic hK hL

/-- Property. The standard crossings of `RibbonTangleFunctor` are crossings. -/
theorem isCrossing_of_isStdCrossing (hs : K.source = [x, y]) (ht : K.target = [y, x])
    (h : K.IsStdCrossing ε x.2 y.2) : IsCrossing K ε x y := by
  obtain ⟨hb, ha, h⟩ := h
  exact ⟨hs, ht, ha, finCongr hb, h⟩

/-- Value. The ribbons of a crossing face the front all the way. -/
theorem crossing_flat (h : IsCrossing K ε x y) (b : Fin K.bands) (t s : I) :
    (K.toFun (.inl (b, t, s))).2 = (K.toFun (.inl (b, t, half))).2 := by
  obtain ⟨-, -, -, e, he⟩ := h
  rw [he, he]
  rfl

/-- Value. Seen from the front, the cores of the two ribbons meet nowhere but half-way. -/
theorem crossing_meet (h : IsCrossing K ε x y) {b c : Fin K.bands} (hbc : b ≠ c) {t u : I}
    (h₁ : (K.toFun (.inl (b, t, half))).1 = (K.toFun (.inl (c, u, half))).1)
    (h₂ : (K.toFun (.inl (b, t, half))).2.2 = (K.toFun (.inl (c, u, half))).2.2) : t = half := by
  obtain ⟨-, -, -, e, he⟩ := h
  rw [he, he] at h₁ h₂
  have hij : e b ≠ e c := fun h => hbc (e.injective h)
  have h₂' : RibbonTangle.stdCrossHeight (![x.2, y.2] (e b)) t =
    RibbonTangle.stdCrossHeight (![x.2, y.2] (e c)) u := h₂
  have h0 : ((half : I) : ℝ) = 1 / 2 := rfl
  simp only [RibbonTangle.stdCrossPoint, h0, ← h₂', sub_self, mul_zero, zero_div, add_zero] at h₁
  generalize ![x.2, y.2] (e b) = d at h₁
  have h₃ : RibbonTangle.stdCrossHeight d t = 1 / 2 := eq_half_of_cos (by
    generalize e b = i at *
    generalize e c = j at *
    match i, j with
    | 0, 0 | 1, 1 => exact absurd rfl hij
    | 0, 1 | 1, 0 =>
      norm_num at h₁
      linarith)
  refine Subtype.ext ?_
  change (t : ℝ) = 1 / 2
  cases d <;> simp [RibbonTangle.stdCrossHeight] at h₃ ⊢ <;> linarith

/-- Value. The sign of the crossing is `ε` for ribbons of the same direction and the opposite one
for ribbons of opposite directions. -/
theorem crossing_sign (h : IsCrossing K ε x y) {b c : Fin K.bands} (hbc : b ≠ c) :
    crossingDet K b c (1 / 2) (1 / 2) = 6 * π * sgn ε * sgn x.2 * sgn y.2 := by
  obtain ⟨-, -, -, e, he⟩ := h
  have hij : e b ≠ e c := fun h => hbc (e.injective h)
  rw [crossingDet_of_strips (he b) (he c) hij]
  generalize e b = i at *
  generalize e c = j at *
  match i, j with
  | 0, 0 | 1, 1 => exact absurd rfl hij
  | 0, 1 => rfl
  | 1, 0 => exact mul_right_comm ..

/-- Non-example. A positive crossing is not a negative one. -/
theorem not_isCrossing_false (h : IsCrossing K true x y) : ¬ IsCrossing K false x y := by
  intro h'
  obtain ⟨e, -⟩ := h.2.2.2
  have hbc : e.symm 0 ≠ e.symm 1 := by simp
  have := (crossing_sign h hbc).symm.trans (crossing_sign h' hbc)
  have hs (d : Bool) : sgn d ≠ 0 := by cases d <;> simp [sgn]
  simp [hs, pi_ne_zero] at this
  norm_num [sgn] at this

/-! ### Full twists -/

/-- Example. Every letter has a full twist. -/
theorem exists_fullTwist (x : Lab × Bool) : ∃ K : RibbonTangle Lab, IsFullTwist K x :=
  exists_isFullTwist x

/-- Property. It is unique up to isotopy. -/
theorem fullTwist_isotopic (hK : IsFullTwist K x) (hL : IsFullTwist L x) : K.Isotopic L :=
  IsDrawnBy.isotopic hK hL

/-- Property. For an upward letter it is the standard twist of `RibbonTangleFunctor`. -/
theorem isFullTwist_iff_isStdTwist (a : Lab) : IsFullTwist K (a, true) ↔
    K.source = [(a, true)] ∧ K.target = [(a, true)] ∧ K.IsStdTwist :=
  ⟨fun ⟨hs, ht, ha, e, h⟩ => ⟨hs, ht, by simpa using Fintype.card_congr e, ha, h⟩,
    fun ⟨hs, ht, hb, ha, h⟩ => ⟨hs, ht, ha, finCongr hb, h⟩⟩

/-- Value. On the way up the ribbon turns once about its core, from the direction of `x` towards
that of `y`. -/
theorem fullTwist_turn (h : IsFullTwist K x) : ∃ θ : ℝ → ℝ, Continuous θ ∧ Monotone θ ∧ θ 0 = 0 ∧
    θ 1 = 2 * π ∧ ∀ (b : Fin K.bands) (t s : I), ∃ z, z = (if x.2 then (t : ℝ) else 1 - t) ∧
      K.toFun (.inl (b, t, s)) =
        (sgn x.2 * (s - 1 / 2) / 2 * cos (θ z), sgn x.2 * (s - 1 / 2) / 2 * sin (θ z), z) := by
  obtain ⟨-, -, -, e, he⟩ := h
  have hg : Monotone expNegInvGlue := fun a b hab => by
    by_cases ha : a ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos ha]
      exact expNegInvGlue.nonneg b
    · rw [expNegInvGlue, expNegInvGlue, if_neg ha, if_neg (fun hb => ha (hab.trans hb))]
      exact Real.exp_le_exp.2 (neg_le_neg (inv_anti₀ (not_le.1 ha) hab))
  have hm : Monotone smoothTransition := fun a b hab => by
    rw [smoothTransition, smoothTransition,
      div_le_div_iff₀ (smoothTransition.pos_denom _) (smoothTransition.pos_denom _)]
    nlinarith [mul_le_mul (hg hab) (hg (sub_le_sub_left hab 1)) (expNegInvGlue.nonneg _)
      (expNegInvGlue.nonneg _)]
  have hstep : Monotone RibbonTangle.throughStep := fun a b hab =>
    hm (show 3 * a - 1 ≤ 3 * b - 1 by linarith)
  refine ⟨fun z => 2 * π * RibbonTangle.throughStep z,
    continuous_const.mul (RibbonTangle.contDiff_throughStep (n := 0)).continuous,
    hstep.const_mul (by positivity), ?_, ?_, fun b t s => ⟨_, rfl, ?_⟩⟩
  · dsimp only
    rw [RibbonTangle.throughStep_of_le (by norm_num), mul_zero]
  · dsimp only
    rw [RibbonTangle.throughStep_of_ge (by norm_num), mul_one]
  · rw [he]
    obtain ⟨a, d⟩ := x
    cases d <;> simp [along, ← RibbonTangle.stdTwistMap_coe, RibbonTangle.stdTwistMap,
      RibbonTangle.stdOffset, sgn] <;>
      constructor <;> ring

/-- Non-example. The vertical ribbon is not a full twist. -/
theorem not_isFullTwist_verticalOn (x : Lab × Bool) :
    ¬ IsFullTwist (TangleStacking.verticalOn [x]) x := by
  rintro ⟨-, -, -, e, he⟩
  have h := (TangleStacking.verticalOn_vertical [x] (e.symm 0) half 1).2
  rw [he, he] at h
  obtain ⟨a, d⟩ := x
  have h2 : (1 - 2⁻¹ : ℝ) = 1 / 2 := by norm_num
  have h3 : 2 * π * (1 / 2) = π := by ring
  have h4 : smoothTransition (1 / 2) = 1 / 2 := by
    have hp : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
    rw [smoothTransition, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      div_eq_iff (add_pos hp hp).ne']
    ring
  cases d <;> norm_num [along, RibbonTangle.stdTwistPoint, RibbonTangle.stdOffset, half, h2,
    h4, smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le, h3] at h

/-! ### Cups -/

/-- Example. Every letter has a cup. -/
theorem exists_cup (x : Lab × Bool) : ∃ K : RibbonTangle Lab, IsCup K x := exists_isCup x

/-- Property. It is unique up to isotopy. -/
theorem cup_isotopic (hK : IsCup K x) (hL : IsCup L x) : K.Isotopic L := IsDrawnBy.isotopic hK hL

/-- Property. With a downward letter on the left it is the standard cup of `RibbonTangleFunctor`. -/
theorem isCup_iff_isStdCup (a : Lab) : IsCup K (a, false) ↔
    K.source = [] ∧ K.target = [(a, false), (a, true)] ∧ K.IsStdCup :=
  ⟨fun ⟨hs, ht, ha, e, h⟩ => ⟨hs, ht, by simpa using Fintype.card_congr e, ha, h⟩,
    fun ⟨hs, ht, hb, ha, h⟩ => ⟨hs, ht, ha, finCongr hb, h⟩⟩

/-- Value. The ribbon lies in the plane `y = 0`. -/
theorem cup_flat (h : IsCup K x) (b : Fin K.bands) (p : I × I) :
    (K.toFun (.inl (b, p))).2.1 = 0 := by
  obtain ⟨-, -, -, e, he⟩ := h
  rw [he]
  rfl

/-- Value. The ribbon starts at the top, on the left if `x` is directed downwards. -/
theorem cup_start (h : IsCup K x) (b : Fin K.bands) :
    K.toFun (.inl (b, 0, half)) = (if x.2 then 1 else 0, 0, 1) := by
  obtain ⟨-, -, -, e, he⟩ := h
  rw [he]
  obtain ⟨a, d⟩ := x
  cases d <;> norm_num [along, RibbonTangle.stdCupPoint, RibbonTangle.stdOffset, half,
    RibbonTangle.stdDepth, RibbonTangle.stdStep, smoothTransition.zero_of_nonpos,
    smoothTransition.one_of_one_le]

/-- Non-example. A cap is not a cup. -/
theorem not_isCup_of_isCap (h : IsCap K x) : ¬ IsCup K y := fun h' =>
  List.cons_ne_nil _ _ (h.1.symm.trans h'.1)

/-! ### Caps -/

/-- Example. Every letter has a cap. -/
theorem exists_cap (x : Lab × Bool) : ∃ K : RibbonTangle Lab, IsCap K x := exists_isCap x

/-- Property. It is unique up to isotopy. -/
theorem cap_isotopic (hK : IsCap K x) (hL : IsCap L x) : K.Isotopic L := IsDrawnBy.isotopic hK hL

/-- Property. With a downward letter on the right it is the standard cap of
`RibbonTangleFunctor`. -/
theorem isCap_iff_isStdCap (a : Lab) : IsCap K (a, false) ↔
    K.source = [(a, true), (a, false)] ∧ K.target = [] ∧ K.IsStdCap :=
  ⟨fun ⟨hs, ht, ha, e, h⟩ => ⟨hs, ht, by simpa using Fintype.card_congr e, ha, h⟩,
    fun ⟨hs, ht, hb, ha, h⟩ => ⟨hs, ht, ha, finCongr hb, h⟩⟩

/-- Value. The ribbon lies in the plane `y = 0`. -/
theorem cap_flat (h : IsCap K x) (b : Fin K.bands) (p : I × I) :
    (K.toFun (.inl (b, p))).2.1 = 0 := by
  obtain ⟨-, -, -, e, he⟩ := h
  rw [he]
  rfl

/-- Non-example. A full twist is not a cap. -/
theorem not_isCap_of_isFullTwist (h : IsFullTwist K x) : ¬ IsCap K y := fun h' =>
  List.cons_ne_nil _ _ (h.2.1.symm.trans h'.2.1)

/-- Value. The ribbon starts at the bottom, on the left if `x` is directed downwards. -/
theorem cap_start (h : IsCap K x) (b : Fin K.bands) :
    K.toFun (.inl (b, 0, half)) = (if x.2 then 1 else 0, 0, 0) := by
  obtain ⟨-, -, -, e, he⟩ := h
  rw [he]
  obtain ⟨a, d⟩ := x
  cases d <;> norm_num [along, RibbonTangle.stdCapPoint, RibbonTangle.stdCupPoint,
    RibbonTangle.stdOffset, half, RibbonTangle.stdDepth, RibbonTangle.stdStep,
    smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le]

end ComparisonTheorems.RibbonTangleFunctor.ElementarySanity

end
