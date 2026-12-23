import Canon.Topology.Knot.Kontsevich.QTangle
import Canon.Topology.Knot.Kontsevich.QTangle.Widening.CheckBoundarySign
import Canon.Topology.Knot.Kontsevich.QTangle.Widening.FurtherChecks4
import Canon.Lemmas.Knot.TangleCrossing
import Canon.Lemmas.Knot.TangleStretch
import Canon.Lemmas.Knot.DiagramPieces
import Canon.Lemmas.Knot.MixedCrossing
import Canon.Lemmas.TangleSkeleton.InflectedStrand
import Canon.Lemmas.TangleSkeleton.InflectedBesideArc
import Canon.Lemmas.TangleSkeleton.MirrorCircle
import Canon.Topology.Knot.Tangle.Category.Widening.ExampleCrossingDiagram
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for the `n`-string configuration `X_n`
-/

namespace StringConfiguration.Sanity

open Set

/-- Example: the standard configuration, with the strings on the lines `x = 0, 1, …, n - 1`
between `t = 0` and `t = 1`. -/
def standard (n : ℕ) : StringConfiguration n where
  pos i := (i : ℕ)
  bottom := 0
  top := 1
  pos_strictMono := fun _ _ h => Nat.cast_lt.2 h
  bottom_lt_top := zero_lt_one

/-- The value of the example: the string `i` of the standard configuration is the path
`s ↦ (i, 1 - s)`, which runs down the line `x = i` from `t = 1` to `t = 0`. -/
theorem standard_string (n : ℕ) (i : Fin n) (s : unitInterval) :
    (standard n).string (i, s) = (((i : ℕ) : ℝ), 1 - (s : ℝ)) := by
  simp [StringConfiguration.string, standard]

variable {n : ℕ} (C : StringConfiguration n)

/-- The set `X_n` traced by the strings is the union of the `n` vertical segments: the points
`(x, t)` with `x = aᵢ` for some `i` and `b₁ ≤ t ≤ b₂`. -/
theorem range_string :
    range C.string = {q : ℝ × ℝ | (∃ i, q.1 = C.pos i) ∧ C.bottom ≤ q.2 ∧ q.2 ≤ C.top} := by
  have hbt := C.bottom_lt_top
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨i, s⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h0 := s.2.1
    have h1 := s.2.2
    refine ⟨⟨i, rfl⟩, ?_, ?_⟩
    · change C.bottom ≤ C.top - s * (C.top - C.bottom)
      nlinarith
    · change C.top - s * (C.top - C.bottom) ≤ C.top
      nlinarith
  · rintro ⟨⟨i, hi⟩, h0, h1⟩
    have hpos : 0 < C.top - C.bottom := sub_pos.2 hbt
    refine ⟨(i, ⟨(C.top - t) / (C.top - C.bottom), div_nonneg (sub_nonneg.2 h1) hpos.le,
      (div_le_one hpos).2 (by linarith)⟩), ?_⟩
    change (C.pos i, C.top - (C.top - t) / (C.top - C.bottom) * (C.top - C.bottom)) = (x, t)
    rw [div_mul_cancel₀ _ hpos.ne', sub_sub_cancel]
    exact Prod.ext hi.symm rfl

/-- Each string is an embedded segment and different strings are disjoint: the parametrisation
of `X_n` is injective. -/
theorem string_injective : Function.Injective C.string := by
  rintro ⟨i, s⟩ ⟨j, s'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hij : i = j := C.pos_strictMono.injective h1
  have hne : C.top - C.bottom ≠ 0 := (sub_pos.2 C.bottom_lt_top).ne'
  have hs : (s : ℝ) = s' := mul_right_cancel₀ hne (sub_right_injective h2)
  exact Prod.ext hij (Subtype.ext hs)

/-- The strings are oriented downwards: the string `i` starts on the upper line `t = b₂` and
ends on the lower line `t = b₁`, both on the vertical line `x = aᵢ`. -/
theorem string_zero_one (i : Fin n) :
    C.string (i, 0) = (C.pos i, C.top) ∧ C.string (i, 1) = (C.pos i, C.bottom) := by
  constructor <;> simp [StringConfiguration.string]

/-- Along each string the height `t` strictly decreases. -/
theorem string_snd_strictAnti (i : Fin n) :
    StrictAnti fun s : unitInterval => (C.string (i, s)).2 := by
  intro s s' h
  have hpos : 0 < C.top - C.bottom := sub_pos.2 C.bottom_lt_top
  have h' : (s : ℝ) < s' := h
  change C.top - s' * (C.top - C.bottom) < C.top - s * (C.top - C.bottom)
  nlinarith

/-- The strings are numbered in increasing order of their `x`-coordinate: the string `i` lies to
the left of the string `j` exactly when `i < j`. -/
theorem string_fst_lt_iff (i j : Fin n) (s s' : unitInterval) :
    (C.string (i, s)).1 < (C.string (j, s')).1 ↔ i < j :=
  C.pos_strictMono.lt_iff_lt

/-- Something that fails: two strings never lie on the same vertical line, and the two horizontal
lines never coincide. -/
theorem pos_ne_and_bottom_ne_top {i j : Fin n} (h : i ≠ j) :
    C.pos i ≠ C.pos j ∧ C.bottom ≠ C.top :=
  ⟨fun h' => h (C.pos_strictMono.injective h'), C.bottom_lt_top.ne⟩

/-- The strings are the connected components of `X_n`: the component of a point of the string
`i` in `X_n` is the whole string `i` and nothing else. -/
theorem connectedComponentIn_string (i : Fin n) (s : unitInterval) :
    connectedComponentIn (range C.string) (C.string (i, s)) =
      range fun s' : unitInterval => C.string (i, s') := by
  have hcont : Continuous fun s' : unitInterval => C.string (i, s') := by
    unfold StringConfiguration.string
    fun_prop
  apply Subset.antisymm
  · intro y hy
    have hyS : y ∈ range C.string := connectedComponentIn_subset _ _ hy
    obtain ⟨⟨j, s'⟩, rfl⟩ := hyS
    have hsub : Prod.fst '' connectedComponentIn (range C.string) (C.string (i, s)) ⊆
        range C.pos := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨⟨k, s''⟩, rfl⟩ := connectedComponentIn_subset _ _ hz
      exact ⟨k, rfl⟩
    have hpre : IsPreconnected
        (Prod.fst '' connectedComponentIn (range C.string) (C.string (i, s))) :=
      isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
    have hsing := Set.Countable.isTotallyDisconnected (countable_range C.pos) _ hsub hpre
    have hx : C.pos i ∈ Prod.fst '' connectedComponentIn (range C.string) (C.string (i, s)) :=
      ⟨_, mem_connectedComponentIn (mem_range_self _), rfl⟩
    have hy' : C.pos j ∈ Prod.fst '' connectedComponentIn (range C.string) (C.string (i, s)) :=
      ⟨_, hy, rfl⟩
    obtain rfl : j = i := C.pos_strictMono.injective (hsing hy' hx)
    exact ⟨s', rfl⟩
  · refine (isPreconnected_range hcont).subset_connectedComponentIn ⟨s, rfl⟩ ?_
    rintro _ ⟨s', rfl⟩
    exact ⟨(i, s'), rfl⟩

/-- The passage takes `n` positive; for `n = 0` the configuration has no string and `X_0` is
empty. -/
theorem range_string_zero (C : StringConfiguration 0) : range C.string = ∅ :=
  range_eq_empty_iff.2 ⟨fun p => p.1.elim0⟩

end StringConfiguration.Sanity

/-!
# Tests for tangle diagrams
-/

namespace TangleDiagramSanity

open Set Tangle

variable {X : TangleSkeleton}

/-! ### Over and under at a double point -/

/-- No point passes over itself. -/
theorem not_passesOver_self (T : Tangle X) (p : X.Point) : ¬ T.PassesOver p p :=
  fun h => lt_irrefl _ h.2

/-- At a double point only one of the two strands is the over strand. -/
theorem not_passesOver_symm (T : Tangle X) {p q : X.Point} (h : T.PassesOver p q) :
    ¬ T.PassesOver q p :=
  fun h' => lt_asymm h.2 h'.2

/-- Two different points of a tangle over one point of the plane are comparable: one of them
passes over the other, since a tangle is embedded. -/
theorem passesOver_or_passesOver (T : Tangle X) {p q : X.Point} (hne : p ≠ q)
    (h : T.projection p = T.projection q) : T.PassesOver p q ∨ T.PassesOver q p := by
  have hy : T.toFun p 1 ≠ T.toFun q 1 := fun hy => hne <| T.injective <| by
    have h0 : T.toFun p 0 = T.toFun q 0 := congrArg Prod.fst h
    have h2 : T.toFun p 2 = T.toFun q 2 := congrArg Prod.snd h
    ext i
    fin_cases i
    · exact h0
    · exact hy
    · exact h2
  rcases lt_or_gt_of_ne hy with hlt | hlt
  · exact Or.inl ⟨h, hlt⟩
  · exact Or.inr ⟨h.symm, hlt⟩

variable (c : ℝ) (hc : c ≠ 0) (hc1 : |c| ≤ 1)

/-- Example: in the crossing whose second strand is bowed away from the viewer (`c > 0`) the
middle `(3/2, 0, 1/2)` of the first strand passes over the middle `(3/2, c/4, 1/2)` of the
second. -/
theorem crossing_passesOver (h0 : 0 < c) :
    (crossing c hc hc1).PassesOver (.inr ((0 : Fin 2), half)) (.inr ((1 : Fin 2), half)) :=
  (crossing_over_iff_of_pos c hc hc1 h0 _ _).2 ⟨rfl, rfl⟩

/-- Non-example: with the second strand bowed away from the viewer, the middle of the second
strand does not pass over the middle of the first. -/
theorem crossing_not_passesOver (h0 : 0 < c) :
    ¬ (crossing c hc hc1).PassesOver (.inr ((1 : Fin 2), half)) (.inr ((0 : Fin 2), half)) :=
  not_passesOver_symm _ (crossing_passesOver c hc hc1 h0)

/-- The crossing with `c > 0` has exactly one pair of an over and an under point. -/
theorem crossing_passesOver_iff_of_pos (h0 : 0 < c) (p q : (TangleSkeleton.twist 2).Point) :
    (crossing c hc hc1).PassesOver p q ↔
      p = .inr ((0 : Fin 2), half) ∧ q = .inr ((1 : Fin 2), half) :=
  crossing_over_iff_of_pos c hc hc1 h0 p q

/-- The mirror image (`c < 0`, second strand bowed towards the viewer) has the opposite pair. -/
theorem crossing_passesOver_iff_of_neg (h0 : c < 0) (p q : (TangleSkeleton.twist 2).Point) :
    (crossing c hc hc1).PassesOver p q ↔
      p = .inr ((1 : Fin 2), half) ∧ q = .inr ((0 : Fin 2), half) :=
  crossing_over_iff_of_neg c hc hc1 h0 p q

/-! ### General position -/

/-- Example: the crossing is in general position with respect to the projection. The velocities
have vertical component `1`; the only double point is the image of the two middles, where the
projected velocities `(1, 1)` and `(-1, 1)` are independent. -/
theorem crossing_isInGeneralPosition : (crossing c hc hc1).IsInGeneralPosition := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨fun i => i.elim0, fun j s _ a => crossing_arc_regular c hc hc1 j s a,
    fun p q hpq => ?_, fun p q r hpq hqr => ?_⟩
  · rcases lt_or_gt_of_ne hc with h0 | h0
    · obtain ⟨rfl, rfl⟩ := (crossing_passesOver_iff_of_neg c hc hc1 h0 p q).1 hpq
      rw [crossing_velocity_one, crossing_velocity_zero]
      norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · obtain ⟨rfl, rfl⟩ := (crossing_passesOver_iff_of_pos c hc hc1 h0 p q).1 hpq
      rw [crossing_velocity_one, crossing_velocity_zero]
      norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · rcases lt_or_gt_of_ne hc with h0 | h0
    · obtain ⟨-, rfl⟩ := (crossing_passesOver_iff_of_neg c hc hc1 h0 p q).1 hpq
      obtain ⟨h, -⟩ := (crossing_passesOver_iff_of_neg c hc hc1 h0 _ r).1 hqr
      exact h01 (congrArg Prod.fst (Sum.inr.inj h))
    · obtain ⟨-, rfl⟩ := (crossing_passesOver_iff_of_pos c hc hc1 h0 p q).1 hpq
      obtain ⟨h, -⟩ := (crossing_passesOver_iff_of_pos c hc hc1 h0 _ r).1 hqr
      exact h01 (congrArg Prod.fst (Sum.inr.inj h)).symm

/-- Non-example: the circle seen edge-on is not in general position: at the point `1` its
velocity `(0, 1/4, 0)` points to the viewer, so the projection is not an immersion there. -/
theorem edgeOnCircle_not_isInGeneralPosition :
    ¬ TangleDiagramExamples.edgeOnCircle.IsInGeneralPosition := by
  intro h
  refine h.circ_regular ⟨0, Nat.one_pos⟩ 0 4 ?_
  have hf : (fun t => TangleDiagramExamples.edgeOnCircle.circ ⟨0, Nat.one_pos⟩ (Circle.exp t)) =
      fun t => !₂[1 / 2, Real.sin t / 4, 1 / 2 + Real.cos t / 4] := by
    funext t
    simp only [TangleDiagramExamples.edgeOnCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  rw [hf, (hasDerivAt_triple (hasDerivAt_const 0 (1 / 2 : ℝ))
    ((Real.hasDerivAt_sin 0).div_const 4)
    (((Real.hasDerivAt_cos 0).div_const 4).const_add (1 / 2))).deriv]
  ext i
  fin_cases i <;> simp

/-- In general position the projection has no triple point: of three points of the tangle over
one point of the plane two are equal. -/
theorem eq_or_eq_or_eq_of_isInGeneralPosition {T : Tangle X} (h : T.IsInGeneralPosition)
    {p q r : X.Point} (hpq : T.projection p = T.projection q)
    (hqr : T.projection q = T.projection r) : p = q ∨ q = r ∨ p = r := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨h1, h2, h3⟩ := hne
  rcases passesOver_or_passesOver T h1 hpq with a | a <;>
    rcases passesOver_or_passesOver T h2 hqr with b | b <;>
    rcases passesOver_or_passesOver T h3 (hpq.trans hqr) with d | d
  · exact h.no_triple p q r a b
  · exact h.no_triple p q r a b
  · exact h.no_triple p r q d b
  · exact h.no_triple r p q d a
  · exact h.no_triple q p r a d
  · exact h.no_triple q r p b d
  · exact h.no_triple r q p b a
  · exact h.no_triple r q p b a

/-- In general position the projection is an immersion along the arcs: the projected velocity
does not vanish. -/
theorem projection_velocity_ne_zero_of_isInGeneralPosition {T : Tangle X}
    (h : T.IsInGeneralPosition) (j : Fin X.arcs) (s : unitInterval) :
    (T.velocity (.inr (j, s)) 0, T.velocity (.inr (j, s)) 2) ≠ 0 := by
  intro h0
  have hx : deriv (T.arc j) s 0 = 0 := congrArg Prod.fst h0
  have hz : deriv (T.arc j) s 2 = 0 := congrArg Prod.snd h0
  have hy : deriv (T.arc j) s 1 ≠ 0 := fun hy => T.arc_deriv_ne_zero j s s.2 <| by
    ext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  refine h.arc_regular j s s.2 (deriv (T.arc j) s 1)⁻¹ ?_
  ext i
  fin_cases i
  · simp [hx]
  · simp [hy]
  · simp [hz]

/-! ### Tangles with the same diagram -/

/-- The identity reparametrisation of the components. -/
def idReparam (X : TangleSkeleton) : X.Reparam where
  circ := fun _ t => t
  arc := fun _ s => s
  circ_continuous := fun _ => continuous_id
  circ_strictMono := fun _ => strictMono_id
  circ_add := fun _ _ => rfl
  arc_continuous := fun _ => continuous_id
  arc_strictMono := fun _ => strictMono_id
  arc_zero := fun _ => rfl
  arc_one := fun _ => rfl

/-- The identity reparametrisation fixes every point of the skeleton. -/
theorem idReparam_toFun (p : X.Point) : (idReparam X).toFun p = p := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · show Sum.inl (i, Circle.exp (Complex.arg z)) = _
    rw [Circle.exp_arg]
  · show Sum.inr (j, projIcc 0 1 zero_le_one (s : ℝ)) = _
    rw [projIcc_val]

/-- A reparametrisation moves a point of an arc along its arc. -/
theorem reparam_toFun_inr (σ : X.Reparam) (j : Fin X.arcs) (s : unitInterval) :
    σ.toFun (.inr (j, s)) = .inr (j, projIcc 0 1 zero_le_one (σ.arc j s)) :=
  rfl

/-- A reparametrisation maps every arc onto itself. -/
theorem exists_reparam_toFun_inr (σ : X.Reparam) (j : Fin X.arcs) (t : unitInterval) :
    ∃ s : unitInterval, σ.toFun (.inr (j, s)) = .inr (j, t) := by
  have hsub : Icc (σ.arc j 0) (σ.arc j 1) ⊆ σ.arc j '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one (σ.arc_continuous j).continuousOn
  obtain ⟨s, hs, hst⟩ := hsub (by rw [σ.arc_zero, σ.arc_one]; exact t.2)
  refine ⟨⟨s, hs⟩, ?_⟩
  rw [reparam_toFun_inr]
  show Sum.inr (j, projIcc 0 1 zero_le_one (σ.arc j s)) = _
  rw [hst, projIcc_val]

/-- A reparametrisation keeps the orientation of every arc: it fixes each endpoint and preserves
the order of the points on the arc. -/
theorem reparam_arc_oriented (σ : X.Reparam) (j : Fin X.arcs) :
    σ.toFun (.inr (j, 0)) = .inr (j, 0) ∧ σ.toFun (.inr (j, 1)) = .inr (j, 1) ∧
      ∀ s t : unitInterval, s ≤ t →
        projIcc 0 1 zero_le_one (σ.arc j s) ≤ projIcc 0 1 zero_le_one (σ.arc j t) := by
  refine ⟨?_, ?_, fun s t h => monotone_projIcc _ ((σ.arc_strictMono j).monotone h)⟩
  · rw [reparam_toFun_inr]
    show Sum.inr (j, projIcc 0 1 zero_le_one (σ.arc j (0 : ℝ))) = _
    rw [σ.arc_zero, projIcc_left]
    rfl
  · rw [reparam_toFun_inr]
    show Sum.inr (j, projIcc 0 1 zero_le_one (σ.arc j (1 : ℝ))) = _
    rw [σ.arc_one, projIcc_right]
    rfl

/-- Every tangle has the same diagram as itself. -/
theorem sameDiagram_refl (T : Tangle X) : T.SameDiagram T :=
  ⟨rfl, idReparam X, funext fun p => by rw [Function.comp_apply, idReparam_toFun], fun p q => by
    rw [idReparam_toFun, idReparam_toFun]⟩

variable (c' : ℝ) (hc' : c' ≠ 0) (hc1' : |c'| ≤ 1)

/-- All the crossings `crossing c` have the same projection to the plane, mirror images
included. -/
theorem crossing_projection_eq (p : (TangleSkeleton.twist 2).Point) :
    (crossing c hc hc1).projection p = (crossing c' hc' hc1').projection p :=
  (scaleY_projection _ c hc hc1 p).trans (scaleY_projection _ c' hc' hc1' p).symm

/-- Two crossings bowed by different amounts are different tangles. -/
theorem crossing_ne (h : c ≠ c') : crossing c hc hc1 ≠ crossing c' hc' hc1' := by
  intro he
  have h1 := congrArg (fun T : Tangle (TangleSkeleton.twist 2) =>
    T.toFun (.inr ((1 : Fin 2), half)) 1) he
  simp only [crossing_toFun_apply_one] at h1
  simp [half] at h1
  norm_num at h1
  exact h h1

/-- Example: two crossings whose second strands are bowed away from the viewer, by any two
amounts, have the same diagram. -/
theorem crossing_sameDiagram (h0 : 0 < c) (h0' : 0 < c') :
    (crossing c hc hc1).SameDiagram (crossing c' hc' hc1') :=
  ⟨rfl, idReparam _, funext fun p => by
      rw [Function.comp_apply, idReparam_toFun]
      exact crossing_projection_eq c' hc' hc1' c hc hc1 p,
    fun p q => by
      rw [idReparam_toFun, idReparam_toFun, crossing_passesOver_iff_of_pos c' hc' hc1' h0',
        crossing_passesOver_iff_of_pos c hc hc1 h0]⟩

/-- Non-example: a crossing and its mirror image in the plane of the diagram have the same
projection and not the same diagram: the over strand differs. -/
theorem crossing_not_sameDiagram (h0 : 0 < c) (h0' : c' < 0) :
    ¬ (crossing c hc hc1).SameDiagram (crossing c' hc' hc1') := by
  rintro ⟨-, σ, -, h⟩
  have h1 := (h (.inr ((0 : Fin 2), half)) (.inr ((1 : Fin 2), half))).2
    (crossing_passesOver c hc hc1 h0)
  have h2 : (Sum.inr ((0 : Fin 2), projIcc 0 1 zero_le_one (σ.arc (0 : Fin 2) half)) :
      (TangleSkeleton.twist 2).Point) = .inr ((1 : Fin 2), half) :=
    ((crossing_passesOver_iff_of_neg c' hc' hc1' h0' _ _).1 h1).1
  exact absurd (congrArg Prod.fst (Sum.inr.inj h2)) (show (0 : Fin 2) ≠ 1 by decide)

/-! ### The type of tangle diagrams -/

/-- Whether the first strand of a two-strand diagram passes over the second somewhere: this
does not depend on the tangle representing the diagram. -/
def firstOverSecond : TangleDiagram (TangleSkeleton.twist 2) → Prop :=
  Quot.lift (fun T => ∃ s s', T.1.PassesOver (.inr ((0 : Fin 2), s)) (.inr ((1 : Fin 2), s')))
    fun T T' h => propext <| by
      obtain ⟨-, σ, -, hσ⟩ := h
      constructor
      · rintro ⟨s, s', hs⟩
        exact ⟨projIcc 0 1 zero_le_one (σ.arc (0 : Fin 2) s),
          projIcc 0 1 zero_le_one (σ.arc (1 : Fin 2) s'), (hσ _ _).2 hs⟩
      · rintro ⟨t, t', ht⟩
        obtain ⟨s, hs⟩ := exists_reparam_toFun_inr σ (0 : Fin 2) t
        obtain ⟨s', hs'⟩ := exists_reparam_toFun_inr σ (1 : Fin 2) t'
        rw [← hs, ← hs'] at ht
        exact ⟨s, s', (hσ _ _).1 ht⟩

/-- In the diagram of `crossing c` the first strand is the over strand exactly for `c > 0`. -/
theorem firstOverSecond_mk_crossing :
    firstOverSecond (TangleDiagram.mk
      ⟨crossing c hc hc1, crossing_isInGeneralPosition c hc hc1⟩) ↔ 0 < c := by
  show (∃ s s', (crossing c hc hc1).PassesOver (.inr ((0 : Fin 2), s))
    (.inr ((1 : Fin 2), s'))) ↔ _
  constructor
  · rintro ⟨s, s', h⟩
    by_contra hneg
    have h0 : c < 0 := lt_of_le_of_ne (not_lt.1 hneg) hc
    have h1 := ((crossing_passesOver_iff_of_neg c hc hc1 h0 _ _).1 h).1
    exact absurd (congrArg Prod.fst (Sum.inr.inj h1)) (show (0 : Fin 2) ≠ 1 by decide)
  · exact fun h0 => ⟨half, half, crossing_passesOver c hc hc1 h0⟩

/-- Example: the crossings bowed away from the viewer are one tangle diagram. -/
theorem mk_crossing_eq (h0 : 0 < c) (h0' : 0 < c') :
    TangleDiagram.mk ⟨crossing c hc hc1, crossing_isInGeneralPosition c hc hc1⟩ =
      TangleDiagram.mk ⟨crossing c' hc' hc1', crossing_isInGeneralPosition c' hc' hc1'⟩ :=
  Quot.sound (crossing_sameDiagram c hc hc1 c' hc' hc1' h0 h0')

/-- The crossing and its mirror image are two different tangle diagrams. -/
theorem mk_crossing_ne (h0 : 0 < c) (h0' : c' < 0) :
    TangleDiagram.mk ⟨crossing c hc hc1, crossing_isInGeneralPosition c hc hc1⟩ ≠
      TangleDiagram.mk ⟨crossing c' hc' hc1', crossing_isInGeneralPosition c' hc' hc1'⟩ := by
  intro h
  have h1 := (firstOverSecond_mk_crossing c hc hc1).2 h0
  rw [h] at h1
  exact absurd ((firstOverSecond_mk_crossing c' hc' hc1').1 h1) (not_lt.2 h0'.le)

/-- Every tangle diagram is the diagram of a tangle in general position. -/
theorem exists_mk_eq (D : TangleDiagram X) : ∃ T, TangleDiagram.mk T = D :=
  Quot.exists_rep D

/-! ### Tangle diagrams and the equivalence of the source -/

/-- The height of the strip of a tangle diagram: it does not depend on the tangle representing
the diagram. -/
def stripHeight : TangleDiagram X → ℝ :=
  Quot.lift (fun T => T.1.height) fun _ _ h => h.1

/-- The strip of the diagram of a tangle has the height of the tangle. -/
theorem stripHeight_mk (T : {T : Tangle X // T.IsInGeneralPosition}) :
    stripHeight (TangleDiagram.mk T) = T.1.height :=
  rfl

/-- Every tangle diagram is equivalent to itself, so that equal elements of `TangleDiagram X`
are equivalent diagrams in the sense of the source. -/
theorem equivalent_refl (D : TangleDiagram X) : D.Equivalent D := by
  obtain ⟨T, rfl⟩ := exists_mk_eq D
  refine ⟨T, T, idReparam X, Prod.fst, 1, rfl, rfl, one_pos, (one_mul _).symm, contDiff_fst,
    fun _ _ => by simp, fun _ => Function.surjective_id, fun p q => ?_⟩
  rw [idReparam_toFun, idReparam_toFun, one_mul]
  exact ⟨rfl, Iff.rfl⟩

/-- Move (b) of the source: a tangle and its image under the rescaling `(x, t) ↦ (x, b t)` of
the plane, `b > 0`, have equivalent diagrams. -/
theorem equivalent_mk_scaleT (T : Tangle X) (hT : T.IsInGeneralPosition) (b : ℝ) (hb : 0 < b) :
    (TangleDiagram.mk ⟨T, hT⟩).Equivalent
      (TangleDiagram.mk ⟨T.scaleT b hb, T.scaleT_isInGeneralPosition b hb hT⟩) :=
  ⟨⟨T, hT⟩, ⟨_, T.scaleT_isInGeneralPosition b hb hT⟩, idReparam X, Prod.fst, b, rfl, rfl, hb,
    rfl, contDiff_fst, fun _ _ => by simp, fun _ => Function.surjective_id, fun p q => by
      rw [idReparam_toFun, idReparam_toFun]
      exact ⟨T.scaleT_projection b hb p, T.scaleT_passesOver_iff b hb p q⟩⟩

/-- The equivalence of the source is coarser than equality in `TangleDiagram X`: for `b ≠ 1` a
tangle and its rescaled image, which have equivalent diagrams, give two different elements of
`TangleDiagram X`, whose strips have different heights. -/
theorem mk_scaleT_ne (T : Tangle X) (hT : T.IsInGeneralPosition) (b : ℝ) (hb : 0 < b)
    (hb1 : b ≠ 1) :
    TangleDiagram.mk ⟨T, hT⟩ ≠
      TangleDiagram.mk ⟨T.scaleT b hb, T.scaleT_isInGeneralPosition b hb hT⟩ := by
  intro h
  have h1 : T.height = b * T.height := congrArg stripHeight h
  have h2 : (1 - b) * T.height = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hb1 (by linarith)
  · exact T.height_pos.ne' h3

/-- A diagram knows its strip: tangles in strips of different heights never have one diagram. -/
theorem mk_ne_of_height_ne (T T' : {T : Tangle X // T.IsInGeneralPosition})
    (h : T.1.height ≠ T'.1.height) : TangleDiagram.mk T ≠ TangleDiagram.mk T' :=
  fun e => h (congrArg stripHeight e)

/-- Example: the crossing stretched to twice its height has a diagram equivalent to that of the
crossing and different from it. -/
theorem mk_crossing_scaleT :
    (TangleDiagram.mk ⟨crossing c hc hc1, crossing_isInGeneralPosition c hc hc1⟩).Equivalent
        (TangleDiagram.mk ⟨(crossing c hc hc1).scaleT 2 two_pos,
          (crossing c hc hc1).scaleT_isInGeneralPosition 2 two_pos
            (crossing_isInGeneralPosition c hc hc1)⟩) ∧
      TangleDiagram.mk ⟨crossing c hc hc1, crossing_isInGeneralPosition c hc hc1⟩ ≠
        TangleDiagram.mk ⟨(crossing c hc hc1).scaleT 2 two_pos,
          (crossing c hc hc1).scaleT_isInGeneralPosition 2 two_pos
            (crossing_isInGeneralPosition c hc hc1)⟩ :=
  ⟨equivalent_mk_scaleT _ _ 2 two_pos, mk_scaleT_ne _ _ 2 two_pos (by norm_num)⟩

/-! ### The symbols on the boundary lines -/

/-- The two strands of the crossing run upwards: the vertical component of the velocity is `1`
at every point, in particular at the four ends, where the tangent points upward. -/
theorem crossing_velocity_two (j : Fin 2) (s : unitInterval) :
    (crossing c hc hc1).velocity (.inr (j, s)) 2 = 1 :=
  deriv_crossing_arc_two c hc hc1 j s

/-- Example: the two symbols on the top line of the crossing, whose strands arrive there
running upwards, are `-`, `-`. -/
theorem twist_topWord : (TangleSkeleton.twist 2).topWord = FreeMonoid.ofList [-1, -1] :=
  congrArg FreeMonoid.ofList (List.ofFn_const 2 (-1))

/-- Example: the two symbols on the bottom line of the crossing, whose strands leave it running
upwards, are `-`, `-`. -/
theorem twist_bottomWord : (TangleSkeleton.twist 2).bottomWord = FreeMonoid.ofList [-1, -1] :=
  congrArg FreeMonoid.ofList (List.ofFn_const 2 (-1))

/-- A skeleton with one arc, which starts at the left point of the bottom line and ends at the
right point of the bottom line. -/
def capSkeleton : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 0
  bottom := 2
  ends :=
    { toFun := fun p => .inr (if p.2 then 1 else 0)
      invFun := Sum.elim Fin.elim0 fun k => (0, decide (k = 1))
      left_inv := by
        rintro ⟨i, b⟩
        fin_cases i
        cases b <;> rfl
      right_inv := by
        rintro (k | k)
        · exact k.elim0
        · fin_cases k <;> rfl }

/-- There is no symbol on the top line of the cap. -/
theorem capSkeleton_topWord : capSkeleton.topWord = 1 :=
  rfl

/-- On the bottom line the arc of the cap leaves its starting point upwards, symbol `-`, and
arrives at its end point downwards, symbol `+`. -/
theorem capSkeleton_bottomWord : capSkeleton.bottomWord = FreeMonoid.ofList [-1, 1] :=
  rfl

/-- The skeleton of the cap turned upside down: one arc, which starts at the left point of the
top line and ends at the right point of the top line. -/
def cupSkeleton : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 2
  bottom := 0
  ends :=
    { toFun := fun p => .inl (if p.2 then 1 else 0)
      invFun := Sum.elim (fun k => (0, decide (k = 1))) Fin.elim0
      left_inv := by
        rintro ⟨i, b⟩
        fin_cases i
        cases b <;> rfl
      right_inv := by
        rintro (k | k)
        · fin_cases k <;> rfl
        · exact k.elim0 }

/-- On the top line the arc of the cup leaves its starting point downwards, symbol `+`, and
arrives at its end point upwards, symbol `-`. -/
theorem cupSkeleton_topWord : cupSkeleton.topWord = FreeMonoid.ofList [1, -1] :=
  rfl

/-- There is no symbol on the bottom line of the cup. -/
theorem cupSkeleton_bottomWord : cupSkeleton.bottomWord = 1 :=
  rfl

/-- The top line carries one symbol for each of its points. -/
theorem length_topWord (X : TangleSkeleton) : X.topWord.toList.length = X.top :=
  List.length_ofFn

/-- The bottom line carries one symbol for each of its points. -/
theorem length_bottomWord (X : TangleSkeleton) : X.bottomWord.toList.length = X.bottom :=
  List.length_ofFn

/-- The symbol at a point of the top line is `+` exactly when an arc starts there. -/
theorem topWord_getElem? (X : TangleSkeleton) (k : Fin X.top) :
    X.topWord.toList[k.val]? = some 1 ↔ (X.ends.symm (.inl k)).2 = false := by
  show (List.ofFn _)[k.val]? = some 1 ↔ _
  rw [List.getElem?_ofFn]
  rcases h : (X.ends.symm (.inl k)).2 with _ | _ <;> simp [h]

/-- The symbol at a point of the bottom line is `+` exactly when an arc ends there. -/
theorem bottomWord_getElem? (X : TangleSkeleton) (k : Fin X.bottom) :
    X.bottomWord.toList[k.val]? = some 1 ↔ (X.ends.symm (.inr k)).2 = true := by
  show (List.ofFn _)[k.val]? = some 1 ↔ _
  rw [List.getElem?_ofFn]
  rcases h : (X.ends.symm (.inr k)).2 with _ | _ <;> simp [h]

/-! ### The rule of the source for the symbols -/

/-- The point of the skeleton at the `k`-th point of the top line: the end of the arc that is
attached there. -/
def topEnd (X : TangleSkeleton) (k : Fin X.top) : X.Point :=
  .inr ((X.ends.symm (.inl k)).1, if (X.ends.symm (.inl k)).2 then 1 else 0)

/-- The point of the skeleton at the `k`-th point of the bottom line: the end of the arc that
is attached there. -/
def bottomEnd (X : TangleSkeleton) (k : Fin X.bottom) : X.Point :=
  .inr ((X.ends.symm (.inr k)).1, if (X.ends.symm (.inr k)).2 then 1 else 0)

/-- The parameter of an end of an arc, as a real number. -/
theorem coe_ite_unitInterval (b : Bool) :
    ((if b then 1 else 0 : unitInterval) : ℝ) = if b then 1 else 0 := by
  cases b <;> rfl

/-- In a tangle the end at the `k`-th point of the top line lies on the top line `t = h`, at
the `k`-th marked abscissa. -/
theorem projection_topEnd (T : Tangle X) (k : Fin X.top) :
    T.projection (topEnd X k) = (T.topX k, T.height) := by
  have h := T.arc_end (X.ends.symm (.inl k)).1 (X.ends.symm (.inl k)).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply, Sum.elim_inl] at h
  have h' : T.toFun (topEnd X k) = !₂[T.topX k, 0, T.height] := by
    rw [← h]
    show T.arc _ ((if _ then 1 else 0 : unitInterval) : ℝ) = _
    rw [coe_ite_unitInterval]
  simp [Tangle.projection, h']

/-- In a tangle the end at the `k`-th point of the bottom line lies on the bottom line `t = 0`,
at the `k`-th marked abscissa. -/
theorem projection_bottomEnd (T : Tangle X) (k : Fin X.bottom) :
    T.projection (bottomEnd X k) = (T.bottomX k, 0) := by
  have h := T.arc_end (X.ends.symm (.inr k)).1 (X.ends.symm (.inr k)).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply, Sum.elim_inr] at h
  have h' : T.toFun (bottomEnd X k) = !₂[T.bottomX k, 0, 0] := by
    rw [← h]
    show T.arc _ ((if _ then 1 else 0 : unitInterval) : ℝ) = _
    rw [coe_ite_unitInterval]
  simp [Tangle.projection, h']

/-- The points of the top line are numbered from left to right. -/
theorem projection_topEnd_lt_iff (T : Tangle X) (k k' : Fin X.top) :
    (T.projection (topEnd X k)).1 < (T.projection (topEnd X k')).1 ↔ k < k' := by
  rw [projection_topEnd, projection_topEnd]
  exact T.topX_strictMono.lt_iff_lt

/-- The points of the bottom line are numbered from left to right. -/
theorem projection_bottomEnd_lt_iff (T : Tangle X) (k k' : Fin X.bottom) :
    (T.projection (bottomEnd X k)).1 < (T.projection (bottomEnd X k')).1 ↔ k < k' := by
  rw [projection_bottomEnd, projection_bottomEnd]
  exact T.bottomX_strictMono.lt_iff_lt

/-- The symbol at a point of the top line is `-` exactly when an arc ends there. -/
theorem topWord_getElem?_neg_one (X : TangleSkeleton) (k : Fin X.top) :
    X.topWord.toList[k.val]? = some (-1) ↔ (X.ends.symm (.inl k)).2 = true := by
  show (List.ofFn _)[k.val]? = some (-1) ↔ _
  rw [List.getElem?_ofFn]
  rcases h : (X.ends.symm (.inl k)).2 with _ | _ <;> simp [h]

/-- The symbol at a point of the bottom line is `-` exactly when an arc starts there. -/
theorem bottomWord_getElem?_neg_one (X : TangleSkeleton) (k : Fin X.bottom) :
    X.bottomWord.toList[k.val]? = some (-1) ↔ (X.ends.symm (.inr k)).2 = false := by
  show (List.ofFn _)[k.val]? = some (-1) ↔ _
  rw [List.getElem?_ofFn]
  rcases h : (X.ends.symm (.inr k)).2 with _ | _ <;> simp [h]

/-- The vertical component of the tangent of a tangle at its `k`-th point on the top line is
negative exactly when the arc attached there starts there. -/
theorem velocity_topEnd_neg_iff (T : Tangle X) (k : Fin X.top)
    (h : T.velocity (topEnd X k) 2 ≠ 0) :
    T.velocity (topEnd X k) 2 < 0 ↔ (X.ends.symm (.inl k)).2 = false := by
  have hv : T.velocity (topEnd X k) = deriv (T.arc (X.ends.symm (.inl k)).1)
      (if (X.ends.symm (.inl k)).2 then 1 else 0) := by
    show deriv _ ((if _ then 1 else 0 : unitInterval) : ℝ) = _
    rw [coe_ite_unitInterval]
  rw [hv] at h ⊢
  exact (T.deriv_arc_boundary_sign _ _ h).1 k (by rw [Prod.mk.eta, Equiv.apply_symm_apply])

/-- The vertical component of the tangent of a tangle at its `k`-th point on the bottom line is
negative exactly when the arc attached there ends there. -/
theorem velocity_bottomEnd_neg_iff (T : Tangle X) (k : Fin X.bottom)
    (h : T.velocity (bottomEnd X k) 2 ≠ 0) :
    T.velocity (bottomEnd X k) 2 < 0 ↔ (X.ends.symm (.inr k)).2 = true := by
  have hv : T.velocity (bottomEnd X k) = deriv (T.arc (X.ends.symm (.inr k)).1)
      (if (X.ends.symm (.inr k)).2 then 1 else 0) := by
    show deriv _ ((if _ then 1 else 0 : unitInterval) : ℝ) = _
    rw [coe_ite_unitInterval]
  rw [hv] at h ⊢
  exact (T.deriv_arc_boundary_sign _ _ h).2 k (by rw [Prod.mk.eta, Equiv.apply_symm_apply])

/-- The rule of the source on the top line: in a tangle whose tangent at the `k`-th point of
the top line is not horizontal, the `k`-th symbol of the top word is `+` exactly when that
tangent points downwards. -/
theorem topWord_getElem?_eq_one_iff (T : Tangle X) (k : Fin X.top)
    (h : T.velocity (topEnd X k) 2 ≠ 0) :
    X.topWord.toList[k.val]? = some 1 ↔ T.velocity (topEnd X k) 2 < 0 :=
  (topWord_getElem? X k).trans (velocity_topEnd_neg_iff T k h).symm

/-- The rule of the source on the top line: in a tangle whose tangent at the `k`-th point of
the top line is not horizontal, the `k`-th symbol of the top word is `-` exactly when that
tangent points upwards. -/
theorem topWord_getElem?_eq_neg_one_iff (T : Tangle X) (k : Fin X.top)
    (h : T.velocity (topEnd X k) 2 ≠ 0) :
    X.topWord.toList[k.val]? = some (-1) ↔ 0 < T.velocity (topEnd X k) 2 := by
  rw [topWord_getElem?_neg_one, ← not_iff_not, not_lt, Bool.not_eq_true,
    ← velocity_topEnd_neg_iff T k h]
  exact ⟨fun h' => h'.le, fun h' => lt_of_le_of_ne h' h⟩

/-- The rule of the source on the bottom line: in a tangle whose tangent at the `k`-th point of
the bottom line is not horizontal, the `k`-th symbol of the bottom word is `+` exactly when
that tangent points downwards. -/
theorem bottomWord_getElem?_eq_one_iff (T : Tangle X) (k : Fin X.bottom)
    (h : T.velocity (bottomEnd X k) 2 ≠ 0) :
    X.bottomWord.toList[k.val]? = some 1 ↔ T.velocity (bottomEnd X k) 2 < 0 :=
  (bottomWord_getElem? X k).trans (velocity_bottomEnd_neg_iff T k h).symm

/-- The rule of the source on the bottom line: in a tangle whose tangent at the `k`-th point of
the bottom line is not horizontal, the `k`-th symbol of the bottom word is `-` exactly when
that tangent points upwards. -/
theorem bottomWord_getElem?_eq_neg_one_iff (T : Tangle X) (k : Fin X.bottom)
    (h : T.velocity (bottomEnd X k) 2 ≠ 0) :
    X.bottomWord.toList[k.val]? = some (-1) ↔ 0 < T.velocity (bottomEnd X k) 2 := by
  rw [bottomWord_getElem?_neg_one, ← not_iff_not, not_lt, Bool.not_eq_false,
    ← velocity_bottomEnd_neg_iff T k h]
  exact ⟨fun h' => h'.le, fun h' => lt_of_le_of_ne h' h⟩

/-- Example: at each of the two points of the top line of the crossing the tangent points
upwards and the symbol is `-`. -/
theorem crossing_topWord_getElem? (k : Fin (TangleSkeleton.twist 2).top) :
    0 < (crossing c hc hc1).velocity (topEnd _ k) 2 ∧
      (TangleSkeleton.twist 2).topWord.toList[k.val]? = some (-1) := by
  have h : (crossing c hc hc1).velocity (topEnd _ k) 2 = 1 := crossing_velocity_two c hc hc1 _ _
  exact ⟨by rw [h]; exact one_pos,
    (topWord_getElem?_eq_neg_one_iff _ k (by rw [h]; exact one_ne_zero)).2
      (by rw [h]; exact one_pos)⟩

/-- Example: at each of the two points of the bottom line of the crossing the tangent points
upwards and the symbol is `-`. -/
theorem crossing_bottomWord_getElem? (k : Fin (TangleSkeleton.twist 2).bottom) :
    0 < (crossing c hc hc1).velocity (bottomEnd _ k) 2 ∧
      (TangleSkeleton.twist 2).bottomWord.toList[k.val]? = some (-1) := by
  have h : (crossing c hc hc1).velocity (bottomEnd _ k) 2 = 1 :=
    crossing_velocity_two c hc hc1 _ _
  exact ⟨by rw [h]; exact one_pos,
    (bottomWord_getElem?_eq_neg_one_iff _ k (by rw [h]; exact one_ne_zero)).2
      (by rw [h]; exact one_pos)⟩

/-- The vertical strand of height `1` that runs down from the top line to the bottom line. -/
noncomputable def downStrand : Tangle (TangleSkeleton.signedStrands [-1]) :=
  Tangle.signedStrands [-1] 1 one_pos

/-- The strand running down has velocity `(0, 0, -1)`: its tangent points downwards at every
point. -/
theorem downStrand_velocity_two (p : (TangleSkeleton.signedStrands [-1]).Point) :
    downStrand.velocity p 2 = -1 := by
  rcases p with ⟨i, -⟩ | ⟨j, s⟩
  · exact i.elim0
  · have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
    have harc : downStrand.arc j = fun t : ℝ => !₂[(j.val : ℝ) + 1, 0, 1 * (1 - t)] := by
      funext t
      fin_cases j
      show !₂[_, 0, if (-1 : ℤˣ) = 1 then _ else _] = _
      rw [if_neg hne]
    show deriv (downStrand.arc j) s 2 = -1
    rw [harc, (hasDerivAt_triple (hasDerivAt_const (s : ℝ) ((j.val : ℝ) + 1))
      (hasDerivAt_const (s : ℝ) (0 : ℝ))
      (((hasDerivAt_id' (s : ℝ)).const_sub 1).const_mul 1)).deriv]
    simp

/-- Example: the symbol on the top line of the strand running down, whose tangent there points
downwards, is `+`. -/
theorem downStrand_topWord :
    (TangleSkeleton.signedStrands [-1]).topWord = FreeMonoid.of 1 ∧
      ∀ k, downStrand.velocity (topEnd _ k) 2 < 0 :=
  ⟨rfl, fun k => by rw [downStrand_velocity_two]; exact neg_one_lt_zero⟩

/-- Example: the symbol on the bottom line of the strand running down, whose tangent there
points downwards, is `+`. -/
theorem downStrand_bottomWord :
    (TangleSkeleton.signedStrands [-1]).bottomWord = FreeMonoid.of 1 ∧
      ∀ k, downStrand.velocity (bottomEnd _ k) 2 < 0 :=
  ⟨rfl, fun k => by rw [downStrand_velocity_two]; exact neg_one_lt_zero⟩

/-- The symbols on the top line are the opposites of the signs `TangleSkeleton.topSign` of the
category of tangles, where an end point has sign `1` when its arc points upwards there. -/
theorem topWord_eq_neg_topSign (X : TangleSkeleton) :
    X.topWord = FreeMonoid.ofList (List.ofFn fun k => -X.topSign k) := by
  unfold TangleSkeleton.topWord TangleSkeleton.topSign
  congr 2
  funext k
  split_ifs <;> simp

/-- The symbols on the bottom line are the opposites of the signs `TangleSkeleton.bottomSign`
of the category of tangles, where an end point has sign `1` when its arc points upwards there. -/
theorem bottomWord_eq_neg_bottomSign (X : TangleSkeleton) :
    X.bottomWord = FreeMonoid.ofList (List.ofFn fun k => -X.bottomSign k) := by
  unfold TangleSkeleton.bottomWord TangleSkeleton.bottomSign
  congr 2
  funext k
  split_ifs <;> simp

/-! ### The picture of a tangle diagram -/

/-- The picture of a tangle diagram: the image of the tangle in the `(x, t)`-plane. It does not
depend on the tangle representing the diagram, since a reparametrisation of the components is
onto. -/
def picture : TangleDiagram X → Set (ℝ × ℝ) :=
  Quot.lift (fun T => range T.1.projection) fun T T' h => by
    obtain ⟨-, σ, hσ, -⟩ := h
    obtain ⟨ρ, hρ⟩ := QTangleFurtherChecks4.exists_reparam_inv σ
    show range T.1.projection = range T'.1.projection
    rw [← hσ]
    exact Function.Surjective.range_comp (fun p => ⟨ρ.toFun p, (hρ p).2⟩) _

/-- The picture of the diagram of a tangle is the image of its projection: equal diagrams have
equal pictures. -/
theorem picture_mk (T : {T : Tangle X // T.IsInGeneralPosition}) :
    picture (TangleDiagram.mk T) = range T.1.projection :=
  rfl

open TangleDiagramExamples in
/-- The point of the bent strand `s ↦ (1 + sin u · s (1 - s), 0, s)` at the parameter `s`. -/
theorem bentStrand_toFun (u : ℝ) (j : Fin (TangleSkeleton.twist 1).arcs) (s : unitInterval) :
    (bentStrand u).toFun (.inr (j, s)) = !₂[1 + Real.sin u * (s * (1 - s)), 0, s] :=
  rfl

open TangleDiagramExamples in
/-- No point of a bent strand passes over another: the strand lies in the plane `y = 0`. -/
theorem bentStrand_not_passesOver (u : ℝ) (p q : (TangleSkeleton.twist 1).Point) :
    ¬ (bentStrand u).PassesOver p q := by
  rintro ⟨-, h⟩
  rcases p with ⟨i, -⟩ | ⟨j, s⟩
  · exact i.elim0
  rcases q with ⟨i, -⟩ | ⟨j', s'⟩
  · exact i.elim0
  rw [bentStrand_toFun, bentStrand_toFun] at h
  simp at h

open TangleDiagramExamples in
/-- Example: every bent strand is in general position. Its velocity `(sin u · (1 - 2 s), 0, 1)`
is never along the line of sight, and it has no double point. -/
theorem bentStrand_isInGeneralPosition (u : ℝ) : (bentStrand u).IsInGeneralPosition where
  circ_regular i := i.elim0
  arc_regular j s _ c h := by
    have hd : deriv ((bentStrand u).arc j) s =
        !₂[Real.sin u * (1 * (1 - s) + s * -1), 0, 1] := (hasDerivAt_bentArc u s).deriv
    rw [hd] at h
    have h1 := congrArg (· 1) h
    simp at h1
  transverse p q h := absurd h (bentStrand_not_passesOver u p q)
  no_triple p q r h := absurd h (bentStrand_not_passesOver u p q)

open TangleDiagramExamples in
/-- Non-example: the straight strand and the strand bowed sideways are two different tangle
diagrams, although they have the same strip, the same end points and no crossing: their pictures
differ at the height `1/2`, where the first passes through `(1, 1/2)` and the second through
`(5/4, 1/2)`. A relation that compares heights and crossings only would identify them. -/
theorem mk_bentStrand_ne :
    TangleDiagram.mk ⟨bentStrand 0, bentStrand_isInGeneralPosition 0⟩ ≠
      TangleDiagram.mk ⟨bentStrand (Real.pi / 2), bentStrand_isInGeneralPosition _⟩ := by
  intro h
  have hp := congrArg picture h
  rw [picture_mk, picture_mk] at hp
  have hmem : ((1 : ℝ), (1 / 2 : ℝ)) ∈ range (bentStrand 0).projection :=
    ⟨.inr ((⟨0, Nat.one_pos⟩ : Fin (TangleSkeleton.twist 1).arcs), Tangle.half), by
      show ((bentStrand 0).toFun _ 0, (bentStrand 0).toFun _ 2) = _
      rw [bentStrand_toFun]
      simp [Tangle.half]⟩
  rw [hp] at hmem
  obtain ⟨p, hp'⟩ := hmem
  rcases p with ⟨i, -⟩ | ⟨j, s⟩
  · exact i.elim0
  have e : ((bentStrand (Real.pi / 2)).toFun (.inr (j, s)) 0,
      (bentStrand (Real.pi / 2)).toFun (.inr (j, s)) 2) = ((1 : ℝ), (1 / 2 : ℝ)) := hp'
  rw [bentStrand_toFun, Real.sin_pi_div_two] at e
  have e1 : 1 + 1 * ((s : ℝ) * (1 - s)) = 1 := congrArg Prod.fst e
  have e2 : (s : ℝ) = 1 / 2 := congrArg Prod.snd e
  rw [e2] at e1
  norm_num at e1

open TangleDiagramExamples in
/-- Non-example: the straight strand and the bowed strand do not have the same diagram. -/
theorem bentStrand_not_sameDiagram :
    ¬ (bentStrand 0).SameDiagram (bentStrand (Real.pi / 2)) := fun h =>
  mk_bentStrand_ne (Quot.sound h)

/-! ### One diagram, two parametrisations -/

/-- The map `s ↦ (s³ + s) / 2` is strictly increasing on the line; it fixes `0` and `1` and is
not the identity between them. -/
theorem strictMono_speed : StrictMono fun s : ℝ => (s ^ 3 + s) / 2 := fun a b hab => by
  have h3 : a ^ 3 < b ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) hab
  show (a ^ 3 + a) / 2 < (b ^ 3 + b) / 2
  linarith

/-- The curve `s ↦ (1, 0, (s³ + s) / 2)` has the velocity `(0, 0, (3 s² + 1) / 2)`. -/
theorem hasDerivAt_spedArc (s : ℝ) :
    HasDerivAt (fun s : ℝ => !₂[(1 : ℝ), 0, (s ^ 3 + s) / 2])
      !₂[0, 0, (3 * s ^ 2 + 1) / 2] s := by
  refine (Tangle.hasDerivAt_triple (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_const s (0 : ℝ))
    (((hasDerivAt_pow 3 s).add (hasDerivAt_id' s)).div_const 2)).congr_deriv ?_
  norm_num

/-- The straight strand from `(1, 0, 0)` to `(1, 0, 1)`, run through at the speed of
`s ↦ (s³ + s) / 2` and not at constant speed. -/
noncomputable def spedStrand : Tangle (TangleSkeleton.twist 1) where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ i := i.elim0
  arc _ s := !₂[1, 0, (s ^ 3 + s) / 2]
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s _ h := by
    rw [(hasDerivAt_spedArc s).deriv] at h
    have h2 : (3 * s ^ 2 + 1) / 2 = 0 := congrArg (· 2) h
    nlinarith [sq_nonneg s]
  injective := by
    rintro (⟨i, _⟩ | ⟨j, s, hs⟩) (⟨i', _⟩ | ⟨j', s', hs'⟩) h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) j j'
    have h2 : (s ^ 3 + s) / 2 = (s' ^ 3 + s') / 2 := congrArg (· 2) h
    obtain rfl : s = s' := strictMono_speed.injective h2
    rfl
  topX _ := 1
  bottomX _ := 1
  topX_strictMono a b h :=
    absurd h (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
  bottomX_strictMono a b h :=
    absurd h (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
  topX_mem _ := ⟨one_pos, one_lt_two⟩
  bottomX_mem _ := ⟨one_pos, one_lt_two⟩
  arc_end j b := by
    cases b
    · show !₂[(1 : ℝ), 0, ((0 : ℝ) ^ 3 + 0) / 2] = !₂[1, 0, 0]
      norm_num
    · show !₂[(1 : ℝ), 0, ((1 : ℝ) ^ 3 + 1) / 2] = !₂[1, 0, 1]
      norm_num
  circ_mem i := i.elim0
  arc_mem _ s hs := by
    obtain ⟨h0, h1⟩ := hs
    have h3 : 0 < s ^ 3 := by positivity
    have h4 : s ^ 3 < 1 := by nlinarith [mul_pos h0 h0, mul_pos h0 (sub_pos.2 h1)]
    simp only [tangleBoxInterior, mem_ofPred_eq, mem_Ioo, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The point of the sped strand at the parameter `s`. -/
theorem spedStrand_toFun (j : Fin (TangleSkeleton.twist 1).arcs) (s : unitInterval) :
    spedStrand.toFun (.inr (j, s)) = !₂[1, 0, ((s : ℝ) ^ 3 + s) / 2] :=
  rfl

/-- No point of the sped strand passes over another: the strand lies in the plane `y = 0`. -/
theorem spedStrand_not_passesOver (p q : (TangleSkeleton.twist 1).Point) :
    ¬ spedStrand.PassesOver p q := by
  rintro ⟨-, h⟩
  rcases p with ⟨i, -⟩ | ⟨j, s⟩
  · exact i.elim0
  rcases q with ⟨i, -⟩ | ⟨j', s'⟩
  · exact i.elim0
  rw [spedStrand_toFun, spedStrand_toFun] at h
  simp at h

/-- The sped strand is in general position. -/
theorem spedStrand_isInGeneralPosition : spedStrand.IsInGeneralPosition where
  circ_regular i := i.elim0
  arc_regular j s _ c h := by
    have hd : deriv (spedStrand.arc j) s = !₂[0, 0, (3 * s ^ 2 + 1) / 2] :=
      (hasDerivAt_spedArc s).deriv
    rw [hd] at h
    have h1 := congrArg (· 1) h
    simp at h1
  transverse p q h := absurd h (spedStrand_not_passesOver p q)
  no_triple p q r h := absurd h (spedStrand_not_passesOver p q)

/-- The reparametrisation `s ↦ (s³ + s) / 2` of the one arc. -/
noncomputable def speedReparam : (TangleSkeleton.twist 1).Reparam where
  circ i := i.elim0
  arc _ s := (s ^ 3 + s) / 2
  circ_continuous i := i.elim0
  circ_strictMono i := i.elim0
  circ_add i := i.elim0
  arc_continuous _ := by fun_prop
  arc_strictMono _ := strictMono_speed
  arc_zero _ := by norm_num
  arc_one _ := by norm_num

/-- The sped strand and the straight strand at constant speed are two tangles: their middle
parameters give the heights `5/16` and `1/2`. -/
theorem spedStrand_ne : spedStrand ≠ TangleDiagramExamples.bentStrand 0 := by
  intro h
  have h1 := congrArg (fun T : Tangle (TangleSkeleton.twist 1) =>
    T.toFun (.inr ((⟨0, Nat.one_pos⟩ : Fin (TangleSkeleton.twist 1).arcs), Tangle.half)) 2) h
  simp only [spedStrand_toFun, bentStrand_toFun] at h1
  have h2 : (((Tangle.half : unitInterval) : ℝ) ^ 3 + (Tangle.half : unitInterval)) / 2 =
      (Tangle.half : unitInterval) := h1
  simp only [Tangle.half] at h2
  norm_num at h2

/-- Example: the sped strand and the straight strand at constant speed have the same diagram,
by the reparametrisation `s ↦ (s³ + s) / 2`, which is not the identity
(`speedReparam_toFun_ne`). -/
theorem spedStrand_sameDiagram :
    spedStrand.SameDiagram (TangleDiagramExamples.bentStrand 0) := by
  refine ⟨rfl, speedReparam, funext fun p => ?_, fun p q => ?_⟩
  · rcases p with ⟨i, -⟩ | ⟨j, s⟩
    · exact i.elim0
    have hm : ((s : ℝ) ^ 3 + s) / 2 ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h0, h1⟩ := s.2
      have h3 : 0 ≤ (s : ℝ) ^ 3 := by positivity
      have h4 : (s : ℝ) ^ 3 ≤ 1 := pow_le_one₀ h0 h1
      constructor <;> linarith
    have ht : speedReparam.toFun (.inr (j, s)) = .inr (j, ⟨((s : ℝ) ^ 3 + s) / 2, hm⟩) := by
      rw [reparam_toFun_inr]
      exact congrArg (fun t => Sum.inr (j, t)) (projIcc_of_mem zero_le_one hm)
    rw [Function.comp_apply, ht]
    show ((TangleDiagramExamples.bentStrand 0).toFun _ 0,
      (TangleDiagramExamples.bentStrand 0).toFun _ 2) = (spedStrand.toFun _ 0, spedStrand.toFun _ 2)
    rw [bentStrand_toFun, spedStrand_toFun]
    simp
  · exact iff_of_false (bentStrand_not_passesOver 0 _ _) (spedStrand_not_passesOver p q)

/-- Example: the sped strand and the straight strand at constant speed are one tangle diagram,
and two tangles (`spedStrand_ne`): the elements of `TangleDiagram` do not remember the
parametrisation. A relation that compares the parametrised projections point by point would
tell them apart. -/
theorem mk_spedStrand_eq :
    TangleDiagram.mk ⟨spedStrand, spedStrand_isInGeneralPosition⟩ =
      TangleDiagram.mk
        ⟨TangleDiagramExamples.bentStrand 0, bentStrand_isInGeneralPosition 0⟩ :=
  Quot.sound spedStrand_sameDiagram

/-- The reparametrisation used is not the identity: it moves the middle of the arc. -/
theorem speedReparam_toFun_ne :
    speedReparam.toFun
        (.inr ((⟨0, Nat.one_pos⟩ : Fin (TangleSkeleton.twist 1).arcs), Tangle.half)) ≠
      .inr (⟨0, Nat.one_pos⟩, Tangle.half) := by
  intro h
  rw [reparam_toFun_inr] at h
  have h1 := congrArg (fun t : unitInterval => (t : ℝ)) (congrArg Prod.snd (Sum.inr.inj h))
  have hm : (((Tangle.half : unitInterval) : ℝ) ^ 3 + (Tangle.half : unitInterval)) / 2 ∈
      Icc (0 : ℝ) 1 := by
    simp only [Tangle.half]
    constructor <;> norm_num
  have h2 : (((Tangle.half : unitInterval) : ℝ) ^ 3 + (Tangle.half : unitInterval)) / 2 =
      (Tangle.half : unitInterval) := by
    have := congrArg (fun t : unitInterval => (t : ℝ)) (projIcc_of_mem zero_le_one hm)
    exact this.symm.trans h1
  simp only [Tangle.half] at h2
  norm_num at h2

/-! ### Having the same diagram is an equivalence relation -/

/-- Having the same diagram is symmetric: the inverse reparametrisation serves. -/
theorem sameDiagram_symm {T T' : Tangle X} (h : T.SameDiagram T') : T'.SameDiagram T := by
  obtain ⟨hh, σ, hσ, hc⟩ := h
  obtain ⟨ρ, hρ⟩ := QTangleFurtherChecks4.exists_reparam_inv σ
  refine ⟨hh.symm, ρ, funext fun p => ?_, fun p q => ?_⟩
  · rw [Function.comp_apply, ← hσ, Function.comp_apply, (hρ p).2]
  · have e := hc (ρ.toFun p) (ρ.toFun q)
    rw [(hρ p).2, (hρ q).2] at e
    exact e.symm

/-- Having the same diagram is transitive: the composite reparametrisation serves. -/
theorem sameDiagram_trans {T₁ T₂ T₃ : Tangle X} (h : T₁.SameDiagram T₂)
    (h' : T₂.SameDiagram T₃) : T₁.SameDiagram T₃ := by
  obtain ⟨hh, σ, hσ, hc⟩ := h
  obtain ⟨hh', σ', hσ', hc'⟩ := h'
  obtain ⟨ρ, hρ⟩ := QTangleFurtherChecks4.exists_reparam_comp σ σ'
  refine ⟨hh.trans hh', ρ, funext fun p => ?_, fun p q => ?_⟩
  · rw [Function.comp_apply, hρ, ← hσ, ← hσ']
    rfl
  · rw [hρ, hρ, hc', hc]

/-- Two tangles in general position give the same element of `TangleDiagram` exactly when they
have the same diagram: the quotient identifies nothing more than the relation does. -/
theorem mk_eq_mk_iff (T T' : {T : Tangle X // T.IsInGeneralPosition}) :
    TangleDiagram.mk T = TangleDiagram.mk T' ↔ T.1.SameDiagram T'.1 := by
  have he : Equivalence fun T T' : {T : Tangle X // T.IsInGeneralPosition} =>
      T.1.SameDiagram T'.1 :=
    ⟨fun T => sameDiagram_refl T.1, sameDiagram_symm, sameDiagram_trans⟩
  exact ⟨fun h => (he.eqvGen_iff).1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-! ### A double point where the pictures touch -/

/-- Non-example: two strands whose pictures touch at `(1, 1/2)` without crossing. The projection
is an immersion and has no triple point, but the double point is not transverse. -/
theorem tangentStrands_not_isInGeneralPosition :
    ¬ tangentStrands.toTangle.IsInGeneralPosition := by
  intro h
  have hp : tangentStrands.toTangle.PassesOver (.inr ((0 : Fin 2), half))
      (.inr ((1 : Fin 2), half)) := by
    have hpic := (tangentStrands_picture_eq_iff 0 1 half half).2 ⟨rfl, .inr rfl⟩
    refine ⟨Prod.ext hpic.1 hpic.2, ?_⟩
    show tangentStrands.y 0 half < tangentStrands.y 1 half
    simp [tangentStrands, half]
    norm_num
  apply h.transverse _ _ hp
  show deriv (tangentStrands.toTangle.arc (0 : Fin 2)) (half : ℝ) 0 *
      deriv (tangentStrands.toTangle.arc (1 : Fin 2)) (half : ℝ) 2 =
    deriv (tangentStrands.toTangle.arc (0 : Fin 2)) (half : ℝ) 2 *
      deriv (tangentStrands.toTangle.arc (1 : Fin 2)) (half : ℝ) 0
  rw [deriv_tangentStrands_arc, deriv_tangentStrands_arc]
  simp [half]

/-! ### The moves of the plane -/

open TangleDiagramExamples in
/-- Move (a) of the source: the isotopy `(x, t) ↦ (x + sin u · t (1 - t), t)` keeps every
horizontal line and carries the straight strand onto the bent one, so their diagrams are
equivalent, although for `u = π / 2` they differ (`mk_bentStrand_ne`). -/
theorem equivalent_bentStrand (u : ℝ) :
    (TangleDiagram.mk ⟨bentStrand 0, bentStrand_isInGeneralPosition 0⟩).Equivalent
      (TangleDiagram.mk ⟨bentStrand u, bentStrand_isInGeneralPosition u⟩) := by
  refine ⟨_, _, idReparam _, fun z => z.1 + Real.sin u * (z.2 * (1 - z.2)), 1, rfl, rfl, one_pos,
    (one_mul _).symm, by fun_prop, fun x t => ?_, fun t x => ?_, fun p q => ?_⟩
  · show 0 < deriv (fun x => x + Real.sin u * (t * (1 - t))) x
    rw [deriv_add_const, deriv_id'']
    exact one_pos
  · exact ⟨x - Real.sin u * (t * (1 - t)), by show x - _ + _ = x; ring⟩
  · rw [idReparam_toFun, idReparam_toFun]
    refine ⟨?_, iff_of_false (bentStrand_not_passesOver u p q) (bentStrand_not_passesOver 0 p q)⟩
    rcases p with ⟨i, -⟩ | ⟨j, s⟩
    · exact i.elim0
    show ((bentStrand u).toFun (.inr (j, s)) 0, (bentStrand u).toFun (.inr (j, s)) 2) =
      ((bentStrand 0).toFun (.inr (j, s)) 0 + Real.sin u * ((bentStrand 0).toFun (.inr (j, s)) 2 *
        (1 - (bentStrand 0).toFun (.inr (j, s)) 2)), 1 * (bentStrand 0).toFun (.inr (j, s)) 2)
    rw [bentStrand_toFun, bentStrand_toFun]
    simp

/-- The moves of the plane keep the marks: the crossing and its mirror image are not equivalent
diagrams, since a reparametrisation keeps each strand. -/
theorem crossing_not_equivalent (hd : c' < 0) (h0 : 0 < c) :
    ¬ (TangleDiagram.mk ⟨crossing c hc hc1, crossing_generalPosition c hc hc1⟩).Equivalent
      (TangleDiagram.mk ⟨crossing c' hc' hc1', crossing_generalPosition c' hc' hc1'⟩) := by
  rintro ⟨T, T', σ, f, b, hT, hT', -, -, -, -, -, hf⟩
  have hI : (TangleDiagram.mk T).IsCrossOver 0 := by
    rw [hT]
    exact crossing_isCrossOver_of_pos c hc hc1 h0
  have hI' : (TangleDiagram.mk T').IsCrossOver 1 := by
    rw [hT']
    exact crossing_isCrossOver_of_neg c' hc' hc1' hd
  have hC : (TangleDiagram.mk T).HasCrossing := by
    rw [hT]
    exact ⟨_, _, (crossing_passesOver_iff_pos c hc hc1 h0 _ _).2 ⟨rfl, rfl⟩⟩
  obtain ⟨p, q, hpq⟩ := hC
  obtain ⟨s, s', rfl, rfl⟩ := hI.2.2.2 p q hpq
  obtain ⟨t, t', e, -⟩ := hI'.2.2.2 _ _ ((hf _ (.inr ((0 : Fin 2).rev, s'))).2.2 hpq)
  exact absurd (congrArg Prod.fst (Sum.inr.inj e)) (show (0 : Fin 2) ≠ 1 by decide)

/-- The moves of the plane, composed and inverted, are again such moves: on the diagrams of one
skeleton equivalence is reflexive, symmetric and transitive. -/
theorem equivalent_isEquivalence (X : TangleSkeleton) :
    Equivalence (TangleDiagram.Equivalent (X := X)) :=
  TangleDiagram.equivalent_equivalence X

/-- A move of the plane neither creates nor removes a crossing: of two equivalent diagrams of two
strands one has a crossing exactly when the other has. -/
theorem hasCrossing_iff_of_equivalent {D D' : TangleDiagram (TangleSkeleton.twist 2)}
    (h : D.Equivalent D') : D.HasCrossing ↔ D'.HasCrossing := by
  have imp : ∀ {A B : TangleDiagram (TangleSkeleton.twist 2)},
      A.Equivalent B → A.HasCrossing → B.HasCrossing := by
    rintro A B ⟨T, T', σ, f, b, rfl, rfl, -, -, -, -, -, hf⟩ ⟨p, q, hpq⟩
    exact ⟨σ.toFun p, σ.toFun q, (hf p q).2.2 hpq⟩
  exact ⟨imp h, imp ((equivalent_isEquivalence _).symm h)⟩

/-- Equivalent tangles in general position stay equivalent when either is replaced by a tangle
with the same diagram. -/
theorem equivalent_congr {T₁ T₂ T₁' T₂' : {T : Tangle X // T.IsInGeneralPosition}}
    (h₁ : T₁.1.SameDiagram T₁'.1) (h₂ : T₂.1.SameDiagram T₂'.1) :
    (TangleDiagram.mk T₁).Equivalent (TangleDiagram.mk T₂) ↔
      (TangleDiagram.mk T₁').Equivalent (TangleDiagram.mk T₂') := by
  rw [(mk_eq_mk_iff T₁ T₁').2 h₁, (mk_eq_mk_iff T₂ T₂').2 h₂]

/-! ### The pieces -/

/-- Left of the crossing with a vertical strand on its left lies one point of its level. -/
theorem leftCount_crossingRightOfStrand :
    crossingRightOfStrand.toTangle.leftCount (.inr ((1 : Fin 3), half)) = 1 :=
  crossingRightOfStrand_leftCount

/-- With both strands turned downwards the strand rising to the right has the sign `+1` when it
is in front, and the other strand `-1`. -/
theorem downSign_crossing :
    (crossing c hc hc1).downSign (.inr ((0 : Fin 2), half)) (.inr ((1 : Fin 2), half)) = 1 ∧
      (crossing c hc hc1).downSign (.inr ((1 : Fin 2), half)) (.inr ((0 : Fin 2), half)) = -1 :=
  ⟨crossing_downSign_zero_one c hc hc1, crossing_downSign_one_zero c hc hc1⟩

/-- Examples: the crossing is `X⁺_{1,2}` when the strand rising to the right is in front and
`X⁻_{1,2}` when the other is, and it has no other sign. -/
theorem crossing_isXPiece (h0 : 0 < c) (hd : c' < 0) :
    (TangleDiagram.mk ⟨crossing c hc hc1, crossing_generalPosition c hc hc1⟩).IsXPiece 1 1 2 ∧
      (TangleDiagram.mk ⟨crossing c' hc' hc1', crossing_generalPosition c' hc' hc1'⟩).IsXPiece
        (-1) 1 2 ∧
      ∀ k n, ¬ (TangleDiagram.mk ⟨crossing c hc hc1,
        crossing_generalPosition c hc hc1⟩).IsXPiece (-1) k n :=
  ⟨TangleDiagram.crossing_isXPiece_of_pos c hc hc1 h0,
    TangleDiagram.crossing_isXPiece_of_neg c' hc' hc1' hd, fun k n h => by
      have e := TangleDiagram.crossing_isXPiece_sign c hc hc1 h
      rw [if_pos h0] at e
      exact absurd e (by decide)⟩

/-- Example: a crossing with one straight strand on its left is `X⁺_{2,3}`. -/
theorem crossingRightOfStrand_isXPiece :
    (TangleDiagram.mk ⟨crossingRightOfStrand.toTangle,
      crossingRightOfStrand_generalPosition⟩).IsXPiece 1 2 3 :=
  TangleDiagram.crossingRightOfStrand_isXPiece

/-- The crossing with one straight strand on its left is in general position, so `X⁺_{2,3}` has
an example: `k` counts the strands on the left of the crossing. -/
theorem exists_isXPiece_two_three : ∃ (Y : TangleSkeleton) (D : TangleDiagram Y),
    D.IsXPiece 1 2 3 :=
  ⟨_, _, crossingRightOfStrand_isXPiece⟩

open Kontsevich.RoundUnknot in
/-- Example: the lower half-circle is `U_{1,2}`, the upper half-circle is `V_{1,2}`. -/
theorem halfCircles_isUPiece_isVPiece (h : ℝ) (hh : 1 < h) :
    (TangleDiagram.mk ⟨minT, gpMin⟩).IsUPiece 1 2 ∧
      (TangleDiagram.mk ⟨maxT h hh, gpMax h hh⟩).IsVPiece 1 2 :=
  ⟨isUPiece_minT, isVPiece_maxT h hh⟩

/-- The two curves of the strand with a cup on its right: the vertical strand over `x = 1/2` and
the lower half-circle about `(2, 0, 2)`. -/
noncomputable def strandCupArc : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun s => !₂[1 / 2, 0, 2 * s], Kontsevich.RoundUnknot.minArc]

open Kontsevich.RoundUnknot in
/-- The strand over `x = 1/2` climbs with velocity `(0, 0, 2)`. -/
theorem hasDerivAt_strandCupArc_zero (s : ℝ) :
    HasDerivAt (strandCupArc 0) !₂[0, 0, 2] s :=
  hasDerivAt_vec (hasDerivAt_const s (1 / 2 : ℝ)) (hasDerivAt_const s (0 : ℝ))
    (((hasDerivAt_id s).const_mul (2 : ℝ)).congr_deriv (mul_one 2))

open Kontsevich.RoundUnknot Real in
/-- The lower half-circle in the box `4 × 2` with a vertical strand on its left. -/
noncomputable def strandCup : Tangle TangleSkeleton.strandCup where
  width := 4
  height := 2
  width_pos := by norm_num
  height_pos := by norm_num
  circ i := i.elim0
  arc := strandCupArc
  circ_contDiff i := i.elim0
  arc_contDiff := (Fin.forall_fin_two (p := fun j => ContDiff ℝ _ (strandCupArc j))).2
    ⟨contDiff_vec contDiff_const contDiff_const (by fun_prop), contDiff_minArc⟩
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero := (Fin.forall_fin_two
      (p := fun j => ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv (strandCupArc j) s ≠ 0)).2
    ⟨fun s _ h => by
      rw [(hasDerivAt_strandCupArc_zero s).deriv] at h
      exact (show (2 : ℝ) ≠ 0 from two_ne_zero) (congrArg (· 2) h), fun s _ => by
      show deriv minArc s ≠ 0
      rw [(hasDerivAt_minArc s).deriv]; exact smul_tan_ne_zero _⟩
  injective := by
    suffices H : ∀ (j j' : Fin 2) (s s' : unitInterval),
        strandCupArc j s = strandCupArc j' s' → j = j' ∧ s = s' by
      rintro (⟨i, _⟩ | ⟨j, s⟩) (⟨i', _⟩ | ⟨j', s'⟩) hq
      · exact i.elim0
      · exact i.elim0
      · exact i'.elim0
      · obtain ⟨rfl, rfl⟩ := H j j' s s' hq
        rfl
    intro j j' s s' hq
    have h0 := congrArg (· 0) hq
    have h2 := congrArg (· 2) hq
    fin_cases j <;> fin_cases j' <;> simp [strandCupArc, minArc] at h0 h2 ⊢
    · exact Subtype.ext h2
    · linarith [Real.cos_le_one (π * s')]
    · linarith [Real.cos_le_one (π * s)]
    · exact Subtype.ext (mul_left_cancel₀ pi_ne_zero
        (Real.injOn_cos (pi_mul_mem_Icc s.2) (pi_mul_mem_Icc s'.2) h0))
  topX := ![1 / 2, 1, 3]
  bottomX := ![1 / 2]
  topX_strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  bottomX_strictMono := Fin.strictMono_iff_lt_succ.2 fun i => i.elim0
  topX_mem k := by
    fin_cases k
    exacts [show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 4 by norm_num,
      show (0 : ℝ) < 1 ∧ (1 : ℝ) < 4 by norm_num, show (0 : ℝ) < 3 ∧ (3 : ℝ) < 4 by norm_num]
  bottomX_mem k := by
    fin_cases k
    exact show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 4 by norm_num
  arc_end j b := by
    change Fin 2 at j
    fin_cases j <;> cases b
    · show strandCupArc 0 0 = !₂[1 / 2, 0, 0]
      exact vec_ext rfl rfl (mul_zero 2)
    · show strandCupArc 0 1 = !₂[1 / 2, 0, 2]
      exact vec_ext rfl rfl (mul_one 2)
    · show minArc 0 = !₂[1, 0, 2]
      apply vec_ext <;> norm_num
    · show minArc 1 = !₂[3, 0, 2]
      apply vec_ext <;> norm_num
  circ_mem i := i.elim0
  arc_mem := (Fin.forall_fin_two (p := fun j => ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      strandCupArc j s ∈ tangleBoxInterior 4 2)).2
    ⟨fun s hs => ⟨⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 4 by norm_num⟩,
      ⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩,
      ⟨show (0 : ℝ) < 2 * s by linarith [hs.1], show 2 * s < 2 by linarith [hs.2]⟩⟩,
    fun s hs => minT.arc_mem (0 : Fin 1) s hs⟩

open Kontsevich.RoundUnknot in
/-- The strand with a cup on its right lies in the plane `y = 0`. -/
theorem strandCup_flat : ∀ p : TangleSkeleton.strandCup.Point, strandCup.toFun p 1 = 0 := by
  rintro (⟨i, _⟩ | ⟨j, s⟩)
  · exact i.elim0
  · change Fin 2 at j
    fin_cases j <;> rfl

open Kontsevich.RoundUnknot in
/-- The strand with a cup on its right is in general position. -/
theorem strandCup_isInGeneralPosition : strandCup.IsInGeneralPosition :=
  isInGeneralPosition_of_flat _ strandCup_flat (fun i => i.elim0)
    ((Fin.forall_fin_two (p := fun j => ∀ s, deriv (strandCupArc j) s 1 = 0)).2
      ⟨fun s => by rw [(hasDerivAt_strandCupArc_zero s).deriv]; rfl, fun s => by
        show deriv minArc s 1 = 0
        rw [(hasDerivAt_minArc s).deriv]; exact smul_tan_one _⟩)

open Kontsevich.RoundUnknot Real in
/-- Example: the lower half-circle with one strand on its left is `U_{2,3}`: one point of its
level lies left of the minimum and none lies right of it, so `k` counts from the left. -/
theorem strandCup_isUPiece :
    (TangleDiagram.mk ⟨strandCup, strandCup_isInGeneralPosition⟩).IsUPiece 2 3 := by
  refine ⟨rfl, rfl, ⟨strandCup, strandCup_isInGeneralPosition⟩, rfl,
    not_passesOver_of_flat _ strandCup_flat,
    .inr ((1 : Fin 2), Kontsevich.RoundUnknot.half), ?_, ?_⟩
  · ext r
    rcases r with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    change Fin 2 at j
    show (deriv (strandCupArc j) s) 2 = 0 ↔
      Sum.inr (j, s) = Sum.inr ((1 : Fin 2), Kontsevich.RoundUnknot.half)
    fin_cases j
    · show (deriv (strandCupArc 0) s) 2 = 0 ↔ _
      rw [(hasDerivAt_strandCupArc_zero s).deriv]
      simp
    · show (deriv minArc s) 2 = 0 ↔ _
      rw [(hasDerivAt_minArc s).deriv, Kontsevich.RoundUnknot.tan, smul_vec, vec_two,
        mul_eq_zero, or_iff_right pi_ne_zero, cos_add_pi, neg_eq_zero, cos_pi_mul_eq_zero]
      exact ⟨fun e => by subst e; rfl, fun e => (Prod.mk.inj (Sum.inr_injective e)).2⟩
  · suffices e : {r | (strandCup.projection r).2 = (strandCup.projection
        (.inr ((1 : Fin 2), Kontsevich.RoundUnknot.half))).2 ∧ (strandCup.projection r).1 <
        (strandCup.projection (.inr ((1 : Fin 2), Kontsevich.RoundUnknot.half))).1} =
        {.inr ((0 : Fin 2), Kontsevich.RoundUnknot.half)} by
      rw [Tangle.leftCount, e, Set.ncard_singleton]
    ext r
    rcases r with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    change Fin 2 at j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases j
    · change (2 * (s : ℝ) = 2 - Real.sin (π * (1 / 2)) ∧
        (1 / 2 : ℝ) < 2 - Real.cos (π * (1 / 2))) ↔ _
      rw [show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, cos_pi_div_two]
      refine ⟨fun h => congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_)), fun h => ?_⟩
      · show (s : ℝ) = 1 / 2
        linarith [h.1]
      · have := congrArg Subtype.val (Prod.mk.inj (Sum.inr_injective h)).2
        change (s : ℝ) = 1 / 2 at this
        constructor <;> linarith
    · change (2 - Real.sin (π * s) = 2 - Real.sin (π * (1 / 2)) ∧
        2 - Real.cos (π * s) < 2 - Real.cos (π * (1 / 2))) ↔ _
      rw [show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, cos_pi_div_two]
      refine ⟨fun h => ?_, fun h => absurd (Prod.mk.inj (Sum.inr_injective h)).1
        (fun e => absurd (congrArg Fin.val e) (by norm_num))⟩
      exfalso
      nlinarith [sin_sq_add_cos_sq (π * s), h.1, h.2]

/-- The three kinds of piece exclude one another: `X` keeps the number of boundary points, `U`
has two more on the top line and `V` two more on the bottom line. -/
theorem pieces_exclusive {D : TangleDiagram X} {ε : ℤˣ} {k n k' n' : ℕ} :
    (D.IsXPiece ε k n → ¬ D.IsUPiece k' n' ∧ ¬ D.IsVPiece k' n') ∧
      (D.IsUPiece k n → ¬ D.IsVPiece k' n') :=
  ⟨fun h => ⟨h.not_isUPiece k' n', h.not_isVPiece k' n'⟩, fun h => h.not_isVPiece k' n'⟩

end TangleDiagramSanity

namespace QTangleFurtherChecks

open Set Tangle

variable {X : TangleSkeleton}

/-- The sign of a crossing with both strands turned downwards is read off from the slopes: whatever
the orientations of two strands that are not horizontal, it is `1` exactly when the over strand
`p` has the larger slope `dx/dt`. -/
theorem downSign_eq_one_iff_slope (T : Tangle X) (p q : X.Point) (hp : T.velocity p 2 ≠ 0)
    (hq : T.velocity q 2 ≠ 0) :
    T.downSign p q = 1 ↔
      T.velocity q 0 / T.velocity q 2 < T.velocity p 0 / T.velocity p 2 := by
  have key : 0 < (T.velocity p 0 * T.velocity q 2 - T.velocity p 2 * T.velocity q 0) *
        (T.velocity p 2 * T.velocity q 2) ↔
      T.velocity q 0 / T.velocity q 2 < T.velocity p 0 / T.velocity p 2 := by
    rw [← sub_pos (a := T.velocity p 0 / T.velocity p 2), div_sub_div _ _ hp hq, div_pos_iff,
      mul_pos_iff]
  rw [← key, downSign]
  split_ifs with h <;> simp [h]

/-- In the picture of the positive crossing, two strands directed downwards with the over strand
going to the lower left and the under strand to the lower right, the sign is `1`. -/
theorem downSign_down_over_to_lower_left (T : Tangle X) (p q : X.Point)
    (hp : T.velocity p 2 < 0) (hp' : T.velocity p 0 < 0) (hq : T.velocity q 2 < 0)
    (hq' : 0 < T.velocity q 0) : T.downSign p q = 1 :=
  (downSign_eq_one_iff_slope T p q hp.ne hq.ne).2
    ((div_neg_of_pos_of_neg hq' hq).trans (div_pos_of_neg_of_neg hp' hp))

/-- The same picture with the over strand turned upwards keeps the sign `1`: only the slopes
count, not the orientations. -/
theorem downSign_mixed_orientation (T : Tangle X) (p q : X.Point)
    (hp : 0 < T.velocity p 2) (hp' : 0 < T.velocity p 0) (hq : T.velocity q 2 < 0)
    (hq' : 0 < T.velocity q 0) : T.downSign p q = 1 :=
  (downSign_eq_one_iff_slope T p q hp.ne' hq.ne).2
    ((div_neg_of_pos_of_neg hq' hq).trans (div_pos hp' hp))

/-- A tangle that is nowhere horizontal consists of strands from one line to the other: it has no
circle, and as many points on each line as arcs. -/
theorem counts_of_velocity_two_ne_zero (T : {T : Tangle X // T.IsInGeneralPosition})
    (hv : ∀ p, T.1.velocity p 2 ≠ 0) :
    X.circles = 0 ∧ X.top = X.arcs ∧ X.bottom = X.arcs := by
  have hd : ∀ {g : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}, DifferentiableAt ℝ g s →
      HasDerivAt (fun s => g s 2) (deriv g s 2) s := fun hg =>
    (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hg.hasDerivAt
  have hcirc : X.circles = 0 := by
    by_contra hne
    let i : Fin X.circles := ⟨0, Nat.pos_of_ne_zero hne⟩
    let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => T.1.circ i (Circle.exp t)
    have hg : ∀ t, DifferentiableAt ℝ g t := fun t =>
      ((T.1.circ_contDiff i).differentiable (by simp)).differentiableAt
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_zero (f := fun t => g t 2)
      (mul_pos two_pos Real.pi_pos) (fun t _ => (hd (hg t)).continuousAt.continuousWithinAt)
      (by simp [g]) (fun t _ => hd (hg t))
    apply hv (.inl (i, Circle.exp c))
    show deriv (fun t => T.1.circ i (Circle.exp c * Circle.exp t)) 0 2 = 0
    have e : (fun t => T.1.circ i (Circle.exp c * Circle.exp t)) = fun t => g (c + t) :=
      funext fun t => by simp [g, Circle.exp_add]
    rw [e, deriv_comp_const_add, add_zero]
    exact hc
  have hends : ∀ j, T.1.arc j 0 2 ≠ T.1.arc j 1 2 := fun j heq => by
    have hg : ∀ t, DifferentiableAt ℝ (T.1.arc j) t := fun t =>
      ((T.1.arc_contDiff j).differentiable (by simp)).differentiableAt
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (f := fun t => T.1.arc j t 2) zero_lt_one
      (fun t _ => (hd (hg t)).continuousAt.continuousWithinAt) heq (fun t _ => hd (hg t))
    exact hv (.inr (j, ⟨c, hc.1.le, hc.2.le⟩)) hc0
  have hval : ∀ j b, T.1.arc j (if b then 1 else 0) 2 =
      Sum.elim (fun _ => T.1.height) (fun _ => 0) (X.ends (j, b)) := fun j b => by
    rw [T.1.arc_end j b]
    cases X.ends (j, b) <;> simp
  have hne : ∀ j, (X.ends (j, false)).isLeft ≠ (X.ends (j, true)).isLeft := fun j he => by
    apply hends j
    have h0 := hval j false
    have h1 := hval j true
    simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
    rw [h0, h1]
    cases hf : X.ends (j, false) <;> cases ht : X.ends (j, true) <;>
      simp_all
  have bij : ∀ (left : Bool), ∀ j, ∃! b, (X.ends (j, b)).isLeft = left := fun left j => by
    have := hne j
    cases left <;> cases hf : (X.ends (j, false)).isLeft <;>
      cases ht : (X.ends (j, true)).isLeft <;> simp_all [ExistsUnique]
  refine ⟨hcirc, ?_, ?_⟩
  · have hf : Function.Bijective fun k : Fin X.top => (X.ends.symm (.inl k)).1 := by
      refine ⟨fun k k' (hk : (_ : Fin _) = _) => ?_, fun j => ?_⟩
      · have e := (bij true (X.ends.symm (.inl k)).1).unique (y₁ := (X.ends.symm (.inl k)).2)
          (y₂ := (X.ends.symm (.inl k')).2) (by simp)
          (by rw [show (X.ends.symm (.inl k)).1 = (X.ends.symm (.inl k')).1 from hk]; simp)
        simpa using X.ends.symm.injective (Prod.ext hk e)
      · obtain ⟨b, hb, -⟩ := bij true j
        obtain ⟨k, hk⟩ := Sum.isLeft_iff.1 hb
        exact ⟨k, by simp [← hk]⟩
    simpa using Fintype.card_of_bijective hf
  · have hf : Function.Bijective fun k : Fin X.bottom => (X.ends.symm (.inr k)).1 := by
      refine ⟨fun k k' (hk : (_ : Fin _) = _) => ?_, fun j => ?_⟩
      · have e := (bij false (X.ends.symm (.inr k)).1).unique (y₁ := (X.ends.symm (.inr k)).2)
          (y₂ := (X.ends.symm (.inr k')).2) (by simp)
          (by rw [show (X.ends.symm (.inr k)).1 = (X.ends.symm (.inr k')).1 from hk]; simp)
        simpa using X.ends.symm.injective (Prod.ext hk e)
      · obtain ⟨b, hb, -⟩ := bij false j
        have hb' : (X.ends (j, b)).isRight := by simpa using hb
        obtain ⟨k, hk⟩ := Sum.isRight_iff.1 hb'
        exact ⟨k, by simp [← hk]⟩
    simpa using Fintype.card_of_bijective hf

end QTangleFurtherChecks

namespace TangleDiagramSanity

open Set Function Tangle
open scoped ContDiff

variable {X : TangleSkeleton}

/-! ### Crossings of strands of opposite orientations -/

/-- The mixed crossing is in general position. -/
theorem mixedCrossing_isInGeneralPosition : mixedCrossing.IsInGeneralPosition := by
  refine ⟨fun i => i.elim0, fun j s hs c h => ?_, fun p q hpq => ?_, fun p q r hpq hqr => ?_⟩
  · change Fin 2 at j
    have h2 := congrArg (· 2) h
    have hv : deriv (mixedCrossing.arc j) s 2 = if j = 0 then 1 else -1 :=
      mixedCrossing_velocity_two j ⟨s, hs⟩
    simp only [PiLp.smul_apply, smul_eq_mul, hv] at h2
    have hc : c = 0 := by fin_cases j <;> simpa using h2.symm
    have h1 := congrArg (· 1) h
    simp [hc] at h1
  · obtain ⟨rfl, rfl⟩ := (mixedCrossing_over_iff p q).1 hpq
    rw [mixedCrossing_velocity.1, mixedCrossing_velocity.2]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · obtain ⟨-, rfl⟩ := (mixedCrossing_over_iff p q).1 hpq
    obtain ⟨h, -⟩ := (mixedCrossing_over_iff _ r).1 hqr
    exact absurd (congrArg Prod.fst (Sum.inr.inj h)) (by decide : (1 : Fin 2) ≠ 0)

/-- With the front strand `(1, 0, 1)` climbing and the other `(1, 0, -1)` descending the sign is
`+1`: turned downwards they give the positive crossing. -/
theorem downSign_mixedCrossing :
    mixedCrossing.downSign (.inr ((0 : Fin 2), half)) (.inr ((1 : Fin 2), half)) = 1 := by
  rw [downSign]
  simp only [mixedCrossing_velocity.1, mixedCrossing_velocity.2]
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- Example: a crossing of strands of opposite orientations is still `X⁺_{1,2}`. -/
theorem mixedCrossing_isXPiece :
    (TangleDiagram.mk ⟨mixedCrossing, mixedCrossing_isInGeneralPosition⟩).IsXPiece 1 1 2 := by
  refine ⟨rfl, rfl, _, rfl, ?_, .inr ((0 : Fin 2), half), .inr ((1 : Fin 2), half), ?_, ?_,
    downSign_mixedCrossing⟩
  · rintro (⟨i, _⟩ | ⟨j, s⟩)
    · exact i.elim0
    · change Fin 2 at j
      rw [mixedCrossing_velocity_two j s]
      split_ifs <;> norm_num
  · ext ⟨p, q⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    exact mixedCrossing_over_iff p q
  · suffices e : {r | (mixedCrossing.projection r).2 =
        (mixedCrossing.projection (.inr ((0 : Fin 2), half))).2 ∧
        (mixedCrossing.projection r).1 <
          (mixedCrossing.projection (.inr ((0 : Fin 2), half))).1} = ∅ by
      rw [leftCount, e, ncard_empty]
    ext r
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    rcases r with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    change Fin 2 at j
    intro hz
    have e0 : ∀ s : unitInterval, mixedCrossing.projection (.inr ((0 : Fin 2), s)) =
        (1 + (s : ℝ), (s : ℝ)) := fun s =>
      (crossing_projection 1 one_ne_zero (by simp) 0 s).trans (by simp)
    have e1 : ∀ s : unitInterval, mixedCrossing.projection (.inr ((1 : Fin 2), s)) =
        (1 + (s : ℝ), 1 - (s : ℝ)) := fun s =>
      (crossing_projection 1 one_ne_zero (by simp) 1 (unitInterval.symm s)).trans (by
        simp; ring)
    fin_cases j <;> simp [e0, e1, half] at hz ⊢ <;> linarith

/-! ### Equivalence keeps the critical points of the height -/

/-- A smooth level-preserving map with `∂f/∂x ≠ 0` carries a point of horizontal tangency of the
picture to a point of horizontal tangency, whatever the reparametrisation. -/
theorem velocity_two_ne_zero_of_map {T T' : Tangle X} (hT : T.IsInGeneralPosition)
    (σ : X.Reparam) {f : ℝ × ℝ → ℝ} {b : ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ x t, 0 < deriv (fun x => f (x, t)) x)
    (h : ∀ p, T'.projection (σ.toFun p) = (f (T.projection p), b * (T.projection p).2))
    (hX : X.circles = 0) (p : X.Point) (hv : T'.velocity (σ.toFun p) 2 ≠ 0) :
    T.velocity p 2 ≠ 0 := by
  rcases p with ⟨i, _⟩ | ⟨j, s⟩
  · exact absurd i.isLt (by omega)
  intro h0
  change deriv (T.arc j) s 2 = 0 at h0
  have hd' : ∀ (S : Tangle X) (k : Fin 3) (u : ℝ),
      HasStrictDerivAt (fun u => S.arc j u k) (deriv (S.arc j) u k) u := fun S k u =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasStrictFDerivAt.comp_hasStrictDerivAt u
      ((S.arc_contDiff j).contDiffAt.hasStrictDerivAt (by simp))
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, σ.arc j u ∈ Icc (0 : ℝ) 1 := fun u hu => by
    rw [← σ.arc_zero j, ← σ.arc_one j]
    exact ⟨(σ.arc_strictMono j).monotone hu.1, (σ.arc_strictMono j).monotone hu.2⟩
  have hproj : ∀ u ∈ Icc (0 : ℝ) 1,
      T'.arc j (σ.arc j u) 0 = f (T.arc j u 0, T.arc j u 2) ∧
      T'.arc j (σ.arc j u) 2 = b * T.arc j u 2 := fun u hu => by
    have e := h (.inr (j, ⟨u, hu⟩))
    simp only [TangleSkeleton.Reparam.toFun, Sum.map_inr, projIcc_of_mem _ (hI u hu)] at e
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hne : deriv (T'.arc j) (σ.arc j s) 2 ≠ 0 := by
    simp only [TangleSkeleton.Reparam.toFun, Sum.map_inr, projIcc_of_mem _ (hI s s.2)] at hv
    exact hv
  have hg := hd' T' 2 (σ.arc j s)
  let ginv := hg.localInverse _ _ _ hne
  have hk : HasDerivAt (fun u => b * T.arc j u 2) 0 (s : ℝ) :=
    (((hd' T 2 s).hasDerivAt).const_mul b).congr_deriv (by rw [h0, mul_zero])
  have hσ : HasDerivWithinAt (σ.arc j) 0 (Icc 0 1) (s : ℝ) := by
    have hi : HasDerivAt ginv (deriv (T'.arc j) (σ.arc j s) 2)⁻¹ (b * T.arc j s 2) := by
      rw [← (hproj s s.2).2]
      exact (hg.to_localInverse hne).hasDerivAt
    have hev := ((σ.arc_continuous j).continuousAt (x := (s : ℝ))).eventually
      (hg.eventually_left_inverse hne)
    refine ((hi.comp (s : ℝ) hk).hasDerivWithinAt.congr_deriv (mul_zero _)).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu'
      show σ.arc j u = ginv (b * T.arc j u 2)
      rw [← (hproj u hu').2]
      exact hu.symm
    · show σ.arc j s = ginv (b * T.arc j s 2)
      rw [← (hproj s s.2).2]
      exact hev.self_of_nhds.symm
  have hl : HasDerivWithinAt (fun u => T'.arc j (σ.arc j u) 0) 0 (Icc 0 1) (s : ℝ) :=
    ((hd' T' 0 _).hasDerivAt.comp_hasDerivWithinAt (s : ℝ) hσ).congr_deriv (mul_zero _)
  have hr : HasDerivAt (fun u => f (T.arc j u 0, T.arc j u 2))
      (fderiv ℝ f (T.arc j s 0, T.arc j s 2) (deriv (T.arc j) s 0, 0)) (s : ℝ) :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (s : ℝ)
      (((hd' T 0 s).hasDerivAt).prodMk ((hd' T 2 s).hasDerivAt.congr_deriv h0))
  have he := (uniqueDiffOn_Icc zero_lt_one s s.2).eq_deriv _ hl
    (hr.hasDerivWithinAt.congr (fun u hu => (hproj u hu).1) (hproj s s.2).1)
  have hfx : 0 < fderiv ℝ f (T.arc j s 0, T.arc j s 2) (1, 0) := by
    exact ((hd _ _).trans_eq ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (T.arc j s 0) ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ (T.arc j s 2)))).deriv)
  rw [show (deriv (T.arc j) s 0, (0 : ℝ)) = deriv (T.arc j) s 0 • ((1 : ℝ), (0 : ℝ)) by simp,
    map_smul, smul_eq_mul] at he
  have hx : deriv (T.arc j) s 0 = 0 := (mul_eq_zero.1 he.symm).resolve_right hfx.ne'
  exact projection_velocity_ne_zero_of_isInGeneralPosition hT j s (Prod.ext hx h0)

/-- The inflected strand is in general position. -/
theorem inflectedStrand_isInGeneralPosition : inflectedStrand.toTangle.IsInGeneralPosition :=
  Kontsevich.RoundUnknot.isInGeneralPosition_of_flat _
    (fun p => by obtain ⟨k, s, rfl⟩ := inflectedStrand.exists_eq_inr p; rfl)
    (fun i => i.elim0) inflectedStrand_deriv_one

/-- No isotopy of the plane keeping the horizontal lines straightens a horizontal inflection,
although a homeomorphism keeping them does (`Tangle.exists_continuous_straightening`). -/
theorem verticalStrand_not_equivalent_inflectedStrand :
    ¬ (TangleDiagram.mk ⟨(verticalStrands 1).toTangle,
        verticalStrands_generalPosition 1⟩).Equivalent
      (TangleDiagram.mk ⟨inflectedStrand.toTangle, inflectedStrand_isInGeneralPosition⟩) :=
  fun h => by
    obtain ⟨T, T', σ, f, b, hT, hT', -, -, hf, hd, -, hp⟩ :=
      (equivalent_isEquivalence _).symm h
    have hX := (QTangleFurtherChecks.counts_of_velocity_two_ne_zero
      ⟨_, verticalStrands_generalPosition 1⟩ (verticalStrands_velocity_two_ne_zero 1)).1
    obtain ⟨-, ρ, hρ, -⟩ := (mk_eq_mk_iff T' _).1 hT'
    have hv : ∀ p, T'.1.velocity p 2 ≠ 0 := fun p => velocity_two_ne_zero_of_map T'.2 ρ
      (b := 1) contDiff_fst (fun _ _ => by simp)
      (fun p => (congrFun hρ p).trans (by rw [one_mul])) hX p
      (verticalStrands_velocity_two_ne_zero 1 _)
    obtain ⟨-, τ, hτ, -⟩ := (mk_eq_mk_iff _ T).1 hT.symm
    exact velocity_two_ne_zero_of_map inflectedStrand_isInGeneralPosition τ (b := 1) contDiff_fst
      (fun _ _ => by simp) (fun p => (congrFun hτ p).trans (Prod.ext rfl (one_mul _).symm)) hX
      (.inr ((0 : Fin 1), half))
      (velocity_two_ne_zero_of_map T.2 σ hf hd (fun p => (hp p p).1) hX _ (hv _))
      (inflectedStrand_deriv_half 0)

/-! ### Renumbering the circles -/

/-- The tangle with its circles renumbered by `π`. -/
def relabel (π : Equiv.Perm (Fin X.circles)) (T : Tangle X) : Tangle X :=
  { T with
    circ := fun i => T.circ (π i)
    circ_contDiff := fun i => T.circ_contDiff (π i)
    circ_deriv_ne_zero := fun i => T.circ_deriv_ne_zero (π i)
    circ_mem := fun i => T.circ_mem (π i)
    injective := by
      refine fun p q h => Sum.map_injective.2 ⟨π.injective.prodMap injective_id,
        injective_id⟩ (T.injective (a₁ := Sum.map (Prod.map π id) id p)
          (a₂ := Sum.map (Prod.map π id) id q) ?_)
      rcases p with ⟨i, z⟩ | r <;> rcases q with ⟨i', z'⟩ | r' <;> exact h }

/-- Renumbering the circles carries tangles with one diagram to tangles with one diagram, and
conversely: the numbering is harmless. -/
theorem relabel_sameDiagram_iff (π : Equiv.Perm (Fin X.circles)) (T T' : Tangle X) :
    (relabel π T).SameDiagram (relabel π T') ↔ T.SameDiagram T' := by
  have key : ∀ (π : Equiv.Perm (Fin X.circles)) (T T' : Tangle X), T.SameDiagram T' →
      (relabel π T).SameDiagram (relabel π T') := by
    rintro π T T' ⟨hh, σ, hσ, hc⟩
    let ρ : X.Reparam :=
      { σ with
        circ := fun i => σ.circ (π i)
        circ_continuous := fun i => σ.circ_continuous (π i)
        circ_strictMono := fun i => σ.circ_strictMono (π i)
        circ_add := fun i => σ.circ_add (π i) }
    let m : X.Point → X.Point := Sum.map (Prod.map π id) id
    have hm : ∀ p, m (ρ.toFun p) = σ.toFun (m p) := by rintro (_ | _) <;> rfl
    have hproj : ∀ (S : Tangle X) p, (relabel π S).projection p = S.projection (m p) ∧
        (relabel π S).toFun p = S.toFun (m p) := by rintro S (_ | _) <;> exact ⟨rfl, rfl⟩
    refine ⟨hh, ρ, funext fun p => ?_, fun p q => ?_⟩
    · rw [comp_apply, (hproj T' _).1, hm, (hproj T p).1]
      exact congrFun hσ (m p)
    · unfold PassesOver
      rw [(hproj T' _).1, (hproj T' _).1, (hproj T' _).2, (hproj T' _).2, hm, hm,
        (hproj T _).1, (hproj T _).1, (hproj T _).2, (hproj T _).2]
      exact hc (m p) (m q)
  refine ⟨fun h => ?_, key π T T'⟩
  have e : ∀ S : Tangle X, relabel π.symm (relabel π S) = S := fun S => by
    simp [relabel]
  simpa [e] using key π.symm _ _ h

/-! ### Pieces have one turning point and nothing else -/

/-- Every tangle with the diagram of `T` has a critical point where `T` has one. -/
theorem exists_critical_of_mk_eq {T T' : {T : Tangle X // T.IsInGeneralPosition}}
    (h : TangleDiagram.mk T = TangleDiagram.mk T') (hX : X.circles = 0) :
    ∃ σ : X.Reparam, ∀ p, T.1.velocity p 2 = 0 → T'.1.velocity (σ.toFun p) 2 = 0 := by
  obtain ⟨-, σ, hσ, -⟩ := (mk_eq_mk_iff T T').1 h
  refine ⟨σ, fun p hp => by_contra fun hv => velocity_two_ne_zero_of_map T.2 σ (b := 1)
    contDiff_fst (fun _ _ => by simp) (fun q => (congrFun hσ q).trans (by rw [one_mul])) hX p hv
    hp⟩

/-- The cup beside an inflected strand is in general position. -/
theorem inflectedCup_isInGeneralPosition : inflectedCup.IsInGeneralPosition :=
  Kontsevich.RoundUnknot.isInGeneralPosition_of_flat _ inflected_flat.1 (fun i => i.elim0)
    inflected_flat.2.2.1

/-- The cap beside an inflected strand is in general position. -/
theorem inflectedCap_isInGeneralPosition : inflectedCap.IsInGeneralPosition :=
  Kontsevich.RoundUnknot.isInGeneralPosition_of_flat _ inflected_flat.2.1 (fun i => i.elim0)
    inflected_flat.2.2.2

/-- Non-example: the cup beside a strand with an inflection has two critical points in every
parametrisation, so it is no `U_{k,n}`. -/
theorem inflectedCup_not_isUPiece (k n : ℕ) :
    ¬ (TangleDiagram.mk ⟨inflectedCup, inflectedCup_isInGeneralPosition⟩).IsUPiece k n := by
  rintro ⟨-, -, T, hT, -, p, hp, -⟩
  obtain ⟨σ, hσ⟩ := exists_critical_of_mk_eq hT.symm rfl
  have h : ∀ j : Fin 2, σ.toFun (.inr (j, Tangle.half)) = p := fun j =>
    hp.subset (hσ _ (inflectedCup_critical j))
  exact absurd (congrArg Prod.fst (Sum.inr.inj ((h 0).trans (h 1).symm)))
    (show (0 : Fin 2) ≠ 1 by decide)

/-- Non-example: the cap beside a strand with an inflection has two critical points in every
parametrisation, so it is no `V_{k,n}`. -/
theorem inflectedCap_not_isVPiece (k n : ℕ) :
    ¬ (TangleDiagram.mk ⟨inflectedCap, inflectedCap_isInGeneralPosition⟩).IsVPiece k n := by
  rintro ⟨-, -, T, hT, -, p, hp, -⟩
  obtain ⟨σ, hσ⟩ := exists_critical_of_mk_eq hT.symm rfl
  have h : ∀ j : Fin 2, σ.toFun (.inr (j, Tangle.half)) = p := fun j =>
    hp.subset (hσ _ (inflectedCap_critical j))
  exact absurd (congrArg Prod.fst (Sum.inr.inj ((h 0).trans (h 1).symm)))
    (show (0 : Fin 2) ≠ 1 by decide)

/-! ### What a piece has in every drawing -/

/-- No drawing of a `U`-piece or of a `V`-piece has a crossing, so a cup or cap crossed by a
strand is neither. -/
theorem no_passesOver_of_isUPiece_or_isVPiece {D : TangleDiagram X} {k n : ℕ}
    (h : D.IsUPiece k n ∨ D.IsVPiece k n) {T : {T : Tangle X // T.IsInGeneralPosition}}
    (hT : TangleDiagram.mk T = D) (p q : X.Point) : ¬ T.1.PassesOver p q := by
  obtain ⟨T₁, hT₁, hcr⟩ : ∃ T₁, TangleDiagram.mk T₁ = D ∧
      ∀ p q, ¬ T₁.1.PassesOver p q := by
    rcases h with ⟨-, -, T₁, h₁, h₂, -⟩ | ⟨-, -, T₁, h₁, h₂, -⟩ <;> exact ⟨T₁, h₁, h₂⟩
  obtain ⟨-, σ, -, hc⟩ := (mk_eq_mk_iff T T₁).1 (hT.trans hT₁.symm)
  exact fun hpq => hcr _ _ ((hc p q).2 hpq)

/-- Every drawing of an `X`-piece has exactly one crossing and no horizontal tangent, so neither a
braid with two crossings nor a crossing with a turning strand is one. -/
theorem one_crossing_of_isXPiece {D : TangleDiagram X} {ε : ℤˣ} {k n : ℕ}
    (h : D.IsXPiece ε k n) {T : {T : Tangle X // T.IsInGeneralPosition}}
    (hT : TangleDiagram.mk T = D) :
    (∃! c : X.Point × X.Point, T.1.PassesOver c.1 c.2) ∧ ∀ p, T.1.velocity p 2 ≠ 0 := by
  obtain ⟨-, -, T₁, hT₁, hv, p₁, q₁, hset, -⟩ := h
  obtain ⟨-, σ, hσ, hc⟩ := (mk_eq_mk_iff T T₁).1 (hT.trans hT₁.symm)
  obtain ⟨ρ, hρ⟩ := QTangleFurtherChecks4.exists_reparam_inv σ
  have h₁ : T₁.1.PassesOver p₁ q₁ := by
    have e : (p₁, q₁) ∈ {c : X.Point × X.Point | T₁.1.PassesOver c.1 c.2} := by rw [hset]; rfl
    exact e
  refine ⟨⟨(ρ.toFun p₁, ρ.toFun q₁), (hc _ _).1 (by rwa [(hρ p₁).2, (hρ q₁).2]), ?_⟩, fun p =>
    velocity_two_ne_zero_of_map T.2 σ (b := 1) contDiff_fst (fun _ _ => by simp)
      (fun r => (congrFun hσ r).trans (by rw [one_mul]))
      (QTangleFurtherChecks.counts_of_velocity_two_ne_zero T₁ hv).1 p (hv _)⟩
  rintro ⟨p, q⟩ hpq
  have e : (σ.toFun p, σ.toFun q) = (p₁, q₁) :=
    hset.subset (show T₁.1.PassesOver (σ.toFun p) (σ.toFun q) from (hc p q).2 hpq)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rw [(hρ p).1, (hρ q).1]

/-! ### Strands of any directions are trivial -/

/-- The vertical velocity of the signed strands is `1` or `-1`, by the sign. -/
theorem signedStrands_velocity_two (w : List ℤˣ) (k : Fin w.length) (s : ℝ) :
    deriv ((Tangle.signedStrands w 1 one_pos).arc k) s 2 = if w.get k = 1 then 1 else -1 := by
  change deriv (fun t : ℝ => (!₂[(k.val : ℝ) + 1, 0, if w.get k = 1 then 1 * t else 1 * (1 - t)] :
    EuclideanSpace ℝ (Fin 3))) s 2 = _
  split_ifs with h
  · rw [(hasDerivAt_triple (hasDerivAt_const s ((k.val : ℝ) + 1)) (hasDerivAt_const s (0 : ℝ))
      ((hasDerivAt_id' s).const_mul 1)).deriv]
    simp
  · rw [(hasDerivAt_triple (hasDerivAt_const s ((k.val : ℝ) + 1)) (hasDerivAt_const s (0 : ℝ))
      (((hasDerivAt_id' s).const_sub 1).const_mul 1)).deriv]
    simp

/-- The signed strands lie in the plane of the diagram. -/
theorem signedStrands_flat (w : List ℤˣ) (p : (TangleSkeleton.signedStrands w).Point) :
    (Tangle.signedStrands w 1 one_pos).toFun p 1 = 0 := by
  rcases p with ⟨i, _⟩ | ⟨k, s⟩
  · exact i.elim0
  · rfl

/-- The signed strands are in general position. -/
theorem signedStrands_isInGeneralPosition (w : List ℤˣ) :
    (Tangle.signedStrands w 1 one_pos).IsInGeneralPosition := by
  refine ⟨fun i => i.elim0, fun k s _ c h => ?_,
    fun p q h => absurd h (Kontsevich.RoundUnknot.not_passesOver_of_flat _ (signedStrands_flat w) p q),
    fun p q r h => absurd h
      (Kontsevich.RoundUnknot.not_passesOver_of_flat _ (signedStrands_flat w) p q)⟩
  have h2 := congrArg (· 2) h
  simp only [PiLp.smul_apply, smul_eq_mul] at h2
  erw [signedStrands_velocity_two w k s] at h2
  have hc : c = 0 := by split_ifs at h2 <;> simpa using h2.symm
  have h1 := congrArg (· 1) h
  simp [hc] at h1

/-! ### Moves of the plane do not mirror -/

open Kontsevich.RoundUnknot in
/-- The mirrored circle is in general position. -/
theorem mirrorCircT_isInGeneralPosition : mirrorCircT.IsInGeneralPosition :=
  isInGeneralPosition_of_flat _ mirrorCircT_flat.1 mirrorCircT_flat.2 fun j => j.elim0

open Kontsevich.RoundUnknot in
/-- Non-example: the circle run anticlockwise is not equivalent to the circle run clockwise: the
moves keep the left and right order on each line and the direction along the curve. -/
theorem circle_not_equivalent_mirror :
    ¬ (TangleDiagram.mk ⟨circT, gpCirc⟩).Equivalent
      (TangleDiagram.mk ⟨mirrorCircT, mirrorCircT_isInGeneralPosition⟩) := by
  rintro ⟨T, T', σ, f, b, hT, hT', hb, hh, -, hd, -, hp⟩
  obtain ⟨hT0, ρ, hρ, -⟩ := (mk_eq_mk_iff ⟨circT, gpCirc⟩ T).1 hT.symm
  obtain ⟨hT1, ρ', hρ', -⟩ := (mk_eq_mk_iff T' ⟨mirrorCircT, mirrorCircT_isInGeneralPosition⟩).1 hT'
  change (5 : ℝ) = T.1.height at hT0
  change T'.1.height = (5 : ℝ) at hT1
  obtain rfl : b = 1 := by
    rw [← hT0, hT1] at hh
    linarith
  obtain ⟨τ, hτ⟩ := QTangleFurtherChecks4.exists_reparam_comp ρ σ
  obtain ⟨τ', hτ'⟩ := QTangleFurtherChecks4.exists_reparam_comp τ ρ'
  let i : Fin 1 := 0
  let g : ℝ → ℝ := τ'.circ i
  have himg : ∀ θ : ℝ, θ ∈ Ioc (-Real.pi) Real.pi →
      mirrorCircT.projection (.inl (i, Circle.exp (g θ))) =
        (f (2 + Real.cos θ, 2 + Real.sin θ), 2 + Real.sin θ) := by
    intro θ hθ
    have h1 : τ'.toFun (.inl (i, Circle.exp θ)) = .inl (i, Circle.exp (g θ)) := by
      show Sum.inl (i, Circle.exp (τ'.circ i (Complex.arg (Circle.exp θ)))) = _
      rw [Circle.arg_exp hθ.1 hθ.2]
      rfl
    rw [← h1, hτ', hτ]
    refine (congrFun hρ' _).trans ((hp _ (.inl (i, Circle.exp θ))).1.trans ?_)
    have e : T.1.projection (ρ.toFun (.inl (i, Circle.exp θ))) =
        (2 + Real.cos θ, 2 + Real.sin θ) :=
      (congrFun hρ _).trans (circle_projection i θ).1
    rw [e, one_mul]
  have hpr : ∀ θ : ℝ, mirrorCircT.projection (.inl (i, Circle.exp θ)) =
      (2 - Real.cos θ, 2 + Real.sin θ) := fun θ => (circle_projection i θ).2
  have a0 := himg 0 ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos.le⟩
  have a1 := himg (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have a2 := himg Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [hpr] at a0 a1 a2
  simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi,
    Real.cos_pi, Prod.mk.injEq, add_zero, add_eq_left, add_right_inj] at a0 a1 a2
  have hlt : f ((2 : ℝ) + -1, 2) < f ((2 : ℝ) + 1, 2) :=
    strictMono_of_deriv_pos (fun x => hd x 2) (show (2 : ℝ) + -1 < 2 + 1 by norm_num)
  have hmono : StrictMono g := τ'.circ_strictMono i
  have hper : g Real.pi < g 0 + 2 * Real.pi := by
    rw [← τ'.circ_add i 0]
    exact hmono (by linarith [Real.pi_pos])
  have hc0 : Real.cos (g 0) = -1 := by
    have e := Real.sin_sq_add_cos_sq (g 0)
    rw [a0.2] at e
    have e2 := Real.sin_sq_add_cos_sq (g Real.pi)
    rw [a2.2] at e2
    have hlt' : Real.cos (g 0) < Real.cos (g Real.pi) := by
      rw [← a0.1, ← a2.1] at hlt
      linarith
    rcases sq_eq_one_iff.1 (show Real.cos (g 0) ^ 2 = 1 by linarith) with h | h
    · linarith [Real.cos_le_one (g Real.pi)]
    · exact h
  have hcπ : Real.cos (g Real.pi) = 1 := by
    have e2 := Real.sin_sq_add_cos_sq (g Real.pi)
    rw [a2.2] at e2
    have hlt' : Real.cos (g 0) < Real.cos (g Real.pi) := by
      rw [← a0.1, ← a2.1] at hlt
      linarith
    rcases sq_eq_one_iff.1 (show Real.cos (g Real.pi) ^ 2 = 1 by linarith) with h | h
    · exact h
    · linarith [hc0]
  obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.1 hc0
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hcπ
  obtain ⟨l, hl⟩ := Real.sin_eq_one_iff.1 a1.2
  have h01 : g 0 < g (Real.pi / 2) := hmono (by linarith [Real.pi_pos])
  have h12 : g (Real.pi / 2) < g Real.pi := hmono (by linarith [Real.pi_pos])
  rw [← hm, ← hl] at h01
  rw [← hl, ← hn] at h12
  rw [← hm, ← hn] at hper
  have e1 : m < l := by
    by_contra hle
    have : (l : ℝ) ≤ m := by exact_mod_cast not_lt.1 hle
    nlinarith [Real.pi_pos]
  have e2 : l < n := by
    by_contra hle
    have : (n : ℝ) ≤ l := by exact_mod_cast not_lt.1 hle
    nlinarith [Real.pi_pos]
  have e3 : n < m + 2 := by
    by_contra hle
    have : (m : ℝ) + 2 ≤ n := by exact_mod_cast not_lt.1 hle
    nlinarith [Real.pi_pos]
  omega

/-! ### Moves of the plane scale the levels affinely -/

open Kontsevich.RoundUnknot in
/-- Of two equivalent diagrams of the upper half-circle in boxes of heights `h` and `h'` the second
box is no higher: the top level is `1` in both. -/
theorem height_le_of_equivalent_maxT {h h' : ℝ} {hh : 1 < h} {hh' : 1 < h'}
    (e : (TangleDiagram.mk ⟨maxT h hh, gpMax h hh⟩).Equivalent
      (TangleDiagram.mk ⟨maxT h' hh', gpMax h' hh'⟩)) : h' ≤ h := by
  obtain ⟨T, T', σ, f, b, hT, hT', hb, hht, -, -, -, hp⟩ := e
  obtain ⟨hT0, ρ, hρ, -⟩ := (mk_eq_mk_iff ⟨maxT h hh, gpMax h hh⟩ T).1 hT.symm
  obtain ⟨hT1, ρ', hρ', -⟩ := (mk_eq_mk_iff T' ⟨maxT h' hh', gpMax h' hh'⟩).1 hT'
  change h = T.1.height at hT0
  change T'.1.height = h' at hT1
  have hle : ∀ p, ((maxT h' hh').projection p).2 ≤ 1 := by
    rintro (⟨i, _⟩ | ⟨j, s⟩)
    · exact i.elim0
    · exact Real.sin_le_one _
  let p₀ : maxSkel.Point := .inr ((0 : Fin 1), Kontsevich.RoundUnknot.half)
  have e1 : (T'.1.projection (σ.toFun (ρ.toFun p₀))).2 = b * 1 := by
    rw [(hp (ρ.toFun p₀) (ρ.toFun p₀)).1, show T.1.projection (ρ.toFun p₀) = _ from congrFun hρ p₀]
    show b * Real.sin (Real.pi * (1 / 2)) = b * 1
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [← hT1, hht, ← hT0]
  have := hle (ρ'.toFun (σ.toFun (ρ.toFun p₀)))
  rw [show (maxT h' hh').projection (ρ'.toFun (σ.toFun (ρ.toFun p₀))) = _ from congrFun hρ' _,
    e1, mul_one] at this
  nlinarith

open Kontsevich.RoundUnknot in
/-- Non-example: the upper half-circle in boxes of different heights gives inequivalent diagrams,
although an increasing change of levels that is not affine carries one to the other. -/
theorem maxT_not_equivalent {h h' : ℝ} (hh : 1 < h) (hh' : 1 < h') (hne : h ≠ h') :
    ¬ (TangleDiagram.mk ⟨maxT h hh, gpMax h hh⟩).Equivalent
      (TangleDiagram.mk ⟨maxT h' hh', gpMax h' hh'⟩) :=
  fun e => hne (le_antisymm (height_le_of_equivalent_maxT ((equivalent_isEquivalence _).symm e))
    (height_le_of_equivalent_maxT e))

/-! ### A cap with a strand on its left -/

open Kontsevich.RoundUnknot Real in
/-- The upper half-circle in the box `4 × 2` with a straight strand on its left. -/
noncomputable def strandCap : Tangle TangleSkeleton.strandCap :=
  { inflectedCap with
    arc := ![strandCupArc 0, maxArc]
    arc_contDiff := (Fin.forall_fin_two
      (p := fun j => ContDiff ℝ _ (![strandCupArc 0, maxArc] j))).2
      ⟨strandCup.arc_contDiff (0 : Fin 2), contDiff_maxArc⟩
    arc_deriv_ne_zero := (Fin.forall_fin_two
        (p := fun j => ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv (![strandCupArc 0, maxArc] j) s ≠ 0)).2
      ⟨fun s hs => strandCup.arc_deriv_ne_zero (0 : Fin 2) s hs, fun s _ => by
        show deriv maxArc s ≠ 0
        rw [(hasDerivAt_maxArc s).deriv]; exact smul_tan_ne_zero _⟩
    injective := by
      suffices H : ∀ (j j' : Fin 2) (s s' : unitInterval), ![strandCupArc 0, maxArc] j s =
          ![strandCupArc 0, maxArc] j' s' → j = j' ∧ s = s' by
        rintro (⟨i, _⟩ | ⟨j, s⟩) (⟨i', _⟩ | ⟨j', s'⟩) hq
        · exact i.elim0
        · exact i.elim0
        · exact i'.elim0
        · obtain ⟨rfl, rfl⟩ := H j j' s s' hq
          rfl
      intro j j' s s' hq
      have h0 := congrArg (· 0) hq
      have h2 := congrArg (· 2) hq
      fin_cases j <;> fin_cases j' <;> simp [strandCupArc, maxArc] at h0 h2 ⊢
      · exact Subtype.ext h2
      · linarith [Real.neg_one_le_cos (π * s')]
      · linarith [Real.neg_one_le_cos (π * s)]
      · exact Subtype.ext (mul_left_cancel₀ pi_ne_zero
          (Real.injOn_cos (pi_mul_mem_Icc s.2) (pi_mul_mem_Icc s'.2) h0))
    arc_end := by
      intro j b
      change Fin 2 at j
      fin_cases j <;> cases b
      · show strandCupArc 0 0 = !₂[1 / 2, 0, 0]
        exact vec_ext rfl rfl (mul_zero 2)
      · show strandCupArc 0 1 = !₂[1 / 2, 0, 2]
        exact vec_ext rfl rfl (mul_one 2)
      · show maxArc 0 = !₂[3, 0, 0]
        apply vec_ext <;> norm_num
      · show maxArc 1 = !₂[1, 0, 0]
        apply vec_ext <;> norm_num
    arc_mem := (Fin.forall_fin_two (p := fun j => ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ![strandCupArc 0, maxArc] j s ∈ tangleBoxInterior 4 2)).2
      ⟨fun s hs => strandCup.arc_mem (0 : Fin 2) s hs,
        fun s hs => (maxT 2 one_lt_two).arc_mem (0 : Fin 1) s hs⟩ }

open Kontsevich.RoundUnknot in
/-- The strand with a cap on its right lies in the plane `y = 0`. -/
theorem strandCap_flat : ∀ p : TangleSkeleton.strandCap.Point, strandCap.toFun p 1 = 0 := by
  rintro (⟨i, _⟩ | ⟨j, s⟩)
  · exact i.elim0
  · change Fin 2 at j
    fin_cases j <;> rfl

open Kontsevich.RoundUnknot in
/-- The strand with a cap on its right is in general position. -/
theorem strandCap_isInGeneralPosition : strandCap.IsInGeneralPosition :=
  isInGeneralPosition_of_flat _ strandCap_flat (fun i => i.elim0)
    ((Fin.forall_fin_two (p := fun j => ∀ s, deriv (![strandCupArc 0, maxArc] j) s 1 = 0)).2
      ⟨fun s => by
        show deriv (strandCupArc 0) s 1 = 0
        rw [(hasDerivAt_strandCupArc_zero s).deriv]; rfl, fun s => by
        show deriv maxArc s 1 = 0
        rw [(hasDerivAt_maxArc s).deriv]; exact smul_tan_one _⟩)

open Kontsevich.RoundUnknot Real in
/-- Example: the upper half-circle with one strand on its left is `V_{2,3}`: one point of its
level lies left of the maximum and none lies right of it, so `k` counts from the left. -/
theorem strandCap_isVPiece :
    (TangleDiagram.mk ⟨strandCap, strandCap_isInGeneralPosition⟩).IsVPiece 2 3 := by
  refine ⟨rfl, rfl, ⟨strandCap, strandCap_isInGeneralPosition⟩, rfl,
    not_passesOver_of_flat _ strandCap_flat,
    .inr ((1 : Fin 2), Kontsevich.RoundUnknot.half), ?_, ?_⟩
  · ext r
    rcases r with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    change Fin 2 at j
    show (deriv (![strandCupArc 0, maxArc] j) s) 2 = 0 ↔
      Sum.inr (j, s) = Sum.inr ((1 : Fin 2), Kontsevich.RoundUnknot.half)
    fin_cases j
    · show (deriv (strandCupArc 0) s) 2 = 0 ↔ _
      rw [(hasDerivAt_strandCupArc_zero s).deriv]
      simp
    · show (deriv maxArc s) 2 = 0 ↔ _
      rw [(hasDerivAt_maxArc s).deriv, Kontsevich.RoundUnknot.tan, smul_vec, vec_two,
        mul_eq_zero, or_iff_right pi_ne_zero, cos_pi_mul_eq_zero]
      exact ⟨fun e => by subst e; rfl, fun e => (Prod.mk.inj (Sum.inr_injective e)).2⟩
  · suffices e : {r | (strandCap.projection r).2 = (strandCap.projection
        (.inr ((1 : Fin 2), Kontsevich.RoundUnknot.half))).2 ∧ (strandCap.projection r).1 <
        (strandCap.projection (.inr ((1 : Fin 2), Kontsevich.RoundUnknot.half))).1} =
        {.inr ((0 : Fin 2), Kontsevich.RoundUnknot.half)} by
      rw [Tangle.leftCount, e, Set.ncard_singleton]
    ext r
    rcases r with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    change Fin 2 at j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases j
    · change (2 * (s : ℝ) = Real.sin (π * (1 / 2)) ∧
        (1 / 2 : ℝ) < 2 + Real.cos (π * (1 / 2))) ↔ _
      rw [show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, cos_pi_div_two]
      refine ⟨fun h => congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_)), fun h => ?_⟩
      · show (s : ℝ) = 1 / 2
        linarith [h.1]
      · have := congrArg Subtype.val (Prod.mk.inj (Sum.inr_injective h)).2
        change (s : ℝ) = 1 / 2 at this
        constructor <;> linarith
    · change (Real.sin (π * s) = Real.sin (π * (1 / 2)) ∧
        2 + Real.cos (π * s) < 2 + Real.cos (π * (1 / 2))) ↔ _
      rw [show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, cos_pi_div_two]
      refine ⟨fun h => ?_, fun h => absurd (Prod.mk.inj (Sum.inr_injective h)).1
        (fun e => absurd (congrArg Fin.val e) (by norm_num))⟩
      exfalso
      nlinarith [sin_sq_add_cos_sq (π * s), h.1, h.2]

end TangleDiagramSanity

/-!
# Tests for reparametrisations of a skeleton
-/

namespace ReparamSanity

open Set Function Real QTangleFurtherChecks4

/-- The skeleton of one circle and no arc. -/
def oneCircle : TangleSkeleton where
  circles := 1
  arcs := 0
  top := 0
  bottom := 0
  ends := Equiv.equivOfIsEmpty _ _

/-- The bulge `t ↦ t + sin t / 2` of the one circle: it is not a rotation. -/
noncomputable def bulge : oneCircle.Reparam where
  circ _ t := t + Real.sin t / 2
  arc j := j.elim0
  circ_continuous _ := by fun_prop
  circ_strictMono _ := by
    intro x y hxy
    have h := abs_le.1 (Real.abs_sin_sub_sin_le x y)
    rw [abs_of_neg (by linarith : x - y < 0)] at h
    show x + Real.sin x / 2 < y + Real.sin y / 2
    linarith
  circ_add _ t := by
    show t + 2 * π + Real.sin (t + 2 * π) / 2 = t + Real.sin t / 2 + 2 * π
    rw [Real.sin_add_two_pi]
    ring
  arc_continuous j := j.elim0
  arc_strictMono j := j.elim0
  arc_zero j := j.elim0
  arc_one j := j.elim0

/-- On a circle, the image of the point of angle `t` is the point of angle `circ t`, whatever
angle represents the point. -/
theorem reparam_circle_exp {X : TangleSkeleton} (σ : X.Reparam) (i : Fin X.circles) (t : ℝ) :
    σ.toFun (.inl (i, Circle.exp t)) = .inl (i, Circle.exp (σ.circ i t)) := by
  rw [toFun_inl, exp_circ_arg_exp]

/-- A value: the bulge moves the point of angle `π / 2` to the point of angle `π / 2 + 1 / 2`. -/
theorem bulge_apply : bulge.toFun (.inl ((0 : Fin 1), Circle.exp (π / 2))) =
    .inl ((0 : Fin 1), Circle.exp (π / 2 + 1 / 2)) := by
  refine (reparam_circle_exp bulge (0 : Fin 1) (π / 2)).trans ?_
  show Sum.inl ((0 : Fin 1), Circle.exp (π / 2 + Real.sin (π / 2) / 2)) = _
  rw [Real.sin_pi_div_two]
  rfl

/-- Every circle may be rotated by any angle, on its own points. -/
theorem exists_reparam_rotation (X : TangleSkeleton) (θ : ℝ) :
    ∃ σ : X.Reparam, ∀ i t,
      σ.toFun (.inl (i, Circle.exp t)) = .inl (i, Circle.exp (t + θ)) :=
  ⟨{ circ := fun _ t => t + θ
     arc := fun _ s => s
     circ_continuous := fun _ => by fun_prop
     circ_strictMono := fun _ => strictMono_id.add_const θ
     circ_add := fun _ t => add_right_comm t _ _
     arc_continuous := fun _ => continuous_id
     arc_strictMono := fun _ => strictMono_id
     arc_zero := fun _ => rfl
     arc_one := fun _ => rfl }, fun i t => reparam_circle_exp _ i t⟩

/-- A reparametrisation permutes the points of the skeleton. -/
theorem reparam_bijective {X : TangleSkeleton} (σ : X.Reparam) : Bijective σ.toFun := by
  obtain ⟨ρ, hρ⟩ := exists_reparam_inv σ
  exact ⟨LeftInverse.injective fun p => (hρ p).1,
    fun p => ⟨ρ.toFun p, (hρ p).2⟩⟩

/-- The reparametrisations are closed under composition and inverse. -/
theorem reparam_comp_inv {X : TangleSkeleton} (σ τ : X.Reparam) :
    (∃ ρ : X.Reparam, ρ.toFun = τ.toFun ∘ σ.toFun) ∧
      ∃ ρ : X.Reparam, LeftInverse ρ.toFun σ.toFun := by
  obtain ⟨ρ, hρ⟩ := exists_reparam_comp σ τ
  obtain ⟨ρ', hρ'⟩ := exists_reparam_inv σ
  exact ⟨⟨ρ, funext hρ⟩, ρ', fun p => (hρ' p).1⟩

/-- A map that fails to be a reparametrisation: reversing a circle, `exp t ↦ exp (-t)`. -/
theorem reparam_not_reverses {X : TangleSkeleton} (σ : X.Reparam) (i : Fin X.circles) :
    ¬ ∀ t, σ.toFun (.inl (i, Circle.exp t)) = .inl (i, Circle.exp (-t)) := by
  intro h
  let f : ℝ → ℝ := fun t => σ.circ i t + t
  have hk : ∀ t, ∃ m : ℤ, f t = m * (2 * π) := fun t => by
    have e := (Prod.mk.inj (Sum.inl.inj ((reparam_circle_exp σ i t).symm.trans (h t)))).2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    exact ⟨m, by show σ.circ i t + t = _; rw [hm]; ring⟩
  have hlt : f 0 < f 1 := add_lt_add (σ.circ_strictMono i zero_lt_one) zero_lt_one
  obtain ⟨n, hn⟩ := hk 0
  obtain ⟨m, hm⟩ := hk 1
  rw [hn, hm] at hlt
  have hnm : (n : ℝ) + 1 ≤ m := by
    exact_mod_cast Int.add_one_le_iff.2
      (Int.cast_lt.1 (lt_of_mul_lt_mul_right hlt (by positivity)))
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one
    ((σ.circ_continuous i).add continuous_id).continuousOn
    (show n * (2 * π) + π ∈ Icc (f 0) (f 1) by
      rw [hn, hm]; constructor <;> nlinarith [pi_pos])
  obtain ⟨k, hk'⟩ := hk t
  have e : ((2 * (k - n) : ℤ) : ℝ) = (1 : ℤ) := by
    have : (k : ℝ) * (2 * π) = n * (2 * π) + π := hk'.symm.trans ht
    push_cast
    exact mul_right_cancel₀ pi_pos.ne' (by linarith)
  have := Int.cast_inj.1 e
  omega

end ReparamSanity
