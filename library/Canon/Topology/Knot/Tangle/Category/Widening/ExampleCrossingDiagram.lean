import Canon.Topology.Knot.Tangle.Category

namespace TangleDiagramExamples

open Set Real
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A curve `s ↦ (u s, v s, w s)` in `ℝ³` has the velocity `(u', v', w')`. -/
theorem hasDerivAt_triple {u v w : ℝ → ℝ} {u' v' w' x : ℝ} (hu : HasDerivAt u u' x)
    (hv : HasDerivAt v v' x) (hw : HasDerivAt w w' x) :
    HasDerivAt (fun s => (!₂[u s, v s, w s] : ℝ³)) !₂[u', v', w'] x := by
  have h : (fun s => (!₂[u s, v s, w s] : ℝ³)) =
      fun s => u s • !₂[1, 0, 0] + v s • !₂[0, 1, 0] + w s • !₂[0, 0, 1] := by
    funext s
    ext i
    fin_cases i <;> simp
  have h' : (!₂[u', v', w'] : ℝ³) = u' • !₂[1, 0, 0] + v' • !₂[0, 1, 0] + w' • !₂[0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [h, h']
  exact ((hu.smul_const _).add (hv.smul_const _)).add (hw.smul_const _)

/-- The middle `1/2` of the unit interval. -/
noncomputable def halfPoint : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The first arc of `twist 2` is the straight segment `s ↦ (1 + s, 0, s)`. -/
theorem twistArc_two_zero : FramedTangle.twistArc 2 0 = fun s => !₂[1 + s, 0, s] := by
  funext s
  ext i
  fin_cases i <;> norm_num [FramedTangle.twistArc]

/-- The second arc of `twist 2` is `s ↦ (2 - s, s (1 - s), s)`, bowed behind the first. -/
theorem twistArc_two_one :
    FramedTangle.twistArc 2 1 = fun s => !₂[2 - s, s * (1 - s), s] := by
  funext s
  ext i
  fin_cases i <;> norm_num [FramedTangle.twistArc]
  ring

/-- The velocity of the first arc of `twist 2` is `(1, 0, 1)` everywhere. -/
theorem deriv_twistArc_two_zero (s : ℝ) :
    deriv (FramedTangle.twistArc 2 0) s = !₂[1, 0, 1] := by
  rw [twistArc_two_zero]
  exact (hasDerivAt_triple ((hasDerivAt_id' s).const_add 1) (hasDerivAt_const s (0 : ℝ))
    (hasDerivAt_id' s)).deriv

/-- The velocity of the second arc of `twist 2` at `s` is `(-1, 1 - 2 s, 1)`. -/
theorem deriv_twistArc_two_one (s : ℝ) :
    deriv (FramedTangle.twistArc 2 1) s = !₂[-1, 1 * (1 - s) + s * -1, 1] := by
  rw [twistArc_two_one]
  exact (hasDerivAt_triple ((hasDerivAt_id' s).const_sub 2)
    ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)) (hasDerivAt_id' s)).deriv

/-- Every arc of `twist 2` has height coordinate `s` at the parameter `s`. -/
theorem twistArc_two_height (j : Fin 2) (s : ℝ) : FramedTangle.twistArc 2 j s 2 = s := by
  simp [FramedTangle.twistArc]

/-- A point of the skeleton of `twist 2` lies on an arc: the skeleton has no circle. -/
theorem twist_two_point (p : (TangleSkeleton.twist 2).Point) :
    ∃ j : Fin 2, ∃ s : unitInterval, p = .inr (j, s) := by
  rcases p with ⟨i, _⟩ | ⟨j, s⟩
  · exact i.elim0
  · exact ⟨j, s, rfl⟩

/-- Two points of `twist 2` with the same projection to the `(x, z)`-plane have the same
parameter, since the height of a point is its parameter. -/
theorem twist_two_projection_param (j j' : Fin 2) (s s' : unitInterval)
    (h : (FramedTangle.twist 2).toTangle.projection (.inr (j, s)) =
      (FramedTangle.twist 2).toTangle.projection (.inr (j', s'))) : s = s' := by
  have h2 := congrArg Prod.snd h
  change FramedTangle.twistArc 2 j s 2 = FramedTangle.twistArc 2 j' s' 2 at h2
  rw [twistArc_two_height, twistArc_two_height] at h2
  exact Subtype.ext h2

/-- The crossing `X₊`, realised as `twist 2`, has a generic projection: the projected velocity is
`(1, 1)` on the first arc and `(-1, 1)` on the second; the height is the parameter, so a point of
the plane has at most one preimage on each arc and no triple point occurs; at a double point the
two projected velocities span the plane (determinant `± 2`). -/
theorem twist_two_isGeneric : (FramedTangle.twist 2).toTangle.IsGeneric := by
  have h01 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  refine ⟨fun p => ?_, fun p q r hpq hpr => ?_, fun p q hne h => ?_⟩
  · obtain ⟨j, s, rfl⟩ := twist_two_point p
    change (deriv (FramedTangle.twistArc 2 j) s 0, deriv (FramedTangle.twistArc 2 j) s 2) ≠ 0
    rcases h01 j with rfl | rfl
    · rw [deriv_twistArc_two_zero]; simp
    · rw [deriv_twistArc_two_one]; simp
  · obtain ⟨j, s, rfl⟩ := twist_two_point p
    obtain ⟨j', s', rfl⟩ := twist_two_point q
    obtain ⟨j'', s'', rfl⟩ := twist_two_point r
    obtain rfl := twist_two_projection_param _ _ _ _ hpq
    obtain rfl := twist_two_projection_param _ _ _ _ hpr
    rcases h01 j with rfl | rfl <;> rcases h01 j' with rfl | rfl <;>
      rcases h01 j'' with rfl | rfl <;> simp
  · obtain ⟨j, s, rfl⟩ := twist_two_point p
    obtain ⟨j', s', rfl⟩ := twist_two_point q
    obtain rfl := twist_two_projection_param _ _ _ _ h
    change deriv (FramedTangle.twistArc 2 j) s 0 * deriv (FramedTangle.twistArc 2 j') s 2 -
      deriv (FramedTangle.twistArc 2 j) s 2 * deriv (FramedTangle.twistArc 2 j') s 0 ≠ 0
    rcases h01 j with rfl | rfl <;> rcases h01 j' with rfl | rfl
    · exact absurd rfl hne
    · rw [deriv_twistArc_two_zero, deriv_twistArc_two_one]
      norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · rw [deriv_twistArc_two_zero, deriv_twistArc_two_one]
      norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · exact absurd rfl hne

/-- The crossing `X₊` as `twist 2` inhabits the hypotheses of the over-point row of the plane
diagram: it is generic, and the middles of its two arcs are the points `(3/2, 0, 1/2)` and
`(3/2, 1/4, 1/2)`, one behind the other as seen from `y = -∞`. -/
theorem twist_two_crossing_points :
    (FramedTangle.twist 2).toTangle.IsGeneric ∧
      (FramedTangle.twist 2).toTangle.toFun (.inr ((0 : Fin 2), halfPoint)) =
        !₂[3 / 2, 0, 1 / 2] ∧
      (FramedTangle.twist 2).toTangle.toFun (.inr ((1 : Fin 2), halfPoint)) =
        !₂[3 / 2, 1 / 4, 1 / 2] := by
  refine ⟨twist_two_isGeneric, ?_, ?_⟩
  · change FramedTangle.twistArc 2 0 (1 / 2) = _
    rw [twistArc_two_zero]
    ext i
    fin_cases i <;> norm_num
  · change FramedTangle.twistArc 2 1 (1 / 2) = _
    rw [twistArc_two_one]
    ext i
    fin_cases i <;> norm_num

/-- The plane diagram of the crossing `X₊` (as `twist 2`) marks exactly one point of its skeleton
as an overcrossing point: the middle of the first arc, `(3/2, 0, 1/2)`. The only double point of
the projection is `(3/2, 1/2)`, where the first arc (`y = 0`) passes in front of the second
(`y = 1/4`). -/
theorem twist_two_planeDiagram_over :
    (FramedTangle.twist 2).toTangle.planeDiagram.2 = {.inr ((0 : Fin 2), halfPoint)} := by
  have h01 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  ext p
  obtain ⟨j, s, rfl⟩ := twist_two_point p
  simp only [Tangle.planeDiagram, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨q, hne, h, hlt⟩
    obtain ⟨j', s', rfl⟩ := twist_two_point q
    obtain rfl := (twist_two_projection_param _ _ _ _ h).symm
    have hx := congrArg Prod.fst h
    change FramedTangle.twistArc 2 j' s 0 = FramedTangle.twistArc 2 j s 0 at hx
    change FramedTangle.twistArc 2 j s 1 < FramedTangle.twistArc 2 j' s 1 at hlt
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    rcases h01 j with rfl | rfl <;> rcases h01 j' with rfl | rfl
    · exact absurd rfl hne
    · rw [twistArc_two_zero, twistArc_two_one] at hx
      norm_num at hx
      have hs : s = halfPoint := Subtype.ext (by simp only [halfPoint]; linarith)
      rw [hs]
    · rw [twistArc_two_zero, twistArc_two_one] at hlt
      norm_num at hlt
      nlinarith
    · exact absurd rfl hne
  · intro hp
    rw [hp]
    refine ⟨.inr ((1 : Fin 2), halfPoint), fun h => ?_, ?_, ?_⟩
    · simp only [Sum.inr.injEq] at h
      exact absurd (congrArg (fun x => x.1.val) h) (by decide)
    · change (FramedTangle.twistArc 2 1 (1 / 2) 0, FramedTangle.twistArc 2 1 (1 / 2) 2) =
        (FramedTangle.twistArc 2 0 (1 / 2) 0, FramedTangle.twistArc 2 0 (1 / 2) 2)
      rw [twistArc_two_zero, twistArc_two_one]
      norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · change FramedTangle.twistArc 2 0 (1 / 2) 1 < FramedTangle.twistArc 2 1 (1 / 2) 1
      rw [twistArc_two_zero, twistArc_two_one]
      norm_num

/-- The skeleton of one circle and no arcs, with no ends. -/
def circleSkeleton : TangleSkeleton := (TangleSkeleton.twist 0).withCircles 1

/-- The round circle of radius `1/4` about `(1/2, 0, 1/2)` in the plane `x = 1/2`, given by
`z ↦ (1/2, Im z / 4, 1/2 + Re z / 4)`, in the box of width `1` and height `1`: a knot (the
unknot) standing edge-on to the viewer at `y = -∞`. -/
noncomputable def edgeOnCircle : Tangle circleSkeleton where
  width := 1
  height := 1
  width_pos := one_pos
  height_pos := one_pos
  circ _ z := !₂[1 / 2, (z : ℂ).im / 4, 1 / 2 + (z : ℂ).re / 4]
  arc j := j.elim0
  circ_contDiff _ := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero _ t h := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    rw [(hasDerivAt_triple (hasDerivAt_const t (1 / 2 : ℝ)) ((hasDerivAt_sin t).div_const 4)
      (((hasDerivAt_cos t).div_const 4).const_add (1 / 2))).deriv] at h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp at h1 h2
    nlinarith [sin_sq_add_cos_sq t]
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (⟨i, z⟩ | ⟨j, _⟩) (⟨i', z'⟩ | ⟨j', _⟩) h
    · obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
      simp only [Sum.elim_inl] at h
      have h1 := congrArg (· 1) h
      have h2 := congrArg (· 2) h
      simp at h1 h2
      rw [Circle.ext (Complex.ext h2 h1)]
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono a := a.elim0
  bottomX_strictMono a := a.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem _ z := by
    have hr := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq (Circle.norm_coe z))
    have hi := abs_le.1 ((Complex.abs_im_le_norm z).trans_eq (Circle.norm_coe z))
    simp only [tangleBoxInterior, mem_ofPred_eq, mem_Ioo, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hr.1, hr.2, hi.1, hi.2]
  arc_mem j := j.elim0

/-- At the point `1` of the edge-on circle the velocity is `(0, 1/4, 0)`, perpendicular to the
`(x, z)`-plane: its projection is zero. -/
theorem edgeOnCircle_velocity_one :
    edgeOnCircle.velocity (.inl (⟨0, Nat.one_pos⟩, 1)) = !₂[0, 1 / 4, 0] := by
  have hf : (fun t => edgeOnCircle.circ ⟨0, Nat.one_pos⟩ (1 * Circle.exp t)) =
      fun t => !₂[1 / 2, sin t / 4, 1 / 2 + cos t / 4] := by
    funext t
    simp only [edgeOnCircle, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  change deriv (fun t => edgeOnCircle.circ ⟨0, Nat.one_pos⟩ (1 * Circle.exp t)) 0 = _
  rw [hf, (hasDerivAt_triple (hasDerivAt_const 0 (1 / 2 : ℝ)) ((hasDerivAt_sin 0).div_const 4)
    (((hasDerivAt_cos 0).div_const 4).const_add (1 / 2))).deriv]
  ext i
  fin_cases i <;> simp

/-- A circle seen edge-on is not generic: its projection to the `(x, z)`-plane is a segment, and
at the point `1` of the circle the projected velocity vanishes, so the first clause (no cusps)
fails. -/
theorem edgeOnCircle_not_isGeneric : ¬ edgeOnCircle.IsGeneric := by
  intro h
  apply h.1 (.inl (⟨0, Nat.one_pos⟩, 1))
  rw [edgeOnCircle_velocity_one]
  simp

/-- The curve `s ↦ (1 + sin u · s (1 - s), 0, s)` has the velocity
`(sin u · (1 - 2 s), 0, 1)`. -/
theorem hasDerivAt_bentArc (u s : ℝ) :
    HasDerivAt (fun s : ℝ => !₂[1 + sin u * (s * (1 - s)), 0, s])
      !₂[sin u * (1 * (1 - s) + s * -1), 0, 1] s :=
  hasDerivAt_triple
    ((((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).const_mul (sin u)).const_add 1)
    (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_id' s)

/-- The strand `s ↦ (1 + sin u · s (1 - s), 0, s)` from `(1, 0, 0)` to `(1, 0, 1)` in the box of
width `2` and height `1`: straight for `u = 0`, bowed sideways in the plane `y = 0` otherwise (by
at most `1/4`). -/
noncomputable def bentStrand (u : ℝ) : Tangle (TangleSkeleton.twist 1) where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ i := i.elim0
  arc _ s := !₂[1 + sin u * (s * (1 - s)), 0, s]
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s _ h := by
    rw [(hasDerivAt_bentArc u s).deriv] at h
    have h2 := congrArg (· 2) h
    simp at h2
  injective := by
    rintro (⟨i, _⟩ | ⟨j, s, hs⟩) (⟨i', _⟩ | ⟨j', s', hs'⟩) h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) j j'
    have h2 : s = s' := by simpa using congrArg (· 2) h
    subst h2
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
    · show !₂[1 + sin u * (0 * (1 - 0)), 0, 0] = !₂[1, 0, 0]
      simp
    · show !₂[1 + sin u * (1 * (1 - 1)), 0, 1] = !₂[1, 0, 1]
      simp
  circ_mem i := i.elim0
  arc_mem _ s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hp : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have hq : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have ha := abs_le.1 (abs_sin_le_one u)
    simp only [tangleBoxInterior, mem_ofPred_eq, mem_Ioo, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h0, h1⟩ <;> nlinarith [ha.1, ha.2]

/-- Every bent strand has a generic projection: the projection `s ↦ (1 + sin u · s (1 - s), s)` is
injective (the height is the parameter) and its velocity has height component `1`. -/
theorem bentStrand_isGeneric (u : ℝ) : (bentStrand u).IsGeneric := by
  have hinj : Function.Injective (bentStrand u).projection := by
    rintro (⟨i, _⟩ | ⟨j, s, hs⟩) (⟨i', _⟩ | ⟨j', s', hs'⟩) h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) j j'
    have h2 := congrArg Prod.snd h
    simp only [Tangle.projection, Tangle.toFun, bentStrand, Sum.elim_inr] at h2
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    subst h2
    rfl
  refine ⟨?_, fun p q r hpq _ => .inl (hinj hpq), fun p q hpq h => absurd (hinj h) hpq⟩
  rintro (⟨i, _⟩ | ⟨j, s⟩)
  · exact i.elim0
  · change (deriv (fun s : ℝ => !₂[1 + sin u * (s * (1 - s)), 0, s]) s 0,
      deriv (fun s : ℝ => !₂[1 + sin u * (s * (1 - s)), 0, s]) s 2) ≠ 0
    rw [(hasDerivAt_bentArc u s).deriv]
    simp

/-- The isotopy moves the diagram: the middle of the strand projects to `(1, 1/2)` at `u = 0` and
to `(1 + sin 1 / 4, 1/2)` at `u = 1`, and `sin 1 ≠ 0`. -/
theorem bentStrand_projection_moves :
    (bentStrand 0).projection (.inr ((0 : Fin 1), halfPoint)) = (1, 1 / 2) ∧
      (bentStrand 1).projection (.inr ((0 : Fin 1), halfPoint)) = (1 + sin 1 / 4, 1 / 2) ∧
      sin 1 ≠ 0 := by
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_,
    (sin_pos_of_pos_of_lt_pi one_pos (by linarith [two_le_pi])).ne'⟩
  · simp only [Tangle.projection, Tangle.toFun, bentStrand, halfPoint, Sum.elim_inr]
    norm_num
  · simp only [Tangle.projection, Tangle.toFun, bentStrand, halfPoint, Sum.elim_inr]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · simp only [Tangle.projection, Tangle.toFun, bentStrand, halfPoint, Sum.elim_inr]
    norm_num
    ring
  · simp only [Tangle.projection, Tangle.toFun, bentStrand, halfPoint, Sum.elim_inr]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

end TangleDiagramExamples
