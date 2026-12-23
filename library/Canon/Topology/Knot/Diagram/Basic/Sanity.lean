/-
Tests for knot diagrams and link diagrams as closed plane curves with over-strands.
-/
import Canon.Topology.Knot.Diagram.Basic
import Canon.Lemmas.Knot.ShadowEightCurve
import Canon.Lemmas.Knot.ShadowHopfCurves
import Canon.Lemmas.Knot.ShadowTrefoilCurve
import Canon.Models.DiagramLiftIsotopy
import Canon.Models.TrefoilKnotType

/-!
# Tests for knot diagrams and link diagrams

Four diagrams are built: the round circle, without crossings; the figure-eight curve
`t ↦ (sin t, sin t cos t)`, which has one crossing, at the origin, where the branch through the
parameter `0` runs north-east and the branch through `π` north-west; the standard diagram of the
left trefoil, on the curve `t ↦ (2 + cos 3t)(cos 2t, sin 2t)`, with three negative crossings; and
the Hopf link diagram, two unit circles centred at `(0, 0)` and `(1, 0)` with two positive
crossings.  Curves with a point of velocity zero, with a tangential double point or covered twice
carry no diagram, nor do two circles that touch or coincide.  The tests compute velocities, double
points, over-strands and crossing signs on these, prove the first properties of reversal and of
the passage from a knot diagram to a link diagram with one component, and show that the round
circle is a diagram of the unknot alone and the trefoil diagram a diagram of the trefoil, not of
the unknot.
-/

namespace KnotDiagramSanity

open Real ShadowCurve

/-! ### Knot diagrams on three curves -/

/-- The round circle `z ↦ (Re z, Im z)`: a knot diagram without crossings and without
over-strands. -/
noncomputable def roundCircle : KnotDiagram :=
  ⟨round, contDiff_round, deriv_round_ne_zero, round_double, round_transversal, ∅,
    fun _ _ hzw h => absurd (round_injective h) hzw, fun _ hz => hz.elim⟩

/-- The figure-eight curve `z ↦ (Im z, Re z * Im z)` with the point `c`, one of the two points
`1 = e^{0}` and `-1 = e^{iπ}` that go to the origin, chosen as the over-strand of its one
crossing. -/
noncomputable def figureEightWith (c : Circle) (hc : (c : ℂ).im = 0) : KnotDiagram :=
  ⟨eight, contDiff_eight, deriv_eight_ne_zero, eight_double, eight_transversal, {c},
    eight_over_iff hc, eight_over_subset hc⟩

/-- The figure-eight diagram whose branch through the parameter `0` passes over. -/
noncomputable def figureEight : KnotDiagram := figureEightWith (Circle.exp 0) im_exp_zero

/-- The figure-eight diagram whose branch through the parameter `π` passes over: the crossing of
`figureEight` is switched. -/
noncomputable def figureEightSwitched : KnotDiagram := figureEightWith (Circle.exp π) im_exp_pi

/-- The standard diagram of the left trefoil with three crossings: the curve
`t ↦ (2 + cos 3t)(cos 2t, sin 2t)`, that is `z ↦ (2 + Re z³)(Re z², Im z²)`, the projection of
the trefoil `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`; at each crossing the branch of
height `sin 3t = Im z³ = 1` passes over. -/
noncomputable def leftTrefoil : KnotDiagram :=
  ⟨ShadowCurve.trefoil, contDiff_trefoil, deriv_trefoil_ne_zero, trefoil_double,
    trefoil_transversal, trefoilOver, trefoil_over_iff, trefoil_over_subset⟩

theorem roundCircle_toFun (t : ℝ) : roundCircle.toFun (Circle.exp t) = (cos t, sin t) :=
  round_exp t

theorem roundCircle_over : roundCircle.over = ∅ := rfl

theorem figureEight_toFun (t : ℝ) : figureEight.toFun (Circle.exp t) = (sin t, cos t * sin t) :=
  eight_exp t

theorem figureEight_over : figureEight.over = {Circle.exp 0} := rfl

theorem figureEightSwitched_toFun (z : Circle) :
    figureEightSwitched.toFun z = figureEight.toFun z := rfl

theorem figureEightSwitched_over : figureEightSwitched.over = {Circle.exp π} := rfl

/-- **A knot diagram with a crossing exists.**  The figure-eight curve, with one of the two
branches through the origin chosen, is a knot diagram. -/
theorem exists_figureEight :
    ∃ D : KnotDiagram, (∀ z : Circle, D.toFun z = ((z : ℂ).im, (z : ℂ).re * (z : ℂ).im)) ∧
      D.over = {Circle.exp 0} :=
  ⟨figureEight, fun _ => rfl, rfl⟩

/-- **The standard diagram of the trefoil exists.**  The curve `(2 + cos 3t)(cos 2t, sin 2t)`,
with the branch of height `Im z³ = sin 3t = 1` over at each crossing, is a knot diagram. -/
theorem exists_trefoil :
    ∃ D : KnotDiagram,
      (∀ z : Circle, D.toFun z = ((2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).re,
        (2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).im)) ∧
        D.over = {z | ((z ^ 3 : Circle) : ℂ).im = 1} :=
  ⟨leftTrefoil, fun _ => rfl, rfl⟩

theorem leftTrefoil_toFun (t : ℝ) :
    leftTrefoil.toFun (Circle.exp t) =
      ((2 + cos (3 * t)) * cos (2 * t), (2 + cos (3 * t)) * sin (2 * t)) :=
  trefoil_exp t

/-- **The trefoil diagram has three crossings**: its over-strand points are the three cube roots
`e^{iπ/6}`, `e^{5iπ/6}` and `e^{3iπ/2}` of `i`. -/
theorem over_leftTrefoil :
    leftTrefoil.over = {Circle.exp (π / 6), Circle.exp (5 * π / 6), Circle.exp (3 * π / 2)} :=
  trefoilOver_eq

theorem ncard_over_leftTrefoil : leftTrefoil.over.ncard = 3 := ncard_trefoilOver

/-- **The figure-eight curve carries exactly two diagrams.**  A diagram on this curve has one
over-strand point, and it is one of the two points over the origin. -/
theorem over_of_figureEight (D : KnotDiagram)
    (h : ∀ z : Circle, D.toFun z = ((z : ℂ).im, (z : ℂ).re * (z : ℂ).im)) :
    D.over = {Circle.exp 0} ∨ D.over = {Circle.exp π} := by
  have hf : ∀ z w, D.toFun z = D.toFun w ↔ eight z = eight w := fun z w => by rw [h, h]; rfl
  have hsub : ∀ z ∈ D.over, z = Circle.exp 0 ∨ z = Circle.exp π := fun z hz => by
    obtain ⟨w, hw, e⟩ := D.over_subset' z hz
    exact exists_ne_eight_eq_iff.1 ⟨w, hw, (hf w z).1 e⟩
  have hiff := D.over_iff' _ _ exp_zero_ne_exp_pi
    ((hf _ _).2 (eight_exp_zero.trans eight_exp_pi.symm))
  by_cases h0 : Circle.exp 0 ∈ D.over
  · refine Or.inl (Set.eq_singleton_iff_unique_mem.2 ⟨h0, fun z hz => ?_⟩)
    rcases hsub z hz with rfl | rfl
    · rfl
    · exact absurd hz (hiff.1 h0)
  · have hpi : Circle.exp π ∈ D.over := by
      by_contra hpi
      exact h0 (hiff.2 hpi)
    refine Or.inr (Set.eq_singleton_iff_unique_mem.2 ⟨hpi, fun z hz => ?_⟩)
    rcases hsub z hz with rfl | rfl
    · exact absurd hz h0
    · rfl

/-- **At every crossing one of the two branches is singled out.**  Over a double point of a
diagram there is an over-strand point. -/
theorem exists_over_of_isDoublePoint (D : KnotDiagram) {z : Circle} (h : D.IsDoublePoint z) :
    ∃ w, D.toFun w = D.toFun z ∧ w ∈ D.over := by
  obtain ⟨w, hw, e⟩ := h
  by_cases hz : z ∈ D.over
  · exact ⟨z, rfl, hz⟩
  · exact ⟨w, e, by_contra fun hw' => hz ((D.over_iff' z w hw.symm e.symm).2 hw')⟩

/-- Of two distinct points of the circle over one crossing, exactly one is an over-strand point:
the other is the under-strand. -/
theorem mem_over_xor (D : KnotDiagram) {z w : Circle} (hzw : z ≠ w)
    (h : D.toFun z = D.toFun w) : Xor (z ∈ D.over) (w ∈ D.over) := by
  have hiff := D.over_iff' z w hzw h
  by_cases hz : z ∈ D.over
  · exact Or.inl ⟨hz, hiff.1 hz⟩
  · exact Or.inr ⟨by_contra fun hw => hz (hiff.2 hw), hz⟩

/-- A diagram on an embedded curve has no over-strand: there is nothing to choose. -/
theorem over_eq_empty_of_injective (D : KnotDiagram) (h : Function.Injective D.toFun) :
    D.over = ∅ :=
  Set.eq_empty_of_forall_notMem fun z hz =>
    let ⟨_, hw, e⟩ := D.over_subset' z hz
    hw (h e)

/-- **No diagram on a curve that stops.**  The circle squashed onto a segment,
`t ↦ (cos t, 0)`, has velocity zero at `t = 0`, so no knot diagram has it for its curve. -/
theorem not_exists_squashed :
    ¬ ∃ D : KnotDiagram, ∀ z : Circle, D.toFun z = ((z : ℂ).re, (0 : ℝ)) := by
  rintro ⟨D, h⟩
  refine D.deriv_ne_zero' 0 ?_
  rw [show (fun t => D.toFun (Circle.exp t)) = fun t : ℝ => (cos t, (0 : ℝ)) from
    funext fun t => by rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]]
  rw [((hasDerivAt_cos 0).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).deriv, sin_zero, neg_zero]
  rfl

/-- **No diagram on a curve with a tangential double point.**  The circle run twice,
`t ↦ (cos 2t, sin 2t)`, passes through the point `(1, 0)` at `t = 0` and at `t = π` with the same
velocity, so no knot diagram has it for its curve. -/
theorem not_exists_doubled :
    ¬ ∃ D : KnotDiagram, ∀ z : Circle,
      D.toFun z = ((z : ℂ).re * (z : ℂ).re - (z : ℂ).im * (z : ℂ).im,
        2 * ((z : ℂ).re * (z : ℂ).im)) := by
  rintro ⟨D, h⟩
  have hfun : (fun t => D.toFun (Circle.exp t)) =
      fun t : ℝ => (cos t * cos t - sin t * sin t, 2 * (cos t * sin t)) :=
    funext fun t => by
      rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hd : ∀ t : ℝ, deriv (fun t => D.toFun (Circle.exp t)) t =
      (-(4 * (cos t * sin t)), 2 * (cos t * cos t - sin t * sin t)) := fun t => by
    rw [hfun]
    have hc := hasDerivAt_cos t
    have hs := hasDerivAt_sin t
    refine ((((hc.mul hc).sub (hs.mul hs)).prodMk ((hc.mul hs).const_mul 2)).congr_deriv
      ?_).deriv
    simp only [Prod.mk.injEq]
    constructor <;> ring
  have key := D.transversal' 0 π exp_zero_ne_exp_pi (by
    have h0 := congrFun hfun 0
    have h1 := congrFun hfun π
    simp only [cos_zero, sin_zero, cos_pi, sin_pi] at h0 h1
    rw [h0, h1]
    norm_num)
  rw [hd 0, hd π] at key
  simp only [cos_zero, sin_zero, cos_pi, sin_pi] at key
  norm_num at key

/-! ### The velocity -/

/-- **The velocity of the round circle** at the parameter `t` is `(-sin t, cos t)`, the unit
tangent vector turning counter-clockwise. -/
theorem velocity_of_circle (D : KnotDiagram)
    (h : ∀ z : Circle, D.toFun z = ((z : ℂ).re, (z : ℂ).im)) (t : ℝ) :
    D.velocity t = (-sin t, cos t) := by
  unfold KnotDiagram.velocity
  rw [show (fun t => D.toFun (Circle.exp t)) = fun t => round (Circle.exp t) from
    funext fun t => h _]
  exact deriv_round t

/-- The velocity of the figure-eight curve `t ↦ (sin t, sin t cos t)`. -/
theorem velocity_figureEight (t : ℝ) :
    figureEight.velocity t = (cos t, cos t * cos t - sin t * sin t) :=
  deriv_eight t

/-- The two branches of the figure-eight curve through its crossing have the velocities `(1, 1)`
and `(-1, 1)`. -/
theorem velocity_figureEight_crossing :
    figureEight.velocity 0 = (1, 1) ∧ figureEight.velocity π = (-1, 1) :=
  ⟨deriv_eight_zero, deriv_eight_pi⟩

/-- **The velocity of the trefoil curve** `(2 + cos 3t)(cos 2t, sin 2t)`. -/
theorem velocity_leftTrefoil (t : ℝ) :
    leftTrefoil.velocity t =
      (-(3 * sin (3 * t)) * cos (2 * t) - 2 * (2 + cos (3 * t)) * sin (2 * t),
        -(3 * sin (3 * t)) * sin (2 * t) + 2 * (2 + cos (3 * t)) * cos (2 * t)) :=
  deriv_trefoil t

/-- The velocity of a diagram vanishes nowhere: the curve is immersed. -/
theorem velocity_ne_zero (D : KnotDiagram) (t : ℝ) : D.velocity t ≠ 0 :=
  D.deriv_ne_zero' t

/-- The velocity is a function on the circle: it has period `2π`. -/
theorem velocity_add_two_pi (D : KnotDiagram) (t : ℝ) :
    D.velocity (t + 2 * π) = D.velocity t := by
  unfold KnotDiagram.velocity
  rw [← deriv_comp_add_const (f := fun t => D.toFun (Circle.exp t))]
  simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The velocity of the reversed diagram at `t` is the opposite of the velocity of the diagram at
`-t`. -/
theorem velocity_reverse (D : KnotDiagram) (t : ℝ) :
    D.reverse.velocity t = -D.velocity (-t) := by
  unfold KnotDiagram.velocity
  rw [← deriv_comp_neg (f := fun t => D.toFun (Circle.exp t))]
  simp only [KnotDiagram.reverse, Circle.exp_neg]

/-! ### Double points -/

/-- **The round circle has no double point.** -/
theorem not_isDoublePoint_of_circle (D : KnotDiagram)
    (h : ∀ z : Circle, D.toFun z = ((z : ℂ).re, (z : ℂ).im)) (z : Circle) :
    ¬ D.IsDoublePoint z := by
  rintro ⟨w, hw, e⟩
  rw [h, h] at e
  exact hw (round_injective e)

/-- **The double points of the figure-eight curve** are the two points `1` and `-1` of the circle
that go to the origin. -/
theorem isDoublePoint_figureEight_iff (z : Circle) :
    figureEight.IsDoublePoint z ↔ z = Circle.exp 0 ∨ z = Circle.exp π :=
  exists_ne_eight_eq_iff

/-- **The double points of the trefoil curve** are the six points with `Re z³ = cos 3t = 0`, two
over each of its three crossings. -/
theorem isDoublePoint_of_trefoil_iff (D : KnotDiagram)
    (h : ∀ z : Circle, D.toFun z = ((2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).re,
      (2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).im)) (z : Circle) :
    D.IsDoublePoint z ↔ ((z ^ 3 : Circle) : ℂ).re = 0 := by
  rw [← exists_ne_trefoil_eq_iff]
  unfold KnotDiagram.IsDoublePoint
  simp only [h]
  rfl

/-- An over-strand point is a double point. -/
theorem isDoublePoint_of_mem_over (D : KnotDiagram) {z : Circle} (h : z ∈ D.over) :
    D.IsDoublePoint z :=
  D.over_subset' z h

/-- **The curve meets itself exactly twice at a double point**: a double point has exactly one
partner. -/
theorem existsUnique_of_isDoublePoint (D : KnotDiagram) {z : Circle} (h : D.IsDoublePoint z) :
    ∃! w, w ≠ z ∧ D.toFun w = D.toFun z := by
  obtain ⟨w, hw, e⟩ := h
  refine ⟨w, ⟨hw, e⟩, fun w' ⟨hw', e'⟩ => ?_⟩
  rcases D.double' z w w' e.symm e'.symm with h1 | h1 | h1
  · exact absurd h1.symm hw
  · exact absurd h1.symm hw'
  · exact h1.symm

/-- The double points of the reversed diagram are the inverses of those of the diagram. -/
theorem isDoublePoint_reverse (D : KnotDiagram) (z : Circle) :
    D.reverse.IsDoublePoint z ↔ D.IsDoublePoint z⁻¹ := by
  constructor
  · rintro ⟨w, hw, e⟩
    exact ⟨w⁻¹, fun h => hw (inv_injective h), e⟩
  · rintro ⟨w, hw, e⟩
    refine ⟨w⁻¹, fun h => hw (by rw [← h, inv_inv]), ?_⟩
    show D.toFun w⁻¹⁻¹ = D.toFun z⁻¹
    rw [inv_inv, e]

/-! ### Reversal -/

/-- The reversed diagram runs the curve backwards. -/
theorem reverse_toFun (D : KnotDiagram) (t : ℝ) :
    D.reverse.toFun (Circle.exp t) = D.toFun (Circle.exp (-t)) := by
  rw [Circle.exp_neg]
  rfl

/-- Reversing twice gives the diagram back. -/
theorem reverse_reverse (D : KnotDiagram) : D.reverse.reverse = D := by
  cases D
  simp only [KnotDiagram.reverse, KnotDiagram.mk.injEq]
  refine ⟨funext fun z => by rw [inv_inv], Set.ext fun z => ?_⟩
  simp only [Set.mem_ofPred_eq, inv_inv]

/-- The reversed diagram has the same curve as a set. -/
theorem range_reverse (D : KnotDiagram) : Set.range D.reverse.toFun = Set.range D.toFun := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z⁻¹, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z⁻¹, congrArg D.toFun (inv_inv z)⟩

/-- The reversed round circle is another diagram: it turns clockwise. -/
theorem reverse_roundCircle_ne : roundCircle.reverse ≠ roundCircle := by
  intro h
  have h1 := velocity_reverse roundCircle 0
  rw [h, velocity_of_circle roundCircle (fun _ => rfl), neg_zero,
    velocity_of_circle roundCircle (fun _ => rfl), sin_zero, cos_zero] at h1
  have := congrArg Prod.snd h1
  norm_num at this

/-- **Reversal keeps the sign of every crossing.**  The over-strand point `z` of a diagram is a
crossing of sign `ε` exactly when the point `z⁻¹` of the reversed diagram is: both branches turn
around, and the determinant of the two velocities is unchanged. -/
theorem hasCrossingSign_reverse (D : KnotDiagram) (z : Circle) (ε : SignType) :
    D.reverse.HasCrossingSign z⁻¹ ε ↔ D.HasCrossingSign z ε := by
  have key : ∀ (D : KnotDiagram) (z : Circle),
      D.HasCrossingSign z ε → D.reverse.HasCrossingSign z⁻¹ ε := by
    rintro D z ⟨hz, t, s, ht, hs, he, hsign⟩
    refine ⟨?_, -t, -s, by rw [Circle.exp_neg, ht], ?_, ?_, ?_⟩
    · show z⁻¹⁻¹ ∈ D.over
      rwa [inv_inv]
    · rw [Circle.exp_neg]
      exact fun h => hs (inv_injective h)
    · show D.toFun (Circle.exp (-s))⁻¹ = D.toFun z⁻¹⁻¹
      rw [Circle.exp_neg, inv_inv, inv_inv, he]
    · rw [velocity_reverse, velocity_reverse]
      simp only [neg_neg, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]
      exact hsign
  refine ⟨fun h => ?_, key D z⟩
  have h' := key D.reverse z⁻¹ h
  rwa [reverse_reverse, inv_inv] at h'

/-- **The crossing of the figure-eight diagram is positive**: the over-strand has velocity
`(1, 1)`, the under-strand `(-1, 1)`. -/
theorem hasCrossingSign_figureEight : figureEight.HasCrossingSign (Circle.exp 0) 1 := by
  refine ⟨rfl, 0, π, rfl, exp_zero_ne_exp_pi.symm, eight_exp_pi.trans eight_exp_zero.symm, ?_⟩
  rw [velocity_figureEight_crossing.1, velocity_figureEight_crossing.2]
  exact sign_pos (by norm_num)

/-- **Switching the crossing changes its sign**: with the other branch over, the crossing of the
figure-eight curve is negative. -/
theorem hasCrossingSign_figureEightSwitched :
    figureEightSwitched.HasCrossingSign (Circle.exp π) (-1) := by
  refine ⟨rfl, π, 0, rfl, exp_zero_ne_exp_pi, eight_exp_zero.trans eight_exp_pi.symm, ?_⟩
  have h := velocity_figureEight_crossing
  change SignType.sign ((figureEight.velocity π).1 * (figureEight.velocity 0).2 -
    (figureEight.velocity π).2 * (figureEight.velocity 0).1) = -1
  rw [h.1, h.2]
  exact sign_neg (by norm_num)

/-- **The three crossings of the trefoil diagram are negative**: it is the diagram of the left
trefoil. -/
theorem hasCrossingSign_of_trefoil (D : KnotDiagram)
    (h : ∀ z : Circle, D.toFun z = ((2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).re,
      (2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).im))
    (ho : D.over = {z | ((z ^ 3 : Circle) : ℂ).im = 1}) (z : Circle) (hz : z ∈ D.over) :
    D.HasCrossingSign z (-1) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hz' : Circle.exp t ∈ trefoilOver := by rw [ho] at hz; exact hz
  have hk : t + π - t = π + ((0 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  have hfun : (fun t => D.toFun (Circle.exp t)) = fun t => ShadowCurve.trefoil (Circle.exp t) :=
    funext fun t => h _
  refine ⟨hz, t, t + π, rfl, exp_ne_exp_of_sub_eq hk, ?_, ?_⟩
  · rw [h, h]
    exact trefoil_exp_eq_iff.2 (Or.inr ⟨cos_three_mul_eq_zero_of_height
      (Or.inl (exp_mem_trefoilOver.1 hz')), 0, hk⟩)
  · unfold KnotDiagram.velocity
    rw [hfun, det_deriv_trefoil_of_mem_over hz']
    exact sign_neg (by norm_num)

/-! ### Link diagrams -/

/-- **The velocity of a component** that is a round circle is `(-sin t, cos t)`. -/
theorem linkVelocity_of_circle (L : LinkDiagram 1)
    (h : ∀ p : Fin 1 × Circle, L.toFun p = ((p.2 : ℂ).re, (p.2 : ℂ).im)) (t : ℝ) :
    L.velocity 0 t = (-sin t, cos t) := by
  unfold LinkDiagram.velocity
  rw [show (fun t => L.toFun (0, Circle.exp t)) = fun t => round (Circle.exp t) from
    funext fun t => h _]
  exact deriv_round t

/-- The velocity of a component of a link diagram vanishes nowhere. -/
theorem linkVelocity_ne_zero {n : ℕ} (L : LinkDiagram n) (i : Fin n) (t : ℝ) :
    L.velocity i t ≠ 0 :=
  L.deriv_ne_zero' i t

/-- **Two components may not run along each other.**  No link diagram with two components has the
same round circle for both: the two components would meet with the same velocity. -/
theorem not_exists_coincident :
    ¬ ∃ L : LinkDiagram 2, ∀ p : Fin 2 × Circle, L.toFun p = ((p.2 : ℂ).re, (p.2 : ℂ).im) := by
  rintro ⟨L, h⟩
  have hfun : ∀ i : Fin 2, (fun t => L.toFun (i, Circle.exp t)) =
      fun t => round (Circle.exp t) := fun i => funext fun t => h _
  have key := L.transversal' 0 1 0 0 (fun e => by simpa using congrArg Prod.fst e)
    (by rw [h, h])
  rw [hfun 0, hfun 1] at key
  exact key (by ring)

/-- The Hopf link diagram: the unit circles centred at `(0, 0)` and `(1, 0)`, both run
counter-clockwise, the first passing over at the upper crossing `(1/2, √3/2)` and the second at
the lower crossing `(1/2, -√3/2)`. -/
noncomputable def hopfLink : LinkDiagram 2 :=
  ⟨hopf, contDiff_hopf, deriv_hopf_ne_zero, hopf_double, hopf_transversal, hopfOver,
    hopf_over_iff, hopf_over_subset⟩

/-- **The Hopf link diagram exists.**  The unit circles centred at `(0, 0)` and `(1, 0)`, with
the first circle over at the upper crossing and the second over at the lower crossing, are a link
diagram with two components. -/
theorem exists_hopf :
    ∃ L : LinkDiagram 2,
      (∀ p : Fin 2 × Circle, L.toFun p = (((p.1 : ℕ) : ℝ) + (p.2 : ℂ).re, (p.2 : ℂ).im)) ∧
        L.over = {p | (p.1 = 0 ∧ 0 < (p.2 : ℂ).im ∧ (p.2 : ℂ).re = 1 / 2) ∨
          (p.1 = 1 ∧ (p.2 : ℂ).im < 0 ∧ (p.2 : ℂ).re = -1 / 2)} :=
  ⟨hopfLink, fun _ => rfl, rfl⟩

/-- **The Hopf link diagram has two crossings**: its over-strand points are `e^{iπ/3}` on the
first circle and `e^{-2iπ/3}` on the second. -/
theorem over_hopfLink :
    hopfLink.over =
      {((0 : Fin 2), Circle.exp (π / 3)), ((1 : Fin 2), Circle.exp (-(2 * π / 3)))} :=
  hopfOver_eq

theorem ncard_over_hopfLink : hopfLink.over.ncard = 2 := ncard_hopfOver

/-- The velocity of either circle of the Hopf link diagram is `(-sin t, cos t)`. -/
theorem linkVelocity_of_hopf (L : LinkDiagram 2)
    (h : ∀ p : Fin 2 × Circle, L.toFun p = (((p.1 : ℕ) : ℝ) + (p.2 : ℂ).re, (p.2 : ℂ).im))
    (i : Fin 2) (t : ℝ) : L.velocity i t = (-sin t, cos t) := by
  unfold LinkDiagram.velocity
  rw [show (fun t => L.toFun (i, Circle.exp t)) = fun t => hopf (i, Circle.exp t) from
    funext fun t => h _]
  exact deriv_hopf i t

/-- **The two circles cross at two points of the plane**: the points of a link diagram on these
circles that lie over a crossing are those of the first circle with real part `1/2` and those of
the second circle with real part `-1/2`. -/
theorem exists_ne_of_hopf_iff (L : LinkDiagram 2)
    (h : ∀ p : Fin 2 × Circle, L.toFun p = (((p.1 : ℕ) : ℝ) + (p.2 : ℂ).re, (p.2 : ℂ).im))
    (p : Fin 2 × Circle) :
    (∃ q, q ≠ p ∧ L.toFun q = L.toFun p) ↔
      (p.1 = 0 ∧ (p.2 : ℂ).re = 1 / 2) ∨ (p.1 = 1 ∧ (p.2 : ℂ).re = -1 / 2) := by
  rw [← exists_ne_hopf_eq_iff]
  simp only [h]
  rfl

/-- **At a crossing of two components exactly one of them passes over.** -/
theorem mem_over_iff_of_hopf (L : LinkDiagram 2)
    (h : ∀ p : Fin 2 × Circle, L.toFun p = (((p.1 : ℕ) : ℝ) + (p.2 : ℂ).re, (p.2 : ℂ).im))
    {z w : Circle} (hz : (z : ℂ).re = 1 / 2) (hw : (w : ℂ).re = -1 / 2)
    (hzw : (z : ℂ).im = (w : ℂ).im) : ((0 : Fin 2), z) ∈ L.over ↔ ((1 : Fin 2), w) ∉ L.over := by
  refine L.over_iff' _ _ (fun e => by simpa using congrArg Prod.fst e) ?_
  rw [h, h]
  exact hopf_zero_eq_one_iff.2 ⟨hz, hw, hzw⟩

/-- **Both crossings of the Hopf link diagram are positive.**  At the upper crossing the first
circle passes over with velocity `(-√3/2, 1/2)`, the second under with velocity `(-√3/2, -1/2)`;
at the lower crossing the second passes over with velocity `(√3/2, -1/2)`, the first under with
velocity `(√3/2, 1/2)`. -/
theorem hasCrossingSign_of_hopf (L : LinkDiagram 2)
    (h : ∀ p : Fin 2 × Circle, L.toFun p = (((p.1 : ℕ) : ℝ) + (p.2 : ℂ).re, (p.2 : ℂ).im))
    (ho : L.over = {p | (p.1 = 0 ∧ 0 < (p.2 : ℂ).im ∧ (p.2 : ℂ).re = 1 / 2) ∨
      (p.1 = 1 ∧ (p.2 : ℂ).im < 0 ∧ (p.2 : ℂ).re = -1 / 2)})
    (p : Fin 2 × Circle) (hp : p ∈ L.over) : L.HasCrossingSign p 1 := by
  have hv := linkVelocity_of_hopf L h
  have h3 : (0 : ℝ) < √3 := sqrt_pos.2 (by norm_num)
  have hp' : p ∈ hopfOver := by rw [ho] at hp; exact hp
  rw [hopfOver_eq] at hp'
  rcases hp' with rfl | rfl
  · refine ⟨hp, 1, π / 3, 2 * π / 3, rfl, fun e => by simpa using congrArg Prod.fst e, ?_, ?_⟩
    · rw [h, h]
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        cos_two_pi_div_three, sin_two_pi_div_three, cos_pi_div_three, sin_pi_div_three]
      norm_num
    · rw [hv, hv]
      simp only [cos_two_pi_div_three, sin_two_pi_div_three, cos_pi_div_three, sin_pi_div_three]
      exact sign_pos (by nlinarith)
  · refine ⟨hp, 0, -(2 * π / 3), -(π / 3), rfl, fun e => by simpa using congrArg Prod.fst e,
      ?_, ?_⟩
    · rw [h, h]
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        cos_neg, sin_neg, cos_two_pi_div_three, sin_two_pi_div_three, cos_pi_div_three,
        sin_pi_div_three]
      norm_num
    · rw [hv, hv]
      simp only [cos_neg, sin_neg, cos_two_pi_div_three, sin_two_pi_div_three, cos_pi_div_three,
        sin_pi_div_three]
      exact sign_pos (by nlinarith)

/-- **Two components may not touch.**  The unit circles centred at `(0, 0)` and `(2, 0)` touch at
the point `(1, 0)`, where their velocities `(0, 1)` and `(0, -1)` are parallel: no link diagram
with two components has them for its curves. -/
theorem not_exists_tangent :
    ¬ ∃ L : LinkDiagram 2, ∀ p : Fin 2 × Circle,
      L.toFun p = (2 * ((p.1 : ℕ) : ℝ) + (p.2 : ℂ).re, (p.2 : ℂ).im) := by
  rintro ⟨L, h⟩
  have hd : ∀ (i : Fin 2) (t : ℝ),
      deriv (fun t => L.toFun (i, Circle.exp t)) t = (-sin t, cos t) := fun i t => by
    rw [show (fun t => L.toFun (i, Circle.exp t)) =
        fun t : ℝ => (2 * ((i : ℕ) : ℝ) + cos t, sin t) from funext fun t => by
      rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]]
    exact (((hasDerivAt_cos t).const_add _).prodMk (hasDerivAt_sin t)).deriv
  have key := L.transversal' 0 1 0 π (fun e => by simpa using congrArg Prod.fst e) (by
    rw [h, h]
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      cos_zero, sin_zero, cos_pi, sin_pi]
    norm_num)
  rw [hd, hd] at key
  simp only [cos_zero, sin_zero, cos_pi, sin_pi] at key
  norm_num at key

/-- **A link diagram with a crossing exists.**  The figure-eight curve, with one of the two
branches through the origin chosen, is a link diagram with one component. -/
theorem exists_figureEight_link :
    ∃ L : LinkDiagram 1,
      (∀ p : Fin 1 × Circle, L.toFun p = ((p.2 : ℂ).im, (p.2 : ℂ).re * (p.2 : ℂ).im)) ∧
        L.over = {((0 : Fin 1), Circle.exp 0)} := by
  refine ⟨figureEight.toLinkDiagram, fun _ => rfl, Set.ext fun p => ⟨fun hp => ?_, ?_⟩⟩
  · exact Prod.ext (Subsingleton.elim _ _) hp
  · rintro rfl
    rfl

/-- The link diagram without components exists and is unique. -/
theorem existsUnique_linkDiagram_zero : ∃! _L : LinkDiagram 0, True := by
  refine ⟨⟨fun p => p.1.elim0, fun i => i.elim0, fun i => i.elim0, fun p => p.1.elim0,
    fun i => i.elim0, ∅, fun p => p.1.elim0, fun p => p.1.elim0⟩, trivial, fun L _ => ?_⟩
  cases L
  simp only [LinkDiagram.mk.injEq]
  exact ⟨funext fun p => p.1.elim0, Set.ext fun p => p.1.elim0⟩

/-! ### From knot diagrams to link diagrams -/

theorem toLinkDiagram_toFun (D : KnotDiagram) (p : Fin 1 × Circle) :
    D.toLinkDiagram.toFun p = D.toFun p.2 := rfl

theorem mem_over_toLinkDiagram (D : KnotDiagram) (p : Fin 1 × Circle) :
    p ∈ D.toLinkDiagram.over ↔ p.2 ∈ D.over := Iff.rfl

/-- The velocity of the one component of the link diagram of a knot diagram is the velocity of the
knot diagram. -/
theorem velocity_toLinkDiagram (D : KnotDiagram) (t : ℝ) :
    D.toLinkDiagram.velocity 0 t = D.velocity t := rfl

/-- **The link diagram of a knot diagram has the same crossings with the same signs.** -/
theorem hasCrossingSign_toLinkDiagram (D : KnotDiagram) (z : Circle) (ε : SignType) :
    D.toLinkDiagram.HasCrossingSign (0, z) ε ↔ D.HasCrossingSign z ε := by
  constructor
  · rintro ⟨hz, j, t, s, ht, hs, he, hsign⟩
    exact ⟨hz, t, s, ht, fun e => hs (Prod.ext (Subsingleton.elim _ _) e), he, hsign⟩
  · rintro ⟨hz, t, s, ht, hs, he, hsign⟩
    exact ⟨hz, 0, t, s, ht, fun e => hs (congrArg Prod.snd e), he, hsign⟩

/-- Distinct knot diagrams give distinct link diagrams. -/
theorem toLinkDiagram_injective : Function.Injective KnotDiagram.toLinkDiagram := by
  intro D D' h
  have h1 : D.toFun = D'.toFun := funext fun z => by
    have := congrArg (fun L : LinkDiagram 1 => L.toFun (0, z)) h
    exact this
  have h2 : D.over = D'.over := Set.ext fun z => by
    have := congrArg (fun L : LinkDiagram 1 => ((0 : Fin 1), z) ∈ L.over) h
    exact iff_of_eq this
  cases D
  cases D'
  simp only [KnotDiagram.mk.injEq]
  exact ⟨h1, h2⟩

/-- **A link diagram with one component is a knot diagram.** -/
theorem exists_toLinkDiagram_eq (L : LinkDiagram 1) : ∃ D : KnotDiagram, D.toLinkDiagram = L := by
  have hp : ∀ p : Fin 1 × Circle, ((0 : Fin 1), p.2) = p := fun p =>
    Prod.ext (Subsingleton.elim _ _) rfl
  refine ⟨⟨fun z => L.toFun (0, z), L.contDiff' 0, L.deriv_ne_zero' 0, fun z w v h₁ h₂ => ?_,
    fun t s hts h => L.transversal' 0 0 t s (fun e => hts (congrArg Prod.snd e)) h,
    {z | ((0 : Fin 1), z) ∈ L.over},
    fun z w hzw h => L.over_iff' _ _ (fun e => hzw (congrArg Prod.snd e)) h, fun z hz => ?_⟩, ?_⟩
  · rcases L.double' (0, z) (0, w) (0, v) h₁ h₂ with e | e | e
    exacts [Or.inl (congrArg Prod.snd e), Or.inr (Or.inl (congrArg Prod.snd e)),
      Or.inr (Or.inr (congrArg Prod.snd e))]
  · obtain ⟨q, hq, e⟩ := L.over_subset' _ hz
    refine ⟨q.2, fun h => hq ?_, ?_⟩
    · rw [← hp q, h]
    · rw [hp q]
      exact e
  · cases L
    simp only [KnotDiagram.toLinkDiagram, LinkDiagram.mk.injEq]
    refine ⟨funext fun p => ?_, Set.ext fun p => ?_⟩
    · rw [hp p]
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, hp p]

/-- **The figure-eight curve carries exactly two link diagrams**, one for each choice of the
over-strand at its crossing. -/
theorem over_of_figureEight_link (L : LinkDiagram 1)
    (h : ∀ p : Fin 1 × Circle, L.toFun p = ((p.2 : ℂ).im, (p.2 : ℂ).re * (p.2 : ℂ).im)) :
    L.over = {((0 : Fin 1), Circle.exp 0)} ∨ L.over = {((0 : Fin 1), Circle.exp π)} := by
  obtain ⟨D, rfl⟩ := exists_toLinkDiagram_eq L
  have hset : ∀ c : Circle, D.over = {c} → D.toLinkDiagram.over = {((0 : Fin 1), c)} :=
    fun c hc => Set.ext fun p => by
      rw [mem_over_toLinkDiagram, hc]
      exact ⟨fun hp => Prod.ext (Subsingleton.elim _ _) hp, fun hp => congrArg Prod.snd hp⟩
  exact (over_of_figureEight D fun z => h (0, z)).imp (hset _) (hset _)

/-! ### Diagrams of knots -/

/-- A knot diagram is its curve together with its over-strand points: nothing else is recorded. -/
theorem eq_of_toFun_eq_of_over_eq {D D' : KnotDiagram} (h : D.toFun = D'.toFun)
    (ho : D.over = D'.over) : D = D' := by
  cases D
  cases D'
  simp only [KnotDiagram.mk.injEq]
  exact ⟨h, ho⟩

/-- **A diagram determines the knot**: two knots with the same diagram have the same knot
type. -/
theorem isDiagramOf_unique (D : KnotDiagram) {K K' : KnotType} (h : D.IsDiagramOf K)
    (h' : D.IsDiagramOf K') : K = K' :=
  DiagramLiftIsotopy.eq_of_isDiagramOf h h'

/-- **The round circle is a diagram of the unknot.** -/
theorem isDiagramOf_roundCircle : roundCircle.IsDiagramOf KnotType.unknot :=
  ⟨ParametrizedKnot.standardCircle, rfl, fun _ => rfl, fun _ hz => hz.elim⟩

/-- The round circle is a diagram of no knot type but the unknot. -/
theorem eq_unknot_of_isDiagramOf_roundCircle {K : KnotType} (h : roundCircle.IsDiagramOf K) :
    K = KnotType.unknot :=
  isDiagramOf_unique _ h isDiagramOf_roundCircle

/-- **The trefoil diagram is a diagram of the trefoil knot**
`((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`: at each crossing the branch of height
`sin 3t = 1` lies above the branch of height `sin 3t = -1`. -/
theorem isDiagramOf_of_trefoil (D : KnotDiagram)
    (h : ∀ z : Circle, D.toFun z = ((2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).re,
      (2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).im))
    (ho : D.over = {z | ((z ^ 3 : Circle) : ℂ).im = 1}) :
    D.IsDiagramOf (KnotType.mk ParametrizedKnot.trefoil) := by
  rw [eq_of_toFun_eq_of_over_eq (D' := leftTrefoil) (funext h) ho]
  refine ⟨ParametrizedKnot.trefoil, rfl, fun _ => rfl, fun z hz w hw e => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  have ht := exp_mem_trefoilOver.1 hz
  have hs : ¬ TrefoilProjection.z s = 1 := fun hs =>
    (trefoil_over_iff _ _ hw e).1 (exp_mem_trefoilOver.2 hs) hz
  show ((Circle.exp s ^ 3 : Circle) : ℂ).im < ((Circle.exp t ^ 3 : Circle) : ℂ).im
  rw [im_exp_pow, im_exp_pow]
  simp only [TrefoilProjection.z] at ht hs
  simp only [Nat.cast_ofNat, ht]
  exact lt_of_le_of_ne (sin_le_one _) hs

/-- **The trefoil diagram is not a diagram of the unknot**: the trefoil is knotted. -/
theorem not_isDiagramOf_unknot_of_trefoil (D : KnotDiagram)
    (h : ∀ z : Circle, D.toFun z = ((2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).re,
      (2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).im))
    (ho : D.over = {z | ((z ^ 3 : Circle) : ℂ).im = 1}) : ¬ D.IsDiagramOf KnotType.unknot :=
  fun hu => TrefoilKnotType.trefoil_ne_unknot
    (isDiagramOf_unique D (isDiagramOf_of_trefoil D h ho) hu)

end KnotDiagramSanity
