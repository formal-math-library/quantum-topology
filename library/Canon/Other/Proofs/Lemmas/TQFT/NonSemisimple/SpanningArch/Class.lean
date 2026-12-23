import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsFunction
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Graph
import Mathlib.Topology.Separation.Lemmas

/-!
# The class of a piece of the arch

`r - 1` times the winding of the function of the arch is a class of the complement of a piece,
relative to any finite set: it gives the segments the degree of `V₀`, restricts along inclusions
of pieces to itself and, on a round sphere that the arch crosses at the marked points, to the class
of `Ŝ₀`.

## Main definitions

* `Canon.SpanningArch.Piece.omega`, `Canon.SpanningArch.Crossing`.
-/

noncomputable section

open CategoryTheory Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology Real

namespace Canon.SpanningArch

open RoundPants (planePoint)
open DecoratedSurface (gradingFunction gradingPoint gradingSphere turnDegree)

theorem re_archFunction_neg {v : EuclideanSpace ℝ (Fin 3)} (h : v 2 ≤ 0) :
    (archFunction v).re < 0 := by
  have := height_pos (v 0)
  simp [archFunction]
  linarith

/-- The arch crosses the sphere of radius `k` about `(cx, 0, 0)` at right angles at the two outer
points, and is elsewhere on the same side as the point of height `3 / 5 * k`. -/
structure Crossing (cx k : ℝ) : Prop where
  pos : 0 < k
  height_left : height (cx - 4 / 5 * k) = 3 / 5 * k
  height_right : height (cx + 4 / 5 * k) = 3 / 5 * k
  slope_left : deriv height (cx - 4 / 5 * k) = -(3 / 4)
  slope_right : deriv height (cx + 4 / 5 * k) = 3 / 4
  side : ∀ w u : ℝ, w ^ 2 + u ^ 2 = 1 → u ≠ 3 / 5 →
    0 < (k * u - height (cx + k * w)) * (u - 3 / 5)

private theorem side_two {w u : ℝ} (h : w ^ 2 + u ^ 2 = 1) (hu : u ≠ 3 / 5) :
    0 < (u - height (2 + w)) * (u - 3 / 5) := by
  have hp := height_pos (2 + w)
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · refine mul_pos_of_neg_of_neg ?_ (by linarith)
    rcases le_total (w ^ 2) (16 / 25) with hw | hw
    · have : u ≤ -(3 / 5) ∨ 3 / 5 ≤ u := by
        rcases le_total 0 u with h0 | h0
        · exact Or.inr (by nlinarith)
        · exact Or.inl (by nlinarith)
      rcases this with h' | h' <;> linarith
    · have : 3 / 5 ≤ height (2 + w) := by
        rcases le_total 0 w with h0 | h0
        · exact le_height_of_ge (by nlinarith)
        · exact le_height_of_mem ⟨by nlinarith, by nlinarith⟩
      linarith
  · refine mul_pos ?_ (by linarith)
    have hw : w ^ 2 < 16 / 25 := by nlinarith
    rw [height_eq_parabola ⟨by nlinarith, by nlinarith⟩]
    nlinarith

theorem crossing_right : Crossing 2 1 where
  pos := one_pos
  height_left := by rw [height_eq_parabola ⟨by norm_num, by norm_num⟩]; norm_num
  height_right := by rw [height_eq_parabola ⟨by norm_num, by norm_num⟩]; norm_num
  slope_left := by
    rw [show (2 : ℝ) - 4 / 5 * 1 = 6 / 5 by norm_num]
    exact deriv_height_crossing.1
  slope_right := by
    rw [show (2 : ℝ) + 4 / 5 * 1 = 14 / 5 by norm_num]
    exact deriv_height_crossing.2.1
  side w u h hu := by simpa using side_two h hu

theorem crossing_left : Crossing (-2) 1 where
  pos := one_pos
  height_left := by
    rw [← height_neg, show -((-2 : ℝ) - 4 / 5 * 1) = 2 + 4 / 5 * 1 by ring]
    exact crossing_right.height_right
  height_right := by
    rw [← height_neg, show -((-2 : ℝ) + 4 / 5 * 1) = 2 - 4 / 5 * 1 by ring]
    exact crossing_right.height_left
  slope_left := by
    rw [show (-2 : ℝ) - 4 / 5 * 1 = -(2 + 4 / 5 * 1) by ring, deriv_height_neg,
      crossing_right.slope_right]
  slope_right := by
    rw [show (-2 : ℝ) + 4 / 5 * 1 = -(2 - 4 / 5 * 1) by ring, deriv_height_neg,
      crossing_right.slope_left]
    norm_num
  side w u h hu := by
    rw [show -2 + 1 * w = -(2 + -w) by ring, height_neg]
    simpa using side_two (w := -w) (by linarith) hu

theorem crossing_outer : Crossing 0 4 where
  pos := four_pos
  height_left := by
    rw [show (0 : ℝ) - 4 / 5 * 4 = -(16 / 5) by norm_num, height_neg,
      height_eq_line (by norm_num)]
    norm_num
  height_right := by
    rw [show (0 : ℝ) + 4 / 5 * 4 = 16 / 5 by norm_num, height_eq_line (by norm_num)]
    norm_num
  slope_left := by
    rw [show (0 : ℝ) - 4 / 5 * 4 = -(16 / 5) by norm_num, deriv_height_neg,
      deriv_height_crossing.2.2]
  slope_right := by
    rw [show (0 : ℝ) + 4 / 5 * 4 = 16 / 5 by norm_num, deriv_height_crossing.2.2]
  side w u h hu := by
    rw [zero_add]
    have hp := height_pos (4 * w)
    have hcase : ∀ v : ℝ, height (4 * v) = height (4 * |v|) := fun v ↦ by
      rcases abs_choice v with e | e <;> rw [e]
      rw [mul_neg, height_neg]
    rw [hcase w] at hp ⊢
    have hs : |w| ^ 2 = w ^ 2 := sq_abs w
    have h0 := abs_nonneg w
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · refine mul_pos_of_neg_of_neg ?_ (by linarith)
      rcases le_total |w| (4 / 5) with hw | hw
      · have : u ≤ -(3 / 5) ∨ 3 / 5 ≤ u := by
          rcases le_total 0 u with hu0 | hu0
          · exact Or.inr (by nlinarith)
          · exact Or.inl (by nlinarith)
        rcases this with h' | h' <;> linarith
      · have : 12 / 5 ≤ height (4 * |w|) := by
          rcases eq_or_lt_of_le hw with e | e
          · rw [← e, height_eq_line (by norm_num)]
            norm_num
          · exact (lt_height_of_gt (by linarith)).le
        linarith
    · refine mul_pos ?_ (by linarith)
      have hw : |w| < 4 / 5 := by nlinarith
      have := height_le (x := 4 * |w|) ⟨by positivity, by linarith⟩
      linarith

namespace Crossing

variable {cx k : ℝ} (hC : Crossing cx k)
include hC

/-- On the sphere the function of the arch is off the ray opposite to the grading function. -/
theorem div_mem_slitPlane {y : UnitSphere 2} (h : gradingFunction y ≠ 0) :
    archFunction (planePoint cx 0 + k • (y : EuclideanSpace ℝ (Fin 3))) / gradingFunction y ∈
      Complex.slitPlane := by
  have hs := SphereCurves.sum_sq y
  set Y := (y : EuclideanSpace ℝ (Fin 3)) with hY
  have e : archFunction (planePoint cx 0 + k • Y) =
      ((k * Y 2 - height (cx + k * Y 0) : ℝ) : ℂ) + ((k * Y 1 : ℝ) : ℂ) * Complex.I := by
    simp [archFunction, planePoint]
  have hne : Y 2 - 3 / 5 ≠ 0 ∨ Y 1 ≠ 0 := by
    by_contra hh
    push Not at hh
    exact h (by unfold gradingFunction; rw [← hY, hh.1, hh.2]; simp)
  rw [e]
  refine RoundPants.div_mem_slitPlane hC.pos hne fun hb ↦ hC.side _ _ (by
    rw [hb] at hs; linarith) fun hu ↦ ?_
  exact hne.elim (fun g ↦ g (by linarith)) fun g ↦ g hb

/-- The arch meets the sphere only at the two outer points. -/
theorem archFunction_eq_zero_iff (y : UnitSphere 2) :
    archFunction (planePoint cx 0 + k • (y : EuclideanSpace ℝ (Fin 3))) = 0 ↔
      y = (gradingPoint 0).proj ∨ y = (gradingPoint 2).proj := by
  rw [← DecoratedSurface.gradingFunction_eq_zero]
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ ?_⟩
  · simpa [h, Complex.mem_slitPlane_iff] using hC.div_mem_slitPlane hne
  · rw [archFunction_eq_zero]
    rcases DecoratedSurface.gradingFunction_eq_zero.1 h with rfl | rfl <;>
      rw [DecoratedSurface.coe_gradingPoint] <;> ext i <;>
      fin_cases i <;> simp [archPoint, planePoint]
    · rw [show cx + k * (-4 / 5) = cx - 4 / 5 * k by ring, hC.height_left]
      ring
    · rw [show cx + k * (4 / 5) = cx + 4 / 5 * k by ring, hC.height_right]
      ring

end Crossing

namespace Piece

variable {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [IsManifold (𝓡 2) ∞ B] [Nonempty B] (P : Piece B) (r : ℕ) [r.AtLeastTwo]

theorem archFunction_val_ne_zero {z : P.domain.Space} (hz : z ∉ (P.graph r).image) :
    archFunction (P.domain.val z) ≠ 0 := fun h ↦ hz ((P.mem_image r).2 (Or.inl h))

/-- The direction of the function of the arch off the graph. -/
def direction : C(↥(P.graph r).imageᶜ, {z : ℂ // z ≠ 0}) :=
  ⟨fun z ↦ ⟨(‖archFunction (P.domain.val z.1)‖ : ℂ)⁻¹ * archFunction (P.domain.val z.1),
    mul_ne_zero (inv_ne_zero (by simpa using P.archFunction_val_ne_zero r z.2))
      (P.archFunction_val_ne_zero r z.2)⟩,
    by
      have hc : Continuous fun z : ↥(P.graph r).imageᶜ ↦ archFunction (P.domain.val z.1) :=
        contDiff_archFunction.continuous.comp
          (P.domain.continuous_val.comp continuous_subtype_val)
      exact (((Complex.continuous_ofReal.comp hc.norm).inv₀ fun z ↦ by
        simpa using P.archFunction_val_ne_zero r z.2).mul hc).subtype_mk _⟩

theorem coe_direction (z : ↥(P.graph r).imageᶜ) :
    (P.direction r z : ℂ) =
      (‖archFunction (P.domain.val z.1)‖ : ℂ)⁻¹ * archFunction (P.domain.val z.1) := rfl

theorem isTotallyDisconnected_preimage {s : Set P.domain.Space} (hs : s.Finite) :
    IsTotallyDisconnected (Subtype.val ⁻¹' s : Set ↥(P.graph r).imageᶜ) := by
  refine isTotallyDisconnected_of_image
    (f := fun z : ↥(P.graph r).imageᶜ ↦ P.domain.val z.1)
    (P.domain.continuous_val.comp continuous_subtype_val).continuousOn
    (P.domain.val_injective.comp Subtype.val_injective) ?_
  refine Set.Countable.isTotallyDisconnected (Set.Finite.countable ?_)
  refine (hs.image P.domain.val).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z.1, hz, rfl⟩

/-- The class of the piece relative to a finite set. -/
def omega (s : Set P.domain.Space) (hs : s.Finite) :
    RelativeCohomologyOne ↥(P.graph r).imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' s) :=
  RelativeCohomologyOne.mk
    (CircleWinding.logCocycle (P.direction r) (turnDegree r)
      (P.isTotallyDisconnected_preimage r hs))

/-- Along an inclusion of pieces the class restricts to the class. -/
theorem map_omega_of_val {B' : Type} [TopologicalSpace B']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B'] [IsManifold (𝓡 2) ∞ B'] [Nonempty B']
    (Q : Piece B') {s : Set P.domain.Space} (hs : s.Finite) {t : Set Q.domain.Space}
    (ht : t.Finite) (f : C(↥(P.graph r).imageᶜ, ↥(Q.graph r).imageᶜ))
    (h : MapsTo f (Subtype.val ⁻¹' s) (Subtype.val ⁻¹' t))
    (hf : ∀ p, Q.domain.val (f p).1 = P.domain.val p.1) :
    RelativeCohomologyOne.map f h (Q.omega r t ht) = P.omega r s hs := by
  have e : (Q.direction r).comp f = P.direction r := ContinuousMap.ext fun p ↦ Subtype.ext (by
    show (Q.direction r (f p) : ℂ) = _
    rw [coe_direction, coe_direction, hf])
  refine congrArg RelativeCohomologyOne.mk (Subtype.ext (funext fun τ ↦ ?_))
  show turnDegree r (logIncrement (Q.direction r) (f.comp τ) 0 1) =
    turnDegree r (logIncrement (P.direction r) τ 0 1)
  rw [← e, CircleWinding.logIncrement_comp]

/-- On a sphere that the arch crosses, the class is that of `Ŝ₀`. -/
theorem map_omega_sphere {s : Set P.domain.Space} (hs : s.Finite)
    (f : C((gradingSphere r 0).Punctured, ↥(P.graph r).imageᶜ))
    (h : MapsTo f (gradingSphere r 0).baseSet (Subtype.val ⁻¹' s)) {cx k : ℝ}
    (hC : Crossing cx k)
    (hf : ∀ y, P.domain.val (f y).1 = planePoint cx 0 + k • (y.1.1 : EuclideanSpace ℝ (Fin 3))) :
    RelativeCohomologyOne.map f h (P.omega r s hs) = (gradingSphere r 0).omega := by
  refine (CircleWinding.map_mk_logCocycle (P.direction r) (turnDegree r) _ f h
    (DecoratedSurface.subsingleton_southPole 0)).trans
    (CircleWinding.logClass_eq_of_div_mem_slitPlane (DecoratedSurface.gradingUnit 0)
      (DecoratedSurface.subsingleton_southPole 0) (turnDegree r)
      (b := (P.direction r).comp f) fun y ↦ ?_)
  have hd := hC.div_mem_slitPlane (DecoratedSurface.gradingUnit 0 y).2
  have hpos : 0 < ‖archFunction (P.domain.val (f y).1)‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (P.archFunction_val_ne_zero r (f y).2))
  show (P.direction r (f y) : ℂ) / _ ∈ _
  rw [coe_direction, mul_div_assoc, ← Complex.ofReal_inv, hf y] at *
  rw [Complex.mem_slitPlane_iff] at hd ⊢
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact hd.imp (mul_pos hpos) (mul_ne_zero hpos.ne')

/-- The meridians of the segments get the degree of `V₀`. -/
theorem omega_meridian {s : Set P.domain.Space} (hs : s.Finite) (e : (P.graph r).Strand)
    (γ : C(Circle, ↥(P.graph r).imageᶜ))
    (hγ : IsMeridianLoop P.domain.orientation (P.graph r).image ((P.graph r).curve e)
      ((P.graph r).domain e) γ) :
    UnrolledWeightModule.weightDegree
      (RelativeCohomologyOne.toHomologyHom (P.omega r s hs) (loopHomologyClass γ))
      ((P.graph r).strandColour e) := by
  rcases e with e | i
  · exact e.elim0
  obtain ⟨φ, hφ, -, -, hK, ⟨t, -, -, htD⟩, hw⟩ := hγ
  have hφd : ContMDiff (𝓡 3) (collarModel 2) ∞ φ := fun x ↦ (hφ x).contMDiffAt
  have hψd : ContDiff ℝ ∞ (P.domain.val ∘ φ) := (P.domain.contMDiff_val.comp hφd).contDiff
  have haxis (z : ℝ) :
      archFunction ((P.domain.val ∘ φ) (z • EuclideanSpace.single 2 1)) = 0 := by
    rw [show z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = !₂[0, 0, z] by
      ext l; fin_cases l <;> simp, Function.comp_apply, (htD z).2]
    exact (congrArg archFunction (P.val_band (htD z).1)).trans (archFunction_archPoint _)
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    archFunction (P.domain.val (φ (horizontal x)))
  have hfc : Continuous f :=
    contDiff_archFunction.continuous.comp (hψd.continuous.comp horizontal.continuous)
  have hzero : ∀ x, f x = 0 ↔ x = 0 := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨h0, h1⟩ := (hK _).1 ((P.mem_image r).2 (Or.inl hx))
      ext l
      fin_cases l <;> simp [horizontal_apply] at h0 h1 ⊢ <;> assumption
    · subst hx
      simpa [f] using haxis 0
  have hne : ∀ w : Circle, f (CircleWinding.unitVector w) ≠ 0 := fun w h ↦
    CircleWinding.unitVector_ne_zero w ((hzero _).1 h)
  let g : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun w ↦ ⟨f (CircleWinding.unitVector w), hne w⟩, by fun_prop⟩
  have hval : ∀ w, archFunction (P.domain.val (γ w).1) = f (CircleWinding.unitVector w) :=
    fun w ↦ (congrArg (fun q ↦ archFunction (P.domain.val q)) (hw w)).trans
      (congrArg (fun v ↦ archFunction (P.domain.val (φ v)))
        (by ext l; fin_cases l <;> simp [horizontal_apply, CircleWinding.unitVector]))
  have hinc : CircleWinding.increment ((P.direction r).comp γ) = CircleWinding.increment g :=
    CircleWinding.increment_eq_of_pos_mul (c := fun w ↦ ‖f (CircleWinding.unitVector w)‖⁻¹)
      (fun w ↦ inv_pos.2 (norm_pos_iff.2 (hne w)))
      ((hfc.comp CircleWinding.continuous_unitVector).norm.inv₀ fun w ↦
        norm_ne_zero_iff.2 (hne w))
      fun w ↦ by simp [g, coe_direction, hval]
  obtain ⟨ε, hε, hinj⟩ := exists_injOn_horizontal (F := archFunction) hψd
    (P.domain.surjective_fderiv_val_comp (hφ 0)) contDiff_archFunction.contDiffAt
    (surjective_fderiv_archFunction _) haxis
  obtain ⟨m, hm⟩ := CircleWinding.exists_odd_increment_of_zero hfc hzero hε hinj g fun _ ↦ rfl
  have hdeg : RelativeCohomologyOne.toHomologyHom (P.omega r s hs) (loopHomologyClass γ) =
      turnDegree r ((2 * (m : ℂ) + 1) * (2 * π * Complex.I)) :=
    ((CircleWinding.toHomologyHom_mk_logCocycle _ _ _ γ).trans
      (congrArg (turnDegree r) hinc)).trans (congrArg (turnDegree r) hm)
  rw [show (2 * (m : ℂ) + 1) = ((2 * m + 1 : ℤ) : ℂ) by push_cast; ring,
    DecoratedSurface.turnDegree_mul] at hdeg
  refine Eq.mpr (congrArg (fun d ↦ UnrolledWeightModule.weightDegree (r := r) d _) hdeg) ?_
  refine UnrolledWeightModule.weightDegree_highestWeightModule ?_
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨((r : ℤ) - 1) * m, ?_⟩)
  simp [UnrolledQuantumGroup.hwWeight]
  ring

/-- On a path in the lower half between points of the plane the class is zero. -/
theorem pathValue_eq_zero {s : Set P.domain.Space} (hs : s.Finite)
    (hplane : ∀ z ∈ s, P.domain.val z 1 = 0) (p q : ↥(P.graph r).imageᶜ) (γ : Path p q)
    (hp : p.1 ∈ s) (hq : q.1 ∈ s) (h : ∀ t, P.domain.val (γ t).1 2 ≤ 0) :
    RelativeCohomologyOne.pathValue γ hp hq (P.omega r s hs) = 0 := by
  set τ := Hurewicz.pathSimplex γ with hτ
  have hsl : ∀ u, -(P.direction r (τ u) : ℂ) ∈ Complex.slitPlane := fun u ↦ by
    refine Or.inl ?_
    rw [coe_direction, Complex.neg_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2
      (P.archFunction_val_ne_zero r (τ u).2))) (re_archFunction_neg (h _)))
  have hL := logIncrement_eq (P.direction r) τ
    ⟨fun u ↦ Complex.log (-(P.direction r (τ u) : ℂ)) + π * Complex.I,
      (((continuous_subtype_val.comp ((P.direction r).continuous.comp τ.continuous)).neg).clog
        hsl).add continuous_const⟩ (fun u ↦ by
      show Complex.exp (_ + _) = _
      rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 (P.direction r (τ u)).2),
        Complex.exp_pi_mul_I]
      ring) 0 1
  show turnDegree r (logIncrement (P.direction r) τ 0 1) = 0
  rw [hL]
  have hbase : ∀ i : Fin 2,
      (P.direction r (τ (simplexVertex i)) : ℂ) = -1 := fun i ↦ by
    set z := τ (simplexVertex i) with hz
    have hmem : z.1 ∈ s := by
      rw [hz]
      fin_cases i
      · simpa [hτ, Hurewicz.pathSimplex, simplexVertex] using hp
      · simpa [hτ, Hurewicz.pathSimplex, simplexVertex] using hq
    have hre := re_archFunction_neg (h ((stdSimplexHomeomorphUnitInterval
      (simplexVertex i))))
    change (archFunction (P.domain.val z.1)).re < 0 at hre
    set x := (archFunction (P.domain.val z.1)).re with hx
    have e : archFunction (P.domain.val z.1) = (x : ℂ) :=
      Complex.ext rfl (by simp [archFunction, hplane _ hmem])
    rw [coe_direction, e, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre]
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hre.ne]
  simp [hbase]

end Piece

end Canon.SpanningArch

end
