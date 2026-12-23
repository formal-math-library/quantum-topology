import Canon.Skein.Surface.DehnThurstonParameter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open Set Real

namespace SkeinSurfaceDehnThurstonParameter.Widening.PantsDegenerate

/-- The point `z / ‖z‖` of `S¹`, for `z ≠ 0`. -/
def unitOf (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])⟩

theorem coe_unitOf (z : ℂ) (hz : z ≠ 0) : (unitOf z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

theorem continuous_unitOf {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) : Continuous fun x ↦ unitOf (f x) (h0 x) :=
  Continuous.subtype_mk (hf.div (Complex.continuous_ofReal.comp hf.norm) fun x ↦
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))) _

theorem sub_half_ne_zero {z : ℂ} (hz : z ∈ standardPants) : z - 1 / 2 ≠ 0 := by
  intro h
  refine hz.2 (Or.inr ?_)
  rw [Metric.mem_ball, dist_eq_norm, h, norm_zero]; norm_num

theorem add_half_ne_zero {z : ℂ} (hz : z ∈ standardPants) : z + 1 / 2 ≠ 0 := by
  intro h
  refine hz.2 (Or.inl ?_)
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, h, norm_zero]; norm_num

/-- The radial retraction of `T` onto the circle about `1/2`. -/
def retractRight : C(standardPants, Circle) :=
  ⟨fun z ↦ unitOf ((z : ℂ) - 1 / 2) (sub_half_ne_zero z.2),
    continuous_unitOf (continuous_subtype_val.sub continuous_const) _⟩

/-- The radial retraction of `T` onto the circle about `-1/2`. -/
def retractLeft : C(standardPants, Circle) :=
  ⟨fun z ↦ unitOf ((z : ℂ) + 1 / 2) (add_half_ne_zero z.2),
    continuous_unitOf (continuous_subtype_val.add continuous_const) _⟩

theorem coe_retractRight (z : standardPants) :
    (retractRight z : ℂ) = ((z : ℂ) - 1 / 2) / (‖(z : ℂ) - 1 / 2‖ : ℂ) := rfl

theorem coe_retractLeft (z : standardPants) :
    (retractLeft z : ℂ) = ((z : ℂ) + 1 / 2) / (‖(z : ℂ) + 1 / 2‖ : ℂ) := rfl

/-- A loop `g` of `S¹` with `g(e^{is}) = e^{i(a + s)}` (a rotation) is not nullhomotopic. -/
theorem not_nullhomotopic_of_rotation (g : C(Circle, Circle)) (a : ℝ)
    (hg : ∀ s : ℝ, g (Circle.exp s) = Circle.exp (a + s)) : ¬g.Nullhomotopic := by
  rintro ⟨c, ⟨H⟩⟩
  let F : C(unitInterval × unitInterval, Circle) :=
    ⟨fun p ↦ H (p.1, Circle.exp (2 * π * p.2)), H.continuous.comp
      (continuous_fst.prodMk (Circle.exp.continuous.comp
        ((continuous_const.mul continuous_subtype_val).comp continuous_snd)))⟩
  let f0 : C(unitInterval, ℝ) := ⟨fun s ↦ a + 2 * π * s, by fun_prop⟩
  have hF0 : ∀ s, F (0, s) = Circle.exp (f0 s) := fun s ↦ by
    simp only [F, f0, ContinuousMap.coe_mk, ContinuousMap.Homotopy.apply_zero, hg]
  let L := Circle.isCoveringMap_exp.liftHomotopy F f0 hF0
  have hL : ∀ p, Circle.exp (L p) = F p := fun p ↦
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts F f0 hF0) p
  have hL0 : ∀ s, L (0, s) = f0 s := Circle.isCoveringMap_exp.liftHomotopy_zero F f0 hF0
  let g1 : unitInterval → ℝ := fun t ↦ L (t, 1) - L (t, 0)
  have hg1c : Continuous g1 := by fun_prop
  have hg1Z : ∀ t, ∃ n : ℤ, g1 t = n * (2 * π) := fun t ↦ by
    have h1 := hL (t, 1)
    have h0 := hL (t, 0)
    have hF : F (t, 1) = F (t, 0) := by
      simp only [F, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero,
        Circle.exp_two_pi, Circle.exp_zero]
    rw [hF, ← h0] at h1
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨n, by simp only [g1]; linarith⟩
  have hg10 : g1 0 = 2 * π := by
    simp only [g1, hL0, f0, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]; ring
  have hg11 : g1 1 = 0 := by
    let Γ : C(unitInterval, ℝ) := ⟨fun s ↦ L (1, s), by fun_prop⟩
    have hΓ : Γ = Circle.isCoveringMap_exp.liftPath (.const unitInterval c) (L (1, 0))
        (by rw [hL]; exact (H.apply_one _).symm) := by
      rw [Circle.isCoveringMap_exp.eq_liftPath_iff']
      refine ⟨funext fun s ↦ ?_, rfl⟩
      simp only [Function.comp_apply, Γ, ContinuousMap.coe_mk, hL, F,
        ContinuousMap.Homotopy.apply_one, ContinuousMap.const_apply]
    have hC : ContinuousMap.const unitInterval (L (1, 0)) = Circle.isCoveringMap_exp.liftPath
        (.const unitInterval c) (L (1, 0)) (by rw [hL]; exact (H.apply_one _).symm) := by
      rw [Circle.isCoveringMap_exp.eq_liftPath_iff']
      refine ⟨funext fun s ↦ ?_, rfl⟩
      simp only [Function.comp_apply, ContinuousMap.const_apply, hL, F, ContinuousMap.coe_mk,
        ContinuousMap.Homotopy.apply_one]
    have := congrArg (fun Γ : C(unitInterval, ℝ) ↦ Γ 1) (hΓ.trans hC.symm)
    simp only [Γ, ContinuousMap.coe_mk, ContinuousMap.const_apply] at this
    simp only [g1, this, sub_self]
  obtain ⟨t, ht⟩ : π ∈ range g1 :=
    intermediate_value_univ 1 0 hg1c
      ⟨by rw [hg11]; exact pi_pos.le, by rw [hg10]; linarith [pi_pos]⟩
  obtain ⟨n, hn⟩ := hg1Z t
  rw [ht] at hn
  have h1 : (1 : ℝ) = 2 * n := by nlinarith [pi_pos]
  have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
  omega

theorem coe_exp_add (a s : ℝ) :
    (Circle.exp (a + s) : ℂ) = Complex.exp (a * Complex.I) * (Circle.exp s : ℂ) := by
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp]

theorem outer_sub_ne_zero (t : unitInterval) (θ : Circle) :
    Complex.I * (θ : ℂ) - (t : ℝ) / 2 ≠ 0 := by
  intro h
  have h1 : ‖Complex.I * (θ : ℂ)‖ = ‖((t : ℝ) / 2 : ℂ)‖ := by rw [sub_eq_zero.1 h]
  rw [norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg t.2.1, Complex.norm_ofNat] at h1
  linarith [t.2.2]

/-- The loop `θ ↦ (iθ - t/2)/|iθ - t/2|` of `S¹`, `t ∈ [0, 1]`: from `θ ↦ iθ` to the retraction of
the outer circle of `T` onto the circle about `1/2`. -/
def outerHomotopy : C(unitInterval × Circle, Circle) :=
  ⟨fun p ↦ unitOf _ (outer_sub_ne_zero p.1 p.2), continuous_unitOf
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).div_const _))
    _⟩

theorem coe_outerHomotopy (p : unitInterval × Circle) :
    (outerHomotopy p : ℂ) = (Complex.I * (p.2 : ℂ) - (p.1 : ℝ) / 2) /
      (‖Complex.I * (p.2 : ℂ) - (p.1 : ℝ) / 2‖ : ℂ) := rfl

theorem not_nullhomotopic_boundary_zero (γ : C(Circle, standardPants))
    (hv : ∀ θ, (γ θ : ℂ) = standardPantsBoundary 0 θ) : ¬γ.Nullhomotopic := fun hnull ↦ by
  refine not_nullhomotopic_of_rotation (retractRight.comp γ) π (fun s ↦ ?_) (hnull.comp_right _)
  have e1 : standardPantsBoundary 0 (Circle.exp s) - 1 / 2 = -((Circle.exp s : ℂ) / 4) := by
    show 1 / 2 - (Circle.exp s : ℂ) / 4 - 1 / 2 = _; ring
  rw [← Circle.coe_inj, ContinuousMap.comp_apply, coe_retractRight, hv, e1, coe_exp_add,
    Complex.exp_pi_mul_I, norm_neg, norm_div, Circle.norm_coe, Complex.norm_ofNat]
  push_cast; field_simp

theorem not_nullhomotopic_boundary_one (γ : C(Circle, standardPants))
    (hv : ∀ θ, (γ θ : ℂ) = standardPantsBoundary 1 θ) : ¬γ.Nullhomotopic := fun hnull ↦ by
  refine not_nullhomotopic_of_rotation (retractLeft.comp γ) 0 (fun s ↦ ?_) (hnull.comp_right _)
  have e1 : standardPantsBoundary 1 (Circle.exp s) + 1 / 2 = (Circle.exp s : ℂ) / 4 := by
    show -(1 / 2) + (Circle.exp s : ℂ) / 4 + 1 / 2 = _; ring
  rw [← Circle.coe_inj, ContinuousMap.comp_apply, coe_retractLeft, hv, e1, zero_add, norm_div,
    Circle.norm_coe, Complex.norm_ofNat]
  push_cast; field_simp

theorem not_nullhomotopic_outerHomotopy_zero :
    ¬(outerHomotopy.comp
      ((ContinuousMap.const Circle (0 : unitInterval)).prodMk (.id _))).Nullhomotopic :=
  not_nullhomotopic_of_rotation _ (π / 2) fun s ↦ by
    rw [← Circle.coe_inj]
    change (outerHomotopy ((0 : unitInterval), Circle.exp s) : ℂ) = _
    rw [coe_outerHomotopy, coe_exp_add]
    simp only [Set.Icc.coe_zero, Complex.ofReal_zero, zero_div, sub_zero, norm_mul, Complex.norm_I,
      Circle.norm_coe, one_mul, Complex.ofReal_one, div_one]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    push_cast; ring

theorem not_nullhomotopic_boundary_two (γ : C(Circle, standardPants))
    (hv : ∀ θ, (γ θ : ℂ) = standardPantsBoundary 2 θ) : ¬γ.Nullhomotopic := fun hnull ↦ by
  let H : ContinuousMap.Homotopy
      (outerHomotopy.comp ((ContinuousMap.const Circle (0 : unitInterval)).prodMk (.id _)))
      (retractRight.comp γ) :=
    { toContinuousMap := outerHomotopy
      map_zero_left := fun θ ↦ rfl
      map_one_left := fun θ ↦ by
        change outerHomotopy ((1 : unitInterval), θ) = (retractRight.comp γ) θ
        have h2 : standardPantsBoundary 2 θ = Complex.I * (θ : ℂ) := rfl
        rw [← Circle.coe_inj, ContinuousMap.comp_apply, coe_retractRight, coe_outerHomotopy, hv, h2]
        simp only [Set.Icc.coe_one, Complex.ofReal_one] }
  obtain ⟨c, hc⟩ := hnull.comp_right retractRight
  exact not_nullhomotopic_outerHomotopy_zero ⟨c, ContinuousMap.Homotopic.trans ⟨H⟩ hc⟩

/-- The three boundary curves of the identity pants of `T` are not nullhomotopic in `T`. -/
theorem boundary_not_nullhomotopic (k : Fin 3) (γ : C(Circle, standardPants))
    (hγ : ∀ θ, ∃ x : standardPants,
      (x : ℂ) = standardPantsBoundary k θ ∧ ContinuousMap.id standardPants x = γ θ) :
    ¬γ.Nullhomotopic := by
  have hv : ∀ θ, ((γ θ : standardPants) : ℂ) = standardPantsBoundary k θ := fun θ ↦ by
    obtain ⟨x, hx, hxγ⟩ := hγ θ
    rw [← hxγ]; exact hx
  fin_cases k
  · exact not_nullhomotopic_boundary_zero γ hv
  · exact not_nullhomotopic_boundary_one γ hv
  · exact not_nullhomotopic_boundary_two γ hv

/-- A space with an isolated point carries no charted-space structure over a model space in which
no singleton is open. -/
theorem isEmpty_chartedSpace_of_isOpen_singleton {H X : Type*} [TopologicalSpace H]
    [TopologicalSpace X] (hH : ∀ y : H, ¬IsOpen ({y} : Set H)) {x : X}
    (hx : IsOpen ({x} : Set X)) : IsEmpty (ChartedSpace H X) := by
  refine ⟨fun c ↦ ?_⟩
  let _ := c
  have hs : ({x} : Set X) ⊆ (chartAt H x).source :=
    singleton_subset_iff.2 (mem_chart_source H x)
  have h := (chartAt H x).isOpen_image_of_subset_source hx hs
  rw [image_singleton] at h
  exact hH _ h

/-- No singleton of `ℝ³` is open. -/
theorem not_isOpen_singleton_euclidean (y : EuclideanSpace ℝ (Fin 3)) :
    ¬IsOpen ({y} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    ⟨⟨PiLp.single 2 (0 : Fin 3) (1 : ℝ), 0, fun h ↦ by
      have h0 := congrArg norm h
      rw [PiLp.norm_single, norm_zero, norm_one] at h0
      exact one_ne_zero h0⟩⟩
  exact not_isOpen_singleton y

/-- The point `inr ()` of `S¹ ⊕ Unit` is isolated. -/
theorem isOpen_singleton_inr : IsOpen ({Sum.inr ()} : Set (Circle ⊕ Unit)) := by
  have h : ({Sum.inr ()} : Set (Circle ⊕ Unit)) = range (Sum.inr : Unit → Circle ⊕ Unit) := by
    ext z
    rcases z with z | z
    · simp only [mem_singleton_iff, reduceCtorEq, mem_range, exists_const]
    · simp only [mem_singleton_iff, mem_range, exists_const]
  rw [h]
  exact isOpen_range_inr

/-- qt-def-degenerate-map-relative-to-a-pair-of-pants: `S¹ ⊕ Unit` carries no charted-space
structure over `ℝ³` (it is no 3-manifold, let alone a hyperbolic one), yet the map
`inl ∘ r : T → S¹ ⊕ Unit` is degenerate on the identity pants of `T`, and so degenerate. -/
theorem pantsDegenerate_widening :
    IsEmpty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Circle ⊕ Unit)) ∧
      ContinuousMap.IsPantsDegenerateOn
        ((⟨Sum.inl, continuous_inl⟩ : C(Circle, Circle ⊕ Unit)).comp retractRight)
        (ContinuousMap.id standardPants) ∧
      ContinuousMap.IsPantsDegenerate
        ((⟨Sum.inl, continuous_inl⟩ : C(Circle, Circle ⊕ Unit)).comp retractRight) := by
  have hOn : ContinuousMap.IsPantsDegenerateOn
      ((⟨Sum.inl, continuous_inl⟩ : C(Circle, Circle ⊕ Unit)).comp retractRight)
      (ContinuousMap.id standardPants) :=
    ⟨Topology.IsEmbedding.id, boundary_not_nullhomotopic, retractRight,
      ⟨Sum.inl, continuous_inl⟩, ContinuousMap.Homotopic.refl _⟩
  exact ⟨isEmpty_chartedSpace_of_isOpen_singleton not_isOpen_singleton_euclidean
    isOpen_singleton_inr, hOn, ⟨_, hOn⟩⟩

end SkeinSurfaceDehnThurstonParameter.Widening.PantsDegenerate
