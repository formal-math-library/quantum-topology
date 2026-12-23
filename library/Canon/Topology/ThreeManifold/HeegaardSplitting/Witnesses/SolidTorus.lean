import Canon.Topology.ThreeManifold.HeegaardSplitting
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.Convex

/-!
# The model handlebody of genus one is a solid torus

The model `standardHandlebody 1` is the closed unit ball of `ℝ³` without the open vertical tunnel
of radius `1/2` around the axis. In cylindrical coordinates it is the product of a circle with
the plane region `1/2 ≤ ρ`, `ρ² + ζ² ≤ 1`, which is a convex body and hence a disc. This file
builds the resulting homeomorphism of `D² × S¹` with the model, which carries the boundary torus
`∂D² × S¹` onto the frontier of the model.
-/

noncomputable section

open Set Metric

namespace HeegaardSplitting.GenusOne

/-- Euclidean three-space, in which the model handlebodies lie. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)


/-- The cross-section of the genus one model in cylindrical coordinates: the part of the closed
unit disc of the plane on and to the right of the line `re w = 1/2`. -/
def crossSection : Set ℂ := {w | 1 / 2 ≤ w.re} ∩ closedBall 0 1

/-- Membership in the cross-section, spelled out. -/
lemma mem_crossSection {w : ℂ} : w ∈ crossSection ↔ 1 / 2 ≤ w.re ∧ ‖w‖ ≤ 1 := by
  simp [crossSection]

/-- The cross-section is closed. -/
lemma isClosed_crossSection : IsClosed crossSection :=
  (isClosed_le continuous_const Complex.continuous_re).inter isClosed_closedBall

/-- The interior of the cross-section: the open unit disc strictly to the right of the chord. -/
lemma interior_crossSection : interior crossSection = {w | 1 / 2 < w.re} ∩ ball 0 1 := by
  rw [crossSection, interior_inter, Complex.interior_setOfPred_le_re,
    interior_closedBall _ one_ne_zero]

/-- The frontier of the cross-section is made of the chord `re w = 1/2` and of the arc of the
unit circle to its right. -/
lemma mem_frontier_crossSection {w : ℂ} :
    w ∈ frontier crossSection ↔ w ∈ crossSection ∧ (w.re = 1 / 2 ∨ ‖w‖ = 1) := by
  rw [isClosed_crossSection.frontier_eq, interior_crossSection, mem_sdiff, mem_crossSection]
  simp only [mem_inter_iff, mem_ofPred_eq, mem_ball_zero_iff, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · exact ⟨⟨h1, h2⟩, Or.inl (le_antisymm h3 h1)⟩
    · exact ⟨⟨h1, h2⟩, Or.inr (le_antisymm h2 h3)⟩
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · exact ⟨⟨h1, h2⟩, Or.inl h3.le⟩
    · exact ⟨⟨h1, h2⟩, Or.inr h3.ge⟩

/-- Some homeomorphism of the plane carries the closed unit disc onto the cross-section and the
unit circle onto its frontier: both are bounded convex sets with interior points. -/
lemma exists_discHomeo : ∃ e : ℂ ≃ₜ ℂ, e '' closedBall 0 1 = crossSection ∧
    e '' sphere 0 1 = frontier crossSection := by
  have hD : (interior (closedBall (0 : ℂ) 1)).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩
  have hR : (interior crossSection).Nonempty := by
    rw [interior_crossSection]
    refine ⟨((3 / 4 : ℝ) : ℂ), ?_, ?_⟩
    · simp only [mem_ofPred_eq, Complex.ofReal_re]; norm_num
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      norm_num
  obtain ⟨e, -, h2, h3⟩ := exists_homeomorph_image_eq (t := crossSection)
    (convex_closedBall (0 : ℂ) 1) hD (NormedSpace.isVonNBounded_closedBall ℝ ℂ 1)
    ((convex_halfSpace_re_ge (1 / 2)).inter (convex_closedBall 0 1)) hR
    ((NormedSpace.isVonNBounded_closedBall ℝ ℂ 1).subset inter_subset_right)
  refine ⟨e, ?_, ?_⟩
  · rwa [isClosed_closedBall.closure_eq, isClosed_crossSection.closure_eq] at h2
  · rwa [frontier_closedBall _ one_ne_zero] at h3

/-- A homeomorphism of the plane that carries the closed unit disc onto the cross-section, and
the unit circle onto its frontier. -/
def discHomeo : ℂ ≃ₜ ℂ := Classical.choose exists_discHomeo

/-- The chosen homeomorphism carries the closed unit disc onto the cross-section. -/
lemma discHomeo_image_closedBall : discHomeo '' closedBall 0 1 = crossSection :=
  (Classical.choose_spec exists_discHomeo).1

/-- The chosen homeomorphism carries the unit circle onto the frontier of the cross-section. -/
lemma discHomeo_image_sphere : discHomeo '' sphere 0 1 = frontier crossSection :=
  (Classical.choose_spec exists_discHomeo).2

/-- A point goes into the cross-section exactly when it lies in the closed unit disc. -/
lemma discHomeo_mem_crossSection {z : ℂ} : discHomeo z ∈ crossSection ↔ ‖z‖ ≤ 1 := by
  rw [← discHomeo_image_closedBall, discHomeo.injective.mem_set_image, mem_closedBall_zero_iff]

/-- A point goes to the frontier of the cross-section exactly when it lies on the unit circle. -/
lemma discHomeo_mem_frontier {z : ℂ} : discHomeo z ∈ frontier crossSection ↔ ‖z‖ = 1 := by
  rw [← discHomeo_image_sphere, discHomeo.injective.mem_set_image, mem_sphere_zero_iff_norm]

/-- The inverse homeomorphism carries the cross-section into the closed unit disc. -/
lemma discHomeo_symm_norm_le {w : ℂ} (hw : w ∈ crossSection) : ‖discHomeo.symm w‖ ≤ 1 := by
  rw [← discHomeo_mem_crossSection, Homeomorph.apply_symm_apply]; exact hw

/-! ### The model of genus one and its frontier -/

/-- Membership in the model of genus one: the closed unit ball outside the open tunnel of
radius `1/2` around the vertical axis. -/
lemma mem_model_iff {x : E3} :
    x ∈ standardHandlebody 1 ↔ ‖x‖ ≤ 1 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 := by
  simp only [standardHandlebody, Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.val_zero,
    Nat.cast_zero, Nat.cast_one]
  norm_num

/-- The square of the norm of a point of `ℝ³` in coordinates. -/
lemma norm_sq_three (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The model of genus one is closed. -/
lemma isClosed_model : IsClosed (standardHandlebody 1) := by
  have h : standardHandlebody 1 = closedBall (0 : E3) 1 ∩ {x | 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2} := by
    ext x; rw [mem_model_iff]; simp
  rw [h]
  exact isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))

/-- The interior of the model of genus one: the open unit ball without the closed tunnel. -/
lemma mem_interior_model {x : E3} :
    x ∈ interior (standardHandlebody 1) ↔ ‖x‖ < 1 ∧ 1 / 4 < x 0 ^ 2 + x 1 ^ 2 := by
  constructor
  · intro hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    have hxm := mem_model_iff.1 (hball (mem_ball_self hε))
    constructor
    · by_contra hlt
      have h1 : ‖x‖ = 1 := le_antisymm hxm.1 (not_lt.1 hlt)
      have hmem : (1 + ε / 2) • x ∈ ball x ε := by
        have e1 : (1 + ε / 2) • x - x = (ε / 2) • x := by
          rw [add_smul, one_smul, add_sub_cancel_left]
        rw [mem_ball, dist_eq_norm, e1, norm_smul, h1, mul_one, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith
      have h2 := (mem_model_iff.1 (hball hmem)).1
      rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
      linarith
    · by_contra hlt
      have h1 : x 0 ^ 2 + x 1 ^ 2 = 1 / 4 := le_antisymm (not_lt.1 hlt) hxm.2
      obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε :=
        ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, min_le_right _ _⟩
      obtain ⟨y, hy⟩ : ∃ y : E3, y = WithLp.toLp 2 ![(1 - δ) * x 0, (1 - δ) * x 1, x 2] := ⟨_, rfl⟩
      have hy0 : y 0 = (1 - δ) * x 0 := by rw [hy]; rfl
      have hy1 : y 1 = (1 - δ) * x 1 := by rw [hy]; rfl
      have hy2 : y 2 = x 2 := by rw [hy]; rfl
      have hmem : y ∈ ball x ε := by
        rw [mem_ball, dist_eq_norm]
        have e2 : ‖y - x‖ ^ 2 = δ ^ 2 * (1 / 4) := by
          rw [norm_sq_three, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, hy0, hy1, hy2, ← h1]
          ring
        nlinarith [norm_nonneg (y - x)]
      have h2 := (mem_model_iff.1 (hball hmem)).2
      have e3 : y 0 ^ 2 + y 1 ^ 2 = (1 - δ) ^ 2 * (1 / 4) := by rw [hy0, hy1, ← h1]; ring
      rw [e3] at h2
      nlinarith
  · rintro ⟨h1, h2⟩
    exact interior_maximal (fun y hy => mem_model_iff.2 ⟨hy.1.le, hy.2.le⟩)
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (g := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) continuous_const (by fun_prop)))
      ⟨h1, h2⟩

/-- The frontier of the model of genus one is made of the part of the unit sphere outside the
tunnel and of the wall of the tunnel. -/
lemma mem_frontier_model {x : E3} :
    x ∈ frontier (standardHandlebody 1) ↔
      x ∈ standardHandlebody 1 ∧ (‖x‖ = 1 ∨ x 0 ^ 2 + x 1 ^ 2 = 1 / 4) := by
  rw [isClosed_model.frontier_eq, mem_sdiff, mem_interior_model, not_and_or, not_lt, not_lt]
  constructor
  · rintro ⟨hx, h3 | h3⟩
    · exact ⟨hx, Or.inl (le_antisymm (mem_model_iff.1 hx).1 h3)⟩
    · exact ⟨hx, Or.inr (le_antisymm h3 (mem_model_iff.1 hx).2)⟩
  · rintro ⟨hx, h3 | h3⟩
    · exact ⟨hx, Or.inl h3.ge⟩
    · exact ⟨hx, Or.inr h3.le⟩

/-! ### Cylindrical coordinates -/

/-- The point of `ℝ³` with cylindrical coordinates `ρ = re w`, `ζ = im w` and direction `u`. -/
def torusPoint (w u : ℂ) : E3 := WithLp.toLp 2 ![w.re * u.re, w.re * u.im, w.im]

/-- A complex number of norm one has `re² + im² = 1`. -/
lemma sq_re_add_sq_im {u : ℂ} (hu : ‖u‖ = 1) : u.re ^ 2 + u.im ^ 2 = 1 := by
  have h := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at h
  nlinarith

/-- The squared distance of `torusPoint w u` from the vertical axis is `(re w)²`. -/
lemma torusPoint_sq {w u : ℂ} (hu : ‖u‖ = 1) :
    torusPoint w u 0 ^ 2 + torusPoint w u 1 ^ 2 = w.re ^ 2 := by
  change (w.re * u.re) ^ 2 + (w.re * u.im) ^ 2 = w.re ^ 2
  have h := sq_re_add_sq_im hu
  calc (w.re * u.re) ^ 2 + (w.re * u.im) ^ 2 = w.re ^ 2 * (u.re ^ 2 + u.im ^ 2) := by ring
    _ = w.re ^ 2 := by rw [h, mul_one]

/-- The norm of `torusPoint w u` is the norm of `w`. -/
lemma norm_torusPoint {w u : ℂ} (hu : ‖u‖ = 1) : ‖torusPoint w u‖ = ‖w‖ := by
  have h1 : ‖torusPoint w u‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_three, torusPoint_sq hu, Complex.sq_norm, Complex.normSq_apply]
    change w.re ^ 2 + w.im ^ 2 = _
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- Cylindrical coordinates in the cross-section give a point of the model. -/
lemma torusPoint_mem_model {w u : ℂ} (hw : w ∈ crossSection) (hu : ‖u‖ = 1) :
    torusPoint w u ∈ standardHandlebody 1 := by
  obtain ⟨h1, h2⟩ := mem_crossSection.1 hw
  rw [mem_model_iff, norm_torusPoint hu, torusPoint_sq hu]
  exact ⟨h2, by nlinarith⟩

/-- A point of the model lies on its frontier exactly when its cylindrical coordinates lie on
the frontier of the cross-section. -/
lemma torusPoint_mem_frontier_iff {w u : ℂ} (hw : w ∈ crossSection) (hu : ‖u‖ = 1) :
    torusPoint w u ∈ frontier (standardHandlebody 1) ↔ w ∈ frontier crossSection := by
  obtain ⟨h1, h2⟩ := mem_crossSection.1 hw
  rw [mem_frontier_model, mem_frontier_crossSection, norm_torusPoint hu, torusPoint_sq hu]
  simp only [torusPoint_mem_model hw hu, hw, true_and]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by nlinarith)
  · rintro (h | h)
    · exact Or.inr (by rw [h]; norm_num)
    · exact Or.inl h

/-- The cylindrical coordinates `ρ + iζ` of a point of `ℝ³`. -/
def polarW (y : E3) : ℂ := (√(y 0 ^ 2 + y 1 ^ 2) : ℝ) + (y 2 : ℝ) * Complex.I

/-- The direction of the horizontal part of a point of `ℝ³` off the vertical axis. -/
def polarU (y : E3) : ℂ :=
  (y 0 / √(y 0 ^ 2 + y 1 ^ 2) : ℝ) + (y 1 / √(y 0 ^ 2 + y 1 ^ 2) : ℝ) * Complex.I

/-- The real part of the cylindrical coordinates is the distance from the vertical axis. -/
lemma polarW_re (y : E3) : (polarW y).re = √(y 0 ^ 2 + y 1 ^ 2) := by simp [polarW]

/-- The imaginary part of the cylindrical coordinates is the height. -/
lemma polarW_im (y : E3) : (polarW y).im = y 2 := by simp [polarW]

/-- The real part of the direction. -/
lemma polarU_re (y : E3) : (polarU y).re = y 0 / √(y 0 ^ 2 + y 1 ^ 2) := by simp [polarU]

/-- The imaginary part of the direction. -/
lemma polarU_im (y : E3) : (polarU y).im = y 1 / √(y 0 ^ 2 + y 1 ^ 2) := by simp [polarU]

/-- A point of the model is at distance at least `1/2` from the vertical axis. -/
lemma half_le_sqrt {y : E3} (hy : y ∈ standardHandlebody 1) :
    1 / 2 ≤ √(y 0 ^ 2 + y 1 ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have := (mem_model_iff.1 hy).2
  linarith

/-- The cylindrical coordinates of a point of the model lie in the cross-section. -/
lemma polarW_mem {y : E3} (hy : y ∈ standardHandlebody 1) : polarW y ∈ crossSection := by
  rw [mem_crossSection, polarW_re]
  refine ⟨half_le_sqrt hy, ?_⟩
  have h1 : ‖polarW y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, polarW_re, polarW_im, norm_sq_three,
      ← sq, ← sq, Real.sq_sqrt (by positivity)]
  have h2 := (mem_model_iff.1 hy).1
  nlinarith [norm_nonneg (polarW y), norm_nonneg y]

/-- The direction of a point of the model has norm one. -/
lemma norm_polarU {y : E3} (hy : y ∈ standardHandlebody 1) : ‖polarU y‖ = 1 := by
  have hρ := half_le_sqrt hy
  have h1 : ‖polarU y‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, polarU_re, polarU_im]
    have h0 : √(y 0 ^ 2 + y 1 ^ 2) ≠ 0 := by linarith
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (polarU y)]

/-- A point of the model is recovered from its cylindrical coordinates and its direction. -/
lemma torusPoint_polar {y : E3} (hy : y ∈ standardHandlebody 1) :
    torusPoint (polarW y) (polarU y) = y := by
  have hρ := half_le_sqrt hy
  have h0 : √(y 0 ^ 2 + y 1 ^ 2) ≠ 0 := by linarith
  ext i
  fin_cases i
  · change (polarW y).re * (polarU y).re = y 0
    rw [polarW_re, polarU_re]; field_simp
  · change (polarW y).re * (polarU y).im = y 1
    rw [polarW_re, polarU_im]; field_simp
  · change (polarW y).im = y 2
    rw [polarW_im]

/-- The cylindrical coordinates of `torusPoint w u` are `w`, for `w` in the cross-section. -/
lemma polarW_torusPoint {w u : ℂ} (hw : w ∈ crossSection) (hu : ‖u‖ = 1) :
    polarW (torusPoint w u) = w := by
  have h1 := (mem_crossSection.1 hw).1
  apply Complex.ext
  · rw [polarW_re, torusPoint_sq hu, Real.sqrt_sq (by linarith)]
  · rw [polarW_im]; rfl

/-- The direction of `torusPoint w u` is `u`, for `w` in the cross-section. -/
lemma polarU_torusPoint {w u : ℂ} (hw : w ∈ crossSection) (hu : ‖u‖ = 1) :
    polarU (torusPoint w u) = u := by
  have h1 := (mem_crossSection.1 hw).1
  have h0 : w.re ≠ 0 := by linarith
  apply Complex.ext
  · rw [polarU_re, torusPoint_sq hu, Real.sqrt_sq (by linarith)]
    change w.re * u.re / w.re = u.re
    field_simp
  · rw [polarU_im, torusPoint_sq hu, Real.sqrt_sq (by linarith)]
    change w.re * u.im / w.re = u.im
    field_simp

/-! ### The homeomorphism -/

/-- `torusPoint` is continuous in both arguments. -/
lemma continuous_torusPoint : Continuous fun p : ℂ × ℂ => torusPoint p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

/-- The cylindrical coordinates are continuous. -/
lemma continuous_polarW : Continuous polarW := by
  unfold polarW
  fun_prop

/-- The direction is continuous on the model, which stays away from the vertical axis. -/
lemma continuous_polarU : Continuous fun y : standardHandlebody 1 => polarU y := by
  have hρ : Continuous fun y : standardHandlebody 1 =>
      √((y : E3) 0 ^ 2 + (y : E3) 1 ^ 2) := by fun_prop
  have hne : ∀ y : standardHandlebody 1, √((y : E3) 0 ^ 2 + (y : E3) 1 ^ 2) ≠ 0 := fun y => by
    have := half_le_sqrt y.2
    linarith
  have h0 : Continuous fun y : standardHandlebody 1 => (y : E3) 0 := by fun_prop
  have h1 : Continuous fun y : standardHandlebody 1 => (y : E3) 1 := by fun_prop
  exact (Complex.continuous_ofReal.comp (h0.div hρ hne)).add
    ((Complex.continuous_ofReal.comp (h1.div hρ hne)).mul continuous_const)

/-- The solid torus `D² × S¹`, the closed unit disc times the unit circle, is homeomorphic to
the model handlebody of genus one: the disc is carried onto the cross-section of the model and
the circle factor turns it around the vertical axis. -/
def solidTorusHomeo : closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1 ≃ₜ standardHandlebody 1 where
  toFun p := ⟨torusPoint (discHomeo p.1) p.2, torusPoint_mem_model
    (discHomeo_mem_crossSection.2 (mem_closedBall_zero_iff.1 p.1.2))
    (mem_sphere_zero_iff_norm.1 p.2.2)⟩
  invFun y := (⟨discHomeo.symm (polarW y), mem_closedBall_zero_iff.2
      (discHomeo_symm_norm_le (polarW_mem y.2))⟩,
    ⟨polarU y, mem_sphere_zero_iff_norm.2 (norm_polarU y.2)⟩)
  left_inv p := by
    have hw := discHomeo_mem_crossSection.2 (mem_closedBall_zero_iff.1 p.1.2)
    have hu := mem_sphere_zero_iff_norm.1 p.2.2
    apply Prod.ext
    · apply Subtype.ext
      change discHomeo.symm (polarW (torusPoint (discHomeo p.1) p.2)) = p.1
      rw [polarW_torusPoint hw hu, Homeomorph.symm_apply_apply]
    · apply Subtype.ext
      exact polarU_torusPoint hw hu
  right_inv y := by
    apply Subtype.ext
    change torusPoint (discHomeo (discHomeo.symm (polarW y))) (polarU y) = y
    rw [Homeomorph.apply_symm_apply, torusPoint_polar y.2]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_torusPoint.comp
      ((discHomeo.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact discHomeo.symm.continuous.comp (continuous_polarW.comp continuous_subtype_val)
    · exact continuous_polarU

/-- The homeomorphism of the solid torus with the model, in coordinates. -/
lemma solidTorusHomeo_apply (p : closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    (solidTorusHomeo p : E3) = torusPoint (discHomeo p.1) p.2 := rfl

/-- The homeomorphism carries the boundary torus `∂D² × S¹` onto the frontier of the model. -/
lemma solidTorusHomeo_mem_frontier (p : closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    (solidTorusHomeo p : E3) ∈ frontier (standardHandlebody 1) ↔ ‖(p.1 : ℂ)‖ = 1 := by
  rw [solidTorusHomeo_apply, torusPoint_mem_frontier_iff
    (discHomeo_mem_crossSection.2 (mem_closedBall_zero_iff.1 p.1.2))
    (mem_sphere_zero_iff_norm.1 p.2.2), discHomeo_mem_frontier]

/-- The torus `S¹ × S¹` is homeomorphic to the frontier of the model of genus one: this is the
homeomorphism of the solid torus with the model, on the boundary torus `∂D² × S¹`. -/
def frontierHomeo : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1 ≃ₜ frontier (standardHandlebody 1) where
  toFun q := ⟨solidTorusHomeo (⟨q.1, sphere_subset_closedBall q.1.2⟩, q.2),
    (solidTorusHomeo_mem_frontier _).2 (mem_sphere_zero_iff_norm.1 q.1.2)⟩
  invFun y :=
    (⟨(solidTorusHomeo.symm ⟨y.1, isClosed_model.frontier_subset y.2⟩).1,
      mem_sphere_zero_iff_norm.2 ((solidTorusHomeo_mem_frontier _).1 (by
        rw [Homeomorph.apply_symm_apply]; exact y.2))⟩,
      (solidTorusHomeo.symm ⟨y.1, isClosed_model.frontier_subset y.2⟩).2)
  left_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp
  right_inv y := by
    apply Subtype.ext
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk
      (continuous_subtype_val.comp (solidTorusHomeo.continuous.comp ?_)) _
    exact (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
      continuous_snd
  continuous_invFun := by
    have h : Continuous fun y : frontier (standardHandlebody 1) =>
        solidTorusHomeo.symm ⟨y.1, isClosed_model.frontier_subset y.2⟩ :=
      solidTorusHomeo.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    exact (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp h)) _).prodMk
      (continuous_snd.comp h)

end HeegaardSplitting.GenusOne
