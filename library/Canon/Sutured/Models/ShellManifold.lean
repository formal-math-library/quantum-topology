/-
The shell between two concentric spheres as an oriented three-manifold with boundary.
-/
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.SpinBoundary
import Canon.Sutured.Basic
import Canon.Sutured.Models.BallField

/-!
# The shell

`Sutured.Shell` is the set of points of space whose squared distance from the origin lies between
one and three, a copy of `S² × [-1, 1]`.  It is a regular superlevel set of
`Sutured.Shell.gauge x = 1 - (‖x‖² - 2)²`, hence a manifold with boundary, and it has the
orientation of space.

## Main results

* `Sutured.Shell.isBoundaryPoint_iff`: the boundary is made of the two spheres.
* `Sutured.Shell.isOutwardPointing_iff`: outward vectors decrease the gauge.
* `Sutured.Shell.contMDiff_mk`: maps into the shell.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Manifold Filter

noncomputable section

namespace Sutured

namespace Shell

/-- Euclidean three-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The level of a point: its squared distance from the origin less two. -/
def level (x : Space) : ℝ := ‖x‖ ^ 2 - 2

/-- The function whose superlevel set is the shell. -/
def gauge (x : Space) : ℝ := 1 - level x ^ 2

/-- The points of the shell in space. -/
def carrier : Set Space := {x | 0 ≤ gauge x}

end Shell

/-- The shell of the points at squared distance between one and three from the origin. -/
def Shell : Type := Shell.carrier

namespace Shell

theorem contDiff_level : ContDiff ℝ ∞ level :=
  (contDiff_norm_sq ℝ).sub contDiff_const

theorem contDiff_gauge : ContDiff ℝ ∞ gauge :=
  contDiff_const.sub (contDiff_level.pow 2)

theorem fderiv_level (x v : Space) : fderiv ℝ level x v = 2 * ⟪x, v⟫ := by
  have h : HasFDerivAt level (2 • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const 2
  rw [h.fderiv]
  simp

theorem fderiv_gauge (x v : Space) : fderiv ℝ gauge x v = -(4 * level x * ⟪x, v⟫) := by
  have h : HasFDerivAt gauge (-((2 * level x) • fderiv ℝ level x)) x := by
    have hd := (((contDiff_level.differentiable (by simp)) x).hasFDerivAt.pow 2).const_sub 1
    exact hd.congr_fderiv (by simp)
  rw [h.fderiv]
  simp [fderiv_level]
  ring

/-- The gauge vanishes on the two levels `1` and `-1`. -/
theorem gauge_eq_zero_iff (x : Space) : gauge x = 0 ↔ level x = 1 ∨ level x = -1 := by
  rw [gauge, sub_eq_zero, eq_comm, sq_eq_one_iff]

theorem regular (x : Space) (hx : gauge x = 0) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) gauge x) := by
  rw [mfderiv_eq_fderiv]
  show Function.Surjective (fun v => (fderiv ℝ gauge x v : ℝ))
  have hl : level x ^ 2 = 1 := by unfold gauge at hx; linarith
  have hx0 : ‖x‖ ^ 2 ≠ 0 := fun h => by
    have : level x = -2 := by simp [level, h]
    rw [this] at hl
    norm_num at hl
  have h : fderiv ℝ gauge x x ≠ 0 := by
    rw [fderiv_gauge, real_inner_self_eq_norm_sq]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (by norm_num)
      fun h0 => by rw [h0] at hl; norm_num at hl) hx0)
  intro (r : ℝ)
  refine ⟨(r / fderiv ℝ gauge x x) • x, ?_⟩
  show fderiv ℝ gauge x ((r / fderiv ℝ gauge x x) • x) = r
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h]

theorem mem_interior_of_pos {x : Space} (hx : 0 < gauge x) : x ∈ interior carrier :=
  mem_interior.2 ⟨{y | 0 < gauge y}, fun y (hy : 0 < gauge y) => (le_of_lt hy : 0 ≤ gauge y),
    isOpen_lt continuous_const contDiff_gauge.continuous, hx⟩

theorem exists_chart (x : carrier) : ∃ c : SubdomainChart 3 carrier, (x : Space) ∈ c.toFlat.source := by
  rcases (show 0 ≤ gauge x from x.2).lt_or_eq with h | h
  · exact SubdomainChart.exists_of_mem_interior (mem_interior_of_pos h)
  · exact (exists_subdomainChart_superlevel (m := 2) contDiff_gauge.contMDiff
      (fun _ => Iff.rfl) regular h.symm).imp fun c hc => hc.1

instance : TopologicalSpace Shell := inferInstanceAs (TopologicalSpace carrier)

instance : T2Space Shell := inferInstanceAs (T2Space carrier)

instance : SecondCountableTopology Shell := inferInstanceAs (SecondCountableTopology carrier)

instance instChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Shell :=
  SubdomainChart.chartedSpace exists_chart

instance : IsManifold (𝓡∂ 3) ∞ Shell :=
  SubdomainChart.isManifold exists_chart

theorem abs_level_le {x : Space} (hx : x ∈ carrier) : |level x| ≤ 1 := by
  have h : 0 ≤ gauge x := hx
  unfold gauge at h
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

theorem isCompact_carrier : IsCompact carrier := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const contDiff_gauge.continuous) ?_
  refine (Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun x hx => ?_
  have h := (abs_le.1 (abs_level_le hx)).2
  unfold level at h
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg x]

instance : CompactSpace Shell := isCompact_iff_compactSpace.1 isCompact_carrier

/-- The point of space underlying a point of the shell. -/
def val (p : Shell) : Space := Subtype.val p

/-- The point of the shell given by a point of space in it. -/
def mk (x : Space) (hx : x ∈ carrier) : Shell := ⟨x, hx⟩

@[simp]
theorem val_mk (x : Space) (hx : x ∈ carrier) : (mk x hx).val = x := rfl

@[ext]
theorem ext {p q : Shell} (h : p.val = q.val) : p = q := Subtype.ext h

theorem val_mem (p : Shell) : p.val ∈ carrier := p.2

theorem continuous_val : Continuous val := continuous_subtype_val

theorem isEmbedding_val : Topology.IsEmbedding val := Topology.IsEmbedding.subtypeVal

theorem abs_level_val_le (p : Shell) : |level p.val| ≤ 1 := abs_level_le p.2

theorem norm_val_pos (p : Shell) : 0 < ‖p.val‖ := by
  have h := (abs_le.1 (abs_level_val_le p)).1
  unfold level at h
  nlinarith [norm_nonneg p.val]

theorem contMDiff_val : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Space) ∞ val :=
  SubdomainChart.contMDiff_val exists_chart

theorem bijective_mfderiv_val (p : Shell) :
    Function.Bijective (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) val p) :=
  SubdomainChart.bijective_mfderiv_val exists_chart p

theorem bijective_mvfderiv_val (p : Shell) :
    Function.Bijective (mvfderiv (𝓡∂ 3) val p) :=
  bijective_mfderiv_val p

/-- A map into the shell is smooth when it is smooth as a map into space. -/
theorem contMDiff_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f : X → Shell} (hf : ContMDiff J 𝓘(ℝ, Space) ∞ fun x => (f x).val) :
    ContMDiff J (𝓡∂ 3) ∞ f :=
  fun x => SubdomainChart.contMDiffWithinAt_of_comp_val exists_chart (hf x)

/-- The boundary of the shell is the zero set of the gauge. -/
theorem isBoundaryPoint_iff (p : Shell) : (𝓡∂ 3).IsBoundaryPoint p ↔ gauge p.val = 0 := by
  rcases (show 0 ≤ gauge p.val from p.2).lt_or_eq with h | h
  · refine iff_of_false (fun hb => ?_) h.ne'
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint p).1
      (SubdomainChart.isInteriorPoint_of_mem_interior exists_chart (mem_interior_of_pos h)) hb
  · obtain ⟨c, hcp, hc⟩ := exists_subdomainChart_superlevel (m := 2) contDiff_gauge.contMDiff
      (fun _ => Iff.rfl) regular h.symm
    refine (SubdomainChart.isBoundaryPoint_iff exists_chart c p hcp).trans ?_
    show c.toFlat p.val 0 = 0 ↔ _
    exact iff_of_eq (congrArg (· = 0) (hc _ hcp))

theorem mem_boundary_iff (p : Shell) :
    p ∈ (𝓡∂ 3).boundary Shell ↔ level p.val = 1 ∨ level p.val = -1 := by
  rw [← gauge_eq_zero_iff]
  exact isBoundaryPoint_iff p

theorem mem_interior_iff (p : Shell) :
    p ∈ (𝓡∂ 3).interior Shell ↔ level p.val ∈ Ioo (-1 : ℝ) 1 := by
  show (𝓡∂ 3).IsInteriorPoint p ↔ _
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_iff,
    gauge_eq_zero_iff, not_or, mem_Ioo]
  have h := abs_le.1 (abs_level_val_le p)
  exact ⟨fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h.1 (Ne.symm h2), lt_of_le_of_ne h.2 h1⟩,
    fun ⟨h1, h2⟩ => ⟨h2.ne, h1.ne'⟩⟩

/-- The standard orientation of the shell. -/
def orientation : Manifold.Orientation (𝓡∂ 3) Shell :=
  (Manifold.Orientation.euclidean 3).comap val (contMDiff_val.of_le (by simp))
    bijective_mfderiv_val

/-- At a boundary point a flattened first coordinate and the gauge increase on the same side. -/
theorem fderiv_coord_zero_lt_iff (c : SubdomainChart 3 carrier) {x : Space}
    (hx : x ∈ c.toFlat.source) (h0 : gauge x = 0) (w : Space) :
    (fderiv ℝ c.toFlat x w) 0 < 0 ↔ fderiv ℝ gauge x w < 0 := by
  have hG : DifferentiableAt ℝ c.toFlat x :=
    ((contMDiffOn_iff_contDiffOn.1 c.contMDiffOn).contDiffAt
      (c.toFlat.open_source.mem_nhds hx)).differentiableAt (by simp)
  set A : Space →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3)).comp (fderiv ℝ c.toFlat x)
  have hA : HasFDerivAt (fun y => c.toFlat y 0) A x :=
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp x hG.hasFDerivAt
  set B : Space →L[ℝ] ℝ := fderiv ℝ gauge x
  have hB : HasFDerivAt gauge B x := (contDiff_gauge.differentiable (by simp) x).hasFDerivAt
  have hKx : x ∈ carrier := le_of_eq h0.symm
  have hc0 : c.toFlat x 0 = 0 := by
    have hb : (𝓡∂ 3).IsBoundaryPoint (mk x hKx) := (isBoundaryPoint_iff _).2 h0
    exact (SubdomainChart.isBoundaryPoint_iff exists_chart c (mk x hKx) hx).1 hb
  -- a function with positive derivative along a line is positive just after its zero
  have pos : ∀ (f : Space → ℝ) (L : Space →L[ℝ] ℝ), HasFDerivAt f L x → f x = 0 → ∀ v, 0 < L v →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (x + t • v) := by
    intro f L hf hfx v hv
    have hg : HasDerivAt (fun t : ℝ => f (x + t • v)) (L v) 0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact HasFDerivAt.comp_hasDerivAt (l := f) (0 : ℝ) (by simpa using hf) hl
    have := (hasDerivAt_iff_tendsto_slope.1 hg).eventually (lt_mem_nhds hv)
    filter_upwards [this.filter_mono (nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht)),
      self_mem_nhdsWithin] with t hs (ht : 0 < t)
    simp [slope, hfx] at hs
    exact pos_of_mul_pos_right hs (by positivity)
  have hline : ∀ v : Space, Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := fun v =>
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have key : ∀ v, 0 < B v → 0 ≤ A v := by
    intro v hv
    by_contra hn
    obtain ⟨t, h1, h2, h3⟩ := ((pos gauge B hB h0 v hv).and
      (((pos (fun y => -(c.toFlat y 0)) (-A) hA.neg (by simp [hc0]) v
        (by simpa using neg_pos.2 (lt_of_not_ge hn))).and
        ((hline v).eventually (c.toFlat.open_source.mem_nhds hx))))).exists
    linarith [(c.mem_iff _ h3).1 (le_of_lt h1)]
  have key' : ∀ v, 0 < A v → 0 ≤ B v := by
    intro v hv
    by_contra hn
    obtain ⟨t, h1, h2, h3⟩ := ((pos (fun y => -gauge y) (-B) hB.neg (by simp [h0]) v
      (by simpa using neg_pos.2 (lt_of_not_ge hn))).and
      ((pos (fun y => c.toFlat y 0) A hA hc0 v hv).and
        ((hline v).eventually (c.toFlat.open_source.mem_nhds hx)))).exists
    have h4 : 0 ≤ gauge (x + t • v) := (c.mem_iff _ h3).2 h2.le
    linarith
  have hAne : ∃ v, 0 < A v := by
    have hl : HasFDerivAt (fun y => c.toFlat.symm (c.toFlat y)) (ContinuousLinearMap.id ℝ Space) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq
        ((c.toFlat.open_source.eventually_mem hx).mono fun y hy => c.toFlat.left_inv hy)
    have hS : DifferentiableAt ℝ c.toFlat.symm (c.toFlat x) :=
      ((contMDiffOn_iff_contDiffOn.1 c.contMDiffOn_symm).contDiffAt
        (c.toFlat.open_target.mem_nhds (c.toFlat.map_source hx))).differentiableAt (by simp)
    have hinj : Function.Injective (fderiv ℝ c.toFlat x) := fun u v huv => by
      have := hl.unique (hS.hasFDerivAt.comp x hG.hasFDerivAt)
      simpa [← ContinuousLinearMap.comp_apply, ← this] using
        congrArg (fderiv ℝ c.toFlat.symm (c.toFlat x)) huv
    obtain ⟨v, hv⟩ := ((LinearMap.injective_iff_surjective
      (f := (fderiv ℝ c.toFlat x).toLinearMap)).1 hinj) (EuclideanSpace.single 0 1)
    refine ⟨v, ?_⟩
    have hv' : fderiv ℝ c.toFlat x v = EuclideanSpace.single 0 1 := hv
    simp [A, hv']
  obtain ⟨u, hu⟩ : ∃ u, 0 < B u := by
    have hs : Function.Surjective (fun v => (fderiv ℝ gauge x v : ℝ)) := by
      have := regular x h0
      rw [mfderiv_eq_fderiv] at this
      exact this
    obtain ⟨v, hv⟩ := hs 1
    exact ⟨v, lt_of_lt_of_eq one_pos hv.symm⟩
  obtain ⟨v, hv⟩ := hAne
  show A w < 0 ↔ B w < 0
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have h2 := key (w + (-A w / (2 * (|A u| + 1))) • u) (by
      simp only [map_add, map_smul, smul_eq_mul]
      have : 0 < -A w / (2 * (|A u| + 1)) := div_pos (neg_pos.2 h) (by positivity)
      nlinarith)
    simp only [map_add, map_smul, smul_eq_mul] at h2
    have h3 : -A w / (2 * (|A u| + 1)) * A u ≤ -A w / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [le_abs_self (A u)]
    linarith
  · intro h
    by_contra hn
    push Not at hn
    have h2 := key' (w + (-B w / (2 * (|B v| + 1))) • v) (by
      simp only [map_add, map_smul, smul_eq_mul]
      have : 0 < -B w / (2 * (|B v| + 1)) := div_pos (neg_pos.2 h) (by positivity)
      nlinarith)
    simp only [map_add, map_smul, smul_eq_mul] at h2
    have h3 : -B w / (2 * (|B v| + 1)) * B v ≤ -B w / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [le_abs_self (B v)]
    linarith

/-- The coordinates of a tangent vector in the preferred chart are the image of its image in space
under the differential of the flattening chart. -/
theorem coord_eq_fderiv (p : Shell) (v : TangentSpace (𝓡∂ 3) p) :
    @id Space v =
      fderiv ℝ (exists_chart p).choose.toFlat p.val (mvfderiv (𝓡∂ 3) val p v) := by
  set c := (exists_chart p).choose
  have hc : p.val ∈ c.toFlat.source := (exists_chart p).choose_spec
  have hG : MDifferentiableAt 𝓘(ℝ, Space) 𝓘(ℝ, Space) c.toFlat p.val :=
    ((c.contMDiffOn.contMDiffAt (c.toFlat.open_source.mem_nhds hc))).mdifferentiableAt (by simp)
  have hev : (extChartAt (𝓡∂ 3) p : Shell → Space) =ᶠ[𝓝 p] c.toFlat ∘ val := by
    filter_upwards [continuous_val.continuousAt.eventually
      (c.toFlat.open_source.mem_nhds hc)] with y hy
    exact c.chart_apply p hy
  have h1 : mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) (extChartAt (𝓡∂ 3) p) p =
      (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) c.toFlat p.val).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) val p) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_comp p hG ((contMDiff_val p).mdifferentiableAt (by simp))
  have := congrArg (fun L : TangentSpace (𝓡∂ 3) p →L[ℝ] Space => L v) h1
  rw [mfderiv_extChartAt_self, mfderiv_eq_fderiv] at this
  exact this

/-- At a boundary point a tangent vector points outward exactly when its image in space has
positive inner product with the position times the level. -/
theorem isOutwardPointing_iff {p : Shell} (hp : gauge p.val = 0)
    (v : TangentSpace (𝓡∂ 3) p) :
    IsOutwardPointing (𝓡∂ 3) p v ↔ 0 < level p.val * ⟪p.val, mvfderiv (𝓡∂ 3) val p v⟫ := by
  set c := (exists_chart p).choose
  have hc : p.val ∈ c.toFlat.source := (exists_chart p).choose_spec
  have hb : (𝓡∂ 3).IsBoundaryPoint p := (isBoundaryPoint_iff p).2 hp
  have h2 := coord_eq_fderiv p v
  have h0 : extChartAt (𝓡∂ 3) p p 0 = 0 := by
    have h := (ModelWithCorners.isBoundaryPoint_iff).1 hb
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have key : (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      extChartAt (𝓡∂ 3) p p - t • @id Space v ∈ interior (range (𝓡∂ 3))) ↔
      (@id Space v) 0 < 0 := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      0 < (extChartAt (𝓡∂ 3) p p - t • @id Space v) 0) ↔ _
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, zero_sub]
    constructor
    · rintro ⟨ε, hε, h⟩
      have := h (ε / 2) (by positivity) (by linarith)
      nlinarith
    · intro hv
      exact ⟨1, one_pos, fun t ht _ => by nlinarith⟩
  rw [IsOutwardPointing, and_iff_right hb, key, h2, fderiv_coord_zero_lt_iff c hc hp, fderiv_gauge]
  constructor <;> intro h <;> nlinarith

/-- The tangent space at a point of the shell is space. -/
def tangentEquiv (p : Shell) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofBijective
    (LinearMap.mk ⟨fun v => mvfderiv (𝓡∂ 3) val p v, fun v w => map_add _ v w⟩
      fun r v => map_smul _ r v : Space →ₗ[ℝ] Space)
    (bijective_mvfderiv_val p)).toContinuousLinearEquiv

theorem tangentEquiv_apply (p : Shell) (v : TangentSpace (𝓡∂ 3) p) :
    tangentEquiv p v = mvfderiv (𝓡∂ 3) val p v :=
  rfl

/-- The tangent vector of the shell with a given image in space. -/
def vector (W : Space → Space) (p : Shell) : TangentSpace (𝓡∂ 3) p :=
  (tangentEquiv p).symm (W p.val)

theorem mvfderiv_vector (W : Space → Space) (p : Shell) :
    mvfderiv (𝓡∂ 3) val p (vector W p) = W p.val :=
  (tangentEquiv p).apply_symm_apply _

/-- A smooth field of space restricts to a smooth field of the shell. -/
theorem contMDiff_vector {W : Space → Space} (hW : ∀ x : Space, x ≠ 0 → ContDiffAt ℝ ∞ W x) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun p => (⟨p, vector W p⟩ : TangentBundle (𝓡∂ 3) Shell)) := by
  refine contMDiff_totalSpaceMk_symm_mvfderiv contMDiff_val tangentEquiv (fun p v => rfl) ?_
  intro p
  exact ((hW p.val (norm_ne_zero_iff.1 (norm_val_pos p).ne')).contMDiffAt).comp p (contMDiff_val p)

/-- A basis of tangent vectors is positive when its images in space have positive determinant. -/
theorem isPositiveFrame_of_det_pos {p : Shell} (v : Fin 3 → TangentSpace (𝓡∂ 3) p)
    (h : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i => mvfderiv (𝓡∂ 3) val p (v i)) :
    IsPositiveFrame orientation p v := by
  obtain ⟨hli, -⟩ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 h.ne')
  have hvli : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (mvfderiv (𝓡∂ 3) val p).toLinearMap hli
  have : Nonempty (Fin (finrank ℝ Space)) := ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  let b : Basis (Fin (finrank ℝ Space)) ℝ (TangentSpace (𝓡∂ 3) p) :=
    basisOfLinearIndependentOfCardEqFinrank
      (hvli.comp (Fin.cast finrank_euclideanSpace_fin) (Fin.cast_injective _))
      (Fintype.card_fin _)
  have hb : ∀ i, b i = v (Fin.cast finrank_euclideanSpace_fin i) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  refine ⟨b, hb, ?_⟩
  obtain ⟨A, hA, hAo'⟩ :=
    Manifold.Orientation.preserves_comap (Manifold.Orientation.euclidean 3) val
      (contMDiff_val.of_le (by simp)) bijective_mfderiv_val p
  have hAo : _root_.Orientation.map (Fin (finrank ℝ Space)) A (orientation.toFun p) =
      (Manifold.Orientation.euclidean 3).toFun p.val :=
    (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo'
  obtain ⟨bE, hbE1, hbE2⟩ : ∃ bE : Basis (Fin (finrank ℝ Space)) ℝ Space,
      (∀ k, bE k = A (b k)) ∧
        bE.orientation = _root_.Orientation.map (Fin (finrank ℝ Space)) A b.orientation :=
    ⟨b.map A, fun k => Basis.map_apply _ _ _, Basis.orientation_map _ _⟩
  have hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun i => mvfderiv (𝓡∂ 3) val p (v i)) =
      (Matrix.of fun a c : Fin 3 =>
        bE (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm c) a).det := by
    rw [Basis.det_apply]
    congr 1
    ext a c
    rw [Basis.toMatrix_apply, Matrix.of_apply, hbE1, hA, hb]
    rfl
  rw [hdet, ← Manifold.orientation_eq_euclidean_iff bE p.val] at h
  exact (_root_.Orientation.map (Fin (finrank ℝ Space)) A).injective
    ((hbE2.symm.trans h).trans hAo.symm)

end Shell

end Sutured
