/-
The holed shell with three sutures, and the behaviour of the fields on its boundary.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Frames
import Canon.Sutured.Models.HoledShell.Saddles
import Canon.Sutured.Models.ShellGradient

/-!
# The holed shell with three sutures

Each of the three spheres of the boundary carries the suture along its equator.  The sphere around
the hole is, in the chart, half the unit sphere with the orientation of the inner sphere of the
shell, as outward vectors point to the centre.  With the height the fields are gradient-like.

## Main definitions

* `Sutured.HoledShell.sutures`: the sutured structure on the holed shell.

## Main results

* `Sutured.HoledShell.isGradientLike_field`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Filter Manifold

noncomputable section

namespace Sutured.HoledShell

open Shell (Space level axial edge collarPoint collarTurn collarRise radius side push)

/-! ### The sign of the Jacobian of the chart -/

theorem injective_fderiv_point {y : Space} (hy : y ∈ box) :
    Function.Injective (fderiv ℝ point y) :=
  Function.LeftInverse.injective (g := fderiv ℝ coord (point y)) (fderiv_coord_comp hy)

theorem surjective_fderiv_point {y : Space} (hy : y ∈ box) :
    Function.Surjective (fderiv ℝ point y) :=
  LinearMap.surjective_of_injective (f := (fderiv ℝ point y : Space →ₗ[ℝ] Space))
    (injective_fderiv_point hy)

theorem fderiv_point_zero (v : Space) :
    fderiv ℝ point 0 v =
      fderiv ℝ Shell.equatorPoint 1 ⟨v 0 / 4, v 1 / 4⟩ +
        (v 2 / 10 * ‖point (0 : Space)‖) • EuclideanSpace.single 2 1 := by
  have h0 : (0 : Space) ∈ box := ⟨by simp, by simp⟩
  set e : Space := EuclideanSpace.single 2 (1 : ℝ) with he
  set h := v - v 2 • e
  have hh : fderiv ℝ point 0 h = fderiv ℝ Shell.equatorPoint 1 ⟨v 0 / 4, v 1 / 4⟩ := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Space) + t • h) h 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
    have h1 := ((contDiffAt_point h0).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hw : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ) * ⟨v 0 / 4, v 1 / 4⟩)
        ⟨v 0 / 4, v 1 / 4⟩ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
        (⟨v 0 / 4, v 1 / 4⟩ : ℂ)).const_add 1
    have h2 := ((Shell.contDiffAt_equatorPoint (one_ne_zero (α := ℂ))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hw (by simp)
    refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    have hp : planeOf ((0 : Space) + t • h) = 1 + (t : ℂ) * ⟨v 0 / 4, v 1 / 4⟩ := by
      apply Complex.ext <;> simp [planeOf, h, e] <;> ring
    simp only [Function.comp_apply, point, hp]
    simp [h, e]
  have hv := fderiv_point_vertical h0
  rw [axial_point h0] at hv
  simp at hv
  conv_lhs => rw [show v = h + v 2 • e by simp [h]]
  rw [map_add, map_smul, hh, ← inv_smul_smul₀ (show (10 : ℝ) ≠ 0 by norm_num)
    (fderiv ℝ point 0 e), he, hv, smul_smul, smul_smul]
  congr 2

theorem det_fderiv_point_zero : 0 < (fderiv ℝ point 0).det := by
  have h := spaceDet_comp (fderiv ℝ point 0) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb : spaceDet ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) = 1 := Basis.det_self _
  rw [hb, mul_one] at h
  rw [← h]
  obtain ⟨d, hd, hpos⟩ := Shell.exists_hasDerivAt_stretch (Q := Complex.normSq (1 : ℂ)) (by simp)
  have hn : 0 < ‖point (0 : Space)‖ := (norm_point ⟨by simp, by simp⟩).2.2
  simp only [spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply,
    fderiv_point_zero, Shell.fderiv_equatorPoint hd]
  simp [Shell.flat_apply]
  simp at hpos
  nlinarith [mul_pos hn hpos]

/-- The chart keeps the orientation. -/
theorem det_fderiv_point_pos {y : Space} (hy : y ∈ box) : 0 < (fderiv ℝ point y).det := by
  have hne : ∀ z ∈ box, (fderiv ℝ point z).det ≠ 0 := fun z hz h => by
    have := (fderiv ℝ point z : Space →ₗ[ℝ] Space).bot_lt_ker_of_det_eq_zero h
    rw [LinearMap.ker_eq_bot.2 (injective_fderiv_point hz)] at this
    exact lt_irrefl _ this
  have hconv : Convex ℝ box := by
    have h0 : Convex ℝ {y : Space | -4 < y 0} :=
      (convex_Ioi (-4 : ℝ)).linear_preimage
        (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).toLinearMap
    have h2 : Convex ℝ {y : Space | -10 < y 2 ∧ y 2 < 10} :=
      (convex_Ioo (-10 : ℝ) 10).linear_preimage
        (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).toLinearMap
    convert h0.inter h2 using 1
    ext z
    exact and_congr_right' abs_lt
  have hcont : ContinuousOn (fun z => (fderiv ℝ point z).det) box := fun z hz =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((contDiffAt_point hz).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  by_contra hle
  obtain ⟨z, hz, h⟩ := hconv.isPreconnected.intermediate_value hy
    (show (0 : Space) ∈ box from ⟨by simp, by simp⟩) hcont
    ⟨not_lt.1 hle, det_fderiv_point_zero.le⟩
  exact hne z hz h

/-! ### The three spheres -/

/-- The sphere of the shell that the `i`-th sphere of the holed shell is modelled on. -/
def baseIndex : Fin 3 → Fin 2 := ![0, 1, 1]

/-- The passage from the model sphere to space: the chart at half size for the hole. -/
def place : Fin 3 → Space → Space := ![id, id, fun u => point ((1 / 2 : ℝ) • u)]

/-- The model of the `i`-th sphere. -/
def model (i : Fin 3) : Set Space := Metric.sphere 0 (radius (baseIndex i))

theorem half_smul_mem {u : Space} (hu : u ∈ model 2) :
    (1 / 2 : ℝ) • u ∈ box ∧ ‖(1 / 2 : ℝ) • u‖ = 1 / 2 := by
  have h : ‖(1 / 2 : ℝ) • u‖ = 1 / 2 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hu]
    simp [radius, baseIndex]
  exact ⟨closedBall_subset_box (mem_closedBall_zero_iff.2 (by linarith)), h⟩

theorem collarPoint_mem_model (i : Fin 3) (q : Circle × ℝ) :
    collarPoint (baseIndex i) q ∈ model i :=
  mem_sphere_zero_iff_norm.2 (Shell.norm_collarPoint _ _)

theorem continuousOn_place (i : Fin 3) : ContinuousOn (place i) (model i) := by
  fin_cases i
  · exact continuousOn_id
  · exact continuousOn_id
  · exact fun u hu => ((contDiffAt_point (half_smul_mem hu).1).continuousAt.comp
      (f := fun v : Space => (1 / 2 : ℝ) • v) (by fun_prop)).continuousWithinAt

theorem level_place {i : Fin 3} (hi : i ≠ 2) {u : Space} (hu : u ∈ model i) :
    place i u = u ∧ level u = side (baseIndex i) := by
  refine ⟨?_, Shell.level_of_norm_eq (mem_sphere_zero_iff_norm.1 hu)⟩
  fin_cases i
  · rfl
  · rfl
  · exact absurd rfl hi

theorem place_mem_carrier (i : Fin 3) {u : Space} (hu : u ∈ model i) : place i u ∈ carrier := by
  rcases eq_or_ne i 2 with rfl | hi
  · exact point_mem_carrier (half_smul_mem hu).1 (half_smul_mem hu).2.ge
  · obtain ⟨he, hl⟩ := level_place hi hu
    rw [he]
    refine mem_carrier_iff.2
      ⟨Shell.mem_carrier_of_norm_eq (mem_sphere_zero_iff_norm.1 hu),
        (margin_of_far fun h => ?_).le⟩
    exfalso
    have := (sq_lt_one_iff_abs_lt_one _).2 h.2
    rw [hl, sq, Shell.side_mul_side] at this
    exact lt_irrefl _ this

theorem place_injective {i j : Fin 3} {u v : Space} (hu : u ∈ model i) (hv : v ∈ model j)
    (h : place i u = place j v) : i = j ∧ u = v := by
  have key : ∀ {i : Fin 3} {u w : Space}, i ≠ 2 → u ∈ model i → w ∈ model 2 →
      place i u ≠ place 2 w := by
    intro i u w hi hu hw he
    obtain ⟨hp, hl⟩ := level_place hi hu
    have hd := (point_mem (half_smul_mem hw).1).2
    rw [hp] at he
    rw [show point ((1 / 2 : ℝ) • w) = u from he.symm, hl,
      ← Real.sqrt_sq_eq_abs, sq, Shell.side_mul_side, Real.sqrt_one] at hd
    exact lt_irrefl _ hd
  rcases eq_or_ne i 2 with rfl | hi <;> rcases eq_or_ne j 2 with rfl | hj
  · refine ⟨rfl, ?_⟩
    have := congrArg coord h
    simp only [place, Matrix.cons_val] at this
    rw [coord_point (half_smul_mem hu).1, coord_point (half_smul_mem hv).1] at this
    exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) this
  · exact absurd h.symm (key hj hv hu)
  · exact absurd h (key hi hu hv)
  · obtain ⟨hp, -⟩ := level_place hi hu
    obtain ⟨hq, -⟩ := level_place hj hv
    rw [hp, hq] at h
    refine ⟨?_, h⟩
    have hr : radius (baseIndex i) = radius (baseIndex j) :=
      (mem_sphere_zero_iff_norm.1 hu).symm.trans (h ▸ mem_sphere_zero_iff_norm.1 hv)
    have := Shell.radius_injective hr
    fin_cases i <;> fin_cases j <;> simp [baseIndex] at *

/-- The boundary is made of the three spheres. -/
theorem mem_boundary_iff_exists_model (p : HoledShell) :
    p ∈ (𝓡∂ 3).boundary HoledShell ↔ ∃ i, ∃ u ∈ model i, place i u = p.val := by
  rw [mem_boundary_iff]
  constructor
  · rintro (h | h)
    · obtain ⟨i, hi⟩ := (Shell.mem_boundary_iff_exists_radius (Shell.mk _ (val_mem_shell p))).1
        ((Shell.mem_boundary_iff _).2 (sq_eq_one_iff.1 h))
      refine ⟨i.castSucc, p.val, ?_, ?_⟩
      · rw [model, mem_sphere_zero_iff_norm]
        fin_cases i <;> simpa [baseIndex] using hi
      · fin_cases i <;> rfl
    · obtain ⟨y, hy, hp, hn⟩ := exists_of_margin_eq_zero h
      refine ⟨2, (2 : ℝ) • y, ?_, ?_⟩
      · rw [model, mem_sphere_zero_iff_norm, norm_smul, hn]
        simp [radius, baseIndex]
      · rw [← hp]
        simp [place, smul_smul]
  · rintro ⟨i, u, hu, hp⟩
    rcases eq_or_ne i 2 with rfl | hi
    · right
      obtain ⟨hb, hn⟩ := half_smul_mem hu
      rw [← hp]
      show margin (point _) = 0
      rw [margin_point hb, chartMargin_of_le (by linarith), hn]
      norm_num
    · left
      obtain ⟨he, hl⟩ := level_place hi hu
      rw [← hp, he, hl, sq, Shell.side_mul_side]

/-! ### The collars and the caps -/

theorem exists_collarSpace :
    ∃ f : Fin 3 → Circle × ℝ → Space, ∀ i q, f i q = place i (collarPoint (baseIndex i) q) :=
  ⟨_, fun _ _ => rfl⟩

/-- The points of space at the parameters of the collars of the sutures: the only function with
the equation `collarSpace_def`.  As it is given by that equation, checking a proof about velocities
of collars does not evaluate the chart at different parameters. -/
def collarSpace : Fin 3 → Circle × ℝ → Space := exists_collarSpace.choose

theorem collarSpace_def (i : Fin 3) (q : Circle × ℝ) :
    collarSpace i q = place i (collarPoint (baseIndex i) q) :=
  exists_collarSpace.choose_spec i q

theorem collarSpace_mem_carrier (i : Fin 3) (q : Circle × ℝ) : collarSpace i q ∈ carrier := by
  rw [collarSpace_def]
  exact place_mem_carrier i (collarPoint_mem_model i q)

/-- The collar of the suture `i`. -/
def collar (i : Fin 3) (q : Circle × ℝ) : HoledShell :=
  mk (collarSpace i q) (collarSpace_mem_carrier i q)

theorem val_collar (i : Fin 3) (q : Circle × ℝ) :
    (collar i q).val = place i (collarPoint (baseIndex i) q) :=
  collarSpace_def i q

theorem contMDiff_collar (i : Fin 3) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (collar i) := by
  refine contMDiff_mk ?_
  simp only [val_collar]
  have h := (Shell.contMDiff_val.comp (Shell.contMDiff_collar (baseIndex i)))
  fin_cases i
  · exact h
  · exact h
  · exact fun q => (((contDiffAt_point (half_smul_mem (collarPoint_mem_model 2 q)).1).comp _
      (contDiff_id.const_smul (1 / 2 : ℝ)).contDiffAt).contMDiffAt).comp q (h q)

theorem isEmbedding_collar (i : Fin 3) : Topology.IsEmbedding (collar i) := by
  have hc : ∀ j, Topology.IsEmbedding (collarPoint j) := fun j =>
    Shell.isEmbedding_val.comp (Shell.isEmbedding_collar j)
  suffices h : Topology.IsEmbedding (collarSpace i) from
    h.codRestrict carrier (collarSpace_mem_carrier i)
  rw [show collarSpace i = fun q => place i (collarPoint (baseIndex i) q) from
    funext (collarSpace_def i)]
  fin_cases i
  · exact hc _
  · exact hc _
  · set f := fun q => place 2 (collarPoint (baseIndex 2) q) with hf
    have hmem : ∀ q, f q ∈ domain := fun q =>
      point_mem (half_smul_mem (collarPoint_mem_model 2 q)).1
    have hcont : Continuous f := (continuousOn_place 2).comp_continuous
      (hc (baseIndex 2)).continuous (collarPoint_mem_model 2)
    have hd : Topology.IsEmbedding (fun q => (⟨f q, hmem q⟩ : domain)) := by
      refine Topology.IsEmbedding.of_comp (hcont.subtype_mk hmem)
        (g := fun x : domain => coord x) ?_ ?_
      · exact continuous_iff_continuousAt.2 fun x =>
          (contDiffAt_coord x.2).continuousAt.comp continuous_subtype_val.continuousAt
      · have he : (fun x : domain => coord x) ∘ (fun q => (⟨f q, hmem q⟩ : domain)) =
            fun q => (1 / 2 : ℝ) • collarPoint (baseIndex 2) q :=
          funext fun q => coord_point (half_smul_mem (collarPoint_mem_model 2 q)).1
        rw [he]
        exact (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).isEmbedding.comp (hc _)
    exact Topology.IsEmbedding.subtypeVal.comp hd

/-- The caps of the three spheres above latitude `1/√2` for `σ = 1`, below `-1/√2` for `σ = -1`. -/
def caps (σ : ℝ) : Set HoledShell :=
  ⋃ i, val ⁻¹' (place i '' (model i ∩ {u | edge ≤ σ * axial u}))

theorem isClosed_caps (σ : ℝ) : IsClosed (caps σ) := by
  refine isClosed_iUnion_of_finite fun i => IsClosed.preimage continuous_val ?_
  have hax : ContinuousOn axial (model i) := fun u hu =>
    (Shell.contDiffAt_axial (norm_pos_iff.1 (by
      rw [mem_sphere_zero_iff_norm.1 hu]; exact Shell.radius_pos _))).continuousAt.continuousWithinAt
  have hK : IsCompact (model i ∩ {u | edge ≤ σ * axial u}) :=
    (isCompact_sphere _ _).of_isClosed_subset
      ((continuousOn_const.mul hax).preimage_isClosed_of_isClosed Metric.isClosed_sphere isClosed_Ici)
      inter_subset_left
  exact (hK.image_of_continuousOn ((continuousOn_place i).mono inter_subset_left)).isClosed

theorem mem_caps_iff {σ : ℝ} {p : HoledShell} {i : Fin 3} {u : Space} (hu : u ∈ model i)
    (hp : place i u = p.val) : p ∈ caps σ ↔ edge ≤ σ * axial u := by
  simp only [caps, mem_iUnion, mem_preimage, mem_image]
  constructor
  · rintro ⟨j, v, ⟨hv, h⟩, he⟩
    obtain ⟨rfl, rfl⟩ := place_injective hv hu (he.trans hp.symm)
    exact h
  · exact fun h => ⟨i, u, ⟨hu, h⟩, hp⟩

theorem caps_subset_boundary (σ : ℝ) : caps σ ⊆ (𝓡∂ 3).boundary HoledShell := fun p hp => by
  obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 hp
  exact (mem_boundary_iff_exists_model p).2 ⟨i, u, hu.1, he⟩

theorem collar_mem_boundary (i : Fin 3) (q : Circle × ℝ) :
    collar i q ∈ (𝓡∂ 3).boundary HoledShell :=
  (mem_boundary_iff_exists_model _).2 ⟨i, _, collarPoint_mem_model i q, (val_collar i q).symm⟩

theorem axial_collarPoint (i : Fin 2) (q : Circle × ℝ) :
    axial (collarPoint i q) = q.2 / Real.sqrt (1 + q.2 ^ 2) :=
  Shell.latitude_collar i q

/-- The points of a sphere between the caps are on its band. -/
theorem exists_collarPoint_eq {i : Fin 3} {u : Space} (hu : u ∈ model i) (h : |axial u| ≤ edge) :
    ∃ q, q.2 ∈ Icc (-1 : ℝ) 1 ∧ collarPoint (baseIndex i) q = u ∧
      (|axial u| < edge → q.2 ∈ Ioo (-1 : ℝ) 1) := by
  have hu' : ‖u‖ = radius (baseIndex i) := mem_sphere_zero_iff_norm.1 hu
  obtain ⟨q, hq⟩ := Shell.exists_collar_eq (i := baseIndex i)
    (p := Shell.mk u (Shell.mem_carrier_of_norm_eq hu')) hu'
    (h.trans_lt (by linarith [Shell.edge_lt]))
  have hq' : collarPoint (baseIndex i) q = u := congrArg Shell.val hq
  have he : -edge = (-1 : ℝ) / Real.sqrt (1 + (-1) ^ 2) := Shell.heightFun_neg_one.symm
  have hlow : ∀ {t : ℝ}, -edge ≤ t / Real.sqrt (1 + t ^ 2) ↔ -1 ≤ t := fun {t} => by
    rw [he]
    exact Sutured.Test.strictMono_heightFun.le_iff_le
  have hlow' : ∀ {t : ℝ}, -edge < t / Real.sqrt (1 + t ^ 2) ↔ -1 < t := fun {t} => by
    rw [he]
    exact Sutured.Test.strictMono_heightFun.lt_iff_lt
  rw [← hq', axial_collarPoint] at h ⊢
  refine ⟨q, ⟨hlow.1 (abs_le.1 h).1, ?_⟩, rfl, fun h' => ⟨hlow'.1 (abs_lt.1 h').1, ?_⟩⟩
  · exact Sutured.Test.strictMono_heightFun.le_iff_le.1
      ((abs_le.1 h).2.trans_eq Sutured.Test.heightFun_one.symm)
  · exact Sutured.Test.strictMono_heightFun.lt_iff_lt.1
      ((abs_lt.1 h').2.trans_eq Sutured.Test.heightFun_one.symm)

theorem collar_mem_caps_one (i : Fin 3) (q : Circle × ℝ) : collar i q ∈ caps 1 ↔ 1 ≤ q.2 := by
  rw [mem_caps_iff (collarPoint_mem_model i q) (val_collar i q).symm, one_mul, axial_collarPoint, edge,
    ← Sutured.Test.heightFun_one]
  exact Sutured.Test.strictMono_heightFun.le_iff_le

theorem collar_mem_caps_neg (i : Fin 3) (q : Circle × ℝ) :
    collar i q ∈ caps (-1) ↔ q.2 ≤ -1 := by
  rw [mem_caps_iff (collarPoint_mem_model i q) (val_collar i q).symm, neg_one_mul, axial_collarPoint, le_neg, edge,
    ← Shell.heightFun_neg_one]
  exact Sutured.Test.strictMono_heightFun.le_iff_le (b := -1)

/-! ### The velocities of the collars -/

/-- The differential of the passage from a model sphere to space. -/
def placeDeriv : Fin 3 → Space → (Space →L[ℝ] Space) :=
  ![fun _ => ContinuousLinearMap.id ℝ Space, fun _ => ContinuousLinearMap.id ℝ Space,
    fun u => (fderiv ℝ point ((1 / 2 : ℝ) • u)).comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Space)]

theorem hasFDerivAt_place (i : Fin 3) {u : Space} (hu : u ∈ model i) :
    HasFDerivAt (place i) (placeDeriv i u) u := by
  fin_cases i
  · exact hasFDerivAt_id u
  · exact hasFDerivAt_id u
  · exact ((contDiffAt_point (half_smul_mem hu).1).differentiableAt (by simp)).hasFDerivAt.comp u
      ((hasFDerivAt_id u).const_smul (1 / 2 : ℝ))

theorem mvfderiv_collar_turn (i : Fin 3) (z : Circle) (t : ℝ) :
    mvfderiv (𝓡∂ 3) val (collar i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z * Circle.exp s, t)) 0 (1 : ℝ)) =
      placeDeriv i (collarPoint (baseIndex i) (z, t)) (collarTurn (baseIndex i) z t) :=
  mvfderiv_val_velocity (by simp)
    ((((contMDiff_collar i).comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
      contMDiff_const)) 0).mdifferentiableAt (by simp))
    (by
      simp only [Function.comp_apply, Pi.mul_apply, val_collar]
      exact (hasFDerivAt_place i (collarPoint_mem_model i (z, t))).comp_hasDerivAt_of_eq (0 : ℝ)
        (Shell.hasDerivAt_collarPoint_turn (baseIndex i) z t) (by simp))

theorem mvfderiv_collar_rise (i : Fin 3) (z : Circle) (t : ℝ) :
    mvfderiv (𝓡∂ 3) val (collar i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)) =
      placeDeriv i (collarPoint (baseIndex i) (z, t)) (collarRise (baseIndex i) z t) :=
  mvfderiv_val_velocity (c := fun s : ℝ => collar i (z, s)) (s₀ := t) rfl
    ((((contMDiff_collar i).comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
      (by simp))
    (by
      simp only [val_collar]
      exact (hasFDerivAt_place i (collarPoint_mem_model i (z, t))).comp_hasDerivAt t
        (Shell.hasDerivAt_collarPoint_rise _ z t))

theorem det_collarFrame_pos (i : Fin 3) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (collar i (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (collar i (z, t)) ν) :
    0 < spaceDet ![mvfderiv (𝓡∂ 3) val (collar i (z, t)) ν,
      placeDeriv i (collarPoint (baseIndex i) (z, t)) (collarTurn (baseIndex i) z t),
      placeDeriv i (collarPoint (baseIndex i) (z, t)) (collarRise (baseIndex i) z t)] := by
  have hm := collarPoint_mem_model i (z, t)
  set u := collarPoint (baseIndex i) (z, t) with hu
  rcases eq_or_ne i 2 with rfl | hi
  · obtain ⟨hb, hn⟩ := half_smul_mem hm
    obtain ⟨w, hw⟩ := surjective_fderiv_point hb (mvfderiv (𝓡∂ 3) val (collar 2 (z, t)) ν)
    have hout := (isOutwardPointing_hole hb hn (val_collar 2 (z, t)) hw.symm).1 hν
    rw [← hw]
    have hpos : 0 < side (baseIndex 2) * ⟪u, w⟫ := by
      rw [real_inner_smul_left] at hout
      simp [side, baseIndex]
      linarith
    have hd := Shell.det_collar_pos _ z t hpos
    have he : spaceDet ![fderiv ℝ point ((1 / 2 : ℝ) • u) w,
        placeDeriv 2 u (collarTurn (baseIndex 2) z t),
        placeDeriv 2 u (collarRise (baseIndex 2) z t)] = (fderiv ℝ point ((1 / 2 : ℝ) • u)).det *
          spaceDet ![w, (1 / 2 : ℝ) • collarTurn (baseIndex 2) z t,
            (1 / 2 : ℝ) • collarRise (baseIndex 2) z t] := by
      rw [← spaceDet_comp]
      congr 1
      funext j
      fin_cases j <;> simp [placeDeriv, map_smul]
    rw [he]
    refine mul_pos (det_fderiv_point_pos hb) ?_
    have := spaceDet_combine w (collarTurn (baseIndex 2) z t) (collarRise (baseIndex 2) z t)
      (1 / 2) 0 0 (1 / 2)
    simp only [zero_smul, add_zero, zero_add] at this
    rw [this, spaceDet]
    exact mul_pos (by norm_num) hd
  · obtain ⟨hp, hl⟩ := level_place hi hm
    have hd : placeDeriv i u = ContinuousLinearMap.id ℝ Space := by
      fin_cases i <;> first | rfl | exact absurd rfl hi
    have hlev : level (collar i (z, t)).val = side (baseIndex i) := by
      rw [val_collar, ← hu, hp, hl]
    have hout := (isOutwardPointing_shell
      (by rw [hlev, sq, Shell.side_mul_side]) ν).1 hν
    rw [hlev, val_collar, ← hu, hp] at hout
    rw [hd, spaceDet]
    simp only [ContinuousLinearMap.id_apply]
    exact Shell.det_collar_pos _ z t hout

/-- An outward vector, the velocity along the collar and the velocity upwards make a positive
frame. -/
theorem positive_collar (i : Fin 3) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (collar i (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (collar i (z, t)) ν) :
    IsPositiveFrame orientation (collar i (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)] := by
  refine isPositiveFrame_of_det_pos _ ?_
  set u := collarPoint (baseIndex i) (z, t) with hu
  have e : (fun j => mvfderiv (𝓡∂ 3) val (collar i (z, t))
      (![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)] j)) =
      ![mvfderiv (𝓡∂ 3) val (collar i (z, t)) ν, placeDeriv i u (collarTurn (baseIndex i) z t),
        placeDeriv i u (collarRise (baseIndex i) z t)] := by
    funext j
    fin_cases j
    exacts [rfl, mvfderiv_collar_turn i z t, mvfderiv_collar_rise i z t]
  rw [e]
  exact det_collarFrame_pos i z t ν hν

/-- The holed shell with one suture along the equator of each of its three spheres. -/
def sutures : SuturedManifold orientation where
  numAnnuli := 3
  collar i := ⟨collar i, contMDiff_collar i⟩
  collar_isEmbedding := isEmbedding_collar
  collar_subset i := by
    rintro _ ⟨q, rfl⟩
    exact collar_mem_boundary i q
  collar_disjoint := fun i j hij => disjoint_left.2 fun p ⟨a, ha⟩ ⟨b, hb⟩ =>
    hij (place_injective (collarPoint_mem_model i a) (collarPoint_mem_model j b)
      (((val_collar i a).symm.trans (congrArg val (ha.trans hb.symm))).trans (val_collar j b))).1
  tori := ∅
  rPlus := caps 1
  rMinus := caps (-1)
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_caps _
  isClosed_rMinus := isClosed_caps _
  disjoint_rPlus_rMinus := by
    refine disjoint_left.2 fun p hp hm => ?_
    obtain ⟨i, u, ⟨hu, h⟩, he⟩ := mem_iUnion.1 hp
    have h' := (mem_caps_iff hu he).1 hm
    have := Shell.edge_pos
    simp only [mem_ofPred_eq] at h
    linarith
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, u, hu, he⟩ := (mem_boundary_iff_exists_model p).1 hp
      by_cases h : |axial u| < edge
      · obtain ⟨q, -, hq, hq'⟩ := exists_collarPoint_eq hu h.le
        exact Or.inr (mem_iUnion.2 ⟨i, q, hq' h, ext (by
          show (collar i q).val = _
          rw [val_collar, hq, he])⟩)
      · refine Or.inl (Or.inl ?_)
        rcases le_abs.1 (not_lt.1 h) with h' | h'
        exacts [Or.inl ((mem_caps_iff hu he).2 (by linarith)),
          Or.inr ((mem_caps_iff hu he).2 (by linarith))]
    · rintro (((h | h) | h) | h)
      exacts [caps_subset_boundary _ h, caps_subset_boundary _ h, h.elim, by
        obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 h
        exact collar_mem_boundary i q]
  mem_rPlus_iff := collar_mem_caps_one
  mem_rMinus_iff := collar_mem_caps_neg
  positive := positive_collar

theorem tori_sutures : sutures.tori = ∅ := rfl

theorem axial_mem_of_not_mem_annuli {p : HoledShell} (hp : p ∉ sutures.annuli) {i : Fin 3}
    {u : Space} (hu : u ∈ model i) (he : place i u = p.val) : edge < |axial u| := by
  by_contra h
  obtain ⟨q, hq, hqu, -⟩ := exists_collarPoint_eq hu (not_lt.1 h)
  exact hp (mem_iUnion.2 ⟨i, q, hq, ext (by
    show (collar i q).val = _
    rw [val_collar, hqu, he])⟩)

/-! ### The boundary behaviour of the fields -/

/-- On a model sphere the field is the meridian field at the rate `side · push`. -/
theorem spaceField_place (P : Twists) (i : Fin 3) {u : Space} (hu : u ∈ model i) :
    ∃ S : ℝ, 0 ≤ axial u * (side (baseIndex i) * S) ∧
      (|axial u| ≤ edge → S = 0) ∧ (edge < |axial u| → 0 < axial u * (side (baseIndex i) * S)) ∧
      spaceField P (place i u) = placeDeriv i u (meridian S u) := by
  have hnorm : ‖u‖ = radius (baseIndex i) := mem_sphere_zero_iff_norm.1 hu
  have hside := Shell.side_mul_side (baseIndex i)
  rcases eq_or_ne i 2 with rfl | hi
  · obtain ⟨hb, hn⟩ := half_smul_mem hu
    set y := (1 / 2 : ℝ) • u with hy
    have h1 : ‖u‖ = 1 := by simpa [radius, baseIndex] using hnorm
    have hpol : polar y = axial u := by
      rw [polar, hy, PiLp.smul_apply, smul_eq_mul, ← hy, hn, axial, Shell.dirCoord, h1]
      ring
    have hy2 : |y 2| < 5 / 2 := (PiLp.norm_apply_le y 2).trans_lt (by linarith)
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hl2 : 9 / 20 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl0 : 0 < Real.log 2 := by linarith
    refine ⟨2 * (-Real.log 2 * push (axial u)), ?_, fun h => ?_, fun h => ?_, ?_⟩
    · simp [side, baseIndex]
      nlinarith [Shell.mul_push_nonneg (axial u)]
    · rw [Shell.push_of_abs_le h]; ring
    · simp [side, baseIndex]
      nlinarith [mul_push_pos_of_edge_lt h]
    have hrad : radialSpeed P y = 1 / 2 * (-Real.log 2 * push (axial u)) := by
      rw [radialSpeed, blend_of_le (by linarith), logSpeed, hn, hlog,
        twistBump_of_le_abs (by rwa [abs_neg, abs_of_pos hl0]), hpol]
      ring
    have hturn : turnSpeed y = 1 / 2 := by
      rw [turnSpeed, blend_of_le (by linarith), hn]; ring
    show spaceField P (point y) = _
    rw [spaceField_central P hb hn.ge hy2]
    show _ = fderiv ℝ point y _
    congr 1
    rw [centralField, hturn, hrad, hpol, hn, hy]
    simp only [meridian, h1]
    show _ = (1 / 2 : ℝ) • ((1 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) +
      (2 * (-Real.log 2 * push (axial u)) / (2 * 1 ^ 2) - axial u) • u)
    module
  · obtain ⟨hp, hl⟩ := level_place hi hu
    have hx : u ≠ 0 := norm_pos_iff.1 (hnorm ▸ Shell.radius_pos _)
    refine ⟨side (baseIndex i) * push (axial u), ?_, fun h => ?_, fun h => ?_, ?_⟩
    · rw [← mul_assoc (side _), hside, one_mul]
      exact Shell.mul_push_nonneg _
    · rw [Shell.push_of_abs_le h, mul_zero]
    · rw [← mul_assoc (side _), hside, one_mul]
      exact mul_push_pos_of_edge_lt h
    have hd : placeDeriv i u = ContinuousLinearMap.id ℝ Space := by
      fin_cases i <;> first | rfl | exact absurd rfl hi
    rw [hp, hd, spaceField_of_far P fun h => by
      exfalso
      have := (sq_lt_one_iff_abs_lt_one _).2 h.2
      rw [hl, sq, hside] at this
      exact lt_irrefl _ this]
    show meridian _ u = meridian _ u
    rw [levelSpeed, hl, sq, hside, sub_self, zero_mul, add_zero]

theorem meridian_zero_collarPoint (i : Fin 2) (z : Circle) (t : ℝ) :
    meridian 0 (collarPoint i (z, t)) = Real.sqrt (1 + t ^ 2) • collarRise i z t := by
  have hr : 0 < Real.sqrt (1 + t ^ 2) := by positivity
  have hr2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  ext j
  rw [meridian_apply, Shell.norm_collarPoint, axial_collarPoint]
  fin_cases j <;> simp [collarPoint, collarRise, Sutured.Test.bandPoint] <;> field_simp <;>
    linear_combination (radius i) * hr2

theorem isOutwardPointing_place (P : Twists) {p : HoledShell} {i : Fin 3} {u : Space}
    (hu : u ∈ model i) (he : place i u = p.val) (c : ℝ) (hc : 0 < c * axial u)
    (hedge : edge < |axial u|) : IsOutwardPointing (𝓡∂ 3) p (c • field P p) := by
  obtain ⟨S, -, -, hpos, hfield⟩ := spaceField_place P i hu
  have hS := hpos hedge
  have himage : mvfderiv (𝓡∂ 3) val p (c • field P p) = placeDeriv i u (c • meridian S u) := by
    rw [map_smul, mvfderiv_field, ← he, hfield, map_smul]
  have hx : u ≠ 0 := norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 hu) ▸ Shell.radius_pos _)
  have hcS : 0 < c * (side (baseIndex i) * S) := by
    by_contra h
    have := mul_nonneg (le_of_lt (mul_pos hc hS)) (sq_nonneg (c * axial u))
    nlinarith [mul_pos hc hS, sq_nonneg (axial u)]
  rcases eq_or_ne i 2 with rfl | hi
  · obtain ⟨hb, hn⟩ := half_smul_mem hu
    refine (isOutwardPointing_hole hb hn he.symm
      (u := (1 / 2 : ℝ) • c • meridian S u) ?_).2 ?_
    · rw [himage]
      simp [placeDeriv, map_smul, smul_comm c]
    · simp [side, baseIndex] at hcS
      simp only [real_inner_smul_left, real_inner_smul_right, inner_meridian S hx]
      linarith
  · obtain ⟨hp, hl⟩ := level_place hi hu
    have hd : placeDeriv i u = ContinuousLinearMap.id ℝ Space := by
      fin_cases i <;> first | rfl | exact absurd rfl hi
    rw [hp] at he
    refine (isOutwardPointing_shell (by rw [← he, hl, sq, Shell.side_mul_side]) _).2 ?_
    rw [himage, hd, ← he, hl, ContinuousLinearMap.id_apply, real_inner_smul_right,
      inner_meridian S hx]
    linarith

/-- The fields have the boundary behaviour of the three sutures. -/
theorem isBoundaryVector_field (P : Twists) (p : HoledShell) :
    sutures.IsBoundaryVector p (field P p) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hP, hA⟩
    obtain ⟨i, u, ⟨hu, h⟩, he⟩ := mem_iUnion.1 (show p ∈ caps 1 from hP)
    rw [← one_smul ℝ (field P p)]
    exact isOutwardPointing_place P hu he 1
      (by simp only [mem_ofPred_eq] at h; linarith [Shell.edge_pos])
      (axial_mem_of_not_mem_annuli hA hu he)
  · rintro ⟨hP, hA⟩
    obtain ⟨i, u, ⟨hu, h⟩, he⟩ := mem_iUnion.1 (show p ∈ caps (-1) from hP)
    rw [← neg_one_smul ℝ (field P p)]
    exact isOutwardPointing_place P hu he (-1)
      (by simp only [mem_ofPred_eq] at h; linarith [Shell.edge_pos])
      (axial_mem_of_not_mem_annuli hA hu he)
  · rintro (i : Fin 3) z t ht rfl
    refine ⟨Real.sqrt (1 + t ^ 2), by positivity, ?_⟩
    show field P (collar i (z, t)) = Real.sqrt (1 + t ^ 2) •
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)
    apply (bijective_mvfderiv_val (collar i (z, t))).1
    rw [map_smul, mvfderiv_collar_rise, mvfderiv_field]
    obtain ⟨S, -, hzero, -, hfield⟩ := spaceField_place P i (collarPoint_mem_model i (z, t))
    rw [val_collar]
    have habs : |axial (collarPoint (baseIndex i) (z, t))| ≤ edge := by
      rw [axial_collarPoint, abs_le]
      constructor
      · show -(Real.sqrt 2)⁻¹ ≤ _
        rw [← Shell.heightFun_neg_one]
        exact Sutured.Test.strictMono_heightFun.monotone ht.1
      · show _ ≤ (Real.sqrt 2)⁻¹
        rw [← Sutured.Test.heightFun_one]
        exact Sutured.Test.strictMono_heightFun.monotone ht.2
    rw [hfield, hzero habs, meridian_zero_collarPoint, map_smul]

theorem height_of_mem_caps {σ : ℝ} (hσ : σ ^ 2 = 1) {p : HoledShell} (hp : p ∈ caps σ) :
    height p = σ := by
  obtain ⟨i, u, ⟨hu, h⟩, he⟩ := mem_iUnion.1 hp
  simp only [mem_ofPred_eq] at h
  rcases eq_or_ne i 2 with rfl | hi
  · obtain ⟨hb, hn⟩ := half_smul_mem hu
    set y := (1 / 2 : ℝ) • u with hy
    have h1 : ‖u‖ = 1 := by
      simpa [radius, baseIndex] using mem_sphere_zero_iff_norm.1 hu
    have hpol : polar y = axial u := by
      rw [polar, hy, PiLp.smul_apply, smul_eq_mul, ← hy, hn, axial, Shell.dirCoord, h1]
      ring
    have hy5 : |y 2| ≤ 5 := (PiLp.norm_apply_le y 2).trans (by linarith)
    rw [height, ← he]
    show spaceHeight (point y) = σ
    rw [spaceHeight_point hb hy5, blend_of_le (by linarith), centralHeight, defect, hn, hpol]
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · have h0 : expNegInvGlue (edge - axial u) = 0 :=
        expNegInvGlue.zero_of_nonpos (by linarith)
      rw [Shell.capWeight_of_edge_le (le_trans (by linarith) (le_abs_self _))]
      simp [Shell.bumpDiff, bumpSum, nearness, h0]
      norm_num
      linarith [Shell.edge_pos]
    · have h0 : expNegInvGlue (edge + axial u) = 0 :=
        expNegInvGlue.zero_of_nonpos (by linarith)
      rw [Shell.capWeight_of_edge_le (le_trans (by linarith) (neg_le_abs _))]
      simp [Shell.bumpDiff, bumpSum, nearness, h0]
      norm_num
      rw [neg_div, div_self (by have := bumpSum_pos (axial u); simp [bumpSum, h0] at this; linarith)]
  · obtain ⟨hp', hl⟩ := level_place hi hu
    rw [hp'] at he
    obtain ⟨-, -, -, -, -, -, ⟨-, hm, hpl, -⟩, -⟩ := Shell.isGradientLike_field 0 0
    set q := Shell.mk p.val (val_mem_shell p)
    have hb : q ∈ (𝓡∂ 3).boundary Shell := by
      refine (Shell.mem_boundary_iff q).2 (sq_eq_one_iff.1 ?_)
      show level p.val ^ 2 = 1
      rw [← he, hl, sq, Shell.side_mul_side]
    have hh : height p = Shell.height q := spaceHeight_of_far fun hd => by
      exfalso
      have := (sq_lt_one_iff_abs_lt_one _).2 hd.2
      rw [← he, hl, sq, Shell.side_mul_side] at this
      exact lt_irrefl _ this
    have hlat : Shell.latitude q = axial u := by rw [he]; rfl
    rw [hh]
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · exact hpl q ((Shell.mem_rPlus_sutures q).2 ⟨hb, by
        rw [hlat]; show edge ≤ _; linarith⟩)
    · exact hm q ((Shell.mem_rMinus_sutures q).2 ⟨hb, by
        rw [hlat]; show _ ≤ -edge; linarith⟩)

theorem lowerPole_upperPole_distinct :
    Function.Injective lowerPole ∧ Function.Injective upperPole ∧
      Disjoint (range lowerPole) (range upperPole) := by
  have ho : ∀ {σ : ℝ} (hσ : σ ^ 2 = 1), axial (outerPole σ hσ).val = σ := fun hσ =>
    Shell.axial_polePoint hσ
  refine ⟨fun i j h => ?_, fun i j h => ?_, disjoint_left.2 ?_⟩
  · have := congrArg (fun p : HoledShell => axial p.val) h
    fin_cases i <;> fin_cases j <;> simp [lowerPole, ho, axial_innerPole] at this ⊢ <;> norm_num at this
  · have := congrArg (fun p : HoledShell => axial p.val) h
    fin_cases i <;> fin_cases j <;> simp [upperPole, ho, axial_innerPole] at this ⊢
  · rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    have := congrArg (fun p : HoledShell => axial p.val) h
    fin_cases i <;> fin_cases j <;>
      simp [lowerPole, upperPole, ho, axial_innerPole] at this <;> norm_num at this

theorem field_eq_zero_iff_mem (P : Twists) (p : HoledShell) :
    field P p = 0 ↔ p ∈ range lowerPole ∪ range upperPole := by
  have hm : p ∈ range lowerPole ∪ range upperPole ↔
      ∃ (σ : ℝ) (hσ : σ ^ 2 = 1), p = outerPole σ hσ ∨ p = innerPole σ hσ := by
    simp only [lowerPole, upperPole, Matrix.range_cons, Matrix.range_empty, union_empty,
      mem_union, mem_singleton_iff]
    constructor
    · rintro ((h | h) | (h | h))
      exacts [⟨_, _, Or.inl h⟩, ⟨_, _, Or.inr h⟩, ⟨_, _, Or.inl h⟩, ⟨_, _, Or.inr h⟩]
    · rintro ⟨σ, hσ, h⟩
      rcases sq_eq_one_iff.1 hσ with rfl | rfl
      exacts [Or.inr h, Or.inl h]
  rw [hm, field_eq_zero_iff]
  constructor
  · rintro (⟨hl, hz⟩ | ⟨y, hy, hp, hn, hz⟩)
    · refine ⟨axial p.val, hz, Or.inl (ext ?_)⟩
      have hx := val_ne_zero p
      have hs := Shell.sum_dirCoord_sq hx
      have h0 : Shell.dirCoord 0 p.val = 0 := by
        nlinarith [sq_nonneg (Shell.dirCoord 1 p.val)]
      have h1 : Shell.dirCoord 1 p.val = 0 := by
        nlinarith [sq_nonneg (Shell.dirCoord 0 p.val)]
      have hne := norm_ne_zero_iff.2 hx
      have hr : ‖p.val‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg p.val)]
        congr 1
        rw [level] at hl
        linarith
      show p.val = Shell.polePoint _
      ext j
      fin_cases j
      · simpa [Shell.polePoint, Shell.dirCoord, hne] using h0
      · simpa [Shell.polePoint, Shell.dirCoord, hne] using h1
      · simp [Shell.polePoint, axial, Shell.dirCoord, ← hr]
        field_simp
    · refine ⟨polar y, hz, Or.inr (ext ?_)⟩
      have hsum : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) y
        simp [Fin.sum_univ_three, hn, sq_abs] at this
        linarith
      have h2 : y 2 = polar y := by rw [polar, hn, div_one]
      rw [← hp]
      show point y = point _
      congr 1
      rw [h2] at hsum
      ext j
      fin_cases j
      · simp; nlinarith [sq_nonneg (y 1)]
      · simp; nlinarith [sq_nonneg (y 0)]
      · simpa using h2
  · rintro ⟨σ, hσ, rfl | rfl⟩
    · exact Or.inl ⟨Shell.level_polePoint hσ, by
        show axial (Shell.polePoint σ) ^ 2 = 1
        rw [Shell.axial_polePoint hσ, hσ]⟩
    · refine Or.inr ⟨_, single_mem_box hσ, rfl, norm_single_sign hσ, ?_⟩
      rw [polar, norm_single_sign hσ]
      simpa using hσ

/-- The fields with the height are gradient-like for the three sutures. -/
theorem isGradientLike_field (P : Twists) :
    IsGradientLike sutures (field P) height lowerPole upperPole := by
  refine ⟨contMDiff_field P, contMDiff_height, lowerPole_upperPole_distinct,
    field_eq_zero_iff_mem P, isLowerSaddle_lowerPole P, isUpperSaddle_upperPole P,
    ⟨height_mem_Icc, fun p hp => height_of_mem_caps (by norm_num) hp,
      fun p hp => height_of_mem_caps (by norm_num) hp, ?_⟩, ?_, isBoundaryVector_field P⟩
  · intro (i : Fin 3) z
    rw [height_eq_zero_iff]
    show axial (collar i (z, 0)).val = 0
    rw [val_collar]
    have h0 : axial (collarPoint (baseIndex i) (z, 0)) = 0 := by simp [axial_collarPoint]
    rcases eq_or_ne i 2 with rfl | hi
    · show axial (point ((1 / 2 : ℝ) • _)) = 0
      rw [axial_point (half_smul_mem (collarPoint_mem_model 2 (z, 0))).1, PiLp.smul_apply,
        Shell.collarPoint_two]
      simp
    · rw [(level_place hi (collarPoint_mem_model i (z, 0))).1, h0]
  · intro p hp h0
    refine mfderiv_height_pos P p (fun he => hp ?_) h0
    have key : ∀ {i : Fin 3} {u : Space}, u ∈ model i → place i u = p.val →
        |axial u| = edge → p ∈ {q | ∃ i z, q = sutures.collar i (z, -1) ∨
          q = sutures.collar i (z, 1)} := by
      intro i u hu heq habs
      obtain ⟨⟨z, t⟩, -, hq, -⟩ := exists_collarPoint_eq hu habs.le
      have hp' : p = collar i (z, t) := ext (by
        rw [val_collar, hq, heq])
      have h1 : axial (collarPoint (baseIndex i) (z, t)) ^ 2 = edge ^ 2 := by
        rw [hq, ← sq_abs, habs]
      rw [axial_collarPoint, Shell.edge_sq, div_pow, Real.sq_sqrt (by positivity),
        div_eq_iff (by positivity)] at h1
      rcases sq_eq_one_iff.1 (show t ^ 2 = 1 by linarith) with rfl | rfl
      exacts [⟨i, z, Or.inr hp'⟩, ⟨i, z, Or.inl hp'⟩]
    rcases he with ⟨hl, hz⟩ | ⟨y, hy, hyp, hn, hz⟩
    · obtain ⟨i, hi⟩ := (Shell.mem_boundary_iff_exists_radius (Shell.mk _ (val_mem_shell p))).1
        ((Shell.mem_boundary_iff _).2 (sq_eq_one_iff.1 hl))
      refine key (i := i.castSucc) (u := p.val) ?_ (by fin_cases i <;> rfl) hz
      rw [model, mem_sphere_zero_iff_norm]
      fin_cases i <;> simpa [baseIndex] using hi
    · refine key (i := 2) (u := (2 : ℝ) • y) ?_ (by rw [← hyp]; simp [place, smul_smul]) ?_
      · rw [model, mem_sphere_zero_iff_norm, norm_smul, hn]
        simp [radius, baseIndex]
      · rw [← hz, axial, Shell.dirCoord, polar, norm_smul, PiLp.smul_apply, hn]
        simp [abs_mul]
        ring

end Sutured.HoledShell
