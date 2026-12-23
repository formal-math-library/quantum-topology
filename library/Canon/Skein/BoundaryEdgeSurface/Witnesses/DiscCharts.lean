/-
Orientation-preserving charts of the closed disc at its boundary circle, and the direction in
which they run along the circle.
-/
import Canon.Lemmas.Skein.BoundaryDirection
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.HalfPlaneMoebius
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Skein.Stated

/-!
# Charts of the closed disc at its boundary

The Möbius map of `Canon.Lemmas.Skein.HalfPlaneMoebius` sends the closed half-plane into the
closed unit disc, the boundary line to the boundary circle, and preserves the standard
orientations: it is an orientation-preserving chart of the disc at its boundary
(`Skein.IsOrientedHalfDisc`), and so is its composite with every orientation-preserving chart of
the half-plane at its boundary.

The boundary of the half-plane `{x₀ ≥ 0}` is oriented in the direction of decreasing `x₁`
(outward normal first), and the boundary circle of the disc counterclockwise.  Every
orientation-preserving chart `ψ` of the disc at its boundary respects this: the point
`ψ (0, u)` runs clockwise along the circle as `u` grows.

## Main definitions and statements

* `Skein.MarkedDisc.moebius`: the Möbius map from the closed half-plane into the closed disc.
* `Skein.MarkedDisc.isOrientedHalfDisc_moebius_comp`: its composites with the charts of the
  half-plane are orientation-preserving charts of the disc at its boundary.
* `Skein.MarkedDisc.exists_hasDerivAt_cross_neg`: the velocity `w` of the point `ψ (0, u)` of the
  circle, for an orientation-preserving chart `ψ`, satisfies `z₀ w₁ - z₁ w₀ < 0` at the point
  `z`: the point runs clockwise.
* `Skein.MarkedDisc.bdPt`, `Skein.MarkedDisc.edge`, `Skein.MarkedDisc.discEdge`: the point of the
  boundary circle with a given parameter, running counterclockwise, the arcs of the circle and a
  sequence of pairwise disjoint arcs.
* `Skein.MarkedDisc.edgeParam`: the affine parametrisation of an arc by the unit interval;
  `Skein.MarkedDisc.exists_isOrientedHalfDisc_edgeParam`: the counterclockwise one is the
  restriction of an orientation-preserving chart, and
  `Skein.MarkedDisc.not_exists_isOrientedHalfDisc_edgeParam`: the clockwise one is not.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace MarkedDisc

open Manifold Surface HalfPlaneBand HalfPlaneMoebius HalfPlaneBoundary

/-- The Möbius map from the closed half-plane into the closed disc. -/
def moebius (x : EuclideanHalfSpace 2) : ClosedBall 2 :=
  ClosedBall.mk (moebiusPlane x.val) (norm_moebiusPlane_le x.2)

/-- The point of the plane under the image of a point of the half-plane. -/
theorem moebius_val (x : EuclideanHalfSpace 2) : (moebius x).val = moebiusPlane x.val := rfl

/-- The Möbius map is smooth. -/
theorem contMDiff_moebius : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ moebius :=
  ClosedBall.contMDiff_mk contMDiff_moebiusPlane_val fun x => norm_moebiusPlane_le x.2

/-- The Möbius map is injective. -/
theorem injective_moebius : Function.Injective moebius := fun _ _ h =>
  injective_moebiusPlane_val (congrArg ClosedBall.val h)

/-- The Möbius map preserves the orientations of the half-plane and of the disc. -/
theorem preserves_moebius :
    HalfPlaneBand.halfPlaneOrientation.Preserves (ClosedBall.orientation 2) moebius := fun x =>
  Manifold.Orientation.PreservesAt.of_comp_left (g := ClosedBall.val)
    (ClosedBall.preserves_val (moebius x)) (preserves_moebiusPlane_val x)
    ((ClosedBall.contMDiff_val (moebius x)).mdifferentiableAt (by simp))
    ((contMDiff_moebius x).mdifferentiableAt (by simp))

/-- The Möbius map sends exactly the boundary line of the half-plane to the boundary circle. -/
theorem moebius_mem_boundary_iff (x : EuclideanHalfSpace 2) :
    moebius x ∈ (𝓡∂ 2).boundary (ClosedBall 2) ↔ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [ClosedBall.boundary_eq]
  change ‖moebiusPlane x.val‖ = 1 ↔ _
  rw [norm_moebiusPlane_eq_one_iff x.2]
  exact (Surface.HalfSpace.mem_boundary_iff x).symm

/-- The Möbius map is an orientation-preserving chart of the disc at its boundary. -/
theorem isOrientedHalfDisc_moebius : IsOrientedHalfDisc (ClosedBall.orientation 2) moebius :=
  ⟨contMDiff_moebius, preserves_moebius, injective_moebius.injOn, fun x =>
    (moebius_mem_boundary_iff x).trans (Surface.HalfSpace.mem_boundary_iff x)⟩

/-- The composite of the Möbius map with an orientation-preserving chart of the half-plane at
its boundary is an orientation-preserving chart of the disc at its boundary. -/
theorem isOrientedHalfDisc_moebius_comp {φ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hφ : IsOrientedHalfDisc halfPlaneOrientation φ) :
    IsOrientedHalfDisc (ClosedBall.orientation 2) (moebius ∘ φ) := by
  obtain ⟨hsm, hpres, hinj, hbd⟩ := hφ
  refine ⟨contMDiff_moebius.comp hsm, ?_, injective_moebius.injOn.comp hinj (mapsTo_univ _ _),
    fun x => ?_⟩
  · exact Manifold.Orientation.Preserves.comp preserves_moebius hpres
      (contMDiff_moebius.mdifferentiable (by simp)) (hsm.mdifferentiable (by simp))
  · rw [← hbd x]
    exact moebius_mem_boundary_iff (φ x)

/-! ### The direction of the boundary circle -/

/-- A map of the half-plane into the plane that preserves the standard orientations at a point
has a differential of positive determinant there. -/
theorem det_pos_of_preservesAt {f : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanHalfSpace 2}
    (h : halfPlaneOrientation.PreservesAt (Manifold.Orientation.euclidean 2) f x)
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hD : mfderiv (𝓡∂ 2) (𝓡 2) f x = D) :
    0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  by_contra hneg
  rcases (not_lt.mp hneg).lt_or_eq with hlt | hzero
  · exact h.not_neg (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl hD hlt)
  · obtain ⟨A, hA, -⟩ := h
    let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
    have hA' : (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ext fun v => (hA v).trans (congrArg
        (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) hD)
    have hu := LinearEquiv.isUnit_det' A'
    rw [hA', hzero] at hu
    exact not_isUnit_zero hu

/-- Read through the model of the half-plane, a map `f` from the half-plane to the plane is
`f ∘ (𝓡∂ 2).symm` in the charts at any point. -/
theorem writtenInExtChartAt_eq (f : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanHalfSpace 2) :
    writtenInExtChartAt (𝓡∂ 2) (𝓡 2) x f = f ∘ (𝓡∂ 2).symm := by
  funext y
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_trans, Function.comp_apply,
    ModelWithCorners.toPartialEquiv_coe_symm, modelWithCornersSelf_partialEquiv,
    PartialEquiv.refl_coe, id_eq]

/-- The velocity of the point `ψ (0, u)` of the boundary circle, for an orientation-preserving
chart `ψ` of the closed disc at its boundary.  The point runs clockwise as `u` grows: at the
point `z` of the circle its velocity `w` satisfies `z₀ w₁ - z₁ w₀ < 0`.  So it runs
counterclockwise, in the direction of the boundary of the disc, as `u` decreases, in the
direction of the boundary of the half-plane. -/
theorem exists_hasDerivAt_cross_neg {ψ : EuclideanHalfSpace 2 → ClosedBall 2}
    (hψ : IsOrientedHalfDisc (ClosedBall.orientation 2) ψ) (u : ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin 2), HasDerivAt (fun s : ℝ => (ψ (bpt s)).val) w u ∧
      (ψ (bpt u)).val 0 * w 1 - (ψ (bpt u)).val 1 * w 0 < 0 := by
  obtain ⟨hsm, hpres, -, hbd⟩ := hψ
  set f : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2) := fun x => (ψ x).val with hf
  have hfsm : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ f := ClosedBall.contMDiff_val.comp hsm
  have hmd : MDifferentiableAt (𝓡∂ 2) (𝓡 2) f (bpt u) :=
    (hfsm (bpt u)).mdifferentiableAt (by simp)
  have hfpres : halfPlaneOrientation.PreservesAt (Manifold.Orientation.euclidean 2) f (bpt u) :=
    Manifold.Orientation.PreservesAt.comp (ClosedBall.preserves_val (ψ (bpt u))) (hpres (bpt u))
      ((ClosedBall.contMDiff_val (ψ (bpt u))).mdifferentiableAt (by simp))
      ((hsm (bpt u)).mdifferentiableAt (by simp))
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := f ∘ (𝓡∂ 2).symm with hF
  set a : EuclideanSpace ℝ (Fin 2) := (𝓡∂ 2) (bpt u) with ha
  set D := fderivWithin ℝ F (range (𝓡∂ 2)) a with hDdef
  have hD : HasFDerivWithinAt F D (range (𝓡∂ 2)) a := by
    have h := ((mdifferentiableAt_iff f (bpt u)).1 hmd).2
    rw [writtenInExtChartAt_eq, extChartAt_self_apply ℝ] at h
    exact h.hasFDerivWithinAt
  have hmf : mfderiv (𝓡∂ 2) (𝓡 2) f (bpt u) = D := by
    rw [hmd.mfderiv, writtenInExtChartAt_eq, extChartAt_self_apply ℝ]
  have hdet : 0 < LinearMap.det
      (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    det_pos_of_preservesAt hfpres hmf
  -- the square of the norm of `F` is at most `1`, and is `1` at the boundary point
  have hsq : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hle : ∀ z, F z 0 ^ 2 + F z 1 ^ 2 ≤ 1 := fun z => by
    rw [← hsq]
    have h1 : ‖F z‖ ≤ 1 := ClosedBall.norm_val_le (ψ ((𝓡∂ 2).symm z))
    have h0 : 0 ≤ ‖F z‖ := norm_nonneg _
    nlinarith
  have hFa : F a = (ψ (bpt u)).val := by
    change (ψ ((𝓡∂ 2).symm ((𝓡∂ 2) (bpt u)))).val = _
    rw [(𝓡∂ 2).left_inv]
  have hFa1 : F a 0 ^ 2 + F a 1 ^ 2 = 1 := by
    rw [← hsq, hFa]
    have h2 : ψ (bpt u) ∈ (𝓡∂ 2).boundary (ClosedBall 2) := (hbd (bpt u)).2 (bpt_val_zero u)
    rw [ClosedBall.boundary_eq] at h2
    have h3 : ‖(ψ (bpt u)).val‖ = 1 := h2
    rw [h3]
    norm_num
  have hmax : IsLocalMaxOn (fun z => F z 0 ^ 2 + F z 1 ^ 2) (range (𝓡∂ 2)) a :=
    Filter.Eventually.of_forall fun z => by
      change F z 0 ^ 2 + F z 1 ^ 2 ≤ F a 0 ^ 2 + F a 1 ^ 2
      rw [hFa1]
      exact hle z
  have hD0 : HasFDerivWithinAt (fun z => F z 0)
      ((EuclideanSpace.proj (0 : Fin 2)).comp D) (range (𝓡∂ 2)) a :=
    ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := F a)).comp_hasFDerivWithinAt a hD
  have hD1 : HasFDerivWithinAt (fun z => F z 1)
      ((EuclideanSpace.proj (1 : Fin 2)).comp D) (range (𝓡∂ 2)) a :=
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := F a)).comp_hasFDerivWithinAt a hD
  have hDN := (hD0.pow 2).add (hD1.pow 2)
  have ha0 : a 0 = 0 := bpt_val_zero u
  have hcone : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 →
      y ∈ posTangentConeAt (range (𝓡∂ 2)) a := by
    intro y hy
    refine mem_posTangentConeAt_of_segment_subset ?_
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    refine mem_range_model ?_
    have : (a + θ • (a + y - a)) 0 = a 0 + θ * y 0 := by simp
    rw [this, ha0]
    have := mul_nonneg hθ.1 hy
    linarith
  have h0 := hmax.hasFDerivWithinAt_nonpos hDN (hcone (EuclideanSpace.single 0 1) (by simp))
  have h1 := hmax.hasFDerivWithinAt_nonpos hDN (hcone (EuclideanSpace.single 1 1) (by simp))
  have h1' := hmax.hasFDerivWithinAt_nonpos hDN (hcone (-EuclideanSpace.single 1 1) (by simp))
  -- the velocity of the curve
  have hc : HasDerivAt (fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 1 1) u := by
    have h1 : (fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2))) =
        fun t => t • EuclideanSpace.single 1 (1 : ℝ) := funext model_bpt
    rw [h1]
    simpa using (hasDerivAt_id u).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hcomp := hasDerivWithinAt_univ.1
    (hD.comp_hasDerivWithinAt u hc.hasDerivWithinAt (s := univ) fun t _ => mem_range_self _)
  have hFc : (F ∘ fun t : ℝ => ((𝓡∂ 2) (bpt t))) = fun t => (ψ (bpt t)).val := by
    funext t
    change (ψ ((𝓡∂ 2).symm ((𝓡∂ 2) (bpt t)))).val = _
    rw [(𝓡∂ 2).left_inv]
  rw [hFc] at hcomp
  refine ⟨D (EuclideanSpace.single 1 1), hcomp, ?_⟩
  rw [det_eq] at hdet
  rw [← hFa]
  have e0 : 2 * F a 0 * D (EuclideanSpace.single 0 1) 0 +
      2 * F a 1 * D (EuclideanSpace.single 0 1) 1 ≤ 0 := by
    simpa using h0
  have e1 : 2 * F a 0 * D (EuclideanSpace.single 1 1) 0 +
      2 * F a 1 * D (EuclideanSpace.single 1 1) 1 ≤ 0 := by
    simpa using h1
  have e1' : -(2 * F a 0 * D (EuclideanSpace.single 1 1) 0) ≤
      2 * F a 1 * D (EuclideanSpace.single 1 1) 1 := by
    simpa using h1'
  set z0 := F a 0
  set z1 := F a 1
  set n0 := D (EuclideanSpace.single 0 1) 0
  set n1 := D (EuclideanSpace.single 0 1) 1
  set w0 := D (EuclideanSpace.single 1 1) 0
  set w1 := D (EuclideanSpace.single 1 1) 1
  have hzw : z0 * w0 + z1 * w1 = 0 := by linarith
  have hid : (n0 * w1 - w0 * n1) * (z0 ^ 2 + z1 ^ 2) =
      (z0 * w1 - z1 * w0) * (z0 * n0 + z1 * n1) +
        (z0 * w0 + z1 * w1) * (z1 * n0 - z0 * n1) := by
    ring
  rw [hFa1, hzw, zero_mul, add_zero, mul_one] at hid
  by_contra hcon
  have hl : 0 ≤ z0 * w1 - z1 * w0 := not_lt.mp hcon
  have hzn : z0 * n0 + z1 * n1 ≤ 0 := by linarith
  have hprod := mul_nonpos_of_nonneg_of_nonpos hl hzn
  linarith

/-- The velocity of the point `ψ (0, -t)` of the boundary circle, for an orientation-preserving
chart `ψ` of the closed disc at its boundary.  The point runs counterclockwise as `t` grows: at
the point `z` of the circle its velocity `w` satisfies `0 < z₀ w₁ - z₁ w₀`. -/
theorem exists_hasDerivAt_cross_pos {ψ : EuclideanHalfSpace 2 → ClosedBall 2}
    (hψ : IsOrientedHalfDisc (ClosedBall.orientation 2) ψ) (t : ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin 2), HasDerivAt (fun s : ℝ => (ψ (bpt (-s))).val) w t ∧
      0 < (ψ (bpt (-t))).val 0 * w 1 - (ψ (bpt (-t))).val 1 * w 0 := by
  obtain ⟨w, hw, hwc⟩ := exists_hasDerivAt_cross_neg hψ (-t)
  refine ⟨-w, ?_, ?_⟩
  · have h0 := HasDerivAt.scomp t hw (hasDerivAt_neg t)
    rw [neg_one_smul] at h0
    exact h0
  · have h1 : (-w) 1 = -(w 1) := rfl
    have h2 : (-w) 0 = -(w 0) := rfl
    rw [h1, h2]
    linarith

/-! ### Arcs of the boundary circle -/

/-- The point of the boundary circle of the disc with the parameter `u`: the image of the point
`(0, -u)` of the boundary line of the half-plane under the Möbius map.  It runs
counterclockwise along the circle, in the direction of the boundary of the disc, as `u`
grows. -/
def bdPt (u : ℝ) : ClosedBall 2 :=
  moebius (bpt (-u))

/-- The parametrisation `bdPt` of the boundary circle is injective. -/
theorem injective_bdPt : Function.Injective bdPt := fun u u' h => by
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) (injective_moebius h)
  simp only [bpt_val_one] at h1
  exact neg_injective h1

/-- The parametrisation `bdPt` of the boundary circle is continuous. -/
theorem continuous_bdPt : Continuous bdPt :=
  contMDiff_moebius.continuous.comp (continuous_bpt.comp continuous_neg)

/-- The points `bdPt u` lie on the boundary circle of the disc. -/
theorem bdPt_mem_boundary (u : ℝ) : bdPt u ∈ (𝓡∂ 2).boundary (ClosedBall 2) :=
  (isOrientedHalfDisc_moebius.2.2.2 _).2 (bpt_val_zero _)

/-- The point `bdPt u` runs counterclockwise along the boundary circle as `u` grows: at the
point `z` its velocity `w` satisfies `0 < z₀ w₁ - z₁ w₀`. -/
theorem exists_hasDerivAt_bdPt (u : ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin 2), HasDerivAt (fun s : ℝ => (bdPt s).val) w u ∧
      0 < (bdPt u).val 0 * w 1 - (bdPt u).val 1 * w 0 :=
  exists_hasDerivAt_cross_pos isOrientedHalfDisc_moebius u

/-- The arc of the boundary circle with the parameters between `u₀` and `u₁`. -/
def edge (u₀ u₁ : ℝ) : Set (ClosedBall 2) :=
  bdPt '' Icc u₀ u₁

/-- The arcs of the boundary circle lie in the boundary of the disc. -/
theorem edge_subset_boundary (u₀ u₁ : ℝ) : edge u₀ u₁ ⊆ (𝓡∂ 2).boundary (ClosedBall 2) := by
  rintro _ ⟨u, -, rfl⟩
  exact bdPt_mem_boundary u

/-- Two arcs of the boundary circle whose intervals of parameters are disjoint are disjoint. -/
theorem disjoint_edge {u₀ u₁ u₂ u₃ : ℝ} (h : u₁ < u₂) : Disjoint (edge u₀ u₁) (edge u₂ u₃) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', e⟩
  have := injective_bdPt e
  linarith [hu.2, hu'.1]

/-- The arcs of the boundary circle are closed. -/
theorem isClosed_edge (u₀ u₁ : ℝ) : IsClosed (edge u₀ u₁) :=
  (isCompact_Icc.image continuous_bdPt).isClosed

/-- The parametrisation of the arc `edge u₀ u₁` by the closed unit interval, affine in the
parameter: it runs from `bdPt u₀` to `bdPt u₁`. -/
def edgeParam (u₀ u₁ : ℝ) (t : unitInterval) : ClosedBall 2 :=
  bdPt (u₀ + t * (u₁ - u₀))

/-- The parametrisation `edgeParam u₀ u₁` is onto the arc `edge u₀ u₁`. -/
theorem range_edgeParam {u₀ u₁ : ℝ} (h : u₀ < u₁) : range (edgeParam u₀ u₁) = edge u₀ u₁ := by
  have hne : u₁ - u₀ ≠ 0 := sub_ne_zero.2 h.ne'
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    have h0 := t.2.1
    have h1 := t.2.2
    exact ⟨_, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨(u - u₀) / (u₁ - u₀), div_nonneg (by linarith [hu.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hu.2])⟩, ?_⟩
    change bdPt (u₀ + (u - u₀) / (u₁ - u₀) * (u₁ - u₀)) = bdPt u
    rw [div_mul_cancel₀ _ hne, add_sub_cancel]

/-- For `u₀ < u₁` the parametrisation `edgeParam u₀ u₁`, which runs counterclockwise, is the
restriction `t ↦ ψ (0, -t)` of an orientation-preserving chart `ψ` of the disc at its
boundary. -/
theorem exists_isOrientedHalfDisc_edgeParam {u₀ u₁ : ℝ} (h : u₀ < u₁) :
    ∃ ψ : EuclideanHalfSpace 2 → ClosedBall 2, IsOrientedHalfDisc (ClosedBall.orientation 2) ψ ∧
      ∀ t : unitInterval, edgeParam u₀ u₁ t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩ := by
  refine ⟨moebius ∘ stretch (u₁ - u₀) (-u₀),
    isOrientedHalfDisc_moebius_comp (isOrientedHalfDisc_stretch (sub_pos.2 h) _), fun t => ?_⟩
  change bdPt (u₀ + t * (u₁ - u₀)) = moebius (stretch (u₁ - u₀) (-u₀) (bpt (-(t : ℝ))))
  rw [stretch_bpt, bdPt]
  congr 2
  ring

/-- For `u₀ < u₁` the parametrisation `edgeParam u₁ u₀`, which runs clockwise from `bdPt u₁` to
`bdPt u₀`, is not the restriction `t ↦ ψ (0, -t)` of an orientation-preserving chart `ψ` of the
disc at its boundary. -/
theorem not_exists_isOrientedHalfDisc_edgeParam {u₀ u₁ : ℝ} (h : u₀ < u₁) :
    ¬ ∃ ψ : EuclideanHalfSpace 2 → ClosedBall 2, IsOrientedHalfDisc (ClosedBall.orientation 2) ψ ∧
      ∀ t : unitInterval, edgeParam u₁ u₀ t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩ := by
  rintro ⟨ψ, hψ, hp⟩
  refine BoundaryDirection.not_forall_eq_bpt_add hψ
    (isOrientedHalfDisc_moebius_comp (isOrientedHalfDisc_stretch (sub_pos.2 h) (-u₁))) 0
    fun t ht => ?_
  have h1 := hp ⟨t, ht⟩
  change bdPt (u₁ + t * (u₀ - u₁)) = ψ (bpt (-t)) at h1
  rw [← h1]
  change bdPt (u₁ + t * (u₀ - u₁)) = moebius (stretch (u₁ - u₀) (-u₁) (bpt (t + 0)))
  rw [stretch_bpt, bdPt]
  congr 2
  ring

/-- The `k`-th of a sequence of pairwise disjoint arcs of the boundary circle: the arc with the
parameters between `2 k` and `2 k + 1`. -/
def discEdge (k : ℕ) : Set (ClosedBall 2) :=
  edge (2 * k) (2 * k + 1)

/-- The arcs `discEdge k` are pairwise disjoint. -/
theorem disjoint_discEdge {k l : ℕ} (h : k ≠ l) : Disjoint (discEdge k) (discEdge l) := by
  rcases lt_or_gt_of_ne h with h | h
  · have h1 : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
    exact disjoint_edge (by linarith)
  · have h1 : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
    exact (disjoint_edge (by linarith)).symm

/-- The arcs `discEdge k` are different for different `k`. -/
theorem injective_discEdge : Function.Injective discEdge := by
  intro k l h
  by_contra hkl
  have hd := disjoint_discEdge hkl
  rw [h, disjoint_self] at hd
  have hm : bdPt (2 * l) ∈ discEdge l := ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩
  rw [hd] at hm
  exact hm

end MarkedDisc

end Skein
