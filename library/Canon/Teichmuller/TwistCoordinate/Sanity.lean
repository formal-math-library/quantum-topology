/-
Tests for pants systems, twist coordinates and the pulled back Weil–Petersson form.
-/
import Canon.Teichmuller.TwistCoordinate
import Canon.Lemmas.Teichmuller.Penner.FigureEightRays
import Canon.Lemmas.Teichmuller.Penner.MirrorMetric
import Canon.Lemmas.FurtherTheory.HalfSeam.PlaneCircle
import Canon.Lemmas.FurtherTheory.TwistPants
import Canon.Teichmuller.Decorated.Sanity
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.PuncturedTorusMeridian
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TwicePuncturedTorusTriangulation
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected
import Canon.Lemmas.Teichmuller.PantsCount
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.FurtherNotions.WeilPetersson.LengthTwist
import Canon.Lemmas.FurtherTheory.TorusTwist
import Canon.Lemmas.FurtherTheory.TwistExample
import Canon.Lemmas.DAHA.GenusTwo.StandardCurves
import Canon.Lemmas.Skein.TwicePuncturedPlane
import Canon.Lemmas.Teichmuller.HorocycleScaling
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Closed
import Canon.Lemmas.FurtherNotions.ClosedTwist.Oriented
import Canon.Lemmas.Teichmuller.PantsSystemExists
import Canon.Lemmas.FurtherTheory.PtolemyRepresentation.PuncturedTorus
import Canon.Lemmas.Teichmuller.SphereVertex
import Canon.Lemmas.Teichmuller.StandardFace
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for Fenchel–Nielsen coordinates

Examples: no curve at all cuts the sphere with three punctures into pairs of pants, and the circle
`|z| = 2` does so to the plane without `0, 1, 3`; there the real axis is a system of seam curves,
and circles through `2` are halves of it.  On the level two sphere two auxiliary curves
through the geodesic of the matrix `(-3, -2; -4, -3)` have the twists `log (3 + 2√2)` and `0`,
half a length apart; as it crosses itself these are no twist coordinates.  The meridian of the
once-punctured torus is a pants decomposition: an auxiliary curve gives it a twist coordinate in
the orientation of the triangulation, which changes its sign with the exchange of the halves, is
kept by the reversal of the curve, and moves by half turns for other auxiliary curves.  At equal
lambda lengths it is a half turn back, `-π`; length and twist take every pair of values at one
point, and the Dehn twist along the meridian adds `2π`.  Every pants decomposition of a closed
surface of genus at least two, or of a triangulated surface, has twist coordinates; on the latter
their form is `-2` times the one that comes from the Petersson product of quadratic differentials.
Two circles on the twice-punctured torus have different twists, and in the system of all closed
geodesics of the sphere the auxiliary curve has none.  Failures: a constant curve, a curve taken
twice, no curve on the sphere with four punctures, all circles of latitude on the sphere with two,
seam curves with a gap, along the curve or too few, a loop round the curve itself or twice round an
end, one loop as both halves, exchanged halves, a jump, a point curve, a perpendicular with a double
point or coming back to its side is no seam, the mirrored projection reverses the order of the
faces, a twist shifted by a half turn is not that of the same loops.  A pants decomposition of a
surface of genus `g` with `n` punctures has `3 g - 3 + n` curves.
-/

noncomputable section

namespace Teichmuller.TwistCoordinateSanity

open UpperHalfPlane Topology Filter
open scoped MatrixGroups
open Hyperbolic.Pleated Surface.IdealTriangulation Surface.PointPush FareySet.Modular
  FiniteAreaSanity DecoratedSanity
open Surface hiding axisPoint
open Teichmuller.FurtherTheory (auxiliaryTwists_eq diagonal_of_intertwine entries_of_smul_eq_mul
  foot_of_intertwine)

/-! ### Radial points -/

/-- The coordinates of a radial point. -/
theorem radialPoint_re_im (R : {R : ℝ // 0 < R}) (s : ℝ) :
    (radialPoint R s).re = R * Real.tanh s ∧ (radialPoint R s).im = R / Real.cosh s :=
  ⟨by rw [Real.tanh_eq_sinh_div_cosh]; rfl, rfl⟩

/-- On the axis at height `R`; positive parameters lie on the right. -/
theorem radialPoint_right (R : {R : ℝ // 0 < R}) :
    (radialPoint R 0).re = 0 ∧ (radialPoint R 0).im = R ∧
      ∀ s, 0 < s → 0 < (radialPoint R s).re := by
  refine ⟨by rw [(radialPoint_re_im R 0).1]; simp, by rw [(radialPoint_re_im R 0).2]; simp,
    fun s hs => ?_⟩
  rw [(radialPoint_re_im R s).1, Real.tanh_eq_sinh_div_cosh]
  exact mul_pos R.2 (div_pos (Real.sinh_pos_iff.2 hs) (Real.cosh_pos s))

/-- The radial points move at unit speed. -/
theorem isometry_radialPoint (R : {R : ℝ // 0 < R}) : Isometry (radialPoint R) := by
  refine Isometry.of_dist_eq fun s t => ?_
  have h := cosh_dist_mul (radialPoint R s) (radialPoint R t)
  simp only [radialPoint_re_im, Real.tanh_eq_sinh_div_cosh] at h
  have hR := R.2
  have := Real.cosh_pos s
  have := Real.cosh_pos t
  field_simp at h
  have e : Real.cosh (dist (radialPoint R s) (radialPoint R t)) = Real.cosh (s - t) := by
    rw [Real.cosh_sub]
    have key : 2 * Real.cosh (dist (radialPoint R s) (radialPoint R t)) =
        2 * (Real.cosh s * Real.cosh t - Real.sinh s * Real.sinh t) := by
      refine mul_right_cancel₀ (mul_ne_zero (Real.cosh_pos s).ne' (Real.cosh_pos t).ne') ?_
      linear_combination h - (Real.cosh t) ^ 2 * Real.cosh_sq' s - (Real.cosh s) ^ 2 *
          Real.cosh_sq' t
    linarith
  rw [← abs_of_nonneg (dist_nonneg (x := radialPoint R s) (y := radialPoint R t)), Real.dist_eq]
  exact le_antisymm (Real.cosh_le_cosh.1 e.le) (Real.cosh_le_cosh.1 e.ge)

/-! ### Pants systems -/

/-- **An example**: the sphere with three punctures needs no curve. -/
theorem isPantsSystem_empty :
    IsPantsSystem (fun i : Empty => (i.elim : C(Circle, twicePuncturedPlane))) := by
  refine ⟨fun i => i.elim, fun i => i.elim, fun y _ => ?_,
    ⟨_, _, isPuncturedSurface_incl.isOfType⟩, inferInstance⟩
  rw [show (⋃ i : Empty, Set.range (i.elim : C(Circle, twicePuncturedPlane)))ᶜ = Set.univ by simp,
    connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  exact (isPuncturedSurface_incl.isOfType).of_homeomorph (Homeomorph.Set.univ _).symm

/-- A constant curve is no system. -/
theorem not_isPantsSystem_const (w : twicePuncturedPlane) :
    ¬ IsPantsSystem (fun _ : Unit => ContinuousMap.const Circle w) := by
  rintro ⟨h, -⟩
  have h1 : (-1 : Circle) = 1 := (h ()).injective rfl
  have := congrArg (fun z : Circle => (z : ℂ)) h1
  norm_num at this

/-- A curve taken twice is no system. -/
theorem not_isPantsSystem_twice {S : Type*} [TopologicalSpace S] (c : C(Circle, S)) :
    ¬ IsPantsSystem (fun _ : Bool => c) := fun h =>
  Set.disjoint_left.1 (h.2.1 Bool.false_ne_true) ⟨1, rfl⟩ ⟨1, rfl⟩

/-- The same for every space and every curve. -/
theorem not_isPantsSystem_twice_all :
    ∀ (S : Type) [TopologicalSpace S] (c : C(Circle, S)), ¬ IsPantsSystem (fun _ : Bool => c) :=
  fun _ _ c => not_isPantsSystem_twice c

/-- A point marked in the punctured plane is no system, although its complement is a pair of
pants: the curves have to be simple. -/
theorem not_isPantsSystem_marked_point :
    ¬ IsPantsSystem (fun _ : Unit =>
      ContinuousMap.const Circle (⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0})) := by
  rintro ⟨h, -⟩
  have h1 : (-1 : Circle) = 1 := (h ()).injective rfl
  have := congrArg (fun z : Circle => (z : ℂ)) h1
  norm_num at this

/-- The circle is no surface: two points cut it in two, and no two points cut a surface. -/
theorem not_isOfType_circle (g n : ℕ) : ¬ Surface.IsOfType Circle g 0 n := by
  classical
  intro h
  set V : Finset Circle := {1, -1}
  have := (h.compl_finset V).connectedSpace
  have him : ∀ x : {x : Circle // x ∉ V}, ((x.1 : Circle) : ℂ).im ≠ 0 := by
    rintro ⟨x, hx⟩ h0
    have hn := Circle.normSq_coe x
    rw [Complex.normSq_apply, h0, mul_zero, add_zero, ← sq, sq_eq_one_iff] at hn
    refine hx (Finset.mem_insert.2 (hn.imp (fun e => Circle.ext (Complex.ext e h0))
      fun e => Finset.mem_singleton.2 (Circle.ext (Complex.ext (by simpa using e) (by simpa using
          h0)))))
  have hI : ∀ z : Circle, (z : ℂ).im ≠ 0 → z ∉ V := fun z hz hV => by
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hV
    rcases hV with rfl | rfl <;> simp at hz
  have hv : ∀ t : ℝ, ((Circle.exp t : Circle) : ℂ).im = Real.sin t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hc : Continuous fun x : {x : Circle // x ∉ V} => ((x.1 : Circle) : ℂ).im := by fun_prop
  obtain ⟨x, hx⟩ := intermediate_value_univ
    (⟨Circle.exp (-(Real.pi / 2)), hI _ (by simp)⟩ : {x : Circle // x ∉ V})
    ⟨Circle.exp (Real.pi / 2), hI _ (by simp)⟩ hc
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simp, by simp⟩)
  exact him x hx

/-- **A non-example**: the circle with itself as the curve is no pants decomposition: nothing is
left to be a pair of pants and the ambient space is no surface. -/
theorem not_isPantsSystem_circle :
    ¬ IsPantsSystem (fun _ : Unit => ContinuousMap.id Circle) :=
  fun ⟨_, _, _, ⟨g, n, h⟩, _⟩ => not_isOfType_circle g n h

/-- The plane without `0`, `1` and `3`. -/
def fourPunctured : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3}

/-- The circle `|z| = 2`. -/
def middleCircle : C(Circle, fourPunctured) :=
  ⟨fun z => ⟨2 * (z : ℂ), by
    have hn : ‖2 * (z : ℂ)‖ = 2 := by rw [norm_mul, Circle.norm_coe]; norm_num
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hn <;> norm_num at hn⟩,
    by fun_prop⟩

/-- The part inside the circle. -/
def inner : Set fourPunctured := {w | ‖(w : ℂ)‖ < 2}

/-- The part outside the circle. -/
def outer : Set fourPunctured := {w | 2 < ‖(w : ℂ)‖}

/-- Inside lies a plane without two points. -/
theorem nonempty_inner_homeomorph : Nonempty (twicePuncturedPlane ≃ₜ inner) :=
  let ⟨e, _⟩ := FurtherTheory.PlaneCircle.exists_inside (P := fourPunctured) fun _ => Iff.rfl
  ⟨e⟩

/-- Outside lies a plane without two points, too. -/
theorem nonempty_outer_homeomorph : Nonempty (twicePuncturedPlane ≃ₜ outer) :=
  let ⟨e, _⟩ := FurtherTheory.PlaneCircle.exists_outside (P := fourPunctured) fun _ => Iff.rfl
  ⟨e⟩

/-- The plane without `0`, `1`, `3` is the sphere with four punctures. -/
theorem isOfType_fourPunctured : IsOfType fourPunctured 0 0 4 :=
  (FurtherTheory.PlaneCircle.isPuncturedSurface fun _ => Iff.rfl).isOfType

/-- **An example**: the circle `|z| = 2` cuts the sphere with four punctures into two pairs of
pants. -/
theorem isPantsSystem_middleCircle : IsPantsSystem (fun _ : Unit => middleCircle) := by
  have hrange : (⋃ _ : Unit, Set.range middleCircle) = {w : fourPunctured | ‖(w : ℂ)‖ = 2} := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_range, exists_const, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩
      show ‖2 * (z : ℂ)‖ = 2
      rw [norm_mul, Circle.norm_coe]; norm_num
    · intro hw
      refine ⟨⟨(w : ℂ) / 2, by simp [Submonoid.unitSphere, hw]⟩, Subtype.ext ?_⟩
      show 2 * ((w : ℂ) / 2) = (w : ℂ)
      ring
  refine ⟨fun _ => ?_, fun i j h => absurd (Subsingleton.elim i j) h, ?_,
    ⟨_, _, isOfType_fourPunctured⟩, inferInstance⟩
  · have : CompactSpace Circle := inferInstance
    refine (middleCircle.continuous.isClosedEmbedding fun z z' h => Circle.ext ?_).isEmbedding
    have := congrArg Subtype.val h
    exact mul_left_cancel₀ two_ne_zero this
  intro y hy
  rw [hrange] at hy ⊢
  have hpre : ∀ {A : Set fourPunctured}, Nonempty (twicePuncturedPlane ≃ₜ A) → IsPreconnected A :=
    fun ⟨e⟩ => isPreconnected_iff_preconnectedSpace.2
      (e.surjective.denseRange.preconnectedSpace e.continuous)
  have hcomp : ∀ A B : Set fourPunctured, IsOpen A → IsOpen B → Disjoint A B →
      A ∪ B = {w : fourPunctured | ‖(w : ℂ)‖ = 2}ᶜ → IsPreconnected A → y ∈ A →
      connectedComponentIn {w : fourPunctured | ‖(w : ℂ)‖ = 2}ᶜ y = A := by
    intro A B hA hB hd hu hc hy'
    refine Set.Subset.antisymm ?_ (hc.subset_connectedComponentIn hy' (hu ▸ Set.subset_union_left))
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hB hd
      (hu ▸ connectedComponentIn_subset _ _) ⟨y, mem_connectedComponentIn hy, hy'⟩
  have hn : Continuous fun w : fourPunctured => ‖(w : ℂ)‖ := by fun_prop
  have hi : IsOpen inner := isOpen_lt hn continuous_const
  have ho : IsOpen outer := isOpen_lt continuous_const hn
  have hd : Disjoint inner outer :=
    Set.disjoint_left.2 fun w (h1 : ‖(w : ℂ)‖ < 2) (h2 : 2 < ‖(w : ℂ)‖) => lt_asymm h1 h2
  have hu : inner ∪ outer = {w : fourPunctured | ‖(w : ℂ)‖ = 2}ᶜ := by
    ext w; simp [inner, outer, lt_or_lt_iff_ne]
  rcases (show y ∈ inner ∪ outer from hu.symm ▸ hy) with h | h
  · rw [hcomp inner outer hi ho hd hu (hpre nonempty_inner_homeomorph) h]
    obtain ⟨e⟩ := nonempty_inner_homeomorph
    exact (isPuncturedSurface_incl.isOfType).of_homeomorph e
  · rw [hcomp outer inner ho hi hd.symm (by rw [Set.union_comm, hu])
      (hpre nonempty_outer_homeomorph) h]
    obtain ⟨e⟩ := nonempty_outer_homeomorph
    exact (isPuncturedSurface_incl.isOfType).of_homeomorph e

/-- **A non-example**: the sphere with four punctures needs a curve. -/
theorem not_isPantsSystem_fourPunctured :
    ¬ IsPantsSystem (fun i : Empty => (i.elim : C(Circle, fourPunctured))) := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨w⟩ : Nonempty fourPunctured := ⟨⟨5, by norm_num [fourPunctured]⟩⟩
  have hu : (⋃ i : Empty, Set.range (i.elim : C(Circle, fourPunctured)))ᶜ = Set.univ := by simp
  have hconn : PreconnectedSpace fourPunctured := by
    have : fourPunctured = ({0, 1, 3} : Set ℂ)ᶜ := by ext z; simp [fourPunctured]
    exact isPreconnected_iff_preconnectedSpace.1 (this ▸
      ((Set.toFinite ({0, 1, 3} : Set ℂ)).countable.isConnected_compl_of_one_lt_rank
        (by simp [Complex.rank_real_complex])).isPreconnected)
  have h3 := h w (by simp)
  rw [hu, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at h3
  have := (isOfType_fourPunctured.of_homeomorph (Homeomorph.Set.univ _).symm).type_unique h3
  simp at this

/-- The circle `|z| = 5 / 2`, parallel to `|z| = 2`. -/
def widerCircle : C(Circle, fourPunctured) :=
  ⟨fun z => ⟨5 / 2 * (z : ℂ), by
    have hn : ‖5 / 2 * (z : ℂ)‖ = 5 / 2 := by rw [norm_mul, Circle.norm_coe]; norm_num
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hn <;> norm_num at hn⟩,
    by fun_prop⟩

/-- **Parallel curves are no system**: the two circles `|z| = 2` and `|z| = 5 / 2` are simple and
disjoint, and between them lies an annulus. -/
theorem not_isPantsSystem_parallel :
    ¬ IsPantsSystem (fun b : Bool => if b then middleCircle else widerCircle) := by
  rintro ⟨-, -, h, -⟩
  let A : Set fourPunctured := {w | 2 < ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < 5 / 2}
  let B : Set fourPunctured := {w | ‖(w : ℂ)‖ < 2 ∨ 5 / 2 < ‖(w : ℂ)‖}
  have hn : Continuous fun w : fourPunctured => ‖(w : ℂ)‖ := by fun_prop
  have hA : IsOpen A := (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)
  have hB : IsOpen B := (isOpen_lt hn continuous_const).union (isOpen_lt continuous_const hn)
  have hd : Disjoint A B := Set.disjoint_left.2 fun w hw hw' => by
    rcases hw' with h' | h' <;> linarith [hw.1, hw.2]
  have hr : ∀ (r : ℝ) (c : C(Circle, fourPunctured)), 0 < r →
      (∀ z, (c z : ℂ) = (r : ℂ) * z) → Set.range c = {w : fourPunctured | ‖(w : ℂ)‖ = r} := by
    intro r c hr hc
    ext w
    refine ⟨fun ⟨z, hz⟩ => ?_, fun hw => ?_⟩
    · rw [← hz, Set.mem_ofPred_eq, hc, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
    · have hw' : ‖(w : ℂ)‖ = r := hw
      refine ⟨⟨(w : ℂ) / r, by simp [Submonoid.unitSphere, hw', abs_of_pos hr, hr.ne']⟩,
        Subtype.ext ((hc _).trans ?_)⟩
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')
  have hU : (⋃ b : Bool, Set.range ⇑((fun b : Bool =>
      if b then middleCircle else widerCircle) b))ᶜ = A ∪ B := by
    rw [show (⋃ b : Bool, Set.range ⇑((fun b : Bool =>
        if b then middleCircle else widerCircle) b)) =
        Set.range middleCircle ∪ Set.range widerCircle by ext; simp [Bool.exists_bool, or_comm],
      hr 2 middleCircle two_pos fun z => by simp [middleCircle],
      hr (5 / 2) widerCircle (by norm_num) fun z => by simp [widerCircle]]
    ext w
    simp only [A, B, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨h2, h5⟩
      rcases lt_or_gt_of_ne h2 with h2 | h2
      · exact Or.inr (Or.inl h2)
      · rcases lt_or_gt_of_ne h5 with h5 | h5
        · exact Or.inl ⟨h2, h5⟩
        · exact Or.inr (Or.inr h5)
    · rintro (⟨h2, h5⟩ | h' | h') <;> constructor <;> intro e <;> linarith
  let y : fourPunctured := ⟨9 / 4, by norm_num [fourPunctured]⟩
  have hy : y ∈ A := by
    have e : ‖(y : ℂ)‖ = 9 / 4 := by simp [y]
    exact ⟨by rw [e]; norm_num, by rw [e]; norm_num⟩
  have h3 := h y (hU ▸ Or.inl hy)
  -- the annulus between the circles is a cylinder
  let k : Set.Ioo (2 : ℝ) (5 / 2) ≃ₜ ℝ :=
    ((affineHomeomorph 4 (-9) four_ne_zero).subtype (q := fun u => u ∈ Metric.ball (0 : ℝ) 1)
      fun u => by
        rw [Real.ball_eq_Ioo]
        show u ∈ Set.Ioo _ _ ↔ 4 * u + -9 ∈ Set.Ioo _ _
        simp only [Set.mem_Ioo]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith).trans
      Homeomorph.unitBall.symm
  let e : Circle × Set.Ioo (2 : ℝ) (5 / 2) ≃ₜ A :=
    { toFun := fun q => ⟨⟨(q.2 : ℝ) * (q.1 : ℂ), by
          have hn : ‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖ = q.2 := by
            rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith [q.2.2.1])]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hn <;>
            norm_num at hn <;> linarith [q.2.2.1, q.2.2.2]⟩, by
          show 2 < ‖_‖ ∧ ‖_‖ < 5 / 2
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith [q.2.2.1])]
          exact q.2.2⟩
      invFun := fun w => (Circle.ofNonzero ⟨(w.1 : ℂ), w.1.2.1⟩, ⟨‖(w.1 : ℂ)‖, w.2⟩)
      left_inv := fun q => by
        have hq : (0 : ℝ) < q.2 := by linarith [q.2.2.1]
        refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
        · show ((q.2 : ℝ) : ℂ) * q.1 / (‖((q.2 : ℝ) : ℂ) * q.1‖ : ℂ) = q.1
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hq, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hq.ne')]
        · show ‖((q.2 : ℝ) : ℂ) * q.1‖ = q.2
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hq]
      right_inv := fun w => by
        refine Subtype.ext (Subtype.ext ?_)
        show ((‖(w.1 : ℂ)‖ : ℝ) : ℂ) * ((w.1 : ℂ) / (‖(w.1 : ℂ)‖ : ℂ)) = _
        exact mul_div_cancel₀ _ (by simpa using w.1.2.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
        show Continuous fun w : A => (w.1 : ℂ) / (‖(w.1 : ℂ)‖ : ℂ)
        exact (by fun_prop : Continuous fun w : A => (w.1 : ℂ)).div (by fun_prop) fun w => by
          simpa using w.1.2.1 }
  have hA2 : IsOfType A 0 0 2 :=
    isOfType_circle_prod_real.of_homeomorph (((Homeomorph.refl Circle).prodCongr k.symm).trans e)
  have hcomp : connectedComponentIn (⋃ b : Bool, Set.range ⇑((fun b : Bool =>
      if b then middleCircle else widerCircle) b))ᶜ y = A := by
    rw [hU]
    have : ConnectedSpace A := hA2.connectedSpace
    refine Set.Subset.antisymm ?_
      ((isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponentIn hy
        Set.subset_union_left)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hB hd
      (connectedComponentIn_subset _ _) ⟨y, mem_connectedComponentIn (Or.inl hy), hy⟩
  rw [hcomp] at h3
  simpa using hA2.type_unique h3

/-! ### Seam curves -/

/-- The real axis in the plane without `0`, `1` and `3`. -/
def realAxis : Set fourPunctured := {w | (w : ℂ).im = 0}

/-- The points of the circle. -/
theorem range_middleCircle : Set.range middleCircle = {w : fourPunctured | ‖(w : ℂ)‖ = 2} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    show ‖2 * (z : ℂ)‖ = 2
    rw [norm_mul, Circle.norm_coe]; norm_num
  · intro hw
    refine ⟨⟨(w : ℂ) / 2, by simp [Submonoid.unitSphere, show ‖(w : ℂ)‖ = 2 from hw]⟩,
      Subtype.ext ?_⟩
    show 2 * ((w : ℂ) / 2) = (w : ℂ)
    ring

/-- **Seam curves**: the real axis cuts the two pairs of pants beside the circle `|z| = 2` into
hexagons, and meets the circle in `2` and `-2`. -/
theorem isSeamSystem_realAxis :
    Teichmuller.FurtherTheory.IsSeamSystem (fun _ : Unit => middleCircle) realAxis ∧
      ∀ w : fourPunctured, w ∈ realAxis ∩ Set.range middleCircle ↔ (w : ℂ) = 2 ∨ (w : ℂ) = -2 := by
  refine ⟨⟨isClosed_eq (by fun_prop) continuous_const, ?_, fun y hy => ?_⟩, fun w => ?_⟩
  · rintro _ x ⟨hi, hx⟩
    rw [range_middleCircle] at hx ⊢
    exact FurtherTheory.PlaneCircle.exists_crossing (fun _ => Iff.rfl) hx hi
  · rw [Set.iUnion_const, range_middleCircle] at hy ⊢
    exact FurtherTheory.PlaneCircle.exists_hexagons (fun _ => Iff.rfl) hy
  · rw [range_middleCircle]
    constructor
    · rintro ⟨hi : (w : ℂ).im = 0, hn : ‖(w : ℂ)‖ = 2⟩
      have e : (w : ℂ) = ((w : ℂ).re : ℂ) := Complex.ext (by simp) (by simp [hi])
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_two] at hn
      rw [e]
      exact hn.imp (fun h => by rw [h]; norm_num) fun h => by rw [h]; norm_num
    · rintro (h | h) <;> constructor <;> simp [realAxis, h]

/-- **Hexagons**: seam curves cut every pair of pants into two open discs. -/
theorem isSeamSystem_hexagons {S κ : Type*} [TopologicalSpace S] {c : κ → C(Circle, S)} {A : Set S}
    (hA : Teichmuller.FurtherTheory.IsSeamSystem c A) {y : S}
    (hy : y ∉ ⋃ i, Set.range (c i)) :
    ∃ U V : Set S, Nonempty (ℍ ≃ₜ U) ∧ Nonempty (ℍ ≃ₜ V) ∧ Disjoint U V ∧
      U ∪ V = connectedComponentIn (⋃ i, Set.range (c i))ᶜ y \ A := by
  obtain ⟨e, he⟩ := hA.2.2 y hy
  have hmem : ∀ w : ℂ, w.im ≠ 0 → w ∈ ({0, 1}ᶜ : Set ℂ) := fun w hw h => by
    rcases h with h | h <;> rw [h] at hw <;> simp at hw
  have hemb : ∀ s : ℂ, (s = 1 ∨ s = -1) → ∃ f : ℍ → S, IsEmbedding f ∧
      ∀ z : ℍ, ∃ h, f z = e ⟨s * z, h⟩ := by
    intro s hs
    have h : ∀ z : ℍ, s * z ∈ ({0, 1}ᶜ : Set ℂ) := fun z => hmem _ (by
      rcases hs with rfl | rfl <;> simp [z.im_ne_zero])
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨fun z => e ⟨s * z, h z⟩, IsEmbedding.subtypeVal.comp (e.isEmbedding.comp ?_),
      fun z => ⟨h z, rfl⟩⟩
    exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      ((Homeomorph.mulLeft₀ s hs0).isEmbedding.comp UpperHalfPlane.isOpenEmbedding_coe.isEmbedding)
  obtain ⟨f, hf, hfe⟩ := hemb 1 (Or.inl rfl)
  obtain ⟨f', hf', hfe'⟩ := hemb (-1) (Or.inr rfl)
  refine ⟨Set.range f, Set.range f', ⟨hf.toHomeomorph⟩, ⟨hf'.toHomeomorph⟩,
    Set.disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    obtain ⟨h, hz⟩ := hfe z
    obtain ⟨h', hz''⟩ := hfe' z'
    rw [hz, hz''] at hz'
    have := congrArg (fun w : ({0, 1}ᶜ : Set ℂ) => (w : ℂ).im) (e.injective (Subtype.ext hz'))
    simp at this
    linarith [z.im_pos, z'.im_pos]
  · ext x
    constructor
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · obtain ⟨h, hz⟩ := hfe z
        rw [hz]
        exact ⟨(e _).2, fun hmem => z.im_ne_zero (by simpa using (he _).1 hmem)⟩
      · obtain ⟨h, hz⟩ := hfe' z
        rw [hz]
        exact ⟨(e _).2, fun hmem => z.im_ne_zero (by simpa using (he _).1 hmem)⟩
    · rintro ⟨hx, hxA⟩
      obtain ⟨w, hw⟩ := e.surjective ⟨x, hx⟩
      have hwx : (e w : S) = x := congrArg Subtype.val hw
      have him : (w : ℂ).im ≠ 0 := fun h => hxA (hwx ▸ (he w).2 h)
      rcases him.lt_or_gt with h | h
      · refine Or.inr ⟨⟨-w, by simpa using h⟩, ?_⟩
        obtain ⟨h', hz⟩ := hfe' ⟨-w, by simpa using h⟩
        rw [hz, ← hwx]
        exact congrArg (fun w => (e w : S)) (Subtype.ext (by simp))
      · refine Or.inl ⟨⟨w, h⟩, ?_⟩
        obtain ⟨h', hz⟩ := hfe ⟨w, h⟩
        rw [hz, ← hwx]
        exact congrArg (fun w => (e w : S)) (Subtype.ext (by simp))

/-- **No seam curves**: the real axis without the point `2` is not closed. -/
theorem not_isSeamSystem_gap :
    ¬ Teichmuller.FurtherTheory.IsSeamSystem (fun _ : Unit => middleCircle)
      {w : fourPunctured | (w : ℂ).im = 0 ∧ (w : ℂ) ≠ 2} := by
  intro h
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have hle : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n =>
    (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
  let u : ℕ → fourPunctured := fun n => ⟨((2 + 1 / (n + 1) / 2 : ℝ) : ℂ), by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      have h' := congrArg Complex.re h <;>
      simp only [Complex.ofReal_re, Complex.zero_re, Complex.one_re, Complex.re_ofNat] at h' <;>
      linarith [hpos n, hle n]⟩
  have ht : Tendsto u atTop (𝓝 ⟨2, by norm_num [fourPunctured]⟩) := by
    refine tendsto_subtype_rng.2 ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2 |>.const_add 2
    have := (Complex.continuous_ofReal.tendsto _).comp this
    simpa [Function.comp_def, u] using this
  have := h.1.mem_of_tendsto ht (Eventually.of_forall fun n => ⟨Complex.ofReal_im _, fun h => ?_⟩)
  · exact this.2 rfl
  · have h' := congrArg Complex.re h
    simp only [u, Complex.ofReal_re, Complex.re_ofNat] at h'
    linarith [hpos n]

/-- **No seam curves**: together with the circle the real axis does not cross the circle. -/
theorem not_isSeamSystem_union :
    ¬ Teichmuller.FurtherTheory.IsSeamSystem (fun _ : Unit => middleCircle)
      (realAxis ∪ Set.range middleCircle) := by
  intro h
  obtain ⟨φ, -, -, hA, hc⟩ := h.2.1 () (middleCircle 1) ⟨Or.inr ⟨1, rfl⟩, 1, rfl⟩
  have h1 : φ (0, 1) ∈ Set.range middleCircle := hc.symm.subset rfl
  exact one_ne_zero (hA.subset (Or.inr h1) : ((0 : ℝ), (1 : ℝ)).2 = 0)

/-- **No seam curves**: the positive half-axis leaves the slit disc `|z| < 2` in one piece. -/
theorem not_isSeamSystem_halfAxis :
    ¬ Teichmuller.FurtherTheory.IsSeamSystem (fun _ : Unit => middleCircle)
      {w : fourPunctured | (w : ℂ).im = 0 ∧ 0 ≤ (w : ℂ).re} := by
  intro h
  have hU : (⋃ _ : Unit, Set.range middleCircle)ᶜ = {w : fourPunctured | ‖(w : ℂ)‖ = 2}ᶜ := by
    rw [Set.iUnion_const, range_middleCircle]
  let y : fourPunctured := ⟨-1, by norm_num [fourPunctured]⟩
  have hy : y ∈ {w : fourPunctured | ‖(w : ℂ)‖ = 2}ᶜ := by simp [y]
  obtain ⟨e, he⟩ := h.2.2 y (by rw [Set.mem_compl_iff, ← Set.mem_compl_iff, hU]; exact hy)
  -- the slit disc is connected
  let D : Set ℂ := {w | ‖w‖ < 2 ∧ ¬ (w.im = 0 ∧ 0 ≤ w.re)}
  have hD : IsPreconnected D := by
    have hs : StarConvex ℝ (-1 : ℂ) D := by
      intro w hw a b ha hb hab
      refine ⟨?_, fun h' => ?_⟩
      · calc ‖a • (-1 : ℂ) + b • w‖ ≤ ‖a • (-1 : ℂ)‖ + ‖b • w‖ := norm_add_le _ _
          _ = a * 1 + b * ‖w‖ := by
            rw [norm_smul, norm_smul, norm_neg, norm_one, Real.norm_of_nonneg ha,
              Real.norm_of_nonneg hb]
          _ < 2 := by
            have := hw.1
            rcases hb.eq_or_lt with rfl | hb
            · linarith
            · nlinarith
      · have h1 : b * w.im = 0 := by simpa using h'.1
        have h2 : 0 ≤ -a + b * w.re := by simpa using h'.2
        rcases mul_eq_zero.1 h1 with rfl | h3
        · linarith
        · have h4 : w.re < 0 := not_le.1 fun h4 => hw.2 ⟨h3, h4⟩
          rcases ha.eq_or_lt with rfl | ha
          · nlinarith
          · nlinarith
    exact (hs.isPathConnected (by norm_num [D])).isConnected.isPreconnected
  let D' : Set fourPunctured := {w | (w : ℂ) ∈ D}
  have hD' : IsPreconnected D' := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert hD using 1
    refine Set.Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hw) fun w hw => ⟨⟨w, ?_⟩, hw, rfl⟩
    refine ⟨fun h0 => hw.2 (by simp [h0]), fun h1 => hw.2 (by simp [h1]), fun h3 => ?_⟩
    have := hw.1
    rw [h3] at this
    norm_num at this
  have hsub : D' ⊆ connectedComponentIn (⋃ _ : Unit, Set.range middleCircle)ᶜ y := by
    rw [hU]
    exact hD'.subset_connectedComponentIn (by norm_num [D', D, y]) fun w hw => hw.1.ne
  have hsup : ∀ w ∈ connectedComponentIn (⋃ _ : Unit, Set.range middleCircle)ᶜ y,
      ‖(w : ℂ)‖ < 2 := by
    rw [hU]
    have hn : Continuous fun w : fourPunctured => ‖(w : ℂ)‖ := by fun_prop
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt hn continuous_const) (isOpen_lt continuous_const hn)
      (Set.disjoint_left.2 fun w (h1 : ‖(w : ℂ)‖ < 2) (h2 : 2 < ‖(w : ℂ)‖) => lt_asymm h1 h2)
      (fun w hw => lt_or_gt_of_ne (connectedComponentIn_subset _ _ hw))
      ⟨y, mem_connectedComponentIn hy, by
        show ‖(-1 : ℂ)‖ < 2
        norm_num⟩
  -- but the seams leave a point above and one below
  have : PreconnectedSpace D' := isPreconnected_iff_preconnectedSpace.1 hD'
  have hpt : ∀ w : ({0, 1}ᶜ : Set ℂ), (w : ℂ).im ≠ 0 → (e w : fourPunctured) ∈ D' := fun w hw =>
    ⟨hsup _ (e w).2, fun hA => hw ((he w).1 hA)⟩
  have hI : Complex.I ∈ ({0, 1}ᶜ : Set ℂ) := fun h => by
    rcases h with h | h <;> simpa using congrArg Complex.im h
  have hI' : -Complex.I ∈ ({0, 1}ᶜ : Set ℂ) := fun h => by
    rcases h with h | h <;> simpa using congrArg Complex.im h
  obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ))
    (f := fun w : D' => ((e.symm ⟨w, hsub w.2⟩ : ({0, 1}ᶜ : Set ℂ)) : ℂ).im) (by fun_prop)
    ⟨⟨_, hpt ⟨_, hI'⟩ (by simp)⟩, by simp⟩ ⟨⟨_, hpt ⟨_, hI⟩ (by simp)⟩, by simp⟩
  have := (he _).2 hw
  rw [e.apply_symm_apply] at this
  exact w.2.2 this

/-- The circle through `2` whose centre is the real number `m`. -/
def circleAt (m : ℝ) (hm : m ≠ 1 ∧ m ≠ 3 / 2 ∧ m ≠ 5 / 2) : C(Circle, fourPunctured) :=
  ⟨fun z => ⟨m + (2 - m) * z, by
    have key : ∀ k : ℝ, (m + (2 - m) * z : ℂ) = k → k ^ 2 - 2 * k * m = 4 - 4 * m := fun k h => by
      have h1 := congrArg Complex.normSq (show ((2 - m : ℝ) : ℂ) * z = ((k - m : ℝ) : ℂ) by
        push_cast; linear_combination h)
      rw [map_mul, Circle.normSq_coe, Complex.normSq_ofReal, Complex.normSq_ofReal] at h1
      linarith
    refine ⟨fun h => hm.1 ?_, fun h => hm.2.1 ?_, fun h => hm.2.2 ?_⟩
    · linarith [key 0 (by simpa using h)]
    · linarith [key 1 (by simpa using h)]
    · linarith [key 3 (by simpa using h)]⟩, by fun_prop⟩

/-- **Halves of a seam curve**: the circles through `2` with the centres `3` and `5 / 4` start where
the real axis crosses the circle `|z| = 2` and meet the axis once more, beyond `3` and between `0`
and `1`.  With the centre `0` the circle is the curve itself, and with the centre `2` a point. -/
theorem isHalfSeam_circleAt {m : ℝ} (hm : m ≠ 1 ∧ m ≠ 3 / 2 ∧ m ≠ 5 / 2) :
    Teichmuller.FurtherTheory.IsHalfSeam (fun _ : Unit => middleCircle) () realAxis
      (circleAt m hm) ↔ m ≠ 0 ∧ m ≠ 2 := by
  have him : ∀ z : Circle, circleAt m hm z ∈ realAxis ↔ (2 - m) * (z : ℂ).im = 0 := fun z => by
    show ((m : ℂ) + (2 - m) * z).im = 0 ↔ _
    simp
  have hnorm : ∀ z : Circle, circleAt m hm z ∈ Set.range middleCircle ↔
      m * (m - 2) * (1 - (z : ℂ).re) = 0 := fun z => by
    have hz := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hz
    rw [range_middleCircle]
    show ‖(m : ℂ) + (2 - m) * z‖ = 2 ↔ _
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      sub_zero, zero_mul, zero_add, add_zero]
    constructor <;> intro h
    · linear_combination h / 2 - (2 - m) ^ 2 / 2 * hz
    · linear_combination 2 * h + (2 - m) ^ 2 * hz
  have hone : ∀ z : Circle, (z : ℂ).im = 0 → z = 1 ∨ z = -1 := fun z h => by
    have hz := Circle.normSq_coe z
    rw [Complex.normSq_apply, h, mul_zero, add_zero, mul_self_eq_one_iff] at hz
    exact hz.imp (fun h' => Circle.ext (Complex.ext (by simp [h']) (by simp [h])))
      fun h' => Circle.ext (Complex.ext (by simp [h']) (by simp [h]))
  have hne : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at this
  constructor
  · rintro ⟨-, -, h, -⟩
    have := h () (-1) hne
    rw [hnorm] at this
    exact ⟨fun h0 => this (by simp [h0]), fun h2 => this (by simp [h2])⟩
  · rintro ⟨h0, h2⟩
    refine ⟨Subtype.ext ?_, ?_, fun _ z hz h => hz ?_, -1, ⟨hne, (him _).2 (by simp)⟩, ?_⟩
    · show (m : ℂ) + (2 - m) * (1 : Circle) = 2 * (1 : Circle)
      simp
    · show (2 * ((1 : Circle) : ℂ)).im = 0
      simp
    · rw [hnorm, mul_eq_zero, or_iff_right (mul_ne_zero h0 (sub_ne_zero.2 h2))] at h
      have hz := Circle.normSq_coe z
      rw [Complex.normSq_apply, show (z : ℂ).re = 1 by linarith] at hz
      have hi : (z : ℂ).im = 0 := mul_self_eq_zero.1 (by linarith)
      rcases hone z hi with rfl | rfl
      · rfl
      · norm_num at h
    · rintro z ⟨hz, hzA⟩
      rw [him, mul_eq_zero, or_iff_right (sub_ne_zero.2 h2.symm)] at hzA
      exact (hone z hzA).resolve_left hz

/-! ### Twists along a closed geodesic of the sphere with three punctures -/

open FigureEight (toAxis coe_toAxis farFoot nearFoot leftPoint planeProj_leftPoint periodMatrix
  period period_smul_toAxis axisProj periodic_axisProj period_pos figureEight range_figureEight
  exists_normSq_eq_half im_eq_of_leftPoint_mem endLoop endLoop_spec exists_axis_lift parabolicAt)

/-- The point `i eˢ` in complex numbers. -/
theorem coe_axisPoint (s : ℝ) : (axisPoint s : ℂ) = (Real.exp s : ℂ) * Complex.I :=
  FigureEight.coe_axisHeight s

/-- A radial point is a multiple of the Cayley image of a point of the axis. -/
theorem coe_radialPoint (R : {R : ℝ // 0 < R}) (s : ℝ) :
    (radialPoint R s : ℂ) = (R : ℂ) * (((axisPoint s : ℂ) - 1) / ((axisPoint s : ℂ) + 1)) :=
  FigureEight.coe_ray R s

/-- The radial point `0` at height `R` is the axis point. -/
theorem radialPoint_zero (R : {R : ℝ // 0 < R}) : radialPoint R 0 = axisPoint (Real.log R) :=
  FigureEight.ray_zero R

/-- The perpendicular at the foot `1` runs along the imaginary axis. -/
theorem toAxis_nearFoot (s : ℝ) :
    toAxis • radialPoint nearFoot s = axisPoint (-s - Real.log 2 / 2) :=
  FigureEight.toAxis_nearFoot s

/-- The axis lies over the curve. -/
theorem axis_mem (r : {R : ℝ // 0 < R}) :
    planeProj (toAxis • radialPoint r 0) ∈ Set.range figureEight :=
  FigureEight.axis_mem r

/-- The imaginary axis meets the curve only at height `1 / √2`. -/
theorem im_eq_of_mem {u : ℍ} (hu : u.re = 0) (h : planeProj u ∈ Set.range figureEight) :
    2 * (u.im * u.im) = 1 :=
  FigureEight.im_eq_of_mem hu h

/-- The image of the curve. -/
theorem iUnion_range : (⋃ _ : Unit, Set.range figureEight) = Set.range figureEight :=
  Set.iUnion_const _

/-- **Seam feet**: the perpendiculars at `1` and at `3 + 2√2` are seams on both sides. -/
theorem isSeamFoot_figureEight {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (R : {R : ℝ // 0 < R})
    (hR : R = nearFoot ∨ R = farFoot) :
    IsSeamFoot incl (fun z => planeProj (toAxis • z))
      (⋃ _ : Unit, Set.range figureEight) ε R := by
  rw [iUnion_range]
  exact Or.inl (FigureEight.rays_free hε R hR)

/-- The level two sphere preserves the order of the faces. -/
theorem preservesFaceOrder_planeProj : PreservesFaceOrder planeTriangulation planeProj := by
  intro f J hJ
  have hJ' : ∀ y, sphereProj (J y) = IdealRealization.mk sphereSide f y := fun y =>
    spherePlaneHomeo.injective (hJ.2 y)
  have : PreconnectedSpace idealTriangle :=
    isPreconnected_iff_preconnectedSpace.1 isConnected_idealTriangle.isPreconnected
  obtain ⟨y₀, hy₀⟩ := isConnected_idealTriangle.nonempty
  obtain ⟨γ, hγ⟩ := sphereProj_eq_iff.1 ((hJ' ⟨y₀, hy₀⟩).trans
    (sphereProjFun_tileChart f ⟨y₀, hy₀⟩).symm).symm
  have e : J = fun y => γ⁻¹ • tileChart f y := by
    refine isCoveringMap_sphereProj.eq_of_comp_eq hJ.1
      ((continuous_const_smul γ⁻¹).comp (continuous_tileChart f)) (funext fun y => ?_)
      ⟨y₀, hy₀⟩ ?_
    · show sphereProj (J y) = sphereProjFun ((γ⁻¹ : sanov) • tileChart f y)
      rw [hJ', sphereProjFun_smul, sphereProjFun_tileChart]
    · show J ⟨y₀, hy₀⟩ = γ⁻¹ • tileChart f ⟨y₀, hy₀⟩
      rw [← hγ, inv_smul_smul]
  have hc := isStandardFace_triNorm_smul (vecDet3_tileVec f 0) (coe_tileChart_eq_kleinTri f 0)
  refine ⟨triNorm _ _ _ (vecDet3_tileVec f 0) *
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ((γ : sanov) : SL(2, ℤ)), ?_⟩
  have key : ∀ y, (triNorm _ _ _ (vecDet3_tileVec f 0) *
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ((γ : sanov) : SL(2, ℤ))) • J y =
      triNorm _ _ _ (vecDet3_tileVec f 0) • tileChart f y := fun y => by
    rw [mul_smul, show Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ((γ : sanov) : SL(2, ℤ)) •
      J y = γ • J y from rfl, e, smul_inv_smul]
  simp only [key]
  exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

/-- The mirrored projection `q = p ∘ (z ↦ -z̄)`, for a `p` that has a face in normal form,
reverses the order of the faces. -/
theorem not_preservesFaceOrder_mirror {S F E : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) {f : F} {J : idealTriangle → ℍ} {p q : ℍ → S}
    (hJ : IsFaceLift T p f J) (hc : IsStandardFace J 0)
    (hq : ∀ z w : ℍ, (w : ℂ) = -(starRingEnd ℂ) (z : ℂ) → q w = p z) :
    ¬ PreservesFaceOrder T q := by
  intro hall
  let J' : idealTriangle → ℍ := fun y => UpperHalfPlane.mk ⟨-(J y).re, (J y).im⟩ (J y).im_pos
  have hmir : ∀ y, (J' y : ℂ) = -(starRingEnd ℂ) (J y : ℂ) := fun y =>
    Complex.ext (by simp [J']) (by simp [J'])
  have hJ' : IsFaceLift T q f J' := by
    refine ⟨?_, fun y => (hq _ _ (hmir y)).trans (hJ.2 y)⟩
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff,
      show UpperHalfPlane.coe ∘ J' = fun y => -(starRingEnd ℂ) (J y : ℂ) from funext hmir]
    exact (Complex.continuous_conj.comp (continuous_coe.comp hJ.1)).neg
  obtain ⟨h, hh0, hh1, hh2⟩ := hall f J' hJ'
  have hcont : Continuous fun w : ℂ => -(starRingEnd ℂ) w := Complex.continuous_conj.neg
  have L0 : Tendsto (fun y => (J' y : ℂ)) (cornerFilter 0) (𝓝 ((0 : ℝ) : ℂ)) := by
    have := (hcont.tendsto 0).comp hc.2.2.1
    simpa [Function.comp_def, hmir] using this
  have L1 : Tendsto (fun y => (J' y).im) (cornerFilter 1) atTop := hc.2.2.2.1
  have L2 : Tendsto (fun y => (J' y : ℂ)) (cornerFilter 2) (𝓝 ((1 : ℝ) : ℂ)) := by
    have := (hcont.tendsto (-1)).comp hc.2.2.2.2
    simpa [Function.comp_def, hmir] using this
  have hdet := sl2_det h
  have h10 : h 1 0 = 0 := by
    by_contra hne
    have T := (Complex.continuous_im.tendsto _).comp (tendsto_sl2_smul_of_im_atTop h L1 hne)
    have := idealVertex_neBot 1
    exact not_tendsto_nhds_of_tendsto_atTop hh1 _ T
  rw [h10, mul_zero, sub_zero] at hdet
  have h11 : h 1 1 ≠ 0 := right_ne_zero_of_mul (hdet.trans_ne one_ne_zero)
  have h01 : h 0 1 = 0 := by
    have := idealVertex_neBot 0
    have e := tendsto_nhds_unique (tendsto_sl2_smul h L0 (by rwa [h10, zero_mul, zero_add])) hh0
    have e' : (h 0 0 * 0 + h 0 1) / (h 1 0 * 0 + h 1 1) = 0 := by exact_mod_cast e
    simp only [h10, mul_zero, zero_add, div_eq_zero_iff] at e'
    exact e'.resolve_right h11
  have h00 : h 0 0 = -h 1 1 := by
    have := idealVertex_neBot 2
    have e := tendsto_nhds_unique (tendsto_sl2_smul h L2 (by rwa [h10, zero_mul, zero_add])) hh2
    have e' : (h 0 0 * 1 + h 0 1) / (h 1 0 * 1 + h 1 1) = -1 := by exact_mod_cast e
    simp only [h10, h01, mul_one, add_zero, zero_add] at e'
    rw [div_eq_iff h11] at e'
    linarith
  rw [h00] at hdet
  nlinarith [sq_nonneg (h 1 1)]

/-- So the projection of the level two sphere, put in normal position on a face and mirrored, is
not an admissible one. -/
theorem exists_not_preservesFaceOrder :
    ∃ q : ℍ → twicePuncturedPlane, ¬ PreservesFaceOrder planeTriangulation q := by
  have hc := isStandardFace_triNorm_smul (vecDet3_tileVec 0 0) (coe_tileChart_eq_kleinTri 0 0)
  set M := triNorm _ _ _ (vecDet3_tileVec 0 0)
  refine ⟨fun z => planeProj (M⁻¹ • UpperHalfPlane.mk ⟨-z.re, z.im⟩ z.im_pos),
    not_preservesFaceOrder_mirror planeTriangulation (f := 0) (J := fun y => M • tileChart 0 y)
      (p := fun z => planeProj (M⁻¹ • z)) ⟨(continuous_const_smul M).comp (continuous_tileChart 0),
        fun y => ?_⟩ hc fun z w h => ?_⟩
  · show planeProj (M⁻¹ • M • tileChart 0 y) = _
    rw [inv_smul_smul]
    exact congrArg spherePlaneHomeo (sphereProjFun_tileChart 0 y)
  · have e : UpperHalfPlane.mk ⟨-w.re, w.im⟩ w.im_pos = z := by
      refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
      · simpa using congrArg (fun u : ℂ => -u.re) h
      · simpa using congrArg Complex.im h
    simp only [e]

/-- The figure eight is the closed geodesic of its class. -/
theorem isGeodesicRepresentative_figureEight :
    IsGeodesicRepresentative planeProj figureEight figureEight := by
  have hne : Real.log (farFoot : ℝ) ≠ 0 := fun h => period_pos.ne' (by rw [h, mul_zero])
  refine ⟨.refl _, toAxis, 2 * Real.log (farFoot : ℝ), period_pos, fun s => ?_⟩
  rw [show Circle.exp (2 * Real.pi * s) = AddCircle.homeomorphCircle period_pos.ne'
    ((2 * Real.log (farFoot : ℝ) * s : ℝ) : AddCircle (2 * Real.log (farFoot : ℝ))) by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      congr 1
      field_simp]
  simp [figureEight, radialPoint_zero]
  exact periodic_axisProj.lift_coe _

/-- The deck transformations and feet of the two halves of an auxiliary curve of the figure
eight. -/
theorem mem_auxiliaryTwists_figureEight {x y : ℝ} (hx : x = 1 ∨ x = -1 ∨ x = -(farFoot : ℝ))
    (hy : y = 1 ∨ y = -1 ∨ y = -(farFoot : ℝ)) (hx1 : x = 1) {Rl : {R : ℝ // 0 < R}}
    (hRl : Rl = nearFoot ∨ Rl = farFoot) (hyl : y = -(Rl : ℝ)) :
    Real.log Rl ∈ auxiliaryTwists incl planeProj (fun _ : Unit => figureEight) () (endLoop x hx)
      (endLoop y hy) := by
  obtain ⟨k, hk, hper, l, hl0, hl1, hl⟩ := endLoop_spec hx
  obtain ⟨k', hk', hper', l', hl0', hl1', hl'⟩ := endLoop_spec hy
  obtain ⟨m, hm0, hm1, hm⟩ := exists_axis_lift
  refine ⟨fun _ => figureEight, fun _ => isGeodesicRepresentative_figureEight, toAxis,
    axisPoint 0, fun r => axis_mem r, ⟨dil (Real.log (farFoot : ℝ)), 2 * Real.log (farFoot : ℝ),
      period_pos, ⟨FigureEight.planeProj_dil, m, hm0, hm1, hm⟩,
      fun w => dil_smul_coe _ w⟩,
    parabolicAt x k, parabolicAt y k', nearFoot, Rl, ⟨hper, l, hl0, hl1, hl⟩, ?_,
    ⟨hper', l', hl0', hl1', hl'⟩, ?_, isSeamFoot_figureEight (Or.inl rfl) _ (Or.inl rfl),
    isSeamFoot_figureEight (Or.inr rfl) _ hRl, by simp [nearFoot]⟩
  · subst hx1
    refine ⟨by simp [parabolicAt, nearFoot], ?_⟩
    simp [parabolicAt]
    nlinarith [mul_self_pos.2 hk]
  · subst hyl
    refine ⟨by simp [parabolicAt], ?_⟩
    simp [parabolicAt]
    nlinarith [mul_pos (mul_self_pos.2 hk') Rl.2]

/-- **The twist of an auxiliary curve**: out to the puncture at the foot `1` on the right and to
that at the foot `3 + 2√2` on the left, the left side has moved forward, so the twist is the
positive number `log (3 + 2√2)` and no other. -/
theorem auxiliaryTwists_figureEight :
    auxiliaryTwists incl planeProj (fun _ : Unit => figureEight) ()
      (endLoop 1 (Or.inl rfl)) (endLoop (-(farFoot : ℝ)) (Or.inr (Or.inr rfl))) =
        {Real.log (3 + 2 * √2)} :=
  have h := mem_auxiliaryTwists_figureEight (Or.inl rfl) (Or.inr (Or.inr rfl)) rfl
    (Or.inr rfl) rfl
  Set.ext fun _ => ⟨fun ht => auxiliaryTwists_eq isPuncturedSurface_incl
    (hp := isFiniteAreaUniformization_planeProj) (hp' := isFiniteAreaUniformization_planeProj) rfl
    ht h, fun ht => Set.mem_singleton_iff.1 ht ▸ h⟩

/-- **Another auxiliary curve**: out to the puncture at the foot `1` on both sides, it has the
twist `0`, which differs by half the length of the curve. -/
theorem auxiliaryTwists_figureEight_near :
    auxiliaryTwists incl planeProj (fun _ : Unit => figureEight) ()
      (endLoop 1 (Or.inl rfl)) (endLoop (-1) (Or.inr (Or.inl rfl))) = {0} := by
  have h := mem_auxiliaryTwists_figureEight (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl
    (Rl := nearFoot) (Or.inl rfl) (by simp [nearFoot])
  rw [show Real.log (nearFoot : ℝ) = 0 by simp [nearFoot]] at h
  exact Set.ext fun _ => ⟨fun ht => auxiliaryTwists_eq isPuncturedSurface_incl
    (hp := isFiniteAreaUniformization_planeProj) (hp' := isFiniteAreaUniformization_planeProj) rfl
    ht h, fun ht => Set.mem_singleton_iff.1 ht ▸ h⟩

/-- **The halves lie on the two sides**: one loop cannot be both of them. -/
theorem auxiliaryTwists_same {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    (ι : S → Sbar) {p : ℍ → S} (hp : IsFiniteAreaUniformization p) (c : κ → C(Circle, S)) (i : κ)
    (a : C(Circle, S)) : auxiliaryTwists ι p c i a a = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro τ ⟨γ, -, g, z, -, -, δr, δl, Rr, Rl, ⟨hqr, l, hl0, hl1, hl⟩, hfr, ⟨hql, m, hm0, hm1, hm⟩,
    hfl, -⟩
  obtain ⟨Δ, hΔ⟩ := hp.1
  have cov : IsCoveringMap fun w => p (g • w) :=
    (isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2).comp_homeomorph (Homeomorph.smul g)
  have h1 := congrFun (cov.eq_of_comp_eq l.continuous m.continuous
    (funext fun s => (hl s).trans (hm s).symm) 0 (hl0.trans hm0.symm)) 1
  rw [hl1, hm1] at h1
  have h2 : (fun w : ℍ => δr • w) = fun w : ℍ => δl • w := cov.eq_of_comp_eq
    (continuous_const_smul δr) (continuous_const_smul δl)
    (funext fun w => (hqr w).trans (hql w).symm) z h1
  have := hfl.of_smul_eq (δ' := δr) (Or.inl fun w => congrFun h2 w)
  linarith [this.2, hfr.2]

/-- On the figure eight. -/
theorem auxiliaryTwists_figureEight_same :
    auxiliaryTwists incl planeProj (fun _ : Unit => figureEight) ()
      (endLoop 1 (Or.inl rfl)) (endLoop 1 (Or.inl rfl)) = ∅ :=
  auxiliaryTwists_same _ isFiniteAreaUniformization_planeProj _ _ _



/-- **The curve directs its sides**: in one covering the halves cannot change their places. -/
theorem auxiliaryTwists_swap {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {p : ℍ → S} (hp : IsFiniteAreaUniformization p) {c : κ → C(Circle, S)} {i : κ}
    {aR aL : C(Circle, S)} {t : ℝ} (ht : t ∈ auxiliaryTwists ι p c i aR aL) :
    auxiliaryTwists ι p c i aL aR = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro t' ⟨γ', -, a', z', -, ⟨δ₀', L', hL', hδ₀', hdil'⟩, δr', δl', Rr', Rl', hr', hrf', -⟩
  obtain ⟨γ, -, a, z, -, ⟨δ₀, L, hL, hδ₀, hdil⟩, δr, δl, Rr, Rl, -, -, hl, hlf, -⟩ := ht
  obtain ⟨Δ, hΔ⟩ := hp.1
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2
  obtain ⟨l₀, hl₀, -, hl₀'⟩ := hδ₀.2
  obtain ⟨m₀, hm₀, -, hm₀'⟩ := hδ₀'.2
  have e₁ : p (a • l₀ 0) = c i 1 := by
    simpa only [mul_zero, Circle.exp_zero] using hl₀' 0
  have e₂ : p (a' • m₀ 0) = c i 1 := by
    simpa only [mul_zero, Circle.exp_zero] using hm₀' 0
  rw [hl₀] at e₁
  rw [hm₀] at e₂
  obtain ⟨σ, hσ, hσz⟩ := (hΔ.2.2.2 _ _).1 (e₁.trans e₂.symm)
  -- the change between the two coordinates
  set A := (σ * a)⁻¹ * a' with hA
  have hAp : ∀ w, p (a • A • w) = p (a' • w) := fun w => by
    rw [← hΔ.apply_smul hσ (a • A • w), hA, ← mul_smul, ← mul_smul, mul_inv_cancel_left]
  have hAz : A • z' = z := by
    rw [hA, mul_smul, inv_smul_eq_iff, mul_smul, hσz]
  have key : ∀ {d : C(Circle, S)} {δ δ' : SL(2, ℝ)},
      IsDeckOfLoop (fun w => p (a • w)) d z δ → IsDeckOfLoop (fun w => p (a' • w)) d z' δ' →
      ∀ w : ℍ, (A * δ') • w = (δ * A) • w := by
    rintro d δ δ' ⟨hδ, l, hl0, hl1, hld⟩ ⟨hδ', m, hm0, hm1, hmd⟩ w
    have cov' : IsCoveringMap fun w => p (a • w) := cov.comp_homeomorph (Homeomorph.smul a)
    have h1 := congrFun (cov'.eq_of_comp_eq l.continuous
      ((continuous_const_smul A).comp m.continuous)
      (funext fun s => (hld s).trans ((hmd s).symm.trans (hAp _).symm)) 0
      (hl0.trans (by rw [Function.comp_apply, hm0, hAz]))) 1
    rw [hl1, Function.comp_apply, hm1] at h1
    have h2 := congrFun (cov'.eq_of_comp_eq ((continuous_const_smul A).comp
      (continuous_const_smul δ')) ((continuous_const_smul δ).comp (continuous_const_smul A))
      (funext fun w => (hAp _).trans ((hδ' w).trans ((hAp w).symm.trans (hδ _).symm))) z'
      (by simp only [Function.comp_apply, hAz, h1])) w
    simpa only [mul_smul, Function.comp_apply] using h2
  have hdiag := diagonal_of_intertwine (Real.one_lt_exp_iff.2 hL) (Real.one_lt_exp_iff.2 hL')
    (entries_of_smul_eq_mul hdil) (entries_of_smul_eq_mul hdil') (key hδ₀ hδ₀')
  have h := (foot_of_intertwine hdiag (key hl hr') hlf).1
  linarith [hrf'.2]

/-- On the figure eight. -/
theorem auxiliaryTwists_figureEight_swap :
    auxiliaryTwists incl planeProj (fun _ : Unit => figureEight) ()
      (endLoop (-(farFoot : ℝ)) (Or.inr (Or.inr rfl))) (endLoop 1 (Or.inl rfl)) = ∅ :=
  auxiliaryTwists_swap isFiniteAreaUniformization_planeProj
    (auxiliaryTwists_figureEight.symm.subset rfl)

/-- The matrix `period` is, as a map, the translation along the axis. -/
theorem period_smul (z : ℍ) :
    period • z = toAxis • dil (Real.log (farFoot : ℝ)) • toAxis⁻¹ • z :=
  FigureEight.period_smul z

/-- The length of the closed geodesic, `2 log (3 + 2√2)`: twice the distance between the feet, so
the two twist values found on it differ by half the length. -/
theorem lengthFunction_figureEight :
    FiniteAreaSpace.lengthFunction figureEight
        (FiniteAreaSpace.mk _ isFiniteAreaUniformization_planeProj) =
      2 * Real.log (3 + 2 * √2) := by
  set P := 2 * Real.log (farFoot : ℝ) with hP
  let D : SL(2, ℝ) := toAxis * dil (Real.log (farFoot : ℝ)) * toAxis⁻¹
  have hDz : ∀ z : ℍ, D • z = toAxis • dil (Real.log (farFoot : ℝ)) • toAxis⁻¹ • z := fun z => by
    simp only [D, mul_smul]
  have hD : ∀ z, planeProj (D • z) = planeProj z := fun z => by
    rw [hDz, ← period_smul]
    exact congrArg spherePlaneHomeo (sphereProjFun_smul period z)
  let l₀ : C(ℝ, ℍ) := ⟨fun s => toAxis • axisPoint (P * s),
    (continuous_const_smul toAxis).comp ((isometry_vertical_line 0).continuous.comp (by fun_prop))⟩
  have hl₀ : ∀ s : ℝ, planeProj (l₀ s) = figureEight (Circle.exp (2 * Real.pi * s)) := fun s => by
    have e : AddCircle.homeomorphCircle period_pos.ne' ((P * s : ℝ) : AddCircle P) =
        Circle.exp (2 * Real.pi * s) := by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      congr 1
      have : Real.log (farFoot : ℝ) ≠ 0 := fun h => period_pos.ne' (by rw [h, mul_zero])
      rw [hP]
      field_simp
    rw [← e]
    simp [figureEight, l₀]
    exact (periodic_axisProj.lift_coe _).symm
  have hdist : ∀ z, P ≤ dist z (D • z) := fun z => by
    rw [hDz, ← dist_smul toAxis⁻¹ z, inv_smul_smul]
    refine le_trans (le_of_eq ?_) (dist_log_im_le _ _)
    rw [Real.dist_eq, ← coe_im (dil _ • _), dil_smul_coe, Complex.im_ofReal_mul, coe_im,
      Real.log_mul (Real.exp_ne_zero _) (toAxis⁻¹ • z).im_ne_zero, Real.log_exp, abs_sub_comm]
    simp [hP, abs_of_pos period_pos]
  have hmem : P ∈ FiniteAreaSpace.straightenedLengths planeProj figureEight := by
    refine ⟨figureEight, l₀, .refl _, hl₀, ?_⟩
    show P = dist (toAxis • axisPoint (P * 0)) (toAxis • axisPoint (P * 1))
    rw [dist_smul, dist_of_re_eq (by rfl)]
    simp [axisPoint, Real.dist_eq, hP, abs_of_pos period_pos]
  rw [lengthFunction_mk isFiniteAreaUniformization_planeProj,
    show 2 * Real.log (3 + 2 * √2) = P from rfl]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ hmem) (le_csInf ⟨_, hmem⟩ ?_)
  · rintro _ ⟨-, -, -, -, rfl⟩
    exact dist_nonneg
  · rintro _ ⟨c', l, hc, hl, rfl⟩
    have hstep : l₀ 1 = D • l₀ 0 := by
      show toAxis • axisPoint (P * 1) = D • toAxis • axisPoint (P * 0)
      rw [hDz, inv_smul_smul]
      congr 1
      refine UpperHalfPlane.ext ?_
      rw [dil_smul_coe, coe_axisPoint, coe_axisPoint]
      simp [hP]
    obtain ⟨ε, hε⟩ := exists_conj_of_homotopic isFiniteAreaUniformization_planeProj D hD hc l₀ hl₀
      hstep l hl
    calc P ≤ dist (ε⁻¹ • l 0) (D • ε⁻¹ • l 0) := hdist _
      _ = dist (l 0) (l 1) := by rw [← dist_smul ε, smul_inv_smul, ← hε]

/-- In a covering of the surface by the plane every deck transformation is that of a loop at any
given point. -/
theorem exists_isDeckOfLoop {S : Type*} [TopologicalSpace S] {q : ℍ → S} (cov : IsCoveringMap q)
    (z : ℍ) (δ : SL(2, ℝ)) (hδ : ∀ w, q (δ • w) = q w) :
    ∃ d : C(Circle, S), IsDeckOfLoop q d z δ := by
  set ρ := PathConnectedSpace.somePath z (δ • z)
  set f : ℝ → S := fun s => q (ρ.extend s) with hf
  have hper : f 0 = f 1 := by
    simp only [hf, ρ.extend_zero, ρ.extend_one]
    exact (hδ z).symm
  have hfc : Continuous f := cov.continuous.comp ρ.continuous_extend
  let d : C(Circle, S) :=
    ⟨fun w => AddCircle.liftIco (1 : ℝ) 0 f ((AddCircle.homeomorphCircle one_ne_zero).symm w),
      (AddCircle.liftIco_zero_continuous hper hfc.continuousOn).comp
        (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.continuous⟩
  have hd : ∀ s : ℝ, d (Circle.exp (2 * Real.pi * s)) = AddCircle.liftIco (1 : ℝ) 0 f s := by
    intro s
    have e : AddCircle.homeomorphCircle (one_ne_zero (α := ℝ)) (s : AddCircle (1 : ℝ)) =
        Circle.exp (2 * Real.pi * s) := by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    simp only [d, ContinuousMap.coe_mk, ← e, Homeomorph.symm_apply_apply]
  obtain ⟨l, ⟨hl0, hl⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    ⟨fun s : ℝ => d (Circle.exp (2 * Real.pi * s)), by fun_prop⟩ 0 z (by
      show q z = d (Circle.exp (2 * Real.pi * 0))
      rw [hd, AddCircle.liftIco_coe_apply (by simp)]
      simp [hf, ρ.extend_zero])
  have hl' : ∀ s : ℝ, q (l s) = d (Circle.exp (2 * Real.pi * s)) := fun s => congrFun hl s
  have heq := cov.eqOn_of_comp_eqOn isPreconnected_Icc l.continuous.continuousOn
    ρ.continuous_extend.continuousOn (fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) => by
      show q (l s) = q (ρ.extend s)
      rw [hl', hd]
      rcases hs.2.lt_or_eq with h | rfl
      · rw [AddCircle.liftIco_coe_apply (by simpa using ⟨hs.1, h⟩)]
      · have e : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
          rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
        rw [e, AddCircle.liftIco_coe_apply (by simp)]
        exact hper)
    (Set.left_mem_Icc.2 zero_le_one) (by rw [hl0, ρ.extend_zero])
  exact ⟨d, hδ, l, hl0, by rw [heq (Set.right_mem_Icc.2 zero_le_one), ρ.extend_one], hl'⟩

/-- The translation of a loop along an axis is its length. -/
theorem lengthFunction_eq_of_deck {S : Type*} [TopologicalSpace S] [T2Space S] {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) {c : C(Circle, S)} {g δ : SL(2, ℝ)} {z : ℍ} {L : ℝ}
    (hL : 0 < L) (hδ : IsDeckOfLoop (fun w => p (g • w)) c z δ)
    (hdil : ∀ w : ℍ, ((δ • w : ℍ) : ℂ) = (Real.exp L : ℂ) * w) :
    FiniteAreaSpace.lengthFunction c (FiniteAreaSpace.mk p hp) = L := by
  obtain ⟨Δ, hΔ⟩ := hp.1
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2
  obtain ⟨hper, m, hm0, hm1, hm⟩ := hδ
  have hd : ∀ w : ℍ, δ • w = dil (L / 2) • w := fun w => UpperHalfPlane.ext (by
    rw [hdil, dil_smul_coe, mul_div_cancel₀ _ two_ne_zero])
  obtain ⟨σ, hσ, hσz⟩ := (hΔ.2.2.2 (g • z) (g • δ • z)).1 (hper z).symm
  have hσw : ∀ w : ℍ, σ • g • w = g • dil (L / 2) • w := fun w => by
    have h := congrFun (cov.eq_of_comp_eq ((continuous_const_smul σ).comp (continuous_const_smul g))
      ((continuous_const_smul g).comp (continuous_const_smul δ))
      (funext fun w => (hΔ.apply_smul hσ _).trans (hper w).symm) z hσz) w
    rw [← hd]
    exact h
  let l₀ : C(ℝ, ℍ) := ⟨fun s => g • m s, (continuous_const_smul g).comp m.continuous⟩
  have hstep : l₀ 1 = σ • l₀ 0 := by
    show g • m 1 = σ • g • m 0
    rw [hm1, hm0, hσz]
  obtain ⟨γ, hγ, hγl⟩ := hΔ.exists_geodesic_loop (l := l₀) (fun s => hm s) hσ hstep.symm hσw
  let l₁ : C(ℝ, ℍ) := ⟨fun s => g • radialPoint ⟨Real.exp (L * s), Real.exp_pos _⟩ 0,
    (continuous_const_smul g).comp (by
      simp only [radialPoint_zero, Real.log_exp]
      exact (isometry_vertical_line 0).continuous.comp (by fun_prop))⟩
  have hmem : L ∈ FiniteAreaSpace.straightenedLengths p c := by
    refine ⟨γ, l₁, hγ, fun s => (hγl s).symm, ?_⟩
    show L = dist (g • radialPoint ⟨Real.exp (L * 0), _⟩ 0)
      (g • radialPoint ⟨Real.exp (L * 1), _⟩ 0)
    rw [dist_smul, radialPoint_zero, radialPoint_zero, dist_of_re_eq (by rfl)]
    simp [axisPoint, Real.dist_eq, abs_of_pos hL]
  have hdist : ∀ w, L ≤ dist w (σ • w) := fun w => by
    rw [show σ • w = g • dil (L / 2) • g⁻¹ • w by rw [← hσw, smul_inv_smul],
      ← dist_smul g⁻¹ w, inv_smul_smul]
    refine le_trans (le_of_eq ?_) (dist_log_im_le _ _)
    rw [Real.dist_eq, ← coe_im (dil _ • _), dil_smul_coe, Complex.im_ofReal_mul, coe_im,
      Real.log_mul (Real.exp_ne_zero _) (g⁻¹ • w).im_ne_zero, Real.log_exp, abs_sub_comm]
    rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, abs_of_pos hL]
  rw [lengthFunction_mk hp]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ hmem) (le_csInf ⟨_, hmem⟩ ?_)
  · rintro _ ⟨-, -, -, -, rfl⟩
    exact dist_nonneg
  · rintro _ ⟨c', l, hc, hl, rfl⟩
    obtain ⟨ε, hε⟩ := exists_conj_of_homotopic hp σ (fun w => hΔ.apply_smul hσ w) hc l₀
      (fun s => hm s) hstep l hl
    calc L ≤ dist (ε⁻¹ • l 0) (σ • ε⁻¹ • l 0) := hdist _
      _ = dist (l 0) (l 1) := by rw [← dist_smul ε, smul_inv_smul, ← hε]

/-- **A full turn adds the length**: with the same right half, the left half carried once around
the curve makes an auxiliary curve with the twist greater by exactly the length of the curve, so
by `2π` in the angle: a twist is no number modulo the length. -/
theorem auxiliaryTwists_fullTurn {S Sbar κ : Type*} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {p : ℍ → S} (hp : IsFiniteAreaUniformization p)
    {c : κ → C(Circle, S)} {i : κ} {aR aL : C(Circle, S)} {t : ℝ}
    (ht : t ∈ auxiliaryTwists ι p c i aR aL) :
    ∃ aL' : C(Circle, S),
      t + FiniteAreaSpace.lengthFunction (c i) (FiniteAreaSpace.mk p hp) ∈
        auxiliaryTwists ι p c i aR aL' := by
  obtain ⟨γ, hγ, g, z, hg, ⟨δ, L, hL, hδ, hdil⟩, δr, δl, Rr, Rl, hr, hfr, hl, hfl, hsr, hsl, e⟩ :=
    ht
  rw [lengthFunction_eq_of_deck hp hL hδ hdil]
  set D := dil (L / 2)
  have hd : ∀ w : ℍ, δ • w = D • w := fun w => UpperHalfPlane.ext (by
    rw [hdil, dil_smul_coe, mul_div_cancel₀ _ two_ne_zero])
  have hD : ∀ w, p (g • D • w) = p (g • w) := fun w => by rw [← hd]; exact hδ.1 w
  have hD' : ∀ w, p (g • D⁻¹ • w) = p (g • w) := fun w => by
    rw [← hD (D⁻¹ • w), smul_inv_smul]
  obtain ⟨Δ, hΔ⟩ := hp.1
  have cov := (isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2).comp_homeomorph
    (Homeomorph.smul g)
  obtain ⟨aL', hl'⟩ := exists_isDeckOfLoop cov z (D * δl * D⁻¹) fun w => by
    show p (g • (D * δl * D⁻¹) • w) = p (g • w)
    rw [mul_smul, mul_smul, hD]
    exact (hl.1 _).trans (hD' w)
  let Rl' : {R : ℝ // 0 < R} := ⟨Real.exp L * Rl, mul_pos (Real.exp_pos _) Rl.2⟩
  have hrad : ∀ s, radialPoint Rl' s = D • radialPoint Rl s := fun s => by
    simp only [D, dil_smul_radialPoint, Rl', mul_div_cancel₀ L two_ne_zero]
  refine ⟨aL', γ, hγ, g, z, hg, ⟨δ, L, hL, hδ, hdil⟩, δr, D * δl * D⁻¹, Rr, Rl', hr, hfr, hl',
    ?_, hsr, ?_, by
      rw [Real.log_mul (Real.exp_ne_zero _) Rl.2.ne', Real.log_exp, e]; ring⟩
  · obtain ⟨h1, h2⟩ := hfl
    obtain ⟨e00, e01, e10, e11⟩ : (D * δl * D⁻¹) 0 0 = δl 0 0 ∧
        (D * δl * D⁻¹) 0 1 = Real.exp L * δl 0 1 ∧ (D * δl * D⁻¹) 1 0 = δl 1 0 / Real.exp L ∧
        (D * δl * D⁻¹) 1 1 = δl 1 1 := by
      have h : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) := by rw [← Real.exp_add]; ring_nf
      have h' := (Real.exp_pos (L / 2)).ne'
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [D, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
          Matrix.vecMul, dotProduct, Fin.sum_univ_two, dil_apply, Real.exp_neg, h] <;> field_simp
    refine ⟨?_, ?_⟩
    · rw [e10, e01]
      show _ * (Real.exp L * (Rl : ℝ)) ^ 2 = _
      field_simp
      linear_combination h1
    · rw [e10, e00, e11, div_mul_eq_mul_div, mul_div_assoc']
      exact div_pos h2 (Real.exp_pos L)
  · rcases hsl with ⟨hinj, hfree, v, hv, htend⟩ | ⟨M, hM, hinj, hfree, ⟨h, hh, hh'⟩, hback⟩
    · refine Or.inl ⟨?_, fun s hs => ?_, v, hv, ?_⟩
      · simpa only [hrad, hD] using hinj
      · simpa only [hrad, hD] using hfree s hs
      · simpa only [hrad, hD] using htend
    · refine Or.inr ⟨M, hM, ?_, fun s hs => ?_, ⟨D * h, fun r => ?_, fun s => ?_⟩, ?_⟩
      · simpa only [hrad, hD] using hinj
      · simpa only [hrad, hD] using hfree s hs
      · simpa only [mul_smul, hD] using hh r
      · rw [mul_smul, hh', hrad]
      · simpa only [hrad, hD] using hback

/-- An oriented twist coordinate is, as a length, one of the displacements at every point. -/
theorem mem_twistValues {S Sbar F E κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {T : Surface.IdealTriangulation S F E} {c : κ → C(Circle, S)} {i : κ}
    {aR aL : C(Circle, S)} {τ : FiniteAreaSpace S → ℝ}
    (hτ : IsOrientedTwistFunction ι T c i aR aL τ) (x : FiniteAreaSpace S) :
    twistLength (c i) τ x ∈ twistValues ι T c i x :=
  FurtherTheory.IsOrientedTwistFunction.mem_twistValues hτ x

/-- **Link.** The twist coordinate of an oriented surface is the twist angle of its two halves. -/
theorem isTwistAngle_of_oriented {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {o : Set (OpenPartialHomeomorph S ℂ)} {c : κ → C(Circle, S)} {i : κ}
    {aR aL : C(Circle, S)} {τ : FiniteAreaSpace S → ℝ}
    (h : IsOrientedTwistFunction ι o c i aR aL τ) : IsTwistAngle ι c i aR aL τ :=
  FurtherTheory.IsOrientedTwistFunction.isTwistAngle h

/-- **The orientation belongs to the auxiliary curve**: a twist coordinate is that of the oriented
surface as soon as, at every point, some covering keeping the orientation has seams for the two
halves. -/
theorem isOrientedTwistFunction_iff {S Sbar κ : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {o : Set (OpenPartialHomeomorph S ℂ)}
    (ho : FurtherTheory.IsOrientedAtlas o)
    {c : κ → C(Circle, S)} {i : κ} {aR aL : C(Circle, S)} {τ : FiniteAreaSpace S → ℝ} :
    IsOrientedTwistFunction ι o c i aR aL τ ↔ IsTwistAngle ι c i aR aL τ ∧
      ∀ x, ∃ p hp, FiniteAreaSpace.mk p hp = x ∧
        (∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) ∧
        (auxiliaryTwists ι p c i aR aL).Nonempty := by
  refine ⟨fun h => ⟨isTwistAngle_of_oriented h, fun x => ?_⟩,
    fun ⟨hτ, h⟩ => ⟨hτ.1, hτ.2.1, ho, hτ.2.2.1, fun x => ?_⟩⟩
  · obtain ⟨p, hp, hpx, hord, ht⟩ := (Set.ext_iff.1 (h.2.2.2.2 x) _).2 rfl
    exact ⟨p, hp, hpx, hord, _, ht⟩
  · obtain ⟨p, hp, hpx, hord, t, ht⟩ := h x
    refine Set.ext fun u => ⟨?_, ?_⟩
    · rintro ⟨q, hq, hqx, -, hu⟩
      exact (hτ.2.2.2 x).subset ⟨q, hq, hqx, hu⟩
    · rintro rfl
      exact ⟨p, hp, hpx, hord, Set.mem_singleton_iff.1
        ((hτ.2.2.2 x).subset ⟨p, hp, hpx, ht⟩) ▸ ht⟩

/-- **The foot and the side**: the matrix fixing `1` and `4` has its foot at `2`, at no other
height, and its fixed points are on the right only. -/
theorem isFootOf_example :
    ∀ δ : SL(2, ℝ), δ 0 0 = 5 / 2 → δ 0 1 = -2 → δ 1 0 = 1 / 2 → δ 1 1 = 0 →
      IsFootOf δ 1 ⟨2, two_pos⟩ ∧ ¬ IsFootOf δ (-1) ⟨2, two_pos⟩ ∧
        ∀ R, IsFootOf δ 1 R → (R : ℝ) = 2 := by
  intro δ h00 h01 h10 h11
  refine ⟨⟨by rw [h10, h01]; norm_num, by rw [h00, h10, h11]; norm_num⟩, fun h => ?_, fun R h => ?_⟩
  · have := h.2
    rw [h00, h10, h11] at this
    norm_num at this
  · have := h.1
    rw [h10, h01] at this
    nlinarith [R.2]

/-- **The deck transformation of a loop**: in the annulus `ℍ / e²` the core, run upwards, has the
translation by `e²` at `i` and not that by `e⁻²`. -/
theorem isDeckOfLoop_annulus :
    IsDeckOfLoop (fun w : ℍ => Circle.exp (Real.pi * Real.log ‖(w : ℂ)‖))
        (ContinuousMap.id Circle) UpperHalfPlane.I (dil 1) ∧
      ¬ IsDeckOfLoop (fun w : ℍ => Circle.exp (Real.pi * Real.log ‖(w : ℂ)‖))
        (ContinuousMap.id Circle) UpperHalfPlane.I (dil (-1)) := by
  have hnorm : ∀ (t : ℝ) (w : ℍ), Real.log ‖((dil t • w : ℍ) : ℂ)‖ = 2 * t + Real.log ‖(w : ℂ)‖ :=
    fun t w => by
    rw [dil_smul_coe, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
      Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 w.ne_zero), Real.log_exp]
  refine ⟨⟨fun w => ?_, ⟨fun s => axisPoint (2 * s),
    (isometry_vertical_line 0).continuous.comp (by fun_prop)⟩, ?_, ?_, fun s => ?_⟩, ?_⟩
  · show Circle.exp _ = Circle.exp _
    rw [hnorm, mul_one, mul_add, Circle.exp_add, mul_comm Real.pi 2, Circle.exp_two_pi, one_mul]
  · refine UpperHalfPlane.ext ?_
    show (axisPoint (2 * 0) : ℂ) = _
    simp [coe_axisPoint]
  · refine UpperHalfPlane.ext ?_
    rw [dil_smul_coe]
    show (axisPoint (2 * 1) : ℂ) = _
    simp [coe_axisPoint]
  · show Circle.exp (Real.pi * Real.log ‖(axisPoint (2 * s) : ℂ)‖) = _
    rw [coe_axisPoint, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp, Real.log_exp]
    exact congrArg Circle.exp (by ring)
  rintro ⟨-, l, hl0, hl1, hl⟩
  let f : ℝ → ℝ := fun s => (Real.pi * Real.log ‖(l s : ℂ)‖ - 2 * Real.pi * s) / (2 * Real.pi)
  have hfc : Continuous f := by
    have : Continuous fun s => Real.log ‖(l s : ℂ)‖ :=
      (continuous_norm.comp (UpperHalfPlane.continuous_coe.comp l.continuous)).log
        fun s => norm_ne_zero_iff.2 (l s).ne_zero
    fun_prop
  have hint : ∀ s, ∃ m : ℤ, f s = m := fun s => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hl s)
    exact ⟨m, by simp only [f, hm]; field_simp; ring⟩
  choose m hm using hint
  have hmc : Continuous m := Int.isClosedEmbedding_coe_real.continuous_iff.2 (by
    simpa [Function.comp_def, ← hm] using hfc)
  have e : f 1 = f 0 := by
    rw [hm, hm, PreconnectedSpace.constant inferInstance hmc (y := 0)]
  simp only [f, hl0, hl1, hnorm] at e
  simp at e
  field_simp at e
  linarith [Real.pi_pos]

/-- A point curve has no twist: no closed geodesic is homotopic to a point. -/
theorem not_isTwistAngle_const (w : twicePuncturedPlane)
    (aR aL : C(Circle, twicePuncturedPlane)) (τ : FiniteAreaSpace twicePuncturedPlane → ℝ) :
    ¬ IsTwistAngle incl (fun _ : Unit => ContinuousMap.const Circle w) () aR aL τ :=
  fun h => not_isPantsSystem_const w h.1

/-- A ray that crosses the system is no seam, whatever happens on the other side. -/
theorem not_isSeamFoot_crossing :
    ¬ IsSeamFoot (fun z : ℍ => (z : OnePoint ℍ)) id {radialPoint ⟨1, one_pos⟩ 1} 1
      ⟨1, one_pos⟩ := by
  rintro (⟨-, hfree, -⟩ | ⟨L, -, -, -, ⟨g, hg, -⟩, -⟩)
  · exact hfree 1 one_pos (by simp)
  · have h := MulAction.injective g
      ((show g • radialPoint ⟨1, one_pos⟩ 0 = _ from hg _).trans
        (show g • radialPoint ⟨2, two_pos⟩ 0 = _ from hg _).symm)
    have := congrArg UpperHalfPlane.im h
    rw [(radialPoint_re_im _ 0).2, (radialPoint_re_im _ 0).2] at this
    norm_num at this

/-- Radial points tell their height and their distance. -/
theorem radialPoint_eq {R R' : {R : ℝ // 0 < R}} {s s' : ℝ}
    (h : radialPoint R s = radialPoint R' s') : R = R' ∧ s = s' := by
  have hnorm : ∀ (R : {R : ℝ // 0 < R}) s,
      Complex.normSq (radialPoint R s : ℂ) = (R : ℝ) * R := fun R s => by
    rw [Complex.normSq_apply, coe_re, coe_im, (radialPoint_re_im R s).1, (radialPoint_re_im R s).2,
      Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_pos s
    field_simp
    linear_combination -(R : ℝ) ^ 2 * Real.cosh_sq' s
  have e : (R : ℝ) * R = (R' : ℝ) * R' := by rw [← hnorm R s, ← hnorm R' s', h]
  obtain rfl : R = R' := Subtype.ext ((mul_self_inj R.2.le R'.2.le).1 e)
  exact ⟨rfl, (isometry_radialPoint R).injective h⟩

/-- The first unit of the perpendicular at height one. -/
def unitSegment : Set ℍ :=
  radialPoint ⟨1, one_pos⟩ '' Set.Ioo 0 1

/-- The identity, but the middle point of the segment goes to a point before it. -/
def pinch : ℍ → ℍ :=
  Function.extend (fun _ : Unit => radialPoint ⟨1, one_pos⟩ (1 / 2))
    (fun _ => radialPoint ⟨1, one_pos⟩ (1 / 4)) id

/-- **A seam is simple**: a segment with a double point, free of the system and ending on it at
right angles, is no seam. -/
theorem not_isSeamFoot_pinched :
    ¬ IsSeamFoot (fun z : ℍ => (z : OnePoint ℍ)) pinch unitSegmentᶜ 1 ⟨1, one_pos⟩ := by
  have hid : ∀ {t : ℝ}, t ≠ 1 / 2 →
      pinch (radialPoint ⟨1, one_pos⟩ t) = radialPoint ⟨1, one_pos⟩ t := fun ht =>
    Function.extend_apply' _ _ _ fun ⟨_, h⟩ => ht (radialPoint_eq h).2.symm
  have hmid : pinch (radialPoint ⟨1, one_pos⟩ (1 / 2)) = radialPoint ⟨1, one_pos⟩ (1 / 4) :=
    Function.Injective.extend_apply (fun _ _ _ => rfl) _ _ ()
  have h1 : pinch (radialPoint ⟨1, one_pos⟩ (1 * 1)) ∈ unitSegmentᶜ := by
    rw [mul_one, hid (by norm_num)]
    exact fun ⟨u, hu, h⟩ => hu.2.ne (radialPoint_eq h).2
  rintro (⟨-, hfree, -⟩ | ⟨L, hL, hinj, hfree, ⟨g, hgU, hgs⟩, -⟩)
  · exact hfree 1 one_pos h1
  have hend : pinch (radialPoint ⟨1, one_pos⟩ L) ∈ unitSegmentᶜ := by
    have h := hgU ⟨1, one_pos⟩
    rwa [hgs 0, add_zero, one_mul] at h
  rcases lt_trichotomy L (1 / 2) with hlt | rfl | hgt
  · rw [hid hlt.ne] at hend
    exact hend ⟨L, ⟨hL, hlt.trans (by norm_num)⟩, rfl⟩
  · rw [hmid] at hend
    exact hend ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
  · have : (1 / 2 : ℝ) = 1 / 4 := hinj ⟨by norm_num, hgt⟩ ⟨by norm_num, by linarith⟩ (by
      show pinch (radialPoint _ _) = pinch (radialPoint _ _)
      rw [one_mul, one_mul, hmid, hid (by norm_num)])
    norm_num at this

/-- The identity, but the first unit of the perpendicular at height four runs back along that at
height one. -/
def foldBack : ℍ → ℍ :=
  Function.extend (fun s : Set.Icc (0 : ℝ) 1 => radialPoint ⟨4, four_pos⟩ s)
    (fun s => radialPoint ⟨1, one_pos⟩ (1 - s)) id

/-- **A seam joins two different ends**: a segment that comes back to the side it left from, the
perpendicular at its other end being folded onto it, is no seam. -/
theorem not_isSeamFoot_returning :
    ¬ IsSeamFoot (fun z : ℍ => (z : OnePoint ℍ)) foldBack unitSegmentᶜ 1 ⟨1, one_pos⟩ := by
  have hi : Function.Injective fun s : Set.Icc (0 : ℝ) 1 => radialPoint ⟨4, four_pos⟩ s :=
    fun s t h => Subtype.ext (radialPoint_eq h).2
  have hid : ∀ t, foldBack (radialPoint ⟨1, one_pos⟩ t) = radialPoint ⟨1, one_pos⟩ t := fun t =>
    Function.extend_apply' _ _ _ fun ⟨u, h⟩ => by
      have := congrArg Subtype.val (radialPoint_eq h).1
      norm_num at this
  have h1 : radialPoint ⟨1, one_pos⟩ 1 ∈ unitSegmentᶜ :=
    fun ⟨u, hu, h⟩ => hu.2.ne (radialPoint_eq h).2
  rintro (⟨-, hfree, -⟩ | ⟨L, hL, -, hfree, ⟨g, hgU, hgs⟩, hside⟩)
  · exact hfree 1 one_pos (by rw [hid, one_mul]; exact h1)
  have hend : foldBack (radialPoint ⟨1, one_pos⟩ L) ∈ unitSegmentᶜ := by
    have h := hgU ⟨1, one_pos⟩
    rwa [hgs 0, add_zero, one_mul] at h
  rcases lt_trichotomy L 1 with hlt | rfl | hgt
  · rw [hid] at hend
    exact hend ⟨L, ⟨hL, hlt⟩, rfl⟩
  · refine hside ⟨⟨4, four_pos⟩, fun s hs => ?_⟩
    rw [one_mul, one_mul, hid]
    exact hi.extend_apply (fun u : Set.Icc (0 : ℝ) 1 => radialPoint ⟨1, one_pos⟩ (1 - u)) id ⟨s, hs⟩
  · exact hfree 1 ⟨one_pos, hgt⟩ (by rw [hid, one_mul]; exact h1)

/-- Two numbers just above `a` taken by two functions tending to `a` from above are common. -/
theorem exists_eq_near {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) {L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (h0 : f₁ 0 = f₂ 0) (hp₁ : ∀ s ∈ Set.Ioo 0 L₁, f₁ 0 < f₁ s)
    (hp₂ : ∀ s ∈ Set.Ioo 0 L₂, f₂ 0 < f₂ s) :
    ∃ s ∈ Set.Ioo 0 L₁, ∃ t ∈ Set.Ioo 0 L₂, f₁ s = f₂ t := by
  have hs : L₁ / 2 ∈ Set.Ioo 0 L₁ := ⟨by linarith, by linarith⟩
  have ht : L₂ / 2 ∈ Set.Ioo 0 L₂ := ⟨by linarith, by linarith⟩
  rcases le_total (f₁ (L₁ / 2)) (f₂ (L₂ / 2)) with h | h
  · obtain ⟨t, ⟨ht0, ht1⟩, he⟩ := intermediate_value_Ioc ht.1.le h₂.continuousOn
      (show f₁ (L₁ / 2) ∈ Set.Ioc (f₂ 0) (f₂ (L₂ / 2)) from ⟨h0 ▸ hp₁ _ hs, h⟩)
    exact ⟨_, hs, t, ⟨ht0, ht1.trans_lt ht.2⟩, he.symm⟩
  · obtain ⟨t, ⟨ht0, ht1⟩, he⟩ := intermediate_value_Ioc hs.1.le h₁.continuousOn
      (show f₂ (L₂ / 2) ∈ Set.Ioc (f₁ 0) (f₁ (L₁ / 2)) from ⟨h0.symm ▸ hp₂ _ ht, h⟩)
    exact ⟨t, ⟨ht0, ht1.trans_lt hs.2⟩, _, ht, he⟩

/-- In a hyperbolic surface the perpendiculars on the two sides of a geodesic at one point of the
surface never start along one arc: this would take an isometry of the group reversing the
geodesic, and such an isometry has a fixed point. -/
theorem no_common_germ {S : Type*} [TopologicalSpace S] {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) (g : SL(2, ℝ)) (Rr Rl : {R : ℝ // 0 < R})
    (h0 : p (g • radialPoint Rr 0) = p (g • radialPoint Rl 0))
    (hnear : ∀ η > 0, ∃ s ∈ Set.Ioo 0 η, ∃ t ∈ Set.Ioo 0 η,
      p (g • radialPoint Rr s) = p (g • radialPoint Rl (-t))) : False := by
  obtain ⟨⟨Δ, -, -, hl, hf⟩, -⟩ := hp
  obtain ⟨δ, hδ, he⟩ := (hf _ _).1 h0
  obtain ⟨V, hV, hmem, hinj⟩ := hl.isLocallyInjective (g • radialPoint Rl 0)
  have hc1 : Continuous fun s => δ • g • radialPoint Rr s :=
    (continuous_const_smul δ).comp ((continuous_const_smul g).comp (isometry_radialPoint
        Rr).continuous)
  have hc2 : Continuous fun t : ℝ => g • radialPoint Rl (-t) :=
    (continuous_const_smul g).comp ((isometry_radialPoint Rl).continuous.comp continuous_neg)
  obtain ⟨η₁, hη₁, hb₁⟩ := Metric.mem_nhds_iff.1 (hc1.continuousAt.preimage_mem_nhds (x := 0)
    (hV.mem_nhds (by simpa [he] using hmem)))
  obtain ⟨η₂, hη₂, hb₂⟩ := Metric.mem_nhds_iff.1 (hc2.continuousAt.preimage_mem_nhds (x := 0)
    (hV.mem_nhds (by simpa using hmem)))
  obtain ⟨s, hs, t, ht, hst⟩ := hnear (min η₁ η₂) (lt_min hη₁ hη₂)
  have e : δ • g • radialPoint Rr s = g • radialPoint Rl (-t) := by
    refine hinj (hb₁ ?_) (hb₂ ?_) ?_
    · simpa [abs_of_pos hs.1] using hs.2.trans_le (min_le_left _ _)
    · simpa [abs_of_pos ht.1] using ht.2.trans_le (min_le_right _ _)
    · exact ((hf (g • radialPoint Rr s) _).2 ⟨δ, hδ, rfl⟩).symm.trans hst
  have hst' : s = t := by
    have := congrArg₂ dist e he
    rw [dist_smul, dist_smul, dist_smul, (isometry_radialPoint Rr).dist_eq,
      (isometry_radialPoint Rl).dist_eq] at this
    simpa [Real.dist_eq, abs_of_pos hs.1, abs_of_pos ht.1] using this
  subst hst'
  let M : SL(2, ℝ) := (dil (Real.log (Rl : ℝ) / 2))⁻¹ * (g⁻¹ * δ * g * dil (Real.log (Rr : ℝ) / 2))
  have hdil : ∀ (R : {R : ℝ // 0 < R}) u,
      dil (Real.log (R : ℝ) / 2) • radialPoint ⟨1, one_pos⟩ u = radialPoint R u := fun R u =>
    UpperHalfPlane.ext (by
      rw [dil_smul_coe, show 2 * (Real.log (R : ℝ) / 2) = Real.log R by ring, Real.exp_log R.2,
        coe_radialPoint, coe_radialPoint]
      simp)
  have hM : ∀ u v, δ • g • radialPoint Rr u = g • radialPoint Rl v →
      M • radialPoint ⟨1, one_pos⟩ u = radialPoint ⟨1, one_pos⟩ v := fun u v h => by
    simp only [M, mul_smul, hdil, h, inv_smul_smul]
    rw [inv_smul_eq_iff, hdil]
  have m0 := congrArg UpperHalfPlane.coe (hM 0 0 he)
  have ms := congrArg UpperHalfPlane.coe (hM s (-s) e)
  rw [sl2_smul_coe] at m0 ms
  have hI : (radialPoint ⟨1, one_pos⟩ 0 : ℂ) = Complex.I :=
    Complex.ext (radialPoint_right _).1 (radialPoint_right _).2.1
  rw [hI, div_eq_iff (fun h => by
    have hd := sl2_det M
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    rw [h1, h2] at hd
    simp at hd)] at m0
  have hac : M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0 :=
    ⟨by simpa using congrArg Complex.im m0, by simpa using congrArg Complex.re m0⟩
  have hz : ∀ u, (radialPoint ⟨1, one_pos⟩ u : ℂ) =
      ((Real.tanh u : ℝ) : ℂ) + ((1 / Real.cosh u : ℝ) : ℂ) * Complex.I := fun u =>
    Complex.ext
      (by simpa [-Complex.ofReal_tanh, -Complex.ofReal_cosh] using
        (radialPoint_re_im ⟨1, one_pos⟩ u).1)
      (by simpa [-Complex.ofReal_tanh, -Complex.ofReal_cosh] using
        (radialPoint_re_im ⟨1, one_pos⟩ u).2)
  rw [hz, hz, div_eq_iff (fun h => by
    have hd := sl2_det M
    have h2 := congrArg Complex.im h
    have h1 := congrArg Complex.re h
    simp [(Real.cosh_pos s).ne', -Complex.ofReal_tanh, -Complex.ofReal_cosh] at h1 h2
    rw [h2] at h1
    simp at h1
    rw [h1, h2] at hd
    simp at hd)] at ms
  have hr := congrArg Complex.re ms
  simp [hac.1, hac.2, Real.tanh_neg, Real.cosh_neg, -Complex.ofReal_tanh,
    -Complex.ofReal_cosh] at hr
  have htanh : 0 < Real.tanh s := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hs.1) (Real.cosh_pos s)
  have hsq : Real.tanh s * Real.tanh s + (Real.cosh s)⁻¹ * (Real.cosh s)⁻¹ = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [Real.cosh_sq' s]
  have hM00 : M 0 0 = 0 := by
    have : M 1 1 * Real.tanh s = 0 := by linear_combination hr / 2 - M 1 0 / 2 * hsq
    exact hac.1.trans ((mul_eq_zero.1 this).resolve_right htanh.ne')
  have hM11 : M 1 1 = 0 := hac.1.symm.trans hM00
  have hfix : ∀ ε : ℝ, δ • g • axisPoint ((Real.log (Rl : ℝ) + Real.log (Rr : ℝ)) / 2 + ε) =
      g • axisPoint ((Real.log (Rl : ℝ) + Real.log (Rr : ℝ)) / 2 - ε) := fun ε => by
    have hδM : δ • g • axisPoint ((Real.log (Rl : ℝ) + Real.log (Rr : ℝ)) / 2 + ε) =
        g • dil (Real.log (Rl : ℝ) / 2) • M • (dil (Real.log (Rr : ℝ) / 2))⁻¹ •
          axisPoint ((Real.log (Rl : ℝ) + Real.log (Rr : ℝ)) / 2 + ε) := by
      simp only [M, mul_smul, smul_inv_smul]
    rw [hδM]
    congr 1
    have hrad : ∀ R : {R : ℝ // 0 < R}, ∀ x,
        dil (Real.log (R : ℝ) / 2) • axisPoint x = axisPoint (Real.log (R : ℝ) + x) := fun R x =>
      UpperHalfPlane.ext (by
        rw [dil_smul_coe, coe_axisPoint, coe_axisPoint, Real.exp_add,
          show 2 * (Real.log (R : ℝ) / 2) = Real.log R by ring]
        push_cast; ring)
    have hinv : ∀ R : {R : ℝ // 0 < R}, ∀ x,
        (dil (Real.log (R : ℝ) / 2))⁻¹ • axisPoint x = axisPoint (x - Real.log (R : ℝ)) :=
      fun R x => by rw [inv_smul_eq_iff, hrad, add_sub_cancel]
    have hturn : ∀ x, M • axisPoint x = axisPoint (-x) := fun x => UpperHalfPlane.ext (by
      have hd := sl2_det M
      rw [hM00, hM11, hac.2] at hd
      have h10 : (M 1 0 : ℂ) ≠ 0 := by
        intro h
        have : M 1 0 = 0 := by exact_mod_cast h
        rw [this] at hd
        simp at hd
      rw [sl2_smul_coe, hM00, hM11, hac.2, coe_axisPoint, coe_axisPoint, Real.exp_neg]
      have he0 : ((Real.exp x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
      push_cast [-Complex.ofReal_exp]
      field_simp
      ring_nf
      simp)
    rw [hinv, hturn, hrad]
    congr 1
    ring
  obtain ⟨U, hU, hu, huinj⟩ :=
    hl.isLocallyInjective (g • axisPoint ((Real.log (Rl : ℝ) + Real.log (Rr : ℝ)) / 2))
  have hc3 : Continuous fun ε : ℝ =>
      g • axisPoint ((Real.log (Rl : ℝ) + Real.log (Rr : ℝ)) / 2 + ε) :=
    (continuous_const_smul g).comp ((isometry_vertical_line 0).continuous.comp (by fun_prop))
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 (hc3.continuousAt.preimage_mem_nhds (x := 0)
    (hU.mem_nhds (by simpa using hu)))
  have h1 : g • axisPoint ((Real.log (Rl : ℝ) + Real.log (Rr : ℝ)) / 2 + η / 2) ∈ U :=
    hb (by simp [abs_of_pos hη, hη])
  have h2 : g • axisPoint ((Real.log (Rl : ℝ) + Real.log (Rr : ℝ)) / 2 + -(η / 2)) ∈ U :=
    hb (by simp [abs_of_pos hη, hη])
  have h3 := huinj h1 h2 ((hf _ _).2 ⟨δ, hδ, hfix _⟩)
  have h4 := Real.exp_injective (congrArg UpperHalfPlane.im (MulAction.injective g h3))
  linarith

/-- The free segment: the negative reals above `-1/2`. -/
def freeSegment : Set twicePuncturedPlane :=
  {w | (w : ℂ).im = 0 ∧ -1 / 2 < (w : ℂ).re ∧ (w : ℂ).re < 0}

/-- The point `-1/2`, where the curve meets the segment. -/
def footPoint : twicePuncturedPlane :=
  ⟨((-1 / 2 : ℝ) : ℂ), mem_twicePuncturedPlane.2 ⟨by norm_num, by norm_num⟩⟩

/-- The projection of the foot `1`. -/
theorem axisProj_zero : axisProj 0 = footPoint := by
  refine Subtype.ext ?_
  show (planeProj (toAxis • axisPoint 0) : ℂ) = _
  rw [show axisPoint 0 = radialPoint nearFoot 0 by rw [radialPoint_zero]; simp [nearFoot],
    toAxis_nearFoot, planeProj_axis rfl]
  show ((-(Real.exp _ * Real.exp _) : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ)
  rw [← Real.exp_add, show -0 - Real.log 2 / 2 + (-0 - Real.log 2 / 2) = -Real.log 2 by ring,
    Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- The curve meets the real interval `[-1/2, 0)` only at `-1/2`. -/
theorem re_eq_of_mem_range {w : twicePuncturedPlane} (hw : w ∈ Set.range figureEight)
    (him : (w : ℂ).im = 0) (h0 : (w : ℂ).re < 0) : (w : ℂ).re = -1 / 2 := by
  have hy : 0 < √(-(w : ℂ).re) := Real.sqrt_pos.2 (by linarith)
  have e : planeProj (axisPoint (Real.log √(-(w : ℂ).re))) = w := by
    refine Subtype.ext ((planeProj_axis rfl).trans ?_)
    show ((-(Real.exp _ * Real.exp _) : ℝ) : ℂ) = _
    rw [Real.exp_log hy, Real.mul_self_sqrt (by linarith), neg_neg]
    exact Complex.ext rfl him.symm
  have h := im_eq_of_mem (u := axisPoint (Real.log √(-(w : ℂ).re))) rfl (e.symm ▸ hw)
  change 2 * (Real.exp _ * Real.exp _) = 1 at h
  rw [Real.exp_log hy, Real.mul_self_sqrt (by linarith)] at h
  linarith

/-- **A seam on one side gives no twist**: when the system fills everything but the segment
`(-1/2, 0)`, the geodesic keeps a seam on its right and no displacement between the sides is
defined. -/
theorem exists_seam_right_no_twist :
    ∃ (g : SL(2, ℝ)) (U : Set twicePuncturedPlane) (R : {R : ℝ // 0 < R}),
      (∀ r, planeProj (g • radialPoint r 0) ∈ U) ∧
      IsSeamFoot (S := twicePuncturedPlane) Surface.TwicePuncturedPlane.toSphere
        (fun z => planeProj (g • z)) U 1 R ∧
      twistDisplacements (S := twicePuncturedPlane) Surface.TwicePuncturedPlane.toSphere
        (fun z => planeProj (g • z)) U = ∅ := by
  have hray : ∀ s : ℝ, 0 < s → planeProj (toAxis • radialPoint nearFoot s) ∈ freeSegment := fun s
      hs => by
    have e : (planeProj (toAxis • radialPoint nearFoot s) : ℂ) =
        ((-(Real.exp (-2 * s) / 2) : ℝ) : ℂ) := by
      rw [toAxis_nearFoot, planeProj_axis rfl]
      congr 1
      show -(Real.exp _ * Real.exp _) = _
      rw [← Real.exp_add, show -s - Real.log 2 / 2 + (-s - Real.log 2 / 2) = -2 * s - Real.log 2 by
          ring,
        Real.exp_sub, Real.exp_log two_pos]
    have h1 : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-2 * s)
    refine ⟨by rw [e, Complex.ofReal_im], ?_, ?_⟩ <;> rw [e, Complex.ofReal_re] <;> linarith
  refine ⟨toAxis, freeSegmentᶜ, nearFoot, fun r hmem => ?_, ?_, ?_⟩
  · have := re_eq_of_mem_range (axis_mem r) hmem.1 hmem.2.2
    linarith [hmem.2.1]
  · rcases isSeamFoot_figureEight (Or.inl rfl) nearFoot (Or.inl rfl) with h | h
    · exact Or.inl ⟨h.1, fun s hs => by
        exact not_not.2 (by simpa using hray s hs), h.2.2⟩
    · obtain ⟨L, hL, -, -, ⟨g, hg, he⟩, -⟩ := h
      refine Or.inl ⟨fun s hs t ht hst => ?_, fun s hs => ?_, ?_⟩
      all_goals exact absurd (hg ⟨1, one_pos⟩) (by
        have := he 0
        simp only [add_zero, one_mul] at this
        rw [iUnion_range, this]
        intro hmem
        have h' := hray L hL
        exact absurd (re_eq_of_mem_range hmem h'.1 h'.2.2).symm h'.2.1.ne)
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro τ ⟨Rr, Rl, hr, hl, -⟩
  have hg : ∀ r, planeProj (toAxis • radialPoint r 0) ∈ Set.range figureEight := axis_mem
  have hp := isFiniteAreaUniformization_planeProj
  revert hr hl hg hp
  generalize (planeProj : ℍ → twicePuncturedPlane) = p
  generalize toAxis = g
  intro hr hl hg hp
  have key : ∀ (ε : ℝ) R, IsSeamFoot (S := twicePuncturedPlane) Surface.TwicePuncturedPlane.toSphere
      (fun z => p (g • z))
      freeSegmentᶜ ε R → ∃ L > 0, (∀ s ∈ Set.Ioo 0 L,
        p (g • radialPoint R (ε * s)) ∈ freeSegment) ∧
        (p (g • radialPoint R (ε * 0)) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by
    intro ε R h
    have : ∃ L > 0, ∀ s ∈ Set.Ioo 0 L, p (g • radialPoint R (ε * s)) ∈ freeSegment := by
      rcases h with ⟨-, h, -⟩ | ⟨L, hL, -, h, -⟩
      · exact ⟨1, one_pos, fun s hs => not_not.1 (h s hs.1)⟩
      · exact ⟨L, hL, fun s hs => not_not.1 (h s hs)⟩
    obtain ⟨L, hL, hLs⟩ := this
    refine ⟨L, hL, hLs, ?_⟩
    obtain ⟨⟨Δ, -, -, hloc, -⟩, -⟩ := hp
    have hc : Continuous fun s => (p (g • radialPoint R (ε * s)) : ℂ) :=
      continuous_subtype_val.comp (hloc.continuous.comp ((continuous_const_smul g).comp
        ((isometry_radialPoint R).continuous.comp (by fun_prop))))
    have hcl : (p (g • radialPoint R (ε * 0)) : ℂ) ∈
        {z : ℂ | z.im = 0 ∧ -1 / 2 ≤ z.re ∧ z.re ≤ 0} := by
      have hclosed : IsClosed {z : ℂ | z.im = 0 ∧ -1 / 2 ≤ z.re ∧ z.re ≤ 0} :=
        (isClosed_eq Complex.continuous_im continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_re).inter
            (isClosed_le Complex.continuous_re continuous_const))
      refine hclosed.mem_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
        (show ∀ᶠ s in 𝓝[>] (0 : ℝ), _ from ?_)
      filter_upwards [Ioo_mem_nhdsGT hL] with s hs
      exact ⟨(hLs s hs).1, (hLs s hs).2.1.le, (hLs s hs).2.2.le⟩
    have hw : p (g • radialPoint R (ε * 0)) ∈ Set.range figureEight := by
      rw [mul_zero]; exact hg R
    have hne := (mem_twicePuncturedPlane.1 (p (g • radialPoint R (ε * 0))).2).1
    have hneg : (p (g • radialPoint R (ε * 0)) : ℂ).re < 0 :=
      lt_of_le_of_ne hcl.2.2 fun h => hne (Complex.ext h hcl.1)
    exact Complex.ext (re_eq_of_mem_range hw hcl.1 hneg) hcl.1
  obtain ⟨Lr, hLr, hr, hr0⟩ := key 1 Rr hr
  obtain ⟨Ll, hLl, hl, hl0⟩ := key (-1) Rl hl
  refine no_common_germ hp g Rr Rl ?_ fun η hη => ?_
  · exact Subtype.ext (by simpa using hr0.trans hl0.symm)
  obtain ⟨⟨Δ, -, -, hloc, -⟩, -⟩ := hp
  have hc : ∀ (ε : ℝ) R, Continuous fun s => (p (g • radialPoint R (ε * s)) : ℂ).re := fun ε R =>
    Complex.continuous_re.comp (continuous_subtype_val.comp (hloc.continuous.comp
      ((continuous_const_smul g).comp ((isometry_radialPoint R).continuous.comp (by fun_prop)))))
  obtain ⟨s, hs, t, ht, hst⟩ := exists_eq_near (hc 1 Rr) (hc (-1) Rl)
    (lt_min hLr hη) (lt_min hLl hη) (by rw [hr0, hl0])
    (fun s hs => by rw [hr0]; exact (hr s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩).2.1)
    (fun s hs => by rw [hl0]; exact (hl s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩).2.1)
  refine ⟨s, ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩, t, ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩,
    Subtype.ext (Complex.ext ?_ ?_)⟩
  · simpa using hst
  · have h1 := (hr s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩).1
    have h2 := (hl t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).1
    simp only [one_mul, neg_one_mul] at h1 h2
    rw [h1, h2]

/-! ### The sign -/

/-- **A twist to the right is positive.**  Leave free, in the plane, only the perpendicular ray to
the right at height `1` and the one to the left at height `2`: the left side has moved forward,
and the one displacement is `log 2`, not `-log 2`. -/
theorem twistDisplacements_right :
    twistDisplacements (fun z : ℍ => (z : OnePoint ℍ)) id
      (radialPoint ⟨1, one_pos⟩ '' Set.Ioi 0 ∪ radialPoint ⟨2, two_pos⟩ '' Set.Iio 0)ᶜ =
        {Real.log 2} := by
  have hnorm : ∀ (R : {R : ℝ // 0 < R}) s,
      Complex.normSq (radialPoint R s : ℂ) = (R : ℝ) * R := fun R s => by
    rw [Complex.normSq_apply, coe_re, coe_im, (radialPoint_re_im R s).1, (radialPoint_re_im R s).2,
      Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_pos s
    field_simp
    linear_combination -(R : ℝ) ^ 2 * Real.cosh_sq' s
  have heq : ∀ {R R' : {R : ℝ // 0 < R}} {s s' : ℝ},
      radialPoint R s = radialPoint R' s' → R = R' := fun {R R' s s'} h => by
    have e : (R : ℝ) * R = (R' : ℝ) * R' := by rw [← hnorm R s, ← hnorm R' s', h]
    exact Subtype.ext ((mul_self_inj R.2.le R'.2.le).1 e)
  have hneg : ∀ (R : {R : ℝ // 0 < R}) s, s < 0 → (radialPoint R s).re < 0 := fun R s hs => by
    rw [(radialPoint_re_im R s).1, Real.tanh_eq_sinh_div_cosh]
    exact mul_neg_of_pos_of_neg R.2 (div_neg_of_neg_of_pos (Real.sinh_neg_iff.2 hs) (Real.cosh_pos
        s))
  have hpuncture : ∀ (R : {R : ℝ // 0 < R}) (ε : ℝ), ε ≠ 0 →
      Tendsto (fun s => ((radialPoint R (ε * s) : ℍ) : OnePoint ℍ)) atTop (𝓝 OnePoint.infty) := by
    intro R ε hε
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine (isometry_radialPoint R).antilipschitz.tendsto_cobounded.comp ?_
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    simp only [Real.norm_eq_abs, abs_mul]
    exact tendsto_abs_atTop_atTop.const_mul_atTop (abs_pos.2 hε)
  have hray : ∀ {ε : ℝ} {R : {R : ℝ // 0 < R}}, IsSeamFoot (fun z : ℍ => (z : OnePoint ℍ)) id
      (radialPoint ⟨1, one_pos⟩ '' Set.Ioi 0 ∪ radialPoint ⟨2, two_pos⟩ '' Set.Iio 0)ᶜ ε R →
      ∃ s > 0, radialPoint R (ε * s) ∈
        radialPoint ⟨1, one_pos⟩ '' Set.Ioi 0 ∪ radialPoint ⟨2, two_pos⟩ '' Set.Iio 0 := by
    rintro ε R (⟨-, h, -⟩ | ⟨L, hL, -, h, -⟩)
    · exact ⟨1, one_pos, not_not.1 (h 1 one_pos)⟩
    · exact ⟨L / 2, half_pos hL, not_not.1 (h _ ⟨half_pos hL, half_lt_self hL⟩)⟩
  ext τ
  constructor
  · rintro ⟨Rr, Rl, hr, hl, rfl⟩
    obtain ⟨s, hs, hr⟩ := hray hr
    obtain ⟨t, ht, hl⟩ := hray hl
    rcases hr with ⟨u, hu, hru⟩ | ⟨u, hu, hru⟩
    · rcases hl with ⟨v, hv, hlv⟩ | ⟨v, hv, hlv⟩
      · have h1 := congrArg UpperHalfPlane.re hlv
        linarith [(radialPoint_right ⟨1, one_pos⟩).2.2 v hv, hneg Rl (-1 * t) (by linarith)]
      · rw [← heq hru, ← heq hlv]
        simp
    · have h1 := congrArg UpperHalfPlane.re hru
      linarith [(radialPoint_right Rr).2.2 (1 * s) (by linarith), hneg ⟨2, two_pos⟩ u hu]
  · rintro rfl
    refine ⟨⟨1, one_pos⟩, ⟨2, two_pos⟩,
      Or.inl ⟨?_, fun s hs h => h (Or.inl ⟨1 * s, by simpa using hs, rfl⟩), OnePoint.infty,
        fun ⟨z, hz⟩ => OnePoint.coe_ne_infty z hz, hpuncture _ _ one_ne_zero⟩,
      Or.inl ⟨?_, fun s hs h => h (Or.inr ⟨-1 * s, by simpa using hs, rfl⟩), OnePoint.infty,
        fun ⟨z, hz⟩ => OnePoint.coe_ne_infty z hz, hpuncture _ _ (neg_ne_zero.2 one_ne_zero)⟩,
      by simp⟩ <;>
    exact fun s _ t _ h => by simpa using (isometry_radialPoint _).injective h

/-! ### The Teichmüller space of the sphere with three punctures -/

/-- Longer horocycles shorten an arc by the logarithms of the ratios at its two ends. -/
theorem exists_signedLength_scale (x : FiniteAreaSpace twicePuncturedPlane) (A : Set
    twicePuncturedPlane)
    {δ : ℝ} (hδ : DecoratedSpace.HasSignedLength (ι := incl) ⟨x, fun _ => ⟨1, one_pos⟩⟩ A δ) :
    ∃ q₀ q₁ : Puncture incl, ∀ h : Puncture incl → {r : ℝ // 0 < r},
      DecoratedSpace.signedLength (⟨x, h⟩ : DecoratedSpace incl) A =
        δ - Real.log (h q₀) - Real.log (h q₁) := by
  obtain ⟨p, hp, a, l, γ, g₀, g₁, q₀, q₁, hx, hae, har, hla, hc₀, hc₁, hγ, hl₀, hl₁, hγ₀, hγ₁,
    ⟨z₀, hz₀, hz₀'⟩, ⟨z₁, hz₁, hz₁'⟩⟩ := hδ
  refine ⟨q₀, q₁, fun h => DecoratedSpace.HasSignedLength.signedLength_eq isPuncturedSurface_incl
      ?_⟩
  refine ⟨p, hp, a, l, fun t => γ (t + Real.log (h q₀)), g₀, g₁, q₀, q₁, hx, hae, har, hla, hc₀,
    hc₁, hγ.comp (isometry_add_right _), hl₀, hl₁,
    hγ₀.comp (tendsto_atBot_add_const_right _ _ tendsto_id),
    hγ₁.comp (tendsto_atTop_add_const_right _ _ tendsto_id),
    ⟨g₀⁻¹ • γ (0 + Real.log (h q₀)), ?_, smul_inv_smul _ _⟩,
    ⟨g₁⁻¹ • γ (δ - Real.log (h q₀) - Real.log (h q₁) + Real.log (h q₀)), ?_, smul_inv_smul _ _⟩⟩
  · have e := (geodesic_re_im ((isometry_smul ℍ g₀⁻¹).comp hγ) hγ₀
      (0 + Real.log (h q₀))).2
    simp only [Function.comp_apply] at e
    change (g₀⁻¹ • γ _).im = 1 / (h q₀ : ℝ)
    rw [e, ← hz₀', inv_smul_smul, show z₀.im = 1 from hz₀.trans (by norm_num), zero_add,
      Real.exp_neg, Real.exp_log (h q₀).2]
    simp
  · have hneg : Isometry fun t => g₁⁻¹ • γ (-t) :=
      (isometry_smul ℍ g₁⁻¹).comp (hγ.comp (IsometryEquiv.neg ℝ).isometry)
    have hlim : Tendsto (fun t => g₁⁻¹ • γ (-t)) atBot atImInfty :=
      hγ₁.comp tendsto_neg_atBot_atTop
    have e1 := (geodesic_re_im hneg hlim (-δ)).2
    have e2 := (geodesic_re_im hneg hlim (-(δ - Real.log (h q₁)))).2
    simp only [neg_neg, neg_zero] at e1 e2
    rw [← hz₁', inv_smul_smul, show z₁.im = 1 from hz₁.trans (by norm_num)] at e1
    change (g₁⁻¹ • γ _).im = 1 / (h q₁ : ℝ)
    rw [show δ - Real.log (h q₀) - Real.log (h q₁) + Real.log (h q₀) = δ - Real.log (h q₁) by ring,
      e2, Real.exp_sub, Real.exp_log (h q₁).2, ← mul_div_assoc, ← e1]

/-- **The Teichmüller space of the sphere with three punctures is one point**: by Penner's
coordinates its three lambda lengths are changed to any values by the three horocycles. -/
theorem eq_mk_planeProj (x : FiniteAreaSpace twicePuncturedPlane) :
    x = FiniteAreaSpace.mk _ isFiniteAreaUniformization_planeProj := by
  obtain ⟨-, hex, -, Φ, hΦ⟩ :=
    Teichmuller.exists_homeomorph_lambdaLength isPuncturedSurface_incl planeTriangulation
  set x₀ := FiniteAreaSpace.mk _ isFiniteAreaUniformization_planeProj
  let one : Puncture incl → {r : ℝ // 0 < r} := fun _ => ⟨1, one_pos⟩
  choose q₀ q₁ hq using fun e => exists_signedLength_scale x (planeTriangulation.edgeSet e)
    (hex ⟨x, one⟩ e).1
  have : Finite (Puncture incl) := isPuncturedSurface_incl.2.2.1.to_subtype
  let _ : Fintype (Puncture incl) := Fintype.ofFinite _
  have hcard : Fintype.card (Puncture incl) = Fintype.card (Fin 3) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (Nat.card_coe_set_eq _).trans isPuncturedSurface_incl.2.2.2
  let A : (Puncture incl → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi fun e => (LinearMap.proj (q₀ e) : (Puncture incl → ℝ) →ₗ[ℝ] ℝ) +
      LinearMap.proj (q₁ e)
  let δ : DecoratedSpace incl → Fin 3 → ℝ := fun y e =>
    DecoratedSpace.signedLength y (planeTriangulation.edgeSet e)
  have hinj : ∀ y y' : DecoratedSpace incl, δ y = δ y' → y = y' := fun y y' h =>
    Φ.injective (funext fun e => Subtype.ext (by
      rw [hΦ, hΦ, show DecoratedSpace.signedLength y (planeTriangulation.edgeSet e) = _ from
        congrFun h e]))
  let pt : (Puncture incl → ℝ) → DecoratedSpace incl := fun u =>
    ⟨x, fun q => ⟨Real.exp (u q), Real.exp_pos _⟩⟩
  have hpt : ∀ u, δ (pt u) = δ ⟨x, one⟩ - A u := fun u => funext fun e => by
    show DecoratedSpace.signedLength _ _ = _
    rw [hq e, Real.log_exp, Real.log_exp]
    simp [A, δ, sub_sub]
  have hA : Function.Injective A := fun u v h => by
    have e := congrArg DecoratedSpace.horocycleLength (hinj (pt u) (pt v) (by rw [hpt, hpt, h]))
    exact funext fun q => Real.exp_injective (congrArg Subtype.val (congrFun e q))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [hcard])).1 hA (δ ⟨x, one⟩ - δ ⟨x₀, one⟩)
  exact congrArg DecoratedSpace.forget (hinj (pt u) ⟨x₀, one⟩ (by rw [hpt, hu, sub_sub_cancel]))

/-- The figure eight crosses itself: the heights `±log (1 + √2)` on its axis have one image. -/
theorem not_injective_figureEight : ¬ Function.Injective figureEight := by
  intro hinj
  set u : ℝ := Real.log (1 + √2)
  have h2 := Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  have hu : Real.exp u = 1 + √2 := Real.exp_log (by positivity)
  have hun : Real.exp (-u) = √2 - 1 := by
    rw [Real.exp_neg, hu]; field_simp; nlinarith
  have hup : 0 < u := Real.log_pos (by linarith [Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)])
  have hfar : Real.log (farFoot : ℝ) = 2 * u := by
    rw [show (farFoot : ℝ) = (1 + √2) ^ 2 by simp [farFoot]; nlinarith, Real.log_pow]
    norm_num [u]
  have e : axisProj u = axisProj (-u) := by
    refine congrArg spherePlaneHomeo (sphereProj_eq_iff.2
      ⟨(⟨parabolicZero, parabolicZero_mem⟩ : sanov), ?_⟩)
    refine UpperHalfPlane.ext ?_
    change ((parabolicZero • (toAxis • axisPoint (-u)) : ℍ) : ℂ) = ((toAxis • axisPoint u : ℍ) : ℂ)
    have hI : ∀ r : ℝ, (r : ℂ) * Complex.I + 1 ≠ 0 := fun r h => by
      simpa using congrArg Complex.re h
    have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    have hq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, h2]; norm_num
    have e₁ : ((toAxis • axisPoint u : ℍ) : ℂ) = (1 + Complex.I) / 2 := by
      rw [coe_toAxis, coe_axisPoint, hu, div_eq_div_iff (mul_ne_zero hr (hI _)) two_ne_zero]
      push_cast
      linear_combination (1 - Complex.I) * hq -
        ((√2 : ℝ) : ℂ) * (1 + ((√2 : ℝ) : ℂ)) * Complex.I_sq
    have e₂ : ((toAxis • axisPoint (-u) : ℍ) : ℂ) = (-1 + Complex.I) / 2 := by
      rw [coe_toAxis, coe_axisPoint, hun, div_eq_div_iff (mul_ne_zero hr (hI _)) two_ne_zero]
      push_cast
      linear_combination (1 + Complex.I) * hq -
        ((√2 : ℝ) : ℂ) * (((√2 : ℝ) : ℂ) - 1) * Complex.I_sq
    rw [coe_smul_eq, e₁, e₂]
    simp [parabolicZero]
    rw [show (2 : ℂ) * ((-1 + Complex.I) / 2) + 1 = Complex.I by ring, Complex.div_I]
    ring_nf
    rw [Complex.I_sq]; ring
  have key : ∀ t : ℝ, figureEight (AddCircle.homeomorphCircle period_pos.ne'
      (t : AddCircle (2 * Real.log (farFoot : ℝ)))) = axisProj t := fun t => by
    simp [figureEight]; exact periodic_axisProj.lift_coe t
  have hz := (AddCircle.homeomorphCircle period_pos.ne').injective
    (hinj ((key u).trans (e.trans (key (-u)).symm)))
  obtain ⟨m, hm⟩ := QuotientAddGroup.eq_iff_sub_mem.1 hz
  simp only [zsmul_eq_mul, hfar] at hm
  have hm2 : (m : ℝ) * 2 = 1 := mul_right_cancel₀ hup.ne' (by linarith)
  have h3 : m * 2 = 1 := by exact_mod_cast hm2
  omega

/-- **A non-example**: the figure eight of the sphere with three punctures has auxiliary curves
with the twists `0` and `log (3 + 2√2)` in the metric, yet no twist coordinate: it is not simple. -/
theorem not_isTwistAngle_figureEight (aR aL : C(Circle, twicePuncturedPlane))
    (τ : FiniteAreaSpace twicePuncturedPlane → ℝ) :
    ¬ IsTwistAngle incl (fun _ : Unit => figureEight) () aR aL τ :=
  fun h => not_injective_figureEight (h.1.1 ()).injective

/-- The reverse of a closed geodesic is the closed geodesic of the reverse class. -/
theorem isGeodesicRepresentative_reverse {S : Type*} [TopologicalSpace S] {p : ℍ → S}
    {c γ : C(Circle, S)} (h : IsGeodesicRepresentative p c γ) :
    IsGeodesicRepresentative p (c.comp (Homeomorph.inv Circle : C(Circle, Circle)))
      (γ.comp (Homeomorph.inv Circle : C(Circle, Circle))) := by
  obtain ⟨hh, g, L, hL, hγ⟩ := h
  refine ⟨hh.comp (.refl _), g * FiniteAreaSanity.turn, L, hL, fun s => ?_⟩
  show γ (Circle.exp (2 * Real.pi * s))⁻¹ = _
  rw [← Circle.exp_neg, show -(2 * Real.pi * s) = 2 * Real.pi * -s by ring, hγ, mul_smul]
  congr 2
  refine UpperHalfPlane.ext ?_
  rw [coe_turn_smul, radialPoint_zero, radialPoint_zero, coe_axisPoint, coe_axisPoint,
    Real.log_exp, Real.log_exp, mul_neg, Real.exp_neg]
  push_cast [-Complex.ofReal_exp]
  rw [mul_comm (Real.exp (L * s) : ℂ) Complex.I, div_mul_eq_div_div, Complex.div_I]
  ring

/-- A curve and its reverse have the same length in every metric. -/
theorem lengthFunction_reverse {S : Type*} [TopologicalSpace S] (c : C(Circle, S))
    (x : FiniteAreaSpace S) :
    FiniteAreaSpace.lengthFunction (c.comp (Homeomorph.inv Circle : C(Circle, Circle))) x =
      FiniteAreaSpace.lengthFunction c x := by
  have key : ∀ (p : ℍ → S) (d : C(Circle, S)), FiniteAreaSpace.straightenedLengths p d ⊆
      FiniteAreaSpace.straightenedLengths p
        (d.comp (Homeomorph.inv Circle : C(Circle, Circle))) := by
    rintro p d r ⟨d', l, hd, hl, rfl⟩
    refine ⟨d'.comp (Homeomorph.inv Circle : C(Circle, Circle)),
      l.comp ⟨fun s : ℝ => 1 - s, by fun_prop⟩, hd.comp (.refl _), fun s => ?_, ?_⟩
    · show p (l (1 - s)) = d' (Circle.exp (2 * Real.pi * s))⁻¹
      rw [hl, ← Circle.exp_neg, show 2 * Real.pi * (1 - s) = 2 * Real.pi + -(2 * Real.pi * s) by
        ring, Circle.exp_add, Circle.exp_two_pi, one_mul]
    · show dist (l 0) (l 1) = dist (l (1 - 0)) (l (1 - 1))
      rw [sub_zero, sub_self, dist_comm]
  have hc : (c.comp (Homeomorph.inv Circle : C(Circle, Circle))).comp
      (Homeomorph.inv Circle : C(Circle, Circle)) = c :=
    ContinuousMap.ext fun z => congrArg c (inv_inv z)
  refine congrArg sInf (Set.ext fun r => exists_congr fun p => exists_congr fun _ =>
    and_congr_right fun _ => ⟨fun h => ?_, fun h => key p c h⟩)
  simpa only [hc] using key p _ h

/-- The reversed system is a system. -/
theorem isPantsSystem_reverse {S κ : Type*} [TopologicalSpace S] {d : κ → C(Circle, S)}
    (h : IsPantsSystem d) :
    IsPantsSystem fun j => (d j).comp (Homeomorph.inv Circle : C(Circle, Circle)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr : ∀ j, Set.range ((d j).comp (Homeomorph.inv Circle : C(Circle, Circle))) =
      Set.range (d j) := fun j => (Homeomorph.inv Circle).surjective.range_comp (d j)
  refine ⟨fun j => (h1 j).comp (Homeomorph.inv Circle).isEmbedding,
    fun j k hjk => by simpa only [hr] using h2 hjk, ?_, h4⟩
  rw [Set.iUnion_congr hr]
  exact h3

/-- Seam curves for a system are seam curves for the reversed system, with the same halves. -/
theorem isSeamSystem_reverse {S κ : Type*} [TopologicalSpace S] {c : κ → C(Circle, S)} {A : Set S}
    (h : Teichmuller.FurtherTheory.IsSeamSystem c A) :
    Teichmuller.FurtherTheory.IsSeamSystem
      (fun j => (c j).comp (Homeomorph.inv Circle : C(Circle, Circle))) A ∧
    ∀ {i a}, Teichmuller.FurtherTheory.IsHalfSeam c i A a →
      Teichmuller.FurtherTheory.IsHalfSeam
        (fun j => (c j).comp (Homeomorph.inv Circle : C(Circle, Circle))) i A a := by
  have hr : ∀ j, Set.range ((c j).comp (Homeomorph.inv Circle : C(Circle, Circle))) =
      Set.range (c j) := fun j => (Homeomorph.inv Circle).surjective.range_comp (c j)
  have h1 : ∀ i, ((c i).comp (Homeomorph.inv Circle : C(Circle, Circle))) 1 = c i 1 := fun i =>
    congrArg (c i) inv_one
  refine ⟨⟨h.1, fun i => ?_, ?_⟩, fun {i a} ha => ?_⟩
  · rw [hr]
    exact h.2.1 i
  · rw [Set.iUnion_congr hr]
    exact h.2.2
  · simpa only [Teichmuller.FurtherTheory.IsHalfSeam, hr, h1] using ha

/-- **The direction of the curve**: with the curves reversed and the halves exchanged, so with
the same crossing direction, the twist is the same. -/
theorem isTwistAngle_reverse {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {c : κ → C(Circle, S)} {i : κ} {aR aL : C(Circle, S)}
    {τ : FiniteAreaSpace S → ℝ} (h : IsTwistAngle ι c i aR aL τ) :
    IsTwistAngle ι (fun j => (c j).comp (Homeomorph.inv Circle : C(Circle, Circle))) i aL aR
      τ := by
  have hx := FurtherTheory.IsTwistAngle.exists_mem h
  obtain ⟨hc, ⟨g₀, n₀, hS⟩, ⟨A, hA, hR, hL⟩, -⟩ := h
  refine FurtherTheory.IsTwistAngle.of_mem hS (isPantsSystem_reverse hc)
    (isSeamSystem_reverse hA).1 ((isSeamSystem_reverse hA).2 hL) ((isSeamSystem_reverse hA).2 hR)
    fun x => ?_
  obtain ⟨p, hp, hpx, γ, hγ, g, z, hg, ⟨δ, L, hL, ⟨hqδ, l, hl0, hl1, hl⟩, hdil⟩, δr, δl, Rr, Rl,
    hr, hfr, hl', hfl, hsr, hsl, e⟩ := hx x
  obtain ⟨Δ, hΔ⟩ := hp.1
  have cov : IsCoveringMap fun w => p (g • w) :=
    (isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2).comp_homeomorph (Homeomorph.smul g)
  have hshift : (fun s => l (s + 1)) = fun s => δ • l s := cov.eq_of_comp_eq
    (l.continuous.comp (continuous_id.add continuous_const))
    ((continuous_const_smul δ).comp l.continuous) (funext fun s => by
      show p (g • l (s + 1)) = p (g • δ • l s)
      rw [show p (g • δ • l s) = p (g • l s) from hqδ _, show p (g • l (s + 1)) = _ from hl _,
        show p (g • l s) = _ from hl s, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi,
        mul_one]) 0 (by simp [hl1, hl0])
  have hrange : ∀ j, Set.range ((γ j).comp (Homeomorph.inv Circle : C(Circle, Circle))) =
      Set.range (γ j) := fun j => (Homeomorph.inv Circle).surjective.range_comp (γ j)
  have hflip : ∀ w : ℍ, (g * axisFlip) • axisFlip • w = g • w := fun w => by
    rw [mul_smul, axisFlip_smul_axisFlip]
  -- the same deck transformations, read in the turned coordinate
  let δ' : SL(2, ℝ) → SL(2, ℝ) := fun d => axisFlip * d * axisFlip⁻¹
  have hdeck : ∀ {a : C(Circle, S)} {d : SL(2, ℝ)},
      IsDeckOfLoop (fun w => p (g • w)) a z d →
      IsDeckOfLoop (fun w => p ((g * axisFlip) • w)) a (axisFlip • z) (δ' d) := by
    rintro a d ⟨hd, m, hm0, hm1, hm⟩
    refine ⟨fun w => ?_, ⟨fun s => axisFlip • m s,
      (continuous_const_smul _).comp m.continuous⟩, ?_, ?_, fun s => ?_⟩
    · show p _ = p _
      rw [mul_smul g, mul_smul g, show axisFlip • δ' d • w = d • axisFlip • w by
        simp only [δ', mul_smul, axisFlip_smul_axisFlip]
        rw [show axisFlip⁻¹ • w = axisFlip • w by rw [inv_smul_eq_iff, axisFlip_smul_axisFlip]]]
      exact hd _
    · exact congrArg (axisFlip • ·) hm0
    · show axisFlip • m 1 = δ' d • axisFlip • z
      simp only [δ', mul_smul, inv_smul_smul, hm1]
    · show p ((g * axisFlip) • axisFlip • m s) = _
      rw [hflip]
      exact hm s
  have hfoot : ∀ {d : SL(2, ℝ)} {ε : ℝ} {R : {R : ℝ // 0 < R}}, IsFootOf d ε R →
      IsFootOf (δ' d) (-ε) (invHeight R) := by
    rintro d ε R ⟨h1, h2⟩
    have hR := R.2.ne'
    obtain ⟨e00, e01, e10, e11⟩ : δ' d 0 0 = d 1 1 ∧ δ' d 0 1 = -d 1 0 ∧ δ' d 1 0 = -d 0 1 ∧
        δ' d 1 1 = d 0 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [δ', axisFlip, coe_slMk, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    refine ⟨?_, ?_⟩
    · rw [e10, e01, show (invHeight R : ℝ) = (R : ℝ)⁻¹ from rfl]
      field_simp
      linarith
    · rw [e10, e00, e11, show -ε * (-d 0 1 * (d 1 1 - d 0 0)) =
        (R : ℝ) ^ 2 * (ε * (d 1 0 * (d 0 0 - d 1 1))) by
          rw [show d 0 1 = -(d 1 0 * (R : ℝ) ^ 2) by linarith]; ring]
      exact mul_pos (pow_pos R.2 2) h2
  have hseam : ∀ {ε : ℝ} {R : {R : ℝ // 0 < R}},
      IsSeamFoot ι (fun w => p (g • w)) (⋃ j, Set.range (γ j)) ε R →
      IsSeamFoot ι (fun w => p ((g * axisFlip) • w))
        (⋃ j, Set.range ((γ j).comp (Homeomorph.inv Circle : C(Circle, Circle)))) (-ε)
        (invHeight R) := by
    intro ε R h
    simp only [hrange]
    have := h.of_coord (q := fun w => p ((g * axisFlip) • w)) (k := axisFlip) (e := -1)
      (σ := invHeight) (fun R s => by rw [neg_one_mul]; exact axisFlip_smul_radialPoint R s)
      fun w => congrArg p (hflip w).symm
    rwa [neg_one_mul] at this
  refine ⟨p, hp, hpx, fun j => (γ j).comp (Homeomorph.inv Circle : C(Circle, Circle)),
    fun j => isGeodesicRepresentative_reverse (hγ j), g * axisFlip, axisFlip • z, fun r => ?_,
    ⟨δ, L, hL, ⟨fun w => ?_, ⟨fun s => axisFlip • l (-s),
      (continuous_const_smul _).comp (l.continuous.comp continuous_neg)⟩, ?_, ?_, fun s => ?_⟩,
      hdil⟩, δ' δl, δ' δr, invHeight Rl, invHeight Rr, hdeck hl', by simpa using hfoot hfl,
    hdeck hr, hfoot hfr, by simpa using hseam hsl, hseam hsr, ?_⟩
  · rw [hrange, mul_smul, axisFlip_smul_radialPoint, neg_zero]
    exact hg _
  · show p _ = p _
    have hd : δ • axisFlip • δ • w = axisFlip • w := UpperHalfPlane.ext (by
      rw [hdil, axisFlip_smul_coe, axisFlip_smul_coe, hdil]
      have := Real.exp_ne_zero L
      field_simp)
    rw [mul_smul, mul_smul]
    refine (hqδ (axisFlip • δ • w)).symm.trans ?_
    show p (g • δ • axisFlip • δ • w) = _
    rw [hd]
  · show axisFlip • l (-0) = _
    rw [neg_zero, hl0]
  · have h1 := congrFun hshift (-1)
    simp only [neg_add_cancel, hl0] at h1
    refine UpperHalfPlane.ext ?_
    show ((axisFlip • l (-1) : ℍ) : ℂ) = _
    rw [hdil, axisFlip_smul_coe, axisFlip_smul_coe, h1, hdil]
    have := Real.exp_ne_zero L
    field_simp
  · show p ((g * axisFlip) • axisFlip • l (-s)) = c i (Circle.exp (2 * Real.pi * s))⁻¹
    rw [hflip, ← Circle.exp_neg, show -(2 * Real.pi * s) = 2 * Real.pi * -s by ring]
    exact hl (-s)
  · refine ((congrArg (fun r => r * τ x / (2 * Real.pi)) (lengthFunction_reverse (c i) x)).trans
      e).trans ?_
    simp [invHeight]
    ring

/-- The opposite angle has the opposite length. -/
theorem twistLength_neg {S : Type*} [TopologicalSpace S] (γ : C(Circle, S))
    (τ : FiniteAreaSpace S → ℝ) (x : FiniteAreaSpace S) :
    twistLength γ (fun x => -τ x) x = -twistLength γ τ x := by
  simp only [twistLength]
  ring

/-- In the mirrored metric the exchanged halves have the opposite twist. -/
theorem neg_mem_auxiliaryTwists_mirror {S Sbar κ : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {p : ℍ → S} {c : κ → C(Circle, S)} {i : κ}
    {aR aL : C(Circle, S)} {t : ℝ} (ht : t ∈ auxiliaryTwists ι p c i aR aL) :
    -t ∈ auxiliaryTwists ι (p ∘ mirror) c i aL aR := by
  obtain ⟨γ, hγ, g, z, hg, ⟨δ, L, hL, hδ, hdil⟩, δr, δl, Rr, Rl,
    hr, hfr, hl, hfl, hsr, hsl, e⟩ := ht
  have hrad : ∀ (R : {R : ℝ // 0 < R}) s, mirror (radialPoint R s) = radialPoint R (-s) :=
    fun R s => UpperHalfPlane.ext (Complex.ext (by simp [radialPoint, mirror, Real.sinh_neg]; ring)
      (by simp [radialPoint, mirror]))
  have hq : ∀ w, p (mirror (mirrorConj g • w)) = p (g • mirror w) := fun w => by
    rw [mirror_smul, mirrorConj_mirrorConj]
  have hdeck : ∀ {a : C(Circle, S)} {d : SL(2, ℝ)},
      IsDeckOfLoop (fun w => p (g • w)) a z d →
      IsDeckOfLoop (fun w => (p ∘ mirror) (mirrorConj g • w)) a (mirror z) (mirrorConj d) := by
    rintro a d ⟨hd, m, hm0, hm1, hm⟩
    refine ⟨fun w => ?_, ⟨fun s => mirror (m s),
      mirrorHomeomorph.continuous.comp m.continuous⟩, congrArg mirror hm0, ?_, fun s => ?_⟩
    · show p (mirror _) = p (mirror _)
      rw [hq, hq, mirror_smul, mirrorConj_mirrorConj]
      exact hd _
    · show mirror (m 1) = _
      rw [hm1, mirror_smul]
    · show p (mirror _) = _
      rw [hq, show mirror ((⟨fun s => mirror (m s),
        mirrorHomeomorph.continuous.comp m.continuous⟩ : C(ℝ, ℍ)) s) = m s from mirror_mirror _]
      exact hm s
  have hfoot : ∀ {d : SL(2, ℝ)} {ε : ℝ} {R : {R : ℝ // 0 < R}}, IsFootOf d ε R →
      IsFootOf (mirrorConj d) (-ε) R := by
    rintro d ε R ⟨h1, h2⟩
    exact ⟨by simp [mirrorConj]; linarith, by simp [mirrorConj]; linarith⟩
  have hseam : ∀ {ε : ℝ} {R : {R : ℝ // 0 < R}},
      IsSeamFoot ι (fun w => p (g • w)) (⋃ j, Set.range (γ j)) ε R →
      IsSeamFoot ι (fun w => (p ∘ mirror) (mirrorConj g • w)) (⋃ j, Set.range (γ j)) (-ε) R := by
    intro ε R h
    have hk : ∀ R' s, (p ∘ mirror) (mirrorConj g • radialPoint R' (-ε * s)) =
        p (g • radialPoint R' (ε * s)) := fun R' s => by
      rw [Function.comp_apply, hq, hrad, neg_mul, neg_neg]
    rcases h with ⟨h1, h2, v, hv, hlim⟩ | ⟨L, hL, h1, h2, ⟨a, ha, hend⟩, hback⟩
    · exact Or.inl ⟨by simpa only [hk] using h1, by simpa only [hk] using h2, v, hv,
        by simpa only [hk] using hlim⟩
    refine Or.inr ⟨L, hL, by simpa only [hk] using h1, by simpa only [hk] using h2,
      ⟨mirrorConj (a * axisFlip), fun r => ?_, fun s => ?_⟩, fun ⟨R', h'⟩ => hback ⟨R',
        fun s hs => ?_⟩⟩
    · show p (mirror _) ∈ _
      rw [hq, mirror_smul, mirrorConj_mirrorConj, hrad, neg_zero, mul_smul,
        axisFlip_smul_radialPoint, neg_zero]
      exact ha _
    · rw [← mirror_mirror (mirrorConj _ • _), mirror_smul, mirrorConj_mirrorConj, hrad, mul_smul,
        axisFlip_smul_radialPoint, neg_neg,
        show (⟨((⟨1, one_pos⟩ : {R : ℝ // 0 < R}) : ℝ)⁻¹, _⟩ : {R : ℝ // 0 < R}) = ⟨1, one_pos⟩
          from Subtype.ext inv_one]
      rw [hend, hrad, neg_mul]
    · have := h' s hs
      simpa only [hk] using this
  refine ⟨γ, fun j => ?_,
    mirrorConj g, mirror z, fun r => ?_, ⟨mirrorConj δ, L, hL, ?_, fun w => ?_⟩, mirrorConj δl,
        mirrorConj δr, Rl,
    Rr, hdeck hl, by simpa using hfoot hfl, hdeck hr, hfoot hfr, by simpa using hseam hsl,
    hseam hsr, (congrArg Neg.neg e).trans (by ring)⟩
  · obtain ⟨h1, k, L', hL', h2⟩ := hγ j
    refine ⟨h1, mirrorConj k, L', hL', fun s => (h2 s).trans ?_⟩
    show _ = p (mirror _)
    rw [mirror_smul, mirrorConj_mirrorConj, hrad, neg_zero]
  · show p (mirror _) ∈ _
    rw [hq, hrad, neg_zero]
    exact hg r
  · exact hdeck hδ
  · have hm : ∀ u : ℍ, (mirror u : ℂ) = -(starRingEnd ℂ) (u : ℂ) := fun u =>
      Complex.ext (by simp [mirror]) (by simp [mirror])
    rw [← mirror_mirror w, ← mirror_smul, hm, hdil, hm (mirror w)]
    simp [-Complex.ofReal_exp, Complex.conj_ofReal]

/-- **Right and left**: exchanging the halves turns the surface over, and the twist changes its
sign. -/
theorem isTwistAngle_swap {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {c : κ → C(Circle, S)} {i : κ} {aR aL : C(Circle, S)}
    {τ : FiniteAreaSpace S → ℝ} (h : IsTwistAngle ι c i aR aL τ) :
    IsTwistAngle ι c i aL aR fun x => -τ x := by
  have hx := FurtherTheory.IsTwistAngle.exists_mem h
  obtain ⟨hc, ⟨g, n, hS⟩, ⟨A, hA, hR, hL⟩, -⟩ := h
  refine FurtherTheory.IsTwistAngle.of_mem hS hc hA hL hR fun x => ?_
  obtain ⟨p, hp, hpx, ht⟩ := hx x
  exact ⟨p ∘ mirror, hp.comp_mirror, (FiniteAreaSpace.mk_comp_mirror hp).trans hpx,
    twistLength_neg (c i) τ x ▸ neg_mem_auxiliaryTwists_mirror ht⟩

/-- On the sphere with three punctures, whose Teichmüller space is one point, the form of the
twist coordinates pulls back to zero under every map. -/
theorem weilPeterssonPullback_figureEight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : V → FiniteAreaSpace twicePuncturedPlane) (y v w : V) :
    weilPeterssonPullback (fun _ : Unit => figureEight)
      (fun _ x => FiniteAreaSpace.lengthFunction figureEight x / 2) X y v w = 0 := by
  rw [show X = fun _ => FiniteAreaSpace.mk _ isFiniteAreaUniformization_planeProj from
    funext fun u => eq_mk_planeProj (X u)]
  simp [weilPeterssonPullback]

/-- **Wolpert's theorem**: along a map into the Teichmüller space of a surface with punctures that
has differentiable lengths, the sum `∑ dℓᵢ ∧ dτᵢ` of every pants decomposition and all its twist
lengths is `-1/2` times the imaginary part of the Petersson product of the quadratic differentials
dual to the two vectors, for an orientation preserving covering. -/
theorem weilPeterssonPullback_eq_coMetric {S Sbar F E κ V : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] [Fintype F] [Fintype E] [Fintype κ] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) {c : κ → C(Circle, S)} (hc : IsPantsSystem c)
    {aR aL : κ → C(Circle, S)} {τ : κ → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i))
    {X : V → FiniteAreaSpace S} {y : V}
    (hX : ∀ c, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction c (X u)) y) :
    ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p)
      (ψ : V → FurtherNotions.WeilPetersson.QuadraticDifferential p),
      FiniteAreaSpace.mk p hp = X y ∧
      (∀ e ∈ FurtherTheory.positiveCharts T, ∀ z : ℍ, p z ∈ e.source →
        IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) ∧
      (∀ v, FurtherNotions.WeilPetersson.IsDual X y v p (ψ v)) ∧
      ∀ v w, weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X y v w =
        -(1 / 2) * (FurtherNotions.WeilPetersson.coMetric p (ψ w) (ψ v)).im := by
  obtain ⟨-, p, hp, ψ, h1, ho, h2, h3⟩ :=
    FurtherNotions.WeilPetersson.isForm_weilPeterssonPullback hS T hc hτ hX
  exact ⟨p, hp, ψ, h1, ho, h2, fun v w => by rw [← h3]; ring⟩

/-! ### The once-punctured torus -/

/-- The meridian `w = -1` of the once-punctured torus. -/
def meridian : C(Circle, Surface.puncturedTorus) :=
  ⟨fun z => ⟨(z, Circle.exp Real.pi), fun h => by
    have h2 : Circle.exp Real.pi = 1 := congrArg Prod.snd h
    have := congrArg (fun w : Circle => (w : ℂ)) h2
    simp at this
    norm_num at this⟩, by fun_prop⟩

/-- The puncture of the torus filled in. -/
def torusIncl : Surface.puncturedTorus → Circle × Circle := Subtype.val

/-- A torus with one puncture. -/
theorem isPuncturedSurface_torusIncl : Surface.IsPuncturedSurface torusIncl 1 1 := by
  have hrange : (Set.range torusIncl)ᶜ = {1} := by
    ext z
    simp [torusIncl, Surface.puncturedTorus]
  exact ⟨Surface.isOfType_of_homeomorph_standard Surface.torusHomeomorphStandard,
    Surface.puncturedTorus.isOpen.isOpenEmbedding_subtypeVal,
    by rw [hrange]; exact Set.finite_singleton _, by rw [hrange, Set.ncard_singleton]⟩

/-- **An example**: the meridian cuts the once-punctured torus into one pair of pants. -/
theorem isPantsSystem_meridian : IsPantsSystem (fun _ : Unit => meridian) :=
  have h := Surface.meridian_cuts_pants meridian fun _ => rfl
  ⟨fun _ => h.1, fun i j e => absurd (Subsingleton.elim i j) e, h.2.1, ⟨_, _, h.2.2⟩, inferInstance⟩

/-- **The values at a point**: along a curve of a pants system the twist is determined up to
half the length, and not up to less. -/
theorem exists_twistValues_eq {S Sbar F E κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    [Fintype F] [Fintype E] [Fintype κ] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    {c : κ → C(Circle, S)} (hc : IsPantsSystem c) (i : κ) (x : FiniteAreaSpace S) :
    0 < FiniteAreaSpace.lengthFunction (c i) x ∧ ∃ τ, twistValues ι T c i x =
      {t | ∃ m : ℤ, t = τ + m * (FiniteAreaSpace.lengthFunction (c i) x / 2)} := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, U, m, T₀, π, ε, hlift', hπ, hL, hedge, hε⟩ :=
    Penner.exists_lift_with_faces T
  obtain ⟨B⟩ := FareySet.Developing.nonempty_baseFace (T := U)
  have hin : ∀ u v, U.IsEdge s(u, v) → ∃ w, sbtw u w v := fun u v h => by
    obtain ⟨k, hk⟩ := U.isEdge_iff_exists.1 h
    exact U.isInnerEdge_of_isOfType hS.isOfType k u v hk
  obtain ⟨ρ, hdet, hsm, hsgn⟩ := Penner.exists_holonomy B hin
  obtain ⟨γ, hlift, hyp, hlen, hun⟩ := Penner.exists_curve_elements hS hπ hL hc hdet hsgn
  choose l hl' hγ using hlift
  obtain ⟨A₀, A₁, hA⟩ := Penner.exists_piece_generators (hdet := hdet) hsgn hS hπ hL hc hl' hγ
  obtain ⟨h, hpart, -⟩ := Penner.exists_piece_partners hdet hsgn hS hπ hL hc hl' hA
  obtain ⟨b, -, -, -⟩ := U.exists_three
  choose Rl Rr hPl hPr hlRl hlRr hside hpair using fun k =>
    Penner.exists_left_right_pieces hS hc hdet hsgn hl' hγ hyp hπ hL hsm hun k b
  let d : DecoratedSpace ι := ⟨x, fun _ => ⟨1, one_pos⟩⟩
  let y : E → ℝ := fun e => DecoratedSpace.signedLength d (T₀.edgeSet e) / 2
  have hlen' : FiniteAreaSpace.lengthFunction (c i) x = Penner.axisLength ρ (γ i) y :=
    hlen i y d fun _ => rfl
  rw [hlen']
  refine ⟨mul_pos two_pos (Real.arcosh_pos (by linarith [hyp i y])),
    Penner.twistCoord U B ρ (γ i) b (h (Rl i) (γ i)) (h (Rr i) (γ i)) y, Set.ext fun t => ?_⟩
  exact Penner.mem_twistValues_iff_of_partners hA hS hc hl' hγ hpart hsgn hπ hL ε hε hyp i b
    (hPl i) (hPr i) (hlRl i) (hlRr i) (hside i) (x := d) (fun _ => rfl) t

/-- The length of a curve is continuous. -/
theorem continuous_lengthFunction {S : Type*} [TopologicalSpace S] (d : C(Circle, S)) :
    Continuous fun x => FiniteAreaSpace.lengthFunction d x := by
  have h : Continuous fun (x : FiniteAreaSpace S) (d : C(Circle, S)) =>
      FiniteAreaSpace.lengthFunction d x := continuous_induced_dom
  exact (continuous_apply d).comp h

/-- Two continuous choices of displacements differ by one multiple of half the length. -/
theorem exists_shift_of_mem {S Sbar F E κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    [Fintype F] [Fintype E] [Fintype κ] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    {c : κ → C(Circle, S)} (hc : IsPantsSystem c) (i : κ) {τ τ' : FiniteAreaSpace S → ℝ}
    (hτ : Continuous τ) (hτ' : Continuous τ') (h : ∀ x, τ x ∈ twistValues ι T c i x)
    (h' : ∀ x, τ' x ∈ twistValues ι T c i x) :
    ∃ m : ℤ, ∀ x, τ' x = τ x + m * (FiniteAreaSpace.lengthFunction (c i) x / 2) := by
  have hval := exists_twistValues_eq hS T hc i
  have hm : ∀ x, ∃ m : ℤ, τ' x = τ x + m * (FiniteAreaSpace.lengthFunction (c i) x / 2) :=
    fun x => by
      obtain ⟨-, a, ha⟩ := hval x
      obtain ⟨k, hk⟩ := ha.subset (h x)
      obtain ⟨k', hk'⟩ := ha.subset (h' x)
      exact ⟨k' - k, by rw [hk, hk']; push_cast; ring⟩
  choose m hm using hm
  have hmc : Continuous m := by
    refine Int.isClosedEmbedding_coe_real.continuous_iff.2 ?_
    have e : (fun x => (m x : ℝ)) =
        fun x => (τ' x - τ x) / (FiniteAreaSpace.lengthFunction (c i) x / 2) := funext fun x => by
      rw [hm x, add_sub_cancel_left, mul_div_cancel_right₀ _ (by linarith [(hval x).1])]
    show Continuous fun x => (m x : ℝ)
    rw [e]
    exact (hτ'.sub hτ).div ((continuous_lengthFunction _).div_const 2) fun x => by
      linarith [(hval x).1]
  obtain ⟨-, -, -, Ψ, -⟩ := exists_homeomorph_lambdaLength hS T
  have : PreconnectedSpace {r : ℝ // 0 < r} :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioi : IsPreconnected (Set.Ioi (0 : ℝ)))
  have hf : Continuous fun x : DecoratedSpace ι => x.forget :=
    continuous_fst.comp (show Continuous fun x : DecoratedSpace ι =>
      (x.forget, x.horocycleLength) from continuous_induced_dom)
  have : PreconnectedSpace (DecoratedSpace ι) :=
    Ψ.symm.surjective.denseRange.preconnectedSpace Ψ.symm.continuous
  rcases isEmpty_or_nonempty (DecoratedSpace ι) with he | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => (he.false ⟨x, fun _ => ⟨1, one_pos⟩⟩).elim⟩
  · refine ⟨m x₀.forget, fun x => ?_⟩
    rw [hm x, show m x = m x₀.forget from
      PreconnectedSpace.constant inferInstance (hmc.comp hf)
        (x := (⟨x, fun _ => ⟨1, one_pos⟩⟩ : DecoratedSpace ι)) (y := x₀)]

/-- **Other auxiliary curves**: twist coordinates of one curve in one orientation differ by the same
number of half turns on the whole Teichmüller space. -/
theorem exists_shift_of_oriented {S Sbar F E κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    [Fintype F] [Fintype E] [Fintype κ] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    {c : κ → C(Circle, S)} (i : κ) {aR aL aR' aL' : C(Circle, S)}
    {τ τ' : FiniteAreaSpace S → ℝ} (hτ : IsOrientedTwistFunction ι T c i aR aL τ)
    (hτ' : IsOrientedTwistFunction ι T c i aR' aL' τ') :
    ∃ m : ℤ, ∀ x, τ' x = τ x + m * Real.pi := by
  obtain ⟨m, hm⟩ := exists_shift_of_mem hS T hτ.1 i
    (FurtherTheory.continuous_twistLength _ (FurtherTheory.IsOrientedTwistFunction.continuous hτ))
    (FurtherTheory.continuous_twistLength _ (FurtherTheory.IsOrientedTwistFunction.continuous hτ'))
    (mem_twistValues hτ) (mem_twistValues hτ')
  refine ⟨m, fun x => ?_⟩
  have h := hm x
  have := (exists_twistValues_eq hS T hτ.1 i x).1
  simp only [twistLength] at h
  field_simp at h
  linarith

/-- **A definite invariant**: given loops have at most one twist. -/
theorem isTwistAngle_unique {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {c : κ → C(Circle, S)} {i : κ} {aR aL : C(Circle, S)}
    {τ τ' : FiniteAreaSpace S → ℝ} (h : IsTwistAngle ι c i aR aL τ)
    (h' : IsTwistAngle ι c i aR aL τ') : τ = τ' :=
  FurtherTheory.IsTwistAngle.unique h h'

/-- **A real twist**: along the meridian of the once-punctured torus the values at every point are
one number and its translates by half the length. -/
theorem exists_twistValues_meridian (x : FiniteAreaSpace Surface.puncturedTorus) :
    0 < FiniteAreaSpace.lengthFunction meridian x ∧ ∃ τ,
      twistValues torusIncl Surface.IdealTriangulation.puncturedTorus (fun _ : Unit => meridian) ()
          x =
        {t | ∃ m : ℤ, t = τ + m * (FiniteAreaSpace.lengthFunction meridian x / 2)} :=
  exists_twistValues_eq isPuncturedSurface_torusIncl _ isPantsSystem_meridian () x

/-- **A twist coordinate exists** along the meridian of the punctured torus, oriented by its
triangulation. -/
theorem exists_isTwistAngle_meridian :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aL τ := by
  obtain ⟨-, -, ⟨aR, aL, τ, hτ⟩, -⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants
    isPuncturedSurface_torusIncl Surface.IdealTriangulation.puncturedTorus
    (fun _ : Unit => meridian) isPantsSystem_meridian
  exact ⟨aR (), aL (), τ (), hτ ()⟩

/-- **Two auxiliary systems**: on the figure eight their twists differ by half its length. -/
theorem exists_auxiliaryTwists_sub_eq_half :
    let x := FiniteAreaSpace.mk _ isFiniteAreaUniformization_planeProj
    ∃ aR aL aL' : C(Circle, twicePuncturedPlane), ∃ t t' : ℝ,
      auxiliaryTwists incl planeProj (fun _ : Unit => figureEight) () aR aL = {t} ∧
      auxiliaryTwists incl planeProj (fun _ : Unit => figureEight) () aR aL' = {t'} ∧
      t - t' = FiniteAreaSpace.lengthFunction figureEight x / 2 :=
  ⟨_, _, _, _, _, auxiliaryTwists_figureEight, auxiliaryTwists_figureEight_near, by
    rw [lengthFunction_figureEight]; ring⟩

/-- **The angle of a twist**: in the angle `θ = 2π τ / ℓ` the values at a point form one coset of
the half turns `π`.  So with a value all its shifts by full turns `2π n` are values, and for
`n ≠ 0` they are other values: a twist is a real number, not one modulo the length. -/
theorem twistValues_angle {S Sbar F E κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    [Fintype F] [Fintype E] [Fintype κ] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    {c : κ → C(Circle, S)} (hc : IsPantsSystem c) (i : κ) (x : FiniteAreaSpace S) {t : ℝ}
    (ht : t ∈ twistValues ι T c i x) :
    let θ : ℝ → ℝ := fun u => 2 * Real.pi * u / FiniteAreaSpace.lengthFunction (c i) x
    (∀ u, u ∈ twistValues ι T c i x ↔ ∃ m : ℤ, θ u = θ t + m * Real.pi) ∧
      ∀ k : ℤ, k ≠ 0 → ∃ u ∈ twistValues ι T c i x, θ u = θ t + 2 * Real.pi * k ∧ u ≠ t := by
  intro θ
  obtain ⟨hpos, a, ha⟩ := exists_twistValues_eq hS T hc i x
  obtain ⟨j, hj⟩ := ha.subset ht
  have key : ∀ u (r : ℝ), θ u = θ t + r * Real.pi ↔
      u = t + r * (FiniteAreaSpace.lengthFunction (c i) x / 2) := fun u r => by
    simp only [θ]
    field_simp
  refine ⟨fun u => ?_, fun k hk => ⟨t + (2 * k : ℤ) * (FiniteAreaSpace.lengthFunction (c i) x / 2),
    ?_, ?_, ?_⟩⟩
  · rw [ha]
    simp only [key, Set.mem_ofPred_eq]
    exact ⟨fun ⟨m, hm⟩ => ⟨m - j, by rw [hm, hj]; push_cast; ring⟩,
      fun ⟨m, hm⟩ => ⟨m + j, by rw [hm, hj]; push_cast; ring⟩⟩
  · rw [ha, hj]
    exact ⟨j + 2 * k, by push_cast; ring⟩
  · rw [show 2 * Real.pi * k = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact (key _ _).2 rfl
  · rw [ne_eq, add_eq_left, mul_eq_zero, not_or]
    exact ⟨by exact_mod_cast mul_ne_zero two_ne_zero hk, by linarith⟩

/-- **Two angles**: on the figure eight the two auxiliary curves have the angles `π` and `0`, a
half turn and none. -/
theorem auxiliaryTwists_figureEight_angle :
    let x := FiniteAreaSpace.mk _ isFiniteAreaUniformization_planeProj
    ∃ aR aL aL' : C(Circle, twicePuncturedPlane), ∃ t t' : ℝ,
      auxiliaryTwists incl planeProj (fun _ : Unit => figureEight) () aR aL = {t} ∧
      auxiliaryTwists incl planeProj (fun _ : Unit => figureEight) () aR aL' = {t'} ∧
      2 * Real.pi * t / FiniteAreaSpace.lengthFunction figureEight x = Real.pi ∧
      2 * Real.pi * t' / FiniteAreaSpace.lengthFunction figureEight x = 0 :=
  ⟨_, _, _, _, _, auxiliaryTwists_figureEight, auxiliaryTwists_figureEight_near, by
    have h : 0 < Real.log (3 + 2 * √2) :=
      Real.log_pos (by linarith [Real.sqrt_nonneg 2])
    rw [lengthFunction_figureEight]; field_simp, by simp⟩

open Classical in
/-- **A jump is no twist**: changed at one point, the twist of given loops is theirs no more. -/
theorem exists_selection_not_isTwistAngle :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ)
      (x : FiniteAreaSpace Surface.puncturedTorus), ∀ d : ℝ, d ≠ 0 →
      IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL τ ∧
      ¬ IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL
        (Function.update τ x (τ x + d)) := by
  obtain ⟨aR, aL, τ, h⟩ := exists_isTwistAngle_meridian
  have hτ := isTwistAngle_of_oriented h
  obtain ⟨x, -⟩ := exists_map_turn_ne
  refine ⟨aR, aL, τ, x, fun d hd => ⟨hτ, fun h => hd ?_⟩⟩
  have e := congrFun (isTwistAngle_unique hτ h) x
  rw [Function.update_self] at e
  linarith

/-- **The orientation decides which half is the right one**: in a given orientation the halves of an
auxiliary curve have a twist coordinate in one order only.  So the orientation is no spare datum. -/
theorem not_isOrientedTwistFunction_swap {S Sbar κ : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {o : Set (OpenPartialHomeomorph S ℂ)}
    {c : κ → C(Circle, S)} {i : κ} {aR aL : C(Circle, S)} {θ θ' : FiniteAreaSpace S → ℝ}
    (h : IsOrientedTwistFunction ι o c i aR aL θ) (x : FiniteAreaSpace S) :
    ¬ IsOrientedTwistFunction ι o c i aL aR θ' :=
  have : Nonempty (FiniteAreaSpace S) := ⟨x⟩
  FurtherNotions.ClosedTwist.not_isOrientedTwistFunction_swap h

/-- **The orientation fixes the sign**: in the opposite orientation, given by the conjugate charts,
the halves change places and the twist changes its sign. -/
theorem isOrientedTwistFunction_reversed {S Sbar κ : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {o : Set (OpenPartialHomeomorph S ℂ)}
    {c : κ → C(Circle, S)} {i : κ} {aR aL : C(Circle, S)} {θ : FiniteAreaSpace S → ℝ}
    (h : IsOrientedTwistFunction ι o c i aR aL θ) :
    IsOrientedTwistFunction ι
      ((fun e => e.trans Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph) '' o)
      c i aL aR fun x => -θ x := by
  obtain ⟨hc, ⟨g, n, hS⟩, ho, ⟨A, hA, hR, hL⟩, h⟩ := h
  have hkeep : ∀ p : ℍ → S,
      (∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) →
      ∀ e ∈ o, ∀ z : ℍ, p (mirror z) ∈ e.source → IsOrientationPreservingAt
        (fun w => (starRingEnd ℂ) (e (p (mirror (ofComplex w))))) z := by
    intro p hp e he z hz
    have h1 := (hp e he _ hz).conj Complex.conjCLE
    have hneg : IsOrientationPreservingAt (fun w : ℂ => -w) z :=
      Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_neg _) (by simp)
        (Eventually.of_forall fun w => continuous_neg.continuousAt)
    have hz' : Complex.conjCLE (mirror z : ℂ) = -(z : ℂ) :=
      Complex.ext (by simp [mirror]) (by simp [mirror])
    rw [hz'] at h1
    refine (h1.comp hneg).congr ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    have hw' : Complex.conjCLE.symm (-w) = (mirror ⟨w, hw⟩ : ℂ) :=
      (ContinuousLinearEquiv.symm_apply_eq _).2
        (Complex.ext (by simp [mirror]) (by simp [mirror]))
    simp only [Function.comp_apply, Complex.conjCLE_apply]
    rw [ofComplex_apply_of_im_pos hw, hw', ofComplex_apply]
  refine ⟨hc, ⟨g, n, hS⟩, ⟨fun x => ?_, ?_⟩, ⟨A, hA, hL, hR⟩, fun x => ?_⟩
  · obtain ⟨e, he, hx⟩ := ho.1 x
    exact ⟨_, ⟨e, he, rfl⟩, by simpa using hx⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
    have := (ho.2 e he e' he' x (by simpa using hx)).conj Complex.conjCLE
    exact this
  · obtain ⟨p, hp, hpx, hop, ht⟩ := (h x).superset rfl
    have hmem : twistLength (c i) (fun x => -θ x) x ∈ auxiliaryTwists ι (p ∘ mirror) c i aL aR := by
      rw [twistLength_neg]
      exact neg_mem_auxiliaryTwists_mirror ht
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨p ∘ mirror, hp.comp_mirror,
      (FiniteAreaSpace.mk_comp_mirror hp).trans hpx, ?_, hmem⟩, ?_⟩
    · rintro _ ⟨e, he, rfl⟩ z hz
      exact hkeep p hop e he z (by simpa using hz)
    · rintro t ⟨q, hq, hqx, -, ht'⟩
      exact FurtherTheory.auxiliaryTwists_eq (hp := hq) (hp' := hp.comp_mirror) hS
        (hqx.trans ((FiniteAreaSpace.mk_comp_mirror hp).trans hpx).symm) ht' hmem

/-- **The orientation**: on the punctured torus some loops have a twist coordinate in the
orientation of the triangulation, and none once they are exchanged; with both orientations allowed
the form would vanish. -/
theorem exists_isOrientedTwistFunction_not_swap :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aL τ ∧
      ∀ τ', ¬ IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aL aR τ' := by
  obtain ⟨aR, aL, τ, hτ⟩ := exists_isTwistAngle_meridian
  obtain ⟨x, -⟩ := exists_map_turn_ne
  exact ⟨aR, aL, τ, hτ, fun τ' => not_isOrientedTwistFunction_swap hτ x⟩

/-- **The sign of a twist**: some twist on the punctured torus is, with the opposite sign, no
twist of the same loops. -/
theorem exists_isTwistAngle_not_neg :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL τ ∧
      ¬ IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL fun x => -τ x := by
  obtain ⟨aR, aL, τ, hτ⟩ := exists_isTwistAngle_meridian
  have hτ' := isTwistAngle_of_oriented hτ
  refine ⟨aR, aL, τ, hτ', fun hneg => ?_⟩
  have h0 : τ = fun _ => 0 := funext fun x => by
    linarith [congrFun (isTwistAngle_unique hτ' hneg) x]
  obtain ⟨-, hlam, -, hform⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants
    isPuncturedSurface_torusIncl Surface.IdealTriangulation.puncturedTorus
    (fun _ : Unit => meridian) isPantsSystem_meridian
  obtain ⟨X, -, h⟩ := hform (fun _ => aR) (fun _ => aL) (fun _ => τ) fun _ => hτ
  obtain ⟨x, hx⟩ := hlam (fun _ => 1) fun _ => one_pos
  have e := (h x).2 (Pi.single 0 1) (Pi.single 1 1)
  have hone : ∀ e, Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x
      (Surface.IdealTriangulation.puncturedTorus.edgeSet e))) = 1 := congrFun hx
  have hside : ∀ f k, Surface.IdealTriangulation.puncturedTorus.side f k =
      Surface.IdealTriangulation.torusSide f k := fun _ _ => rfl
  subst h0
  simp only [hone] at e
  simp [weilPeterssonPullback, twistLength, Fin.sum_univ_succ, hside,
    Surface.IdealTriangulation.torusSide, Pi.single_apply] at e

/-- **The ends of seams are punctures**: the same function is no twist coordinate for a map `ι`
into an indiscrete space of two points, in which every ray would tend to a point outside the
image; that space is no closed surface. -/
theorem not_isTwistAngle_indiscrete :
    ∀ [TopologicalSpace Bool], (∀ U : Set Bool, IsOpen U → U = ∅ ∨ U = Set.univ) →
      ∀ aR aL τ, IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL τ →
        ¬ IsTwistAngle (fun _ : Surface.puncturedTorus => false)
          (fun _ : Unit => meridian) () aR aL τ := by
  intro _ hB aR aL τ _ h
  obtain ⟨g, n, -, hι, -, -⟩ := h.2.1
  rcases hB _ hι.isOpen_range with e | e
  · have : Nonempty Surface.puncturedTorus :=
      ⟨meridian 1⟩
    exact (Set.range_nonempty (fun _ : Surface.puncturedTorus => false)).ne_empty e
  · exact Bool.noConfusion (e.symm.subset (Set.mem_univ true)).choose_spec

/-- **Closed surfaces, the source's notion**: without punctures the two seams of a twist, those in
the classes of its halves, end at right angles on geodesics of the system, and the twist, as a
length, is the signed distance of their feet. -/
theorem exists_seams_closed {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {n : ℕ} (hS : Surface.IsPuncturedSurface ι n 0) {c : κ → C(Circle, S)} {i : κ}
    {aR aL : C(Circle, S)} {τ : FiniteAreaSpace S → ℝ} (h : IsTwistAngle ι c i aR aL τ)
    (x : FiniteAreaSpace S) :
    ∃ p hp, FiniteAreaSpace.mk p hp = x ∧ ∃ γ : κ → C(Circle, S),
      (∀ j, IsGeodesicRepresentative p (c j) (γ j)) ∧
      ∃ (a : SL(2, ℝ)) (z : ℍ) (δr δl : SL(2, ℝ)) (Rr Rl : {R : ℝ // 0 < R}) (Lr Ll : ℝ)
        (er el : SL(2, ℝ)), 0 < Lr ∧ 0 < Ll ∧
        (∀ r, p (a • radialPoint r 0) ∈ Set.range (γ i)) ∧
        IsDeckOfLoop (fun w => p (a • w)) aR z δr ∧ IsFootOf δr 1 Rr ∧
        IsDeckOfLoop (fun w => p (a • w)) aL z δl ∧ IsFootOf δl (-1) Rl ∧
        (∀ r, p (a • er • radialPoint r 0) ∈ ⋃ j, Set.range (γ j)) ∧
        (∀ s, er • radialPoint ⟨1, one_pos⟩ s = radialPoint Rr (Lr + s)) ∧
        (∀ r, p (a • el • radialPoint r 0) ∈ ⋃ j, Set.range (γ j)) ∧
        (∀ s, el • radialPoint ⟨1, one_pos⟩ s = radialPoint Rl (-(Ll + s))) ∧
        twistLength (c i) τ x = Real.log Rl - Real.log Rr := by
  obtain ⟨-, -, hfin, hcard⟩ := hS
  have hno : ¬ ∃ v, v ∉ Set.range ι := fun ⟨v, hv⟩ =>
    ((Set.ncard_eq_zero hfin).1 hcard).subset hv
  obtain ⟨p, hp, hpx, γ, hγ, a, z, ha, -, δr, δl, Rr, Rl, hδr, hRr, hδl, hRl, hr, hl, e⟩ :=
    FurtherTheory.IsTwistAngle.exists_mem h x
  rcases hr with ⟨-, -, v, hv, -⟩ | ⟨Lr, hLr, -, -, ⟨er, her, her'⟩, -⟩
  · exact (hno ⟨v, hv⟩).elim
  rcases hl with ⟨-, -, v, hv, -⟩ | ⟨Ll, hLl, -, -, ⟨el, hel, hel'⟩, -⟩
  · exact (hno ⟨v, hv⟩).elim
  exact ⟨p, hp, hpx, γ, hγ, a, z, δr, δl, Rr, Rl, Lr, Ll, er, el, hLr, hLl, ha, hδr, hRr, hδl, hRl,
    her, fun s => by rw [her', one_mul], hel, fun s => by rw [hel', neg_one_mul], e⟩

/-! ### The twice-punctured torus -/

/-- The two circles `z = ± i` of the torus without `(1, 1)` and `(-1, 1)`. -/
def twoCircles (b : Bool) : C(Circle, Surface.twicePuncturedTorus) :=
  ⟨fun w => ⟨(Circle.exp (if b then Real.pi / 2 else -(Real.pi / 2)), w), fun h => by
    rcases h with h | h <;> replace h := congrArg (fun v : Circle × Circle => (v.1 : ℂ).re) h <;>
      cases b <;> simp [Circle.coe_exp] at h⟩, by fun_prop⟩

/-- The part of the torus on the side of `a` of the two circles. -/
def halfTorus (a : Circle) : Set Surface.twicePuncturedTorus :=
  {w | 0 < ((a⁻¹ * w.1.1 : Circle) : ℂ).re}

/-- Each of the two parts is a plane without two points. -/
theorem nonempty_halfTorus_homeomorph {a : Circle} (ha : a = 1 ∨ a = Circle.exp Real.pi) :
    Nonempty (meridianCompl ≃ₜ halfTorus a) := by
  have harg : ∀ v : meridianCompl, Complex.arg (v.1.1.2 : ℂ) / 2 ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun v => by
    have h := (Complex.arg_le_pi (v.1.1.2 : ℂ)).lt_of_ne fun h => v.2 (by rw [← h, Circle.exp_arg])
    constructor <;> linarith [Complex.neg_pi_lt_arg (v.1.1.2 : ℂ)]
  let f : meridianCompl → Circle × Circle := fun v =>
    (a * Circle.exp (Complex.arg (v.1.1.2 : ℂ) / 2), v.1.1.1)
  have hre : ∀ v, 0 < ((a⁻¹ * (f v).1 : Circle) : ℂ).re := fun v => by
    simp only [f, inv_mul_cancel_left]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo (harg v)
  have hf : ∀ v, f v ∉ Surface.torusTwoPoints := fun v h => by
    have h2 : v.1.1.1 = 1 := by
      rcases h with h | h
      exacts [congrArg Prod.snd h, congrArg Prod.snd h]
    have h1 : (f v).1 = 1 ∨ (f v).1 = Circle.exp Real.pi := by
      rcases h with h | h
      exacts [Or.inl (congrArg Prod.fst h), Or.inr (congrArg Prod.fst h)]
    have hpi : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi :=
      inv_eq_of_mul_eq_one_left (by rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi])
    have hx := hre v
    have key : a⁻¹ * (f v).1 = 1 := by
      rcases ha with rfl | rfl <;> rcases h1 with h1 | h1 <;> rw [h1] at hx ⊢
      · simp
      · simp [Circle.coe_exp] at hx; linarith
      · simp [hpi, Circle.coe_exp] at hx; linarith
      · simp
    simp only [f, inv_mul_cancel_left] at key
    have h0 := congrArg (fun w : Circle => Complex.arg (w : ℂ)) key
    simp only [Circle.coe_one, Complex.arg_one] at h0
    rw [Circle.arg_exp (by linarith [(harg v).1, Real.pi_pos])
      (by linarith [(harg v).2, Real.pi_pos])] at h0
    refine v.1.2 (Prod.ext h2 ?_)
    rw [← Circle.exp_arg v.1.1.2, show Complex.arg (v.1.1.2 : ℂ) = 0 by linarith, Circle.exp_zero]
    rfl
  have hbound : ∀ u : halfTorus a, Complex.arg ((a⁻¹ * u.1.1.1 : Circle) : ℂ) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun u =>
    abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl u.2))
  let g : halfTorus a → Circle × Circle := fun u =>
    (u.1.1.2, Circle.exp (2 * Complex.arg ((a⁻¹ * u.1.1.1 : Circle) : ℂ)))
  have harg2 : ∀ u, Complex.arg ((g u).2 : ℂ) = 2 * Complex.arg ((a⁻¹ * u.1.1.1 : Circle) : ℂ) :=
    fun u => Circle.arg_exp (by linarith [(hbound u).1]) (by linarith [(hbound u).2])
  have hg2 : ∀ u, (g u).2 ≠ Circle.exp Real.pi := fun u h => by
    have h' := harg2 u
    rw [h, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at h'
    linarith [(hbound u).2]
  have hg1 : ∀ u, g u ≠ 1 := fun u h => u.1.2 (by
    have h1 : u.1.1.2 = 1 := congrArg Prod.fst h
    have h2 := harg2 u
    rw [show (g u).2 = 1 from congrArg Prod.snd h, Circle.coe_one, Complex.arg_one] at h2
    have h3 : a⁻¹ * u.1.1.1 = 1 := by
      rw [← Circle.exp_arg (a⁻¹ * u.1.1.1),
        show Complex.arg ((a⁻¹ * u.1.1.1 : Circle) : ℂ) = 0 by linarith, Circle.exp_zero]
    rw [inv_mul_eq_one] at h3
    rcases ha with rfl | rfl
    exacts [Or.inl (Prod.ext h3.symm h1), Or.inr (Prod.ext h3.symm h1)])
  refine ⟨⟨⟨fun v => ⟨⟨f v, hf v⟩, hre v⟩, fun u => ⟨⟨g u, hg1 u⟩, hg2 u⟩, fun v => ?_,
    fun u => ?_⟩, ?_, ?_⟩⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    simp only [g, f, inv_mul_cancel_left]
    rw [Circle.arg_exp (by linarith [(harg v).1, Real.pi_pos])
      (by linarith [(harg v).2, Real.pi_pos]), mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]
  · refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    show a * Circle.exp (Complex.arg ((g u).2 : ℂ) / 2) = _
    rw [harg2, mul_div_cancel_left₀ _ two_ne_zero, Circle.exp_arg, mul_inv_cancel_left]
  · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _) _
    refine continuous_const.mul (Circle.exp.continuous.comp
      ((continuous_iff_continuousAt.2 fun v => ?_).div_const 2))
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
      ⟨fun h => v.2 (by rw [← h, Circle.exp_arg]), Circle.coe_ne_zero _⟩)).comp
      (f := fun v : meridianCompl => (v.1.1.2 : ℂ)) (by fun_prop)
  · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _) _
    refine Circle.exp.continuous.comp ((continuous_iff_continuousAt.2 fun u => ?_).const_mul 2)
    exact (Complex.continuousAt_arg (Or.inl u.2)).comp
      (f := fun u : halfTorus a => ((a⁻¹ * u.1.1.1 : Circle) : ℂ)) (by fun_prop)

/-- The punctures filled in. -/
def twiceIncl : Surface.twicePuncturedTorus → Circle × Circle := Subtype.val

/-- A torus with two punctures. -/
theorem isPuncturedSurface_twiceIncl : Surface.IsPuncturedSurface twiceIncl 1 2 := by
  have hrange : (Set.range twiceIncl)ᶜ = Surface.torusTwoPoints := by
    rw [twiceIncl, Subtype.range_coe, compl_compl]
  have hne : (1 : Circle × Circle) ≠ (Circle.exp Real.pi, 1) := fun h => by
    have := congrArg (fun v : Circle × Circle => (v.1 : ℂ)) h
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
    norm_num at this
  have hfin : Surface.torusTwoPoints.Finite := (Set.finite_singleton _).insert _
  exact ⟨Surface.isOfType_of_homeomorph_standard Surface.torusHomeomorphStandard,
    hfin.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal, by rw [hrange]; exact hfin,
    by rw [hrange]; exact Set.ncard_pair hne⟩

/-- **An example with two curves**: the circles `z = ± i` cut the torus without two points into
two pairs of pants. -/
theorem isPantsSystem_twoCircles : IsPantsSystem twoCircles := by
  have hre : ∀ b (w : Circle), ((twoCircles b w).1.1 : ℂ).re = 0 := fun b w => by
    cases b <;> simp [twoCircles, Circle.coe_exp]
  have hne : Circle.exp (Real.pi / 2) ≠ Circle.exp (-(Real.pi / 2)) := fun h => by
    have := congrArg (fun v : Circle => (v : ℂ).im) h
    simp [Circle.coe_exp] at this
    norm_num at this
  refine ⟨fun b => ((twoCircles b).continuous.isClosedEmbedding fun w w' h =>
    congrArg (fun v : Surface.twicePuncturedTorus => v.1.2) h).isEmbedding, fun b b' hbb => ?_, ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, rfl⟩ ⟨w', h⟩
    have := congrArg (fun v : Surface.twicePuncturedTorus => v.1.1) h
    cases b <;> cases b' <;> simp [twoCircles] at hbb this
    exacts [hne (this.trans (Circle.exp_neg _).symm), hne (this.symm.trans (Circle.exp_neg _).symm)]
  have hU : (⋃ b, Set.range (twoCircles b))ᶜ = {w | ((w.1.1 : Circle) : ℂ).re ≠ 0} := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
    refine not_congr ⟨fun ⟨b, v, h⟩ => h ▸ hre b v, fun h => ?_⟩
    have hn := Circle.normSq_coe w.1.1
    rw [Complex.normSq_apply, h, zero_mul, zero_add] at hn
    rcases mul_self_eq_one_iff.1 hn with h' | h'
    · exact ⟨true, w.1.2, Subtype.ext (Prod.ext (Circle.ext (Complex.ext
        (by simp [twoCircles, h]) (by simp [twoCircles, h']))) rfl)⟩
    · exact ⟨false, w.1.2, Subtype.ext (Prod.ext (Circle.ext (Complex.ext
        (by simp [twoCircles, h]) (by simp [twoCircles, h']))) rfl)⟩
  refine ⟨?_, ⟨_, _, isPuncturedSurface_twiceIncl.isOfType⟩, inferInstance⟩
  intro y hy
  rw [hU] at hy ⊢
  have hopen : ∀ a, IsOpen (halfTorus a) := fun a => isOpen_lt continuous_const (by fun_prop)
  have hdisj : Disjoint (halfTorus 1) (halfTorus (Circle.exp Real.pi)) :=
    Set.disjoint_left.2 fun w h h' => by
      simp [halfTorus, Circle.coe_exp, Complex.exp_pi_mul_I] at h h'
      linarith
  have hunion : halfTorus 1 ∪ halfTorus (Circle.exp Real.pi) =
      {w | ((w.1.1 : Circle) : ℂ).re ≠ 0} := by
    ext w
    simp [halfTorus, Circle.coe_exp, Complex.exp_pi_mul_I, lt_or_lt_iff_ne, ne_comm]
  obtain ⟨e⟩ := nonempty_meridianCompl_homeomorph
  have hpiece : ∀ a b : Circle, a = 1 ∨ a = Circle.exp Real.pi →
      Disjoint (halfTorus a) (halfTorus b) →
      halfTorus a ∪ halfTorus b = {w | ((w.1.1 : Circle) : ℂ).re ≠ 0} → y ∈ halfTorus a →
      Surface.IsOfType
        (connectedComponentIn {w | ((w.1.1 : Circle) : ℂ).re ≠ 0} y) 0 0 3 := by
    intro a b ha hd hu hy'
    obtain ⟨e'⟩ := nonempty_halfTorus_homeomorph ha
    have hc : IsPreconnected (halfTorus a) := isPreconnected_iff_preconnectedSpace.2
      ((e.trans e').surjective.denseRange.preconnectedSpace (e.trans e').continuous)
    have heq : connectedComponentIn {w | ((w.1.1 : Circle) : ℂ).re ≠ 0} y = halfTorus a :=
      Set.Subset.antisymm
        (isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen a) (hopen b) hd
          (hu ▸ connectedComponentIn_subset _ _) ⟨y, mem_connectedComponentIn hy, hy'⟩)
        (hc.subset_connectedComponentIn hy' (hu ▸ Set.subset_union_left))
    rw [heq]
    exact (DecoratedSanity.isPuncturedSurface_incl.isOfType).of_homeomorph (e.trans e')
  rcases (hunion.symm.subset hy) with h | h
  · exact hpiece _ _ (Or.inl rfl) hdisj hunion h
  · exact hpiece _ _ (Or.inr rfl) hdisj.symm (by rw [Set.union_comm, hunion]) h

/-- Two equal cosets of the multiples of positive numbers have equal spacing. -/
theorem half_length_eq {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : {t : ℝ | ∃ m : ℤ, t = a + m * u} = {t | ∃ m : ℤ, t = b + m * v}) : u = v := by
  obtain ⟨j, hj⟩ := h.subset ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := h.subset ⟨1, rfl⟩
  obtain ⟨l, hl⟩ := h.superset ⟨j + 1, rfl⟩
  push_cast at hj hk hl
  have h1 : u = ((k - j : ℤ) : ℝ) * v := by push_cast; linarith
  have h2 : v = (l : ℝ) * u := by linarith
  have h3 : (0 : ℤ) < k - j := by
    have : (0 : ℝ) < ((k - j : ℤ) : ℝ) := pos_of_mul_pos_left (h1 ▸ hu) hv.le
    exact_mod_cast this
  have h4 : (0 : ℤ) < l := by
    have : (0 : ℝ) < (l : ℝ) := pos_of_mul_pos_left (h2 ▸ hv) hu.le
    exact_mod_cast this
  have h5 : (((k - j) * l : ℤ) : ℝ) = 1 := by
    push_cast at h1 ⊢
    refine mul_right_cancel₀ hu.ne' ?_
    rw [one_mul, mul_assoc, ← h2, ← h1]
  have h6 : k - j = 1 := by
    have : (k - j) * l = 1 := by exact_mod_cast h5
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 this with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  simpa [h6] using h1

/-- **Each curve has its own twist**: at some point the two circles have different values, as two
length–twist pairs are needed to give Penner's form of the twice-punctured torus its rank. -/
theorem exists_twistValues_ne :
    ∃ x, twistValues twiceIncl Surface.IdealTriangulation.twicePuncturedTorus twoCircles false x ≠
      twistValues twiceIncl Surface.IdealTriangulation.twicePuncturedTorus twoCircles true x := by
  by_contra! hall
  obtain ⟨-, hlam, ⟨aR, aL, τ, hτ⟩, hform⟩ :=
    FurtherTheory.exists_twistFunction_and_formula_of_pants isPuncturedSurface_twiceIncl
    Surface.IdealTriangulation.twicePuncturedTorus twoCircles isPantsSystem_twoCircles
  obtain ⟨X, -, h⟩ := hform aR aL τ hτ
  have hlen : ∀ x, FiniteAreaSpace.lengthFunction (twoCircles true) x =
      FiniteAreaSpace.lengthFunction (twoCircles false) x := fun x => by
    obtain ⟨h1, a, ha⟩ := exists_twistValues_eq isPuncturedSurface_twiceIncl
      Surface.IdealTriangulation.twicePuncturedTorus isPantsSystem_twoCircles false x
    obtain ⟨h2, b, hb⟩ := exists_twistValues_eq isPuncturedSurface_twiceIncl
      Surface.IdealTriangulation.twicePuncturedTorus isPantsSystem_twoCircles true x
    linarith [half_length_eq (half_pos h1) (half_pos h2) (ha.symm.trans ((hall x).trans hb))]
  obtain ⟨x, hx⟩ := hlam (fun _ => 1) fun _ => one_pos
  have hone : ∀ e, Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x
      (Surface.IdealTriangulation.twicePuncturedTorus.edgeSet e))) = 1 := congrFun hx
  have hside : ∀ q k, Surface.IdealTriangulation.twicePuncturedTorus.side q k =
      Surface.IdealTriangulation.doubleSide q k := fun _ _ => rfl
  let v : Fin 3 × Fin 2 → Fin 3 × Fin 2 → ℝ := fun e => Pi.single e 1
  have e1 := (h x).2 (v (0, 0)) (v (2, 0))
  have e2 := (h x).2 (v (0, 1)) (v (2, 1))
  have e3 := (h x).2 (v (0, 0)) (v (0, 1))
  have e4 := (h x).2 (v (2, 0)) (v (2, 1))
  have e5 := (h x).2 (v (0, 0)) (v (2, 1))
  have e6 := (h x).2 (v (2, 0)) (v (0, 1))
  simp only [hone] at e1 e2 e3 e4 e5 e6
  simp [weilPeterssonPullback, hlen, Fintype.sum_prod_type, Fin.sum_univ_succ, hside,
    Surface.IdealTriangulation.doubleSide, v, Pi.single_apply] at e1 e2 e3 e4 e5 e6
  -- equal lengths leave a form of rank two, whose Pfaffian vanishes
  nlinarith [congrArg₂ (· * ·) e1 e2,
    congrArg₂ (· * ·) e3 e4, congrArg₂ (· * ·) e5 e6]

/-! ### A system that fills the surface -/

/-- The fixed points of a matrix are the zeros of this polynomial. -/
def fixPoly (M : SL(2, ℝ)) (x : ℝ) : ℝ :=
  M 1 0 * x ^ 2 + (M 1 1 - M 0 0) * x - M 0 1

/-- The level two group has hyperbolic elements with fixed points next to any two rationals. -/
theorem exists_deck_fixed_near {a b : ℚ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < (b : ℝ) - a) :
    ∃ M ∈ sanov.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)), ∃ a' b' x₀ : ℝ,
      |a' - a| < δ ∧ |b' - b| < δ ∧ fixPoly M a' = 0 ∧ fixPoly M b' = 0 ∧ fixPoly M x₀ ≠ 0 := by
  obtain ⟨p, q, hq, ha⟩ : ∃ p q : ℤ, 0 < q ∧ (a : ℝ) = p / q :=
    ⟨a.num, a.den, by exact_mod_cast a.pos, by rw [Rat.cast_def]; norm_cast⟩
  obtain ⟨r, s, hs, hb⟩ : ∃ r s : ℤ, 0 < s ∧ (b : ℝ) = r / s :=
    ⟨b.num, b.den, by exact_mod_cast b.pos, by rw [Rat.cast_def]; norm_cast⟩
  let par : ℤ → ℤ → ℕ → SL(2, ℤ) := fun u w m =>
    ⟨!![1 - 4 * m * (u * w), 4 * m * (u * u); -(4 * m * (w * w)), 1 + 4 * m * (u * w)], by
      rw [Matrix.det_fin_two_of]; ring⟩
  have hpar : ∀ u w m, par u w m ∈ sanov := fun u w m => by
    rw [mem_sanov]
    refine ⟨⟨-(m * (u * w)), ?_⟩, ⟨2 * m * (u * u), ?_⟩, ⟨-(2 * m * (w * w)), ?_⟩,
      ⟨m * (u * w), ?_⟩⟩ <;> simp [par] <;> ring
  let Mf : ℕ → SL(2, ℝ) := fun m =>
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (par p q m * par r s m)
  let B : ℝ → ℝ := fun x => ((p : ℝ) * s - q * r) * ((q : ℝ) * x - p) * (r - s * x)
  let A : ℝ → ℝ := fun x => -((q : ℝ) * x - p) ^ 2 - ((s : ℝ) * x - r) ^ 2
  have hφ : ∀ m x, fixPoly (Mf m) x = 4 * m * A x + 16 * (m : ℝ) ^ 2 * B x := fun m x => by
    have hprod : ∀ i j, (Mf m) i j =
        ((par p q m i 0 * par r s m 0 j + par p q m i 1 * par r s m 1 j : ℤ) : ℝ) := fun i j => by
      simp [Mf, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [fixPoly, hprod]
    simp [A, B, par]
    ring
  have hlim : ∀ x, Tendsto (fun m : ℕ => fixPoly (Mf m) x / (m : ℝ) ^ 2) atTop (𝓝 (16 * B x)) := by
    intro x
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (4 * A x)).add
      (tendsto_const_nhds (x := 16 * B x)))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with m hm
    have : (m : ℝ) ≠ 0 := by positivity
    rw [hφ]
    field_simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hB : ∀ x, B x = ((q : ℝ) * s) ^ 2 * ((b : ℝ) - a) * (x - a) * (x - b) := fun x => by
    rw [ha, hb]
    simp only [B]
    field_simp
    ring
  have hsign : ∀ c : ℝ, (c = a ∨ c = b) → B (c - δ) * B (c + δ) < 0 := fun c hc => by
    have hqs : 0 < ((q : ℝ) * s) ^ 2 * ((b : ℝ) - a) := mul_pos (by positivity) (hδ.trans hδ')
    rw [hB, hB]
    rcases hc with rfl | rfl
    · have h1 : 0 < ((b : ℝ) - a + δ) * ((b : ℝ) - a - δ) := mul_pos (by linarith) (by linarith)
      nlinarith [mul_pos (mul_pos (mul_pos hqs hqs) h1) (mul_pos hδ hδ)]
    · have h1 : 0 < ((b : ℝ) - a + δ) * ((b : ℝ) - a - δ) := mul_pos (by linarith) (by linarith)
      nlinarith [mul_pos (mul_pos (mul_pos hqs hqs) h1) (mul_pos hδ hδ)]
  have hev : ∀ c : ℝ, (c = a ∨ c = b) →
      ∀ᶠ m : ℕ in atTop, fixPoly (Mf m) (c - δ) * fixPoly (Mf m) (c + δ) < 0 := fun c hc => by
    have h := ((hlim (c - δ)).mul (hlim (c + δ))).eventually_lt_const
      (show 16 * B (c - δ) * (16 * B (c + δ)) < 0 by nlinarith [hsign c hc])
    filter_upwards [h] with m hm
    rw [div_mul_div_comm, div_lt_iff₀ (by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hm
      · positivity), zero_mul] at hm
    exact hm
  obtain ⟨m, hma, hmb⟩ := ((hev a (Or.inl rfl)).and (hev b (Or.inr rfl))).exists
  have hroot : ∀ c : ℝ, fixPoly (Mf m) (c - δ) * fixPoly (Mf m) (c + δ) < 0 →
      ∃ c', |c' - c| < δ ∧ fixPoly (Mf m) c' = 0 := fun c h => by
    have hcont : Continuous (fixPoly (Mf m)) := by unfold fixPoly; fun_prop
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨c', hc', e⟩ := intermediate_value_Ioo' (by linarith) hcont.continuousOn
        (⟨h2, h1⟩ : (0 : ℝ) ∈ Set.Ioo (fixPoly (Mf m) (c + δ)) (fixPoly (Mf m) (c - δ)))
      exact ⟨c', abs_lt.2 ⟨by linarith [hc'.1], by linarith [hc'.2]⟩, e⟩
    · obtain ⟨c', hc', e⟩ := intermediate_value_Ioo (by linarith) hcont.continuousOn
        (⟨h1, h2⟩ : (0 : ℝ) ∈ Set.Ioo (fixPoly (Mf m) (c - δ)) (fixPoly (Mf m) (c + δ)))
      exact ⟨c', abs_lt.2 ⟨by linarith [hc'.1], by linarith [hc'.2]⟩, e⟩
  obtain ⟨a', ha', ea⟩ := hroot a hma
  obtain ⟨b', hb', eb⟩ := hroot b hmb
  refine ⟨Mf m, ⟨_, mul_mem (hpar p q m) (hpar r s m), rfl⟩, a', b', (a : ℝ) - δ, ha', hb', ea, eb,
    fun h => ?_⟩
  rw [h, zero_mul] at hma
  exact lt_irrefl _ hma

/-- Two fixed points on the line give the axis of a translation. -/
theorem exists_frame {M : SL(2, ℝ)} {a b x₀ : ℝ} (hab : a < b) (ha : fixPoly M a = 0)
    (hb : fixPoly M b = 0) (h₀ : fixPoly M x₀ ≠ 0) :
    ∃ (g : SL(2, ℝ)) (L : ℝ), 0 < L ∧ (∀ z : ℍ, M • g • z = g • dil (L / 2) • z) ∧
      ∀ z : ℍ, (z.re - a) * (z.re - b) + z.im * z.im = 0 → ∃ r, z = g • radialPoint r 0 := by
  have hd : 0 < √(b - a) := Real.sqrt_pos.2 (sub_pos.2 hab)
  let g : SL(2, ℝ) := ⟨!![b / √(b - a), a / √(b - a); 1 / √(b - a), 1 / √(b - a)], by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [Real.sq_sqrt (sub_nonneg.2 hab.le)]⟩
  have hg : ∀ z : ℍ, ((g • z : ℍ) : ℂ) = ((b : ℂ) * z + a) / ((z : ℂ) + 1) := fun z => by
    have h1 : (z : ℂ) + 1 ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      exact z.im_pos.ne' this
    have h2 : ((√(b - a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [sl2_smul_coe]
    simp [g]
    field_simp
  have hl : (M 1 0 * b + M 1 1) * (M 1 0 * a + M 1 1) = 1 ∧
      M 0 0 * b + M 0 1 = b * (M 1 0 * b + M 1 1) ∧ M 0 0 * a + M 0 1 = a * (M 1 0 * a + M 1 1) :=
          by
    have e1 : M 0 0 * b + M 0 1 = b * (M 1 0 * b + M 1 1) := by
      unfold fixPoly at hb; linarith
    have e2 : M 0 0 * a + M 0 1 = a * (M 1 0 * a + M 1 1) := by
      unfold fixPoly at ha; linarith
    refine ⟨mul_right_cancel₀ (sub_ne_zero.2 hab.ne') ?_, e1, e2⟩
    linear_combination -(M 1 0 * a + M 1 1) * e1 + (M 1 0 * b + M 1 1) * e2 +
      (b - a) * sl2_det M
  obtain ⟨h1, eb, ea⟩ := hl
  set l := M 1 0 * b + M 1 1 with hl
  have hl0 : l ≠ 0 := left_ne_zero_of_mul (h1.trans_ne one_ne_zero)
  have hl1 : l * l ≠ 1 := fun h => by
    have e : M 1 0 * (b - a) = 0 := by
      have : M 1 0 * a + M 1 1 = l := mul_left_cancel₀ hl0 (by rw [h1, h])
      rw [hl] at this
      linarith
    have h10 : M 1 0 = 0 := (mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 hab.ne')
    have hlin : M 1 1 - M 0 0 = 0 := by
      have : (M 1 1 - M 0 0) * (b - a) = 0 := by
        rw [hl, h10] at eb; rw [h10] at ea; linarith
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab.ne')
    refine h₀ ?_
    unfold fixPoly at hb ⊢
    rw [h10, hlin] at hb ⊢
    linarith
  set L := Real.log (l * l)
  have hM : ∀ z : ℍ, M • g • z = g • dil (L / 2) • z := fun z => by
    refine UpperHalfPlane.ext ?_
    have hz1 : (z : ℂ) + 1 ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      exact z.im_pos.ne' this
    have hw : ((l * l : ℝ) : ℂ) * (z : ℂ) + 1 ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp [hl0] at this
      exact z.im_pos.ne' this
    rw [sl2_smul_coe, hg, hg, dil_smul_coe, mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (mul_self_pos.2 hl0), mul_div_assoc', mul_div_assoc', div_add' _ _ _ hz1,
      div_add' _ _ _ hz1, div_div_div_cancel_right₀ hz1]
    have hr : M 1 0 * a + M 1 1 = 1 / l := by field_simp; linarith
    rw [show (M 0 0 : ℂ) * ((b : ℂ) * z + a) + (M 0 1 : ℂ) * ((z : ℂ) + 1) =
        ((M 0 0 * b + M 0 1 : ℝ) : ℂ) * z + ((M 0 0 * a + M 0 1 : ℝ) : ℂ) by push_cast; ring,
      show (M 1 0 : ℂ) * ((b : ℂ) * z + a) + (M 1 1 : ℂ) * ((z : ℂ) + 1) =
        ((l : ℝ) : ℂ) * z + ((M 1 0 * a + M 1 1 : ℝ) : ℂ) by rw [hl]; push_cast; ring,
      eb, ea, hr]
    have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0
    push_cast
    field_simp
  have haxis : ∀ z : ℍ, (z.re - a) * (z.re - b) + z.im * z.im = 0 →
      ∃ r, z = g • radialPoint r 0 := fun z hz => by
    have hn : Complex.normSq ((b : ℂ) - z) ≠ 0 := (Complex.normSq_pos.2 fun h => by
      have := congrArg Complex.im h
      simp at this
      exact z.im_pos.ne' this).ne'
    have hbz : (b : ℂ) - z ≠ 0 := fun h => hn (by simp [h])
    have hw : ((g⁻¹ • z : ℍ) : ℂ) = ((z : ℂ) - a) / ((b : ℂ) - z) := by
      have h := congrArg UpperHalfPlane.coe (smul_inv_smul g z)
      rw [hg, div_eq_iff (fun h => by
        have := congrArg Complex.im h
        simp at this
        exact (g⁻¹ • z).im_pos.ne' this)] at h
      field_simp
      linear_combination h
    have h0 : (g⁻¹ • z).re = 0 := by
      rw [← coe_re, hw, Complex.div_re, ← add_div]
      simp
      left
      nlinarith
    refine ⟨⟨_, (g⁻¹ • z).im_pos⟩, ?_⟩
    rw [← exists_eq_radialPoint h0, smul_inv_smul]
  rcases (Real.log_ne_zero_of_pos_of_ne_one (mul_self_pos.2 hl0) hl1).lt_or_gt with hneg | hpos
  · refine ⟨g * axisFlip, -L, neg_pos.2 hneg, fun z => ?_, fun z hz => ?_⟩
    · have e : axisFlip • dil (-L / 2) • z = dil (L / 2) • axisFlip • z := UpperHalfPlane.ext (by
        rw [axisFlip_smul_coe, dil_smul_coe, dil_smul_coe, axisFlip_smul_coe,
          mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero, Real.exp_neg]
        have := z.ne_zero
        have : ((Real.exp L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos L).ne'
        push_cast [-Complex.ofReal_exp]
        field_simp)
      rw [mul_smul, mul_smul, e, hM]
    · obtain ⟨r, rfl⟩ := haxis z hz
      refine ⟨⟨(r : ℝ)⁻¹, inv_pos.2 r.2⟩, ?_⟩
      rw [mul_smul, axisFlip_smul_radialPoint, neg_zero]
      congr 2
      exact Subtype.ext (inv_inv (r : ℝ)).symm
  · exact ⟨g, L, hpos, hM, haxis⟩

/-- Every two points are separated by the axis of an element of the level two group. -/
theorem exists_axis_between {P Q : ℍ} (hPQ : P ≠ Q) :
    ∃ M ∈ sanov.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)), ∃ (g : SL(2, ℝ)) (L : ℝ),
      0 < L ∧ (∀ z : ℍ, M • g • z = g • dil (L / 2) • z) ∧
        ∀ γ : ℝ → ℍ, Continuous γ → γ 0 = P → γ 1 = Q →
          ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ r, γ t = g • radialPoint r 0 := by
  let F : ℍ → ℝ × ℝ → ℝ := fun z v => (z.re - v.1) * (z.re - v.2) + z.im * z.im
  obtain ⟨v, hv, hv1⟩ : ∃ v : ℝ × ℝ, F P v * F Q v < 0 ∧ v.1 < v.2 := by
    obtain ⟨c, hc⟩ : ∃ c : ℝ, F P (c, c) ≠ F Q (c, c) := by
      by_contra! h
      have h0 := h 0
      have h1 := h 1
      simp only [F] at h0 h1
      have hre : P.re = Q.re := by linarith
      refine hPQ (UpperHalfPlane.ext (Complex.ext hre ?_))
      rw [hre] at h0
      exact (mul_self_inj P.im_pos.le Q.im_pos.le).1 (by linarith)
    have hpos : ∀ z : ℍ, 0 < F z (c, c) := fun z => by
      simp only [F]; nlinarith [mul_self_nonneg (z.re - c), z.im_pos]
    set m := (F P (c, c) + F Q (c, c)) / 2 with hm'
    have hm : 0 < m := by rw [hm']; linarith [hpos P, hpos Q]
    refine ⟨(c - √m, c + √m), ?_, by linarith [Real.sqrt_pos.2 hm]⟩
    have e : ∀ z : ℍ, F z (c - √m, c + √m) = F z (c, c) - m := fun z => by
      simp only [F]
      nlinarith [Real.mul_self_sqrt hm.le]
    rw [e, e]
    have : 0 < (F P (c, c) - F Q (c, c)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hc)
    rw [hm']
    nlinarith
  have hopen : IsOpen {w : ℝ × ℝ | F P w * F Q w < 0 ∧ w.1 < w.2} :=
    (isOpen_lt (f := fun w => F P w * F Q w) (by simp only [F]; fun_prop) continuous_const).inter
        (isOpen_lt continuous_fst continuous_snd)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen v ⟨hv, hv1⟩
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show v.1 < v.1 + η / 2 by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v.2 < v.2 + η / 2 by linarith)
  have hd : ∀ {u w : ℝ}, |u - v.1| < η → |w - v.2| < η → F P (u, w) * F Q (u, w) < 0 ∧ u < w :=
    fun hu hw => hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hu hw)
  have hab : (a : ℝ) < b := (hd (abs_lt.2 ⟨by linarith, by linarith⟩)
    (abs_lt.2 ⟨by linarith, by linarith⟩)).2
  obtain ⟨M, hM, a', b', x₀, h1, h2, e1, e2, e0⟩ := exists_deck_fixed_near
    (a := a) (b := b) (δ := min (η / 2) (((b : ℝ) - a) / 2)) (lt_min (half_pos hη) (by linarith))
    ((min_le_right _ _).trans_lt (by linarith))
  have hA := abs_lt.1 (h1.trans_le (min_le_left _ _))
  have hB := abs_lt.1 (h2.trans_le (min_le_left _ _))
  obtain ⟨hF, hlt⟩ := hd (u := a') (w := b') (abs_lt.2 ⟨by linarith, by linarith⟩)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨g, L, hL, hg, hax⟩ := exists_frame hlt e1 e2 e0
  refine ⟨M, hM, g, L, hL, hg, fun γ hγ h0 h1 => ?_⟩
  have hc : Continuous fun t => F (γ t) (a', b') := by simp only [F]; fun_prop
  have h0' : (fun t => F (γ t) (a', b')) 0 = F P (a', b') := by simp [h0]
  have h1' : (fun t => F (γ t) (a', b')) 1 = F Q (a', b') := by simp [h1]
  obtain ⟨t, ht, e⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, F (γ t) (a', b') = 0 := by
    rcases mul_neg_iff.1 hF with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' zero_le_one hc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h1'.trans_le hn.le, hp.le.trans h0'.ge⟩)
    · exact intermediate_value_Icc zero_le_one hc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h0'.trans_le hn.le, hp.le.trans h1'.ge⟩)
  exact ⟨t, ht, hax _ e⟩

/-- In the system of all closed geodesics of the sphere with three punctures the figure eight has
no seams. -/
theorem twistValues_all_geodesics :
    twistValues (S := twicePuncturedPlane) Surface.TwicePuncturedPlane.toSphere planeTriangulation
      (fun j : {d : C(Circle, twicePuncturedPlane) // IsGeodesicRepresentative planeProj d d} =>
        j.1) ⟨figureEight, isGeodesicRepresentative_figureEight⟩
      (FiniteAreaSpace.mk planeProj isFiniteAreaUniformization_planeProj) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro τ ⟨p', hp', hmk, -, γ', hγ', e, -, R, -, hseam, -, -⟩
  obtain ⟨h, G, hh, hG⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 hmk
  obtain ⟨hd, hq, hloc, hf⟩ := Hyperbolic.PlaneConvexity.isUniformization_sphereProj
  have hΔ : IsUniformization _ (planeProj : ℍ → twicePuncturedPlane) :=
    ⟨hd, spherePlaneHomeo.isQuotientMap.comp hq, spherePlaneHomeo.isLocalHomeomorph.comp hloc,
      fun z w => spherePlaneHomeo.injective.eq_iff.trans (hf z w)⟩
  -- the first stretch of a seam is free
  obtain ⟨L, hL, hfree⟩ : ∃ L > 0, ∀ s ∈ Set.Ioo 0 L,
      p' (e • radialPoint R (1 * s)) ∉ ⋃ j, Set.range (γ' j) := by
    rcases hseam with ⟨-, hU, -⟩ | ⟨L, hL, -, hU, -⟩
    · exact ⟨1, one_pos, fun s hs => hU s hs.1⟩
    · exact ⟨L, hL, hU⟩
  let path : ℝ → ℍ := fun t => G (e • radialPoint R (L / 3 + t * (L / 3)))
  have hpath : Continuous path := G.continuous.comp ((continuous_const_smul e).comp
    ((isometry_radialPoint R).continuous.comp (by fun_prop)))
  have hne : path 0 ≠ path 1 := fun h => by
    have := (isometry_radialPoint R).injective (MulAction.injective e (G.injective h))
    linarith
  obtain ⟨M, hM, g, L₀, hL₀, hg, hmeet⟩ := exists_axis_between hne
  obtain ⟨t, ht, r, hr⟩ := hmeet path hpath rfl rfl
  -- the closed geodesic of `M`
  let l : C(ℝ, ℍ) := ⟨fun s => g • axisPoint (L₀ * s),
    (continuous_const_smul g).comp ((isometry_vertical_line 0).continuous.comp (by fun_prop))⟩
  have hstep : ∀ s, M • l s = l (s + 1) := fun s => by
    show M • g • axisPoint (L₀ * s) = g • axisPoint (L₀ * (s + 1))
    rw [hg]
    congr 1
    refine UpperHalfPlane.ext ?_
    rw [dil_smul_coe, coe_axisPoint, coe_axisPoint, mul_div_cancel₀ _ two_ne_zero, mul_add,
      mul_one, Real.exp_add]
    push_cast
    ring
  obtain ⟨d₀, hd₀⟩ := exists_continuous_descend (X := Unit)
    (f := fun x : Unit × ℝ => planeProj (l x.2))
    (planeProj.continuous.comp (l.continuous.comp continuous_snd)) fun _ s => by
      show planeProj (l (s + 1)) = planeProj (l s)
      rw [← hstep]
      exact ((hΔ.2.2.2 _ _).2 ⟨M, hM, rfl⟩).symm
  let d : C(Circle, twicePuncturedPlane) := d₀.comp ⟨fun z => ((), z), by fun_prop⟩
  have hd' : ∀ s : ℝ, planeProj (l s) = d (Circle.exp (2 * Real.pi * s)) := fun s =>
    (hd₀ () s).symm
  have hdd : IsGeodesicRepresentative planeProj d d := ⟨.refl _, g, L₀, hL₀, fun s => by
    rw [← hd', radialPoint_zero]
    simp [l]⟩
  obtain ⟨hhom, g', L', hL', hγ⟩ := hγ' ⟨d, hdd⟩
  obtain ⟨N, hN⟩ : ∃ N : SL(2, ℝ), ∀ r, G (g' • radialPoint r 0) = N • radialPoint r 0 := by
    obtain ⟨N, hN | hN⟩ := exists_eq_smul_or_smul_mirror
      (G.isometry.comp (isometry_smul ℍ g'))
    · exact ⟨N, fun r => hN _⟩
    · refine ⟨N, fun r => (hN _).trans (congrArg _ (UpperHalfPlane.ext (Complex.ext ?_ ?_)))⟩
      · simp [radialPoint, mirror]
      · simp [radialPoint, mirror]
  have hback : ∀ z, h (p' z) = planeProj (G z) := congrFun hG
  have hloop : ∀ s : ℝ, ((⟨h, h.continuous⟩ : C(_, _)).comp (γ' ⟨d, hdd⟩))
      (Circle.exp (2 * Real.pi * s)) =
        planeProj (N • radialPoint ⟨Real.exp (L' * s), Real.exp_pos _⟩ 0) := fun s => by
    rw [← hN, ← hback, ← hγ]
    rfl
  obtain ⟨-, δ, hδ, τ', hτ⟩ := hΔ.exists_eq_of_geodesic_loop
    ((Surface.homotopic_comp_of_isotopicB hh _).trans hhom) hd' hM ((hstep 0).trans (by simp))
    hL₀ hL' hg hloop
  -- the crossing point is on the system
  let R₀ : {R : ℝ // 0 < R} := ⟨Real.exp (-(2 * τ')) * r, mul_pos (Real.exp_pos _) r.2⟩
  have hR₀ : planeProj (g • radialPoint r 0) = planeProj (N • radialPoint R₀ 0) := by
    rw [hτ, dil_smul_radialPoint, hΔ.apply_smul hδ]
    refine congrArg (fun u => planeProj (g • radialPoint u 0)) (Subtype.ext ?_)
    simp [R₀, ← mul_assoc, ← Real.exp_add]
  have hmem : p' (g' • radialPoint R₀ 0) ∈ Set.range (γ' ⟨d, hdd⟩) := by
    refine ⟨Circle.exp (2 * Real.pi * (Real.log R₀ / L')), ?_⟩
    rw [hγ]
    congr 3
    exact Subtype.ext (by
      show Real.exp (L' * (Real.log R₀ / L')) = R₀
      rw [mul_div_cancel₀ _ hL'.ne', Real.exp_log R₀.2])
  refine hfree (L / 3 + t * (L / 3)) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ ?_
  rw [one_mul]
  refine Set.mem_iUnion.2 ⟨⟨d, hdd⟩, ?_⟩
  convert hmem using 1
  refine h.injective ?_
  rw [hback, hback, hN]
  exact (congrArg _ hr).trans hR₀

/-- **The seams avoid the whole system**: the closed geodesics of the sphere with three
punctures fill it, so with all of them in the system no curve has a twist, though the figure
eight alone has the twist `0`. -/
theorem exists_filling_system :
    ∃ (κ : Type) (c : κ → C(Circle, twicePuncturedPlane)) (i : κ) (p : ℍ → twicePuncturedPlane)
      (hp : IsFiniteAreaUniformization p),
      (∀ j, IsGeodesicRepresentative p (c j) (c j)) ∧ PreservesFaceOrder planeTriangulation p ∧
      (∃ g : SL(2, ℝ), (∀ r, p (g • radialPoint r 0) ∈ Set.range (c i)) ∧
        (0 : ℝ) ∈ twistDisplacements (S := twicePuncturedPlane)
          Surface.TwicePuncturedPlane.toSphere (fun z => p (g • z))
          (Set.range (c i))) ∧
      twistValues (S := twicePuncturedPlane) Surface.TwicePuncturedPlane.toSphere
        planeTriangulation c i (FiniteAreaSpace.mk p hp) = ∅ := by
  refine ⟨{d : C(Circle, twicePuncturedPlane) // IsGeodesicRepresentative planeProj d d},
    Subtype.val, ⟨figureEight, isGeodesicRepresentative_figureEight⟩, planeProj,
    isFiniteAreaUniformization_planeProj, fun j => j.2, preservesFaceOrder_planeProj,
    ⟨toAxis, axis_mem, nearFoot, nearFoot,
      iUnion_range ▸ isSeamFoot_figureEight (Or.inl rfl) _ (Or.inl rfl),
      iUnion_range ▸ isSeamFoot_figureEight (Or.inr rfl) _ (Or.inl rfl), (sub_self _).symm⟩,
    twistValues_all_geodesics⟩

/-- **The whole system is avoided**: with all closed geodesics of the sphere in the system the
auxiliary curve that has the twist `log (3 + 2√2)` alone has none. -/
theorem exists_filling_system_auxiliary :
    ∃ (κ : Type) (c : κ → C(Circle, twicePuncturedPlane)) (i : κ),
      c i = figureEight ∧ (∀ j, IsGeodesicRepresentative planeProj (c j) (c j)) ∧
      auxiliaryTwists incl planeProj c i (endLoop 1 (Or.inl rfl))
        (endLoop (-(farFoot : ℝ)) (Or.inr (Or.inr rfl))) = ∅ := by
  refine ⟨{d : C(Circle, twicePuncturedPlane) // IsGeodesicRepresentative planeProj d d},
    Subtype.val, ⟨figureEight, isGeodesicRepresentative_figureEight⟩, rfl, fun j => j.2, ?_⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun τ hτ => ?_
  exact (twistValues_all_geodesics.subset (mem_twistValues_of_auxiliary (c := Subtype.val)
    (hp := isFiniteAreaUniformization_planeProj) preservesFaceOrder_planeProj hτ)).elim

/-! ### The pulled back form -/

/-- The form is alternating. -/
theorem weilPeterssonPullback_swap {κ V : Type*} [Fintype κ] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Type*} [TopologicalSpace S] (c : κ → C(Circle, S))
    (τ : κ → FiniteAreaSpace S → ℝ) (X : V → FiniteAreaSpace S) (y v w : V) :
    weilPeterssonPullback c τ X y v w = -weilPeterssonPullback c τ X y w v := by
  rw [weilPeterssonPullback, weilPeterssonPullback, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- No vector pairs with itself. -/
theorem weilPeterssonPullback_self :
    ∀ (S : Type) [TopologicalSpace S] (c : Unit → C(Circle, S))
      (τ : Unit → FiniteAreaSpace S → ℝ) (X : ℝ → FiniteAreaSpace S) (y v : ℝ),
      weilPeterssonPullback c τ X y v v = 0 := fun S _ c τ X y v => by
  have := weilPeterssonPullback_swap c τ X y v v
  linarith

/-- A constant map pulls the form back to zero. -/
theorem weilPeterssonPullback_const {κ V : Type*} [Fintype κ] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Type*} [TopologicalSpace S] (c : κ → C(Circle, S))
    (τ : κ → FiniteAreaSpace S → ℝ) (x : FiniteAreaSpace S) (y v w : V) :
    weilPeterssonPullback c τ (fun _ => x) y v w = 0 := by
  simp [weilPeterssonPullback]

/-- In one pair of coordinates `(ℓ, τ)` with `dℓ = (1, 0)` and `dτ = (0, 1)` the form is the area,
positive on the first and second basis vectors. -/
theorem weilPeterssonPullback_coordinates {S : Type*} [TopologicalSpace S]
    (c : Unit → C(Circle, S)) (τ : Unit → FiniteAreaSpace S → ℝ)
    (X : ℝ × ℝ → FiniteAreaSpace S) (y : ℝ × ℝ)
    (hl : HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction (c ()) (X u))
      (ContinuousLinearMap.fst ℝ ℝ ℝ) y)
    (ht : HasFDerivAt (fun u => τ () (X u)) (ContinuousLinearMap.snd ℝ ℝ ℝ) y) :
    weilPeterssonPullback c τ X y (1, 0) (0, 1) = 1 := by
  simp [weilPeterssonPullback, hl.fderiv, ht.fderiv]

/-- **The normalisation**: in coordinates `(ℓ, τ)` the unit square has area `+1`, length first. -/
theorem weilPeterssonPullback_area :
    ∀ (S : Type) [TopologicalSpace S] (c : Unit → C(Circle, S))
      (τ : Unit → FiniteAreaSpace S → ℝ) (X : ℝ × ℝ → FiniteAreaSpace S),
      HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction (c ()) (X u))
        (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 →
      HasFDerivAt (fun u => τ () (X u)) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 →
      weilPeterssonPullback c τ X 0 (1, 0) (0, 1) = 1 :=
  fun _ _ c τ X hl ht => weilPeterssonPullback_coordinates c τ X 0 hl ht

/-- The lambda lengths of a decorated point on the punctured torus, for the edges of its two
triangles. -/
def torusLambda (x : DecoratedSpace torusIncl) (e : Fin 3) : ℝ :=
  Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x
    (Surface.IdealTriangulation.puncturedTorus.edgeSet e)))

/-- Some map of the lambda lengths to the Teichmüller space forgets the horocycles. -/
theorem exists_torusChart :
    ∃ X : (Fin 3 → ℝ) → FiniteAreaSpace Surface.puncturedTorus,
      ∀ x, X (torusLambda x) = x.forget := by
  obtain ⟨aR, aL, τ, hτ⟩ := exists_isTwistAngle_meridian
  obtain ⟨-, -, -, hform⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants
    isPuncturedSurface_torusIncl Surface.IdealTriangulation.puncturedTorus
    (fun _ : Unit => meridian) isPantsSystem_meridian
  obtain ⟨X, hX, -⟩ := hform (fun _ => aR) (fun _ => aL) (fun _ => τ) fun _ => hτ
  exact ⟨X, hX⟩

/-- **Penner's value on the once-punctured torus**: in the chart of lambda lengths, whichever
extension of it off the positive ones and whichever twist along the meridian are taken, the form
at equal lambda lengths is `-4` on the first two unit vectors. -/
theorem weilPeterssonPullback_puncturedTorus
    (X : (Fin 3 → ℝ) → FiniteAreaSpace Surface.puncturedTorus)
    (hX : ∀ x, X (torusLambda x) = x.forget)
    (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ) (aR aL : C(Circle, Surface.puncturedTorus))
    (hτ : IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
      (fun _ : Unit => meridian) () aR aL τ) :
    weilPeterssonPullback (fun _ : Unit => meridian) (fun _ => twistLength meridian τ) X
      (fun _ => 1) (Pi.single 0 1) (Pi.single 1 1) = -4 := by
  obtain ⟨-, hlam, -, hform⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants
    isPuncturedSurface_torusIncl Surface.IdealTriangulation.puncturedTorus
    (fun _ : Unit => meridian) isPantsSystem_meridian
  obtain ⟨X₀, hX₀, h⟩ := hform (fun _ => aR) (fun _ => aL) (fun _ => τ) fun _ => hτ
  obtain ⟨x, hx⟩ := hlam (fun _ => 1) fun _ => one_pos
  have hev : X =ᶠ[𝓝 fun _ => 1] X₀ := by
    filter_upwards [(isOpen_set_pi (Set.finite_univ (α := Fin 3))
      fun _ _ => isOpen_Ioi (a := (0 : ℝ))).mem_nhds fun _ _ => Set.mem_Ioi.2 one_pos] with y hy
    obtain ⟨z, rfl⟩ := hlam y fun e => hy e trivial
    exact (hX z).trans (hX₀ z).symm
  have hlen := (hev.fun_comp (FiniteAreaSpace.lengthFunction meridian)).fderiv_eq (𝕜 := ℝ)
  have htw := (hev.fun_comp (twistLength meridian τ)).fderiv_eq (𝕜 := ℝ)
  simp only [Function.comp_def] at hlen htw
  have e := (h x).2 (Pi.single 0 1) (Pi.single 1 1)
  have hone : ∀ e, Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x
      (Surface.IdealTriangulation.puncturedTorus.edgeSet e))) = 1 := congrFun hx
  simp only [hone] at e
  simp only [weilPeterssonPullback] at e ⊢
  rw [hlen, htw]
  refine e.trans ?_
  have hside : ∀ f k, Surface.IdealTriangulation.puncturedTorus.side f k =
      Surface.IdealTriangulation.torusSide f k := fun _ _ => rfl
  simp only [hside, Fin.sum_univ_two, Fin.sum_univ_three, div_one,
    show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  simp [Surface.IdealTriangulation.torusSide]
  norm_num

/-- **The form on a real pair of coordinates**: the meridian of the punctured torus has a twist
coordinate, and some family of points has its length and this twist length as coordinates to first
order; there the form is the area, `+1` with the length first. -/
theorem exists_weilPetersson_coordinates_torus :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ)
      (Y : ℝ × ℝ → FiniteAreaSpace Surface.puncturedTorus),
      IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aL τ ∧
      HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction meridian (Y u))
        (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 ∧
      HasFDerivAt (fun u => twistLength meridian τ (Y u)) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 ∧
      weilPeterssonPullback (fun _ : Unit => meridian) (fun _ => twistLength meridian τ) Y 0
        (1, 0) (0, 1) = 1 := by
  obtain ⟨aR, aL, τ, Y, hτ, hl, ht⟩ := FurtherTheory.exists_twist_chart_puncturedTorus
    isPuncturedSurface_torusIncl (fun _ : Unit => meridian) isPantsSystem_meridian
  exact ⟨aR, aL, τ, Y, hτ, hl, ht, weilPeterssonPullback_coordinates _ _ Y 0 hl ht⟩

/-- **The form for two curves**: on the twice-punctured torus there are twists of both circles and
coordinates to first order, in which a length pairs to one with its own twist and to zero with the
other. -/
theorem exists_weilPetersson_coordinates_twoCircles :
    ∃ (aR aL : Bool → C(Circle, Surface.twicePuncturedTorus))
      (τ : Bool → FiniteAreaSpace Surface.twicePuncturedTorus → ℝ)
      (Y : (Bool → ℝ × ℝ) → FiniteAreaSpace Surface.twicePuncturedTorus),
      (∀ b, IsOrientedTwistFunction twiceIncl Surface.IdealTriangulation.twicePuncturedTorus
        twoCircles b (aR b) (aL b) (τ b) ∧
        HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction (twoCircles b) (Y u))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj b)) 0 ∧
        HasFDerivAt (fun u => twistLength (twoCircles b) (τ b) (Y u))
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj b)) 0) ∧
      weilPeterssonPullback twoCircles (fun b => twistLength (twoCircles b) (τ b)) Y 0
        (Pi.single true (1, 0)) (Pi.single true (0, 1)) = 1 ∧
      weilPeterssonPullback twoCircles (fun b => twistLength (twoCircles b) (τ b)) Y 0
        (Pi.single true (1, 0)) (Pi.single false (0, 1)) = 0 := by
  obtain ⟨aR, aL, τ, Y, h⟩ := FurtherTheory.exists_twist_chart_twicePuncturedTorus
    isPuncturedSurface_twiceIncl twoCircles isPantsSystem_twoCircles
  refine ⟨aR, aL, τ, Y, h, ?_, ?_⟩ <;>
    simp [weilPeterssonPullback, (h true).2.1.fderiv, (h true).2.2.fderiv,
      (h false).2.1.fderiv, (h false).2.2.fderiv]

/-- **Penner's value, nothing assumed**: the punctured torus has a twist along the meridian and a
chart of lambda lengths in which the form at equal lambda lengths is `-4` on the first two unit
vectors. -/
theorem exists_weilPetersson_puncturedTorus :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ)
      (X : (Fin 3 → ℝ) → FiniteAreaSpace Surface.puncturedTorus),
      IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aL τ ∧ (∀ x, X (torusLambda x) = x.forget) ∧
      weilPeterssonPullback (fun _ : Unit => meridian) (fun _ => twistLength meridian τ) X
        (fun _ => 1) (Pi.single 0 1) (Pi.single 1 1) = -4 := by
  obtain ⟨aR, aL, τ, hτ⟩ := exists_isTwistAngle_meridian
  obtain ⟨X, hX⟩ := exists_torusChart
  exact ⟨aR, aL, τ, X, hτ, hX, weilPeterssonPullback_puncturedTorus X hX τ aR aL hτ⟩

/-- **A computed twist coordinate**: along the meridian of the punctured torus some loops have the
twist length `2 arsinh ((c² - a² - b²) / 2ac)` in the lambda lengths `a`, `b`, `c` of its arcs, and
in the chart of lambda lengths the form of this twist at equal lengths is `-4` on the first two unit
vectors. -/
theorem weilPeterssonPullback_torusTwist :
    ∀ c : Unit → C(Circle, Surface.puncturedTorus),
      (∀ z, (c () z : Circle × Circle) = (z, Circle.exp Real.pi)) →
      ∃ (aR aL : C(Circle, Surface.puncturedTorus))
        (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ)
        (X : (Fin 3 → ℝ) → FiniteAreaSpace Surface.puncturedTorus),
        IsOrientedTwistFunction (Subtype.val : Surface.puncturedTorus → Circle × Circle)
          Surface.IdealTriangulation.puncturedTorus c () aR aL τ ∧
        (∀ x : DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle),
          X (fun e => Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x
            (Surface.IdealTriangulation.puncturedTorus.edgeSet e)))) = x.forget ∧
          twistLength (c ()) τ x.forget = FurtherTheory.torusTwist (fun e => Real.sqrt (2 * Real.exp
            (DecoratedSpace.signedLength x
              (Surface.IdealTriangulation.puncturedTorus.edgeSet e))))) ∧
        weilPeterssonPullback c (fun _ => twistLength (c ()) τ) X (fun _ => 1) (Pi.single 0 1)
          (Pi.single 1 1) = -4 := by
  intro c hc
  obtain ⟨X, hX⟩ := exists_torusChart
  obtain ⟨aR, aL, τ, hτ, hval⟩ :=
    FurtherTheory.exists_torusTwist isPuncturedSurface_torusIncl c hc
  refine ⟨aR, aL, τ, X, hτ, fun x => ⟨hX x, (hval x).2.1⟩, ?_⟩
  obtain ⟨L, M, hL, hM, hLM⟩ := FurtherTheory.exists_fderiv_torus
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength isPuncturedSurface_torusIncl
    Surface.IdealTriangulation.puncturedTorus
  have hev : ∀ᶠ u : Fin 3 → ℝ in 𝓝 fun _ => 1, ∃ x : DecoratedSpace torusIncl,
      torusLambda x = u := by
    filter_upwards [(isOpen_set_pi (Set.finite_univ (α := Fin 3))
      fun _ _ => isOpen_Ioi (a := (0 : ℝ))).mem_nhds fun _ _ => Set.mem_Ioi.2 one_pos] with u hu
    refine ⟨Ψ.symm fun e => ⟨u e / Real.sqrt 2, div_pos (hu e trivial) (by positivity)⟩,
      funext fun e => ?_⟩
    rw [torusLambda, Real.sqrt_mul zero_le_two, ← Real.exp_half, ← hΨ, Ψ.apply_symm_apply,
      mul_div_cancel₀ _ (by positivity)]
  have hl : HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction (c ()) (X u)) L fun _ => 1 :=
    hL.congr_of_eventuallyEq (hev.mono fun u ⟨x, hx⟩ => by
      subst hx; simp only [hX x]; exact (hval x).1)
  have ht : HasFDerivAt (fun u => twistLength (c ()) τ (X u)) M fun _ => 1 :=
    hM.congr_of_eventuallyEq (hev.mono fun u ⟨x, hx⟩ => by
      subst hx; simp only [hX x]; exact (hval x).2.1)
  simpa [weilPeterssonPullback, hl.fderiv, ht.fderiv] using hLM

/-- **A half turn is `π`**: for equal lambda lengths the meridian of the punctured torus has the
length `2 log ((3 + √5) / 2)`.  The left foot of some seam curve lies half of it behind the right
one, and the twist is `-π`. -/
theorem exists_torusTwist_half_turn :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ)
      (p : ℍ → Surface.puncturedTorus) (hp : IsFiniteAreaUniformization p),
      IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aL τ ∧
      FiniteAreaSpace.lengthFunction meridian (FiniteAreaSpace.mk p hp) =
        2 * Real.log ((3 + Real.sqrt 5) / 2) ∧
      -Real.log ((3 + Real.sqrt 5) / 2) ∈
        auxiliaryTwists torusIncl p (fun _ : Unit => meridian) () aR aL ∧
      τ (FiniteAreaSpace.mk p hp) = -Real.pi := by
  obtain ⟨aR, aL, τ, hτ, hval⟩ := FurtherTheory.exists_torusTwist isPuncturedSurface_torusIncl
    (fun _ : Unit => meridian) fun _ => rfl
  obtain ⟨-, hlam, -, -⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants
    isPuncturedSurface_torusIncl Surface.IdealTriangulation.puncturedTorus
    (fun _ : Unit => meridian) isPantsSystem_meridian
  obtain ⟨x, hx⟩ := hlam (fun _ => 1) fun _ => one_pos
  obtain ⟨h1, h2, -⟩ := hval x
  rw [show (fun e => Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x
    (Surface.IdealTriangulation.puncturedTorus.edgeSet e)))) = fun _ => (1 : ℝ) from hx] at h1 h2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hl : 0 < Real.log ((3 + Real.sqrt 5) / 2) := Real.log_pos (by linarith)
  have e1 : FurtherTheory.torusLength (fun _ : Fin 3 => (1 : ℝ)) =
      2 * Real.log ((3 + Real.sqrt 5) / 2) := by
    unfold FurtherTheory.torusLength
    rw [Real.arcosh]
    congr 2
    rw [show ((1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2) / (2 * (1 * 1)) = 3 / 2 by norm_num,
      show ((3 : ℝ) / 2) ^ 2 - 1 = (Real.sqrt 5 / 2) ^ 2 by rw [div_pow, div_pow, h5]; norm_num,
      Real.sqrt_sq (by positivity)]
    ring
  have e2 : FurtherTheory.torusTwist (fun _ : Fin 3 => (1 : ℝ)) =
      -Real.log ((3 + Real.sqrt 5) / 2) := by
    unfold FurtherTheory.torusTwist
    rw [Real.arsinh, show ((1 : ℝ) ^ 2 - 1 ^ 2 - 1 ^ 2) / (2 * (1 * 1)) = -(1 / 2) by norm_num,
      show 1 + (-(1 / 2 : ℝ)) ^ 2 = (Real.sqrt 5 / 2) ^ 2 by rw [div_pow, h5]; norm_num,
      Real.sqrt_sq (by positivity),
      show (3 + Real.sqrt 5) / 2 = ((-(1 / 2) + Real.sqrt 5 / 2) ^ 2)⁻¹ by
        refine eq_inv_of_mul_eq_one_left ?_
        linear_combination (Real.sqrt 5 + 1) / 8 * h5,
      Real.log_inv, Real.log_pow]
    ring
  obtain ⟨p, hp, e, ht⟩ :=
    FurtherTheory.IsTwistAngle.exists_mem (isTwistAngle_of_oriented hτ) x.forget
  rw [e1] at h1
  rw [h2, e2] at ht
  rw [twistLength, h1, e2] at h2
  refine ⟨aR, aL, τ, p, hp, hτ, e ▸ h1, ht, e ▸ ?_⟩
  field_simp at h2
  linarith

/-- **A half turn, with and without an orientation**: it is `-π` as the twist angle of the halves
and as the twist coordinate of the oriented surface. -/
theorem exists_isTwistAngle_half_turn :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ)
      (p : ℍ → Surface.puncturedTorus) (hp : IsFiniteAreaUniformization p),
      IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL τ ∧
      IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aL τ ∧
      FiniteAreaSpace.lengthFunction meridian (FiniteAreaSpace.mk p hp) =
        2 * Real.log ((3 + Real.sqrt 5) / 2) ∧
      -Real.log ((3 + Real.sqrt 5) / 2) ∈
        auxiliaryTwists torusIncl p (fun _ : Unit => meridian) () aR aL ∧
      τ (FiniteAreaSpace.mk p hp) = -Real.pi :=
  let ⟨aR, aL, τ, p, hp, h, h'⟩ := exists_torusTwist_half_turn
  ⟨aR, aL, τ, p, hp, isTwistAngle_of_oriented h, h, h'⟩

/-- **The same half turn as a length**: it is half the length of the meridian. -/
theorem exists_torusTwist_half_length :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ)
      (p : ℍ → Surface.puncturedTorus) (hp : IsFiniteAreaUniformization p),
      IsTwistFunction torusIncl (fun _ : Unit => meridian) () aR aL τ ∧
      FiniteAreaSpace.lengthFunction meridian (FiniteAreaSpace.mk p hp) =
        2 * Real.log ((3 + Real.sqrt 5) / 2) ∧
      -Real.log ((3 + Real.sqrt 5) / 2) ∈
        auxiliaryTwists torusIncl p (fun _ : Unit => meridian) () aR aL ∧
      τ (FiniteAreaSpace.mk p hp) = -Real.log ((3 + Real.sqrt 5) / 2) := by
  obtain ⟨aR, aL, θ, p, hp, h, hl, ht, hθ⟩ := exists_torusTwist_half_turn
  refine ⟨aR, aL, _, p, hp, ⟨θ, isTwistAngle_of_oriented h, rfl⟩, hl, ht, ?_⟩
  rw [twistLength, hl, hθ]
  field_simp

/-- **Seams between curves, the source's notion**: a twist coordinate of the punctured torus has
both seams on geodesics of the system, so it is a twist also when no point is allowed as an end. -/
theorem exists_twist_seams_between_curves :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ)
      (p : ℍ → Surface.puncturedTorus) (hp : IsFiniteAreaUniformization p),
      IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL τ ∧
      twistLength meridian τ (FiniteAreaSpace.mk p hp) ∈ auxiliaryTwists
        (id : Surface.puncturedTorus → _) p (fun _ : Unit => meridian) () aR aL := by
  obtain ⟨aR, aL, τ, hτ, hval⟩ := FurtherTheory.exists_torusTwist isPuncturedSurface_torusIncl
    (fun _ : Unit => meridian) fun _ => rfl
  obtain ⟨-, hlam, -, -⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants
    isPuncturedSurface_torusIncl Surface.IdealTriangulation.puncturedTorus
    (fun _ : Unit => meridian) isPantsSystem_meridian
  obtain ⟨x, -⟩ := hlam (fun _ => 1) fun _ => one_pos
  obtain ⟨-, -, p, hp, e, hmem⟩ := hval x
  exact ⟨aR, aL, τ, p, hp, isTwistAngle_of_oriented hτ, by rw [e]; exact hmem⟩

/-- The pullback sees the map only near the point. -/
theorem weilPeterssonPullback_congr {S V κ : Type*} [TopologicalSpace S] [Fintype κ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c : κ → C(Circle, S))
    (τ : κ → FiniteAreaSpace S → ℝ) {X X' : V → FiniteAreaSpace S} {y : V} (h : X' =ᶠ[𝓝 y] X)
    (v w : V) : weilPeterssonPullback c τ X' y v w = weilPeterssonPullback c τ X y v w := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl := (h.fun_comp (FiniteAreaSpace.lengthFunction (c i))).fderiv_eq (𝕜 := ℝ)
  have ht := (h.fun_comp (τ i)).fderiv_eq (𝕜 := ℝ)
  simp only [Function.comp_def] at hl ht
  rw [hl, ht]

/-- **One form for all choices**: on a punctured surface any two pants decompositions, each with
any twist coordinates, have the same pullback to decorated space in lambda lengths, and this form
vanishes on the scaling of all horocycles by one factor, which moves no point of Teichmüller
space.  This is the invariance that makes Wolpert's sum the Weil–Petersson form of the surface. -/
theorem weilPeterssonPullback_independent {S Sbar F E κ κ' : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] [Fintype F] [Fintype E] [Fintype κ] [Fintype κ'] {ι : S → Sbar}
    {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    {c : κ → C(Circle, S)} (hc : IsPantsSystem c) {c' : κ' → C(Circle, S)} (hc' : IsPantsSystem c')
    {aR aL : κ → C(Circle, S)} {τ : κ → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i))
    {aR' aL' : κ' → C(Circle, S)} {τ' : κ' → FiniteAreaSpace S → ℝ}
    (hτ' : ∀ i, IsOrientedTwistFunction ι T c' i (aR' i) (aL' i) (τ' i)) :
    let lam : DecoratedSpace ι → E → ℝ := fun x e =>
      Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e)))
    ∃ X : (E → ℝ) → FiniteAreaSpace S, (∀ x, X (lam x) = x.forget) ∧ ∀ x v w,
      weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X (lam x) v w =
        weilPeterssonPullback c' (fun i => twistLength (c' i) (τ' i)) X (lam x) v w ∧
      weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X (lam x) (lam x) w = 0 := by
  intro lam
  obtain ⟨-, hlam, -, hform⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c hc
  obtain ⟨-, -, -, hform'⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c' hc'
  obtain ⟨X, hX, h⟩ := hform aR aL τ hτ
  obtain ⟨X', hX', h'⟩ := hform' aR' aL' τ' hτ'
  have hpos : ∀ x e, 0 < lam x e := fun x e => Real.sqrt_pos.2 (by positivity)
  refine ⟨X, hX, fun x v w => ⟨?_, ?_⟩⟩
  · have hev : X =ᶠ[𝓝 (lam x)] X' := by
      filter_upwards [(isOpen_set_pi (Set.finite_univ (α := E))
        fun _ _ => isOpen_Ioi (a := (0 : ℝ))).mem_nhds fun e _ => Set.mem_Ioi.2 (hpos x e)]
        with y hy
      obtain ⟨z, rfl⟩ := hlam y fun e => hy e trivial
      exact (hX z).trans (hX' z).symm
    rw [weilPeterssonPullback_congr c' _ hev]
    exact ((h x).2 v w).trans ((h' x).2 v w).symm
  · have e := (h x).2 (lam x) w
    rw [e]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f _ => ?_)
    have hd : ∀ e, Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e))) /
        Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e))) = 1 :=
      fun e => div_self (hpos x e).ne'
    simp only [lam, hd, Fin.sum_univ_three,
      show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
    ring

/-- Each length is paired with its own twist alone: a curve listed twice, the second time with
twist zero, adds nothing. -/
theorem weilPeterssonPullback_pair {S V : Type*} [TopologicalSpace S] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c : C(Circle, S)) (τ : FiniteAreaSpace S → ℝ) (X : V → FiniteAreaSpace S)
    (y v w : V) :
    weilPeterssonPullback (fun _ : Fin 2 => c) ![τ, fun _ => 0] X y v w =
      weilPeterssonPullback (fun _ : Unit => c) (fun _ => τ) X y v w := by
  simp [weilPeterssonPullback, Fin.sum_univ_two]


/-! ### A closed surface of genus two -/

section GenusTwoExample

open Surface.GenusTwo Metric Skein.TwicePuncturedPlane

/-- The radius that opens a hole of radius `1 / 6`. -/
def openSixth (r : ℝ) : ℝ := max r (1 / 6 + r / 2)

/-- The radius that closes a hole of radius `1 / 6`. -/
def closeSixth (r : ℝ) : ℝ := min r (2 * r - 1 / 3)

/-- The two radii undo each other and change only radii below `1 / 3`. -/
theorem sixth_facts (r : ℝ) :
    (0 < r → 1 / 6 < openSixth r ∧ closeSixth (openSixth r) = r) ∧
      (1 / 6 < r → 0 < closeSixth r ∧ openSixth (closeSixth r) = r) ∧
      (1 / 3 ≤ r → openSixth r = r ∧ closeSixth r = r) ∧
      (r ≤ 1 / 3 → openSixth r ≤ 1 / 3 ∧ closeSixth r ≤ 1 / 3) := by
  rcases le_total (1 / 3) r with h | h
  · have e₁ : openSixth r = r := max_eq_left (by linarith)
    have e₂ : closeSixth r = r := min_eq_left (by linarith)
    simp only [e₁, e₂]
    exact ⟨fun _ => ⟨by linarith, trivial⟩, fun _ => ⟨by linarith, trivial⟩,
      fun _ => ⟨trivial, trivial⟩, fun h' => ⟨h', h'⟩⟩
  · have e₁ : openSixth r = 1 / 6 + r / 2 := max_eq_right (by linarith)
    have e₂ : closeSixth r = 2 * r - 1 / 3 := min_eq_right (by linarith)
    have e₃ : closeSixth (1 / 6 + r / 2) = r := by
      rw [closeSixth, min_eq_right (by linarith)]; ring
    have e₄ : openSixth (2 * r - 1 / 3) = r := by
      rw [openSixth, max_eq_right (by linarith)]; ring
    simp only [e₁, e₂, e₃, e₄]
    exact ⟨fun h' => ⟨by linarith, trivial⟩, fun h' => ⟨by linarith, trivial⟩,
      fun h' => ⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, by linarith⟩⟩

/-- A change of radius about `c` that keeps radii from `1 / 3` on keeps a point off a hole about a
point at distance one from `c`. -/
theorem radial_keep {c d z : ℂ} (hcd : ‖c - d‖ = 1) (hz : z ≠ c) {φ : ℝ → ℝ}
    (hbig : ∀ r, 1 / 3 ≤ r → φ r = r) (hsmall : ∀ r, r ≤ 1 / 3 → φ r ≤ 1 / 3)
    (h0 : 0 ≤ φ ‖z - c‖) :
    (z ≠ d → radial c φ z ≠ d) ∧ (1 / 6 < ‖z - d‖ → 1 / 6 < ‖radial c φ z - d‖) := by
  rcases le_total (1 / 3) ‖z - c‖ with h | h
  · rw [radial_eq_self hz (hbig _ h)]
    exact ⟨id, id⟩
  · have hn := norm_radial hz h0
    have h1 := norm_sub_le_norm_sub_add_norm_sub c (radial c φ z) d
    rw [norm_sub_rev c (radial c φ z)] at h1
    have h2 := hsmall _ h
    exact ⟨fun _ he => by rw [he, sub_self, norm_zero] at h1; rw [he, norm_sub_rev] at hn; linarith,
      fun _ => by linarith⟩

/-- The plane is pulled into the unit disc, radii up to `3 / 4` being kept. -/
def squeezeDisc (r : ℝ) : ℝ := 1 - (16 * (max r (3 / 4) - 1 / 2))⁻¹ + min (r - 3 / 4) 0

/-- The unit disc is stretched to the plane. -/
def stretchDisc (r : ℝ) : ℝ := 1 / 2 + (16 * (1 - max r (3 / 4)))⁻¹ + min (r - 3 / 4) 0

/-- The two changes of radius undo each other. -/
theorem squeezeDisc_facts (r : ℝ) :
    (r ≤ 3 / 4 → squeezeDisc r = r ∧ stretchDisc r = r) ∧
      (3 / 4 ≤ r → 3 / 4 ≤ squeezeDisc r ∧ squeezeDisc r < 1 ∧ stretchDisc (squeezeDisc r) = r) ∧
      (3 / 4 ≤ r → r < 1 → 3 / 4 ≤ stretchDisc r ∧ squeezeDisc (stretchDisc r) = r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [squeezeDisc, stretchDisc, max_eq_right h, min_eq_left (by linarith)]
    norm_num
  · have e : squeezeDisc r = 1 - (16 * (r - 1 / 2))⁻¹ := by
      rw [squeezeDisc, max_eq_left h, min_eq_right (by linarith), add_zero]
    have hp : 0 < (16 * (r - 1 / 2))⁻¹ := inv_pos.2 (by linarith)
    have hle : (16 * (r - 1 / 2))⁻¹ ≤ 1 / 4 := by
      rw [one_div (4 : ℝ)]
      exact inv_anti₀ four_pos (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [stretchDisc, max_eq_left (by linarith), min_eq_right (by linarith), e, sub_sub_cancel,
      mul_inv, mul_inv, mul_inv, inv_inv, inv_inv]
    ring
  · have e : stretchDisc r = 1 / 2 + (16 * (1 - r))⁻¹ := by
      rw [stretchDisc, max_eq_left h, min_eq_right (by linarith), add_zero]
    have hle : 1 / 4 ≤ (16 * (1 - r))⁻¹ := by
      rw [one_div (4 : ℝ)]
      exact inv_anti₀ (by linarith) (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [squeezeDisc, max_eq_left (by linarith), min_eq_right (by linarith), e, add_sub_cancel_left,
      mul_inv, mul_inv, mul_inv, inv_inv, inv_inv]
    ring

/-- The unit disc without two closed discs is a plane without two points. -/
theorem nonempty_homeomorph_discTwoHoles :
    Nonempty (twicePuncturedPlane ≃ₜ ↥(ball (0 : ℂ) 1 \
      (closedBall (-1 / 2 : ℂ) (1 / 6) ∪ closedBall (1 / 2 : ℂ) (1 / 6)))) := by
  have ho : Continuous openSixth := by unfold openSixth; fun_prop
  have hcl : Continuous closeSixth := by unfold closeSixth; fun_prop
  have hd : ‖(-1 / 2 : ℂ) - 1 / 2‖ = 1 := by norm_num
  have hd' : ‖(1 / 2 : ℂ) - -1 / 2‖ = 1 := by norm_num
  let A : Set ℂ := {z | z ≠ -1 / 2 ∧ z ≠ 1 / 2}
  let B : Set ℂ := {z | 1 / 6 < ‖z - -1 / 2‖ ∧ z ≠ 1 / 2}
  let C : Set ℂ := {z | 1 / 6 < ‖z - -1 / 2‖ ∧ 1 / 6 < ‖z - 1 / 2‖}
  have off : ∀ {c z : ℂ}, 1 / 6 < ‖z - c‖ → z ≠ c := fun {c z} h e => by
    rw [e, sub_self, norm_zero] at h; linarith
  have e₀ : twicePuncturedPlane ≃ₜ A := (Homeomorph.addRight (-1 / 2 : ℂ)).subtype fun z => by
    show z ∈ ({0, 1}ᶜ : Set ℂ) ↔ z + -1 / 2 ≠ -1 / 2 ∧ z + -1 / 2 ≠ 1 / 2
    rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine and_congr (not_congr ⟨fun h => by rw [h, zero_add], fun h => by linear_combination h⟩)
      (not_congr ⟨fun h => by rw [h]; norm_num, fun h => by linear_combination h⟩)
  -- open the hole on the left
  obtain ⟨e₁⟩ := nonempty_homeomorph_radial (c := (-1 / 2 : ℂ)) (φ := openSixth) (ψ := closeSixth)
    (S := A) (T := B) ho.continuousOn hcl.continuousOn (fun h => h.1 rfl)
    (fun h => off h.1 rfl)
    (fun z hz => by
      have hf := (sixth_facts ‖z - -1 / 2‖).1 (norm_pos_iff.2 (sub_ne_zero.2 hz.1))
      exact ⟨by rw [norm_radial hz.1 (by linarith [hf.1])]; exact hf.1,
        (radial_keep hd hz.1 (fun r h => ((sixth_facts r).2.2.1 h).1)
          (fun r h => ((sixth_facts r).2.2.2 h).1) (by linarith [hf.1])).1 hz.2⟩)
    (fun z hz => by
      have hf := (sixth_facts ‖z - -1 / 2‖).2.1 hz.1
      refine ⟨fun h => ?_, (radial_keep hd (off hz.1) (fun r h => ((sixth_facts r).2.2.1 h).2)
        (fun r h => ((sixth_facts r).2.2.2 h).2) hf.1.le).1 hz.2⟩
      have hn := norm_radial (φ := closeSixth) (off hz.1) hf.1.le
      rw [h, sub_self, norm_zero] at hn
      linarith [hf.1])
    (fun z hz => by
      have hf := (sixth_facts ‖z - -1 / 2‖).1 (norm_pos_iff.2 (sub_ne_zero.2 hz.1))
      exact ⟨by linarith [hf.1], hf.2⟩)
    (fun z hz => (sixth_facts _).2.1 hz.1)
  -- open the hole on the right
  obtain ⟨e₂⟩ := nonempty_homeomorph_radial (c := (1 / 2 : ℂ)) (φ := openSixth) (ψ := closeSixth)
    (S := B) (T := C) ho.continuousOn hcl.continuousOn (fun h => h.2 rfl)
    (fun h => off h.2 rfl)
    (fun z hz => by
      have hf := (sixth_facts ‖z - 1 / 2‖).1 (norm_pos_iff.2 (sub_ne_zero.2 hz.2))
      exact ⟨(radial_keep hd' hz.2 (fun r h => ((sixth_facts r).2.2.1 h).1)
          (fun r h => ((sixth_facts r).2.2.2 h).1) (by linarith [hf.1])).2 hz.1,
        by rw [norm_radial hz.2 (by linarith [hf.1])]; exact hf.1⟩)
    (fun z hz => by
      have hf := (sixth_facts ‖z - 1 / 2‖).2.1 hz.2
      refine ⟨(radial_keep hd' (off hz.2) (fun r h => ((sixth_facts r).2.2.1 h).2)
        (fun r h => ((sixth_facts r).2.2.2 h).2) hf.1.le).2 hz.1, fun h => ?_⟩
      have hn := norm_radial (φ := closeSixth) (off hz.2) hf.1.le
      rw [h, sub_self, norm_zero] at hn
      linarith [hf.1])
    (fun z hz => by
      have hf := (sixth_facts ‖z - 1 / 2‖).1 (norm_pos_iff.2 (sub_ne_zero.2 hz.2))
      exact ⟨by linarith [hf.1], hf.2⟩)
    (fun z hz => (sixth_facts _).2.1 hz.2)
  -- pull the plane into the disc, which meets neither hole
  let D : Set ℂ := ball 0 1 \
    (closedBall (-1 / 2 : ℂ) (1 / 6) ∪ closedBall (1 / 2 : ℂ) (1 / 6))
  have hD : ∀ z, z ∈ D ↔ ‖z‖ < 1 ∧ z ∈ C := fun z => by
    simp [D, C, dist_eq_norm]
  have hout : ∀ {φ : ℝ → ℝ} {z : ℂ}, z ≠ 0 → 3 / 4 ≤ φ ‖z‖ → radial 0 φ z ∈ C := by
    intro φ z hz h
    have hn := norm_radial (c := 0) (φ := φ) hz (by simpa using le_trans (by norm_num) h)
    rw [sub_zero, sub_zero] at hn
    have h1 := norm_sub_norm_le (radial 0 φ z) (-1 / 2 : ℂ)
    have h2 := norm_sub_norm_le (radial 0 φ z) (1 / 2 : ℂ)
    norm_num at h1 h2
    constructor <;> norm_num <;> linarith
  have zero_mem : (0 : ℂ) ∈ C := by constructor <;> norm_num
  have hsq : Continuous squeezeDisc := by
    unfold squeezeDisc
    exact (continuous_const.sub ((by fun_prop :
      Continuous fun r : ℝ => 16 * (max r (3 / 4) - 1 / 2)).inv₀
        fun r => by linarith [le_max_right r (3 / 4)])).add (by fun_prop)
  have hst : ContinuousOn stretchDisc (Set.Iio 1) := by
    unfold stretchDisc
    exact (continuousOn_const.add ((by fun_prop :
      Continuous fun r : ℝ => 16 * (1 - max r (3 / 4))).continuousOn.inv₀
        fun r hr => by nlinarith [max_lt (Set.mem_Iio.1 hr) (by norm_num : (3 / 4 : ℝ) < 1)])).add
      (by fun_prop)
  have hlow : ∀ {φ : ℝ → ℝ} {z : ℂ}, φ ‖z‖ = ‖z‖ → radial 0 φ z = z := by
    intro φ z h
    rcases eq_or_ne z 0 with rfl | hz
    · simp [radial]
    · exact radial_eq_self hz (by simpa using h)
  have hf : ∀ z ∈ C, radial 0 squeezeDisc z ∈ D := fun z hz => by
    rcases le_total ‖z‖ (3 / 4) with h | h
    · rw [hlow ((squeezeDisc_facts _).1 h).1]
      exact (hD z).2 ⟨by linarith, hz⟩
    · have h0 : z ≠ 0 := fun e => by rw [e, norm_zero] at h; linarith
      obtain ⟨h1, h2, -⟩ := (squeezeDisc_facts ‖z‖).2.1 h
      refine (hD _).2 ⟨?_, hout h0 h1⟩
      have hn := norm_radial (c := 0) (φ := squeezeDisc) h0
        (by simpa using le_trans (by norm_num) h1)
      rw [sub_zero, sub_zero] at hn
      rwa [hn]
  have hg : ∀ z ∈ D, radial 0 stretchDisc z ∈ C := fun z hz => by
    obtain ⟨h1, hC⟩ := (hD z).1 hz
    rcases le_total ‖z‖ (3 / 4) with h | h
    · rwa [hlow ((squeezeDisc_facts _).1 h).2]
    · exact hout (fun e => by rw [e, norm_zero] at h; linarith)
        ((squeezeDisc_facts _).2.2 h h1).1
  have hgf : ∀ z ∈ C, radial 0 stretchDisc (radial 0 squeezeDisc z) = z := fun z hz => by
    rcases le_total ‖z‖ (3 / 4) with h | h
    · rw [hlow ((squeezeDisc_facts _).1 h).1, hlow ((squeezeDisc_facts _).1 h).2]
    · obtain ⟨h1, -, h3⟩ := (squeezeDisc_facts ‖z‖).2.1 h
      exact radial_radial (fun e => by rw [e, norm_zero] at h; linarith)
        (by rw [sub_zero]; linarith) (by rw [sub_zero]; exact h3)
  have hfg : ∀ z ∈ D, radial 0 squeezeDisc (radial 0 stretchDisc z) = z := fun z hz => by
    obtain ⟨h1, -⟩ := (hD z).1 hz
    rcases le_total ‖z‖ (3 / 4) with h | h
    · rw [hlow ((squeezeDisc_facts _).1 h).2, hlow ((squeezeDisc_facts _).1 h).1]
    · obtain ⟨h2, h3⟩ := (squeezeDisc_facts ‖z‖).2.2 h h1
      exact radial_radial (fun e => by rw [e, norm_zero] at h; linarith)
        (by rw [sub_zero]; linarith) (by rw [sub_zero]; exact h3)
  have hc : ∀ (φ : ℝ → ℝ) (s : Set ℝ), ContinuousOn φ s → (∀ r, r ≤ 3 / 4 → φ r = r) →
      ∀ U : Set ℂ, (∀ z ∈ U, ‖z‖ ∈ s) → Continuous fun z : U => radial 0 φ z.1 := by
    intro φ s hφ hl U hU
    show Continuous (U.domRestrict fun z => radial 0 φ z)
    rw [← continuousOn_iff_continuous_domRestrict]
    intro z hz
    rcases lt_or_ge ‖z‖ (3 / 4) with h | h
    · refine continuousWithinAt_id.congr_of_eventuallyEq (g := fun w => radial 0 φ w) ?_
        (hlow (hl _ h.le))
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds h)]
        with w hw using hlow (hl _ hw.le)
    · have hn : ‖z‖ ≠ 0 := by linarith
      simp only [radial, sub_zero, zero_add]
      exact ((((hφ.comp continuous_norm.continuousOn hU) z hz).div
        continuous_norm.continuousWithinAt hn).smul continuousWithinAt_id)
  let e₃ : C ≃ₜ D :=
    { toFun := fun z => ⟨_, hf z.1 z.2⟩
      invFun := fun z => ⟨_, hg z.1 z.2⟩
      left_inv := fun z => Subtype.ext (hgf z.1 z.2)
      right_inv := fun z => Subtype.ext (hfg z.1 z.2)
      continuous_toFun := (hc _ Set.univ hsq.continuousOn (fun r h => ((squeezeDisc_facts r).1 h).1)
        C fun _ _ => trivial).subtype_mk _
      continuous_invFun := (hc _ _ hst (fun r h => ((squeezeDisc_facts r).1 h).2)
        D fun z hz => ((hD z).1 hz).1).subtype_mk _ }
  exact ⟨e₀.trans (e₁.trans (e₂.trans e₃))⟩

/-- The three seams of the standard closed surface of genus two. -/
def genusTwoCurves : Fin 3 → C(Circle, Surface.standard 2) :=
  ![outerLoop, Surface.holeLoop 2 0, Surface.holeLoop 2 1]

/-- **Three curves cut a closed surface of genus two into pairs of pants**: they are a pants
system and a pants decomposition in the sense of `Surface.IsPantsDecomposition`. -/
theorem isPantsSystem_genusTwo :
    Surface.IsOfType (Surface.standard 2) 2 0 0 ∧ IsPantsSystem genusTwoCurves ∧
      Surface.IsPantsDecomposition (Set.range fun k => Set.range (genusTwoCurves k)) := by
  have hseam : ∀ k, Set.range (genusTwoCurves k) = GenusTwoDAHA.StandardSurface.seam k :=
    fun k => by fin_cases k <;> rfl
  obtain ⟨U, V, hU, hV, hdisj, hUV, hUc, hVc, ⟨eU⟩, ⟨eV⟩⟩ := exists_sheets
  have hunion : (⋃ k, Set.range (genusTwoCurves k)) = ⋃₀ ({Set.range outerLoop,
      Set.range (Surface.holeLoop 2 0), Set.range (Surface.holeLoop 2 1)} :
        Set (Set (Surface.standard 2))) := by
    rw [Set.sUnion_insert, Set.sUnion_insert, Set.sUnion_singleton]
    ext q
    simp [genusTwoCurves, Fin.exists_fin_succ]
  have htype : ∀ {W W' : Set (Surface.standard 2)}, IsOpen W → IsOpen W' → Disjoint W W' →
      IsConnected W → W ∪ W' = (⋃ k, Set.range (genusTwoCurves k))ᶜ →
      (W ≃ₜ ↥(ball (0 : ℂ) 1 \ (closedBall (-1 / 2 : ℂ) (1 / 6) ∪ closedBall (1 / 2 : ℂ) (1 / 6))))
          →
      ∀ y ∈ W,
        Surface.IsOfType (connectedComponentIn (⋃ k, Set.range (genusTwoCurves k))ᶜ y) 0 0 3 := by
    intro W W' hW hW' hd hWc hWW e y hy
    have hcomp : connectedComponentIn (⋃ k, Set.range (genusTwoCurves k))ᶜ y = W := by
      refine Set.Subset.antisymm ?_
        (hWc.isPreconnected.subset_connectedComponentIn hy (hWW ▸ Set.subset_union_left))
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hW hW' hd ?_
        ⟨y, mem_connectedComponentIn (hWW ▸ Or.inl hy), hy⟩
      rw [hWW]
      exact connectedComponentIn_subset _ _
    rw [hcomp]
    obtain ⟨d⟩ := nonempty_homeomorph_discTwoHoles
    exact DecoratedSanity.isPuncturedSurface_incl.isOfType.of_homeomorph (d.trans e.symm)
  rw [← hunion] at hUV
  refine ⟨Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _),
    ⟨fun k => ?_, ?_, ?_, ?_, inferInstance⟩, ?_⟩
  · fin_cases k <;>
      first
        | exact Surface.GenusTwo.isEmbedding_outerLoop
        | exact Surface.isEmbedding_holeLoop _ _
  · intro i j hij
    rw [hseam, hseam]
    exact GenusTwoDAHA.StandardSurface.pairwise_disjoint_seam hij
  · intro y hy
    rcases (Set.ext_iff.1 hUV y).2 hy with h | h
    · exact htype hU hV hdisj hUc hUV eU y h
    · exact htype hV hU hdisj.symm hVc (by rw [Set.union_comm, hUV]) eV y h
  · exact ⟨2, 0, Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩
  · convert GenusTwoDAHA.StandardSurface.isPantsDecomposition_seam using 2
    exact funext hseam

end GenusTwoExample

/-- **The number of curves**: the curves that cut a surface of genus `g` with `n` punctures into
pairs of pants are `3 g - 3 + n` in number. -/
theorem card_add_three_of_isPantsSystem {S κ : Type*} [TopologicalSpace S]
    {c : κ → C(Circle, S)} (hc : IsPantsSystem c) {g n : ℕ} (hS : Surface.IsOfType S g 0 n) :
    Nat.card κ + 3 = 3 * g + n :=
  hc.card_add_three hS

/-- **A surface with a pants decomposition is hyperbolic**: the sphere, the plane, the annulus and
the torus have none. -/
theorem two_lt_of_isPantsSystem {S κ : Type*} [TopologicalSpace S] {c : κ → C(Circle, S)}
    (hc : IsPantsSystem c) {g n : ℕ} (hS : Surface.IsOfType S g 0 n) : 2 < 2 * g + n := by
  have hcard := card_add_three_of_isPantsSystem hc hS
  by_contra h
  obtain ⟨rfl, rfl⟩ : g = 1 ∧ n = 0 := by omega
  have := hc.2.2.2.2
  have : IsEmpty κ := (Nat.card_eq_zero.1 (by omega)).resolve_right fun h => h.not_finite this
  have := hS.connectedSpace
  obtain ⟨y⟩ := this.toNonempty
  have h3 := hc.2.2.1 y (by simp)
  rw [Set.iUnion_of_empty, Set.compl_empty, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ] at h3
  have := (hS.of_homeomorph (Homeomorph.Set.univ _).symm).type_unique h3
  simp at this

/-- The circle of latitude at height `t` on the open cylinder, the sphere without its poles. -/
def latitude (t : ℝ) : C(Circle, Circle × ℝ) := ⟨fun z => (z, t), by fun_prop⟩

/-- **Finitely many curves**: the circles of latitude together are simple, disjoint and leave no
piece that is no pair of pants, but the sphere with two punctures has no pants decomposition. -/
theorem not_isPantsSystem_latitude : ¬ IsPantsSystem latitude := fun h => by
  have := two_lt_of_isPantsSystem h Surface.isOfType_circle_prod_real
  omega

/-! ### One value at each point -/

/-- **The value is the only one**: a function is the twist of given halves of a seam curve exactly
if at every point its length is a twist in some metric of the point; any twist in any metric of the
point is then this length. -/
theorem isTwistAngle_iff_mem {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {c : κ → C(Circle, S)}
    (hc : IsPantsSystem c) (i : κ) {A : Set S} (hA : Teichmuller.FurtherTheory.IsSeamSystem c A)
    (aR aL : C(Circle, S)) (hR : Teichmuller.FurtherTheory.IsHalfSeam c i A aR)
    (hL : Teichmuller.FurtherTheory.IsHalfSeam c i A aL) (τ : FiniteAreaSpace S → ℝ) :
    (IsTwistAngle ι c i aR aL τ ↔ ∀ x, ∃ p hp, FiniteAreaSpace.mk p hp = x ∧
      twistLength (c i) τ x ∈ auxiliaryTwists ι p c i aR aL) ∧
    (IsTwistAngle ι c i aR aL τ → ∀ p hp t, t ∈ auxiliaryTwists ι p c i aR aL →
      twistLength (c i) τ (FiniteAreaSpace.mk p hp) = t) :=
  ⟨⟨FurtherTheory.IsTwistAngle.exists_mem,
      FurtherTheory.IsTwistAngle.of_mem hS hc hA hR hL⟩,
    fun h p hp _ ht => ((h.2.2.2 _).subset ⟨p, hp, rfl, ht⟩).symm⟩

/-- **Every pants decomposition has twist coordinates**, on every triangulated surface and in its
orientation. -/
theorem exists_isOrientedTwistFunction {S Sbar F E κ : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] [Fintype F] [Fintype E] [Fintype κ] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    {c : κ → C(Circle, S)} (hc : IsPantsSystem c) :
    ∃ (aR aL : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ),
      ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i) :=
  (FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c hc).2.2.1

/-- **The form in lambda lengths** is the same for every pants decomposition and all its twist
lengths: `-2` times the sum of the wedges of neighbouring sides over the faces. -/
theorem weilPeterssonPullback_lambdaLength {S Sbar F E κ : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] [Fintype F] [Fintype E] [Fintype κ] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    {c : κ → C(Circle, S)} (hc : IsPantsSystem c) {aR aL : κ → C(Circle, S)}
    {τ : κ → FiniteAreaSpace S → ℝ}
    (h : ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) :
    let lam : DecoratedSpace ι → E → ℝ := fun x e =>
      Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e)))
    ∃ X : (E → ℝ) → FiniteAreaSpace S, (∀ x, X (lam x) = x.forget) ∧
      ∀ (x : DecoratedSpace ι) (v w : E → ℝ),
        weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X (lam x) v w =
          -2 * ∑ f, ∑ k : Fin 3, (v (T.side f k) / lam x (T.side f k) *
              (w (T.side f (k + 1)) / lam x (T.side f (k + 1))) -
            w (T.side f k) / lam x (T.side f k) *
              (v (T.side f (k + 1)) / lam x (T.side f (k + 1)))) := by
  obtain ⟨X, hX, hx⟩ :=
    (FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c hc).2.2.2 aR aL τ h
  exact ⟨X, hX, fun x => (hx x).2⟩

/-- **A twist is continuous**: on a triangulated punctured surface continuity follows from the
definition. -/
theorem isTwistAngle_continuous {S Sbar F E κ : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] [Fintype E] [Fintype κ] {ι : S → Sbar}
    (T : Surface.IdealTriangulation S F E) {c : κ → C(Circle, S)} {i : κ}
    {aR aL : C(Circle, S)} {τ : FiniteAreaSpace S → ℝ} (h : IsTwistAngle ι c i aR aL τ) :
    Continuous τ :=
  FurtherTheory.IsTwistAngle.continuous T h

/-- **Not a class modulo full turns**: shifted by full turns, or by half turns, the twist of given
loops is theirs no more. -/
theorem exists_not_isTwistAngle_shift :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL τ ∧
      ∀ m : ℤ, m ≠ 0 → ¬ IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL
        fun x => τ x + m * Real.pi := by
  obtain ⟨aR, aL, τ, hτ⟩ := exists_isTwistAngle_meridian
  obtain ⟨x, -⟩ := exists_map_turn_ne
  have hτ' := isTwistAngle_of_oriented hτ
  refine ⟨aR, aL, τ, hτ', fun m hm h => ?_⟩
  have e := congrFun (isTwistAngle_unique hτ' h) x
  have : (m : ℝ) * Real.pi = 0 := by linarith
  exact hm (Int.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_right Real.pi_ne_zero))

/-- **Loops without a twist**: one loop as both halves has no twist function, whatever the
orientation. -/
theorem not_isTwistAngle_same :
    ∀ (a : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      ¬ IsTwistAngle torusIncl (fun _ : Unit => meridian) () a a τ := by
  intro a τ h
  obtain ⟨x, -⟩ := exists_map_turn_ne
  obtain ⟨p, hp, -, ht⟩ := FurtherTheory.IsTwistAngle.exists_mem h x
  rw [auxiliaryTwists_same torusIncl hp] at ht
  exact ht

/-- **Loops without an oriented twist**: some loops have a twist coordinate in the orientation of the
triangulation, and one of them as both halves has none. -/
theorem exists_isOrientedTwistFunction_not_same :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aL τ ∧
      ∀ τ', ¬ IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aR τ' := by
  obtain ⟨aR, aL, τ, hτ⟩ := exists_isTwistAngle_meridian
  exact ⟨aR, aL, τ, hτ, fun τ' h => not_isTwistAngle_same aR τ' (isTwistAngle_of_oriented h)⟩

/-- The loop that runs `k` times round the torus along the meridian, raised above the meridian
except at its first point. -/
def raisedMeridian (k : ℕ) : C(Circle, Surface.puncturedTorus) :=
  ⟨fun z => ⟨(z ^ k, Circle.exp (Real.pi + (1 - (z : ℂ).re))), fun h =>
    FurtherTheory.TorusTwist.exp_pi_add.1 (congrArg Prod.snd h)⟩, by fun_prop⟩

/-- **The circles at right angles to the meridian are seam curves of the torus**, on both sides of
the same pair of pants, and the raised meridian meets them once beside its first point. -/
theorem isHalfSeam_raisedMeridian :
    Teichmuller.FurtherTheory.IsSeamSystem (fun _ : Unit => meridian)
      {w | ((w : Circle × Circle).1 : ℂ).im = 0} ∧
    Teichmuller.FurtherTheory.IsHalfSeam (fun _ : Unit => meridian) ()
      {w | ((w : Circle × Circle).1 : ℂ).im = 0} (raisedMeridian 1) := by
  obtain ⟨h1, h2, h3⟩ := FurtherTheory.TorusTwist.raised_meridian (c := fun _ => meridian)
    (a := raisedMeridian 1) (fun _ => rfl) fun _ => rfl
  exact ⟨FurtherTheory.TorusTwist.isSeamSystem_longitudes fun _ => rfl, h1, h2, h3,
    FurtherTheory.TorusTwist.existsUnique_raised_meridian fun _ => rfl⟩

/-- **One crossing**: run three times round the torus the loop meets the seam curves five times. -/
theorem not_isHalfSeam_raisedMeridian :
    ¬ Teichmuller.FurtherTheory.IsHalfSeam (fun _ : Unit => meridian) ()
      {w | ((w : Circle × Circle).1 : ℂ).im = 0} (raisedMeridian 3) := by
  rintro ⟨-, -, -, h⟩
  have hne : ∀ t : ℝ, 0 < t → t ≤ Real.pi → Circle.exp t ≠ 1 := fun t h0 h1 h => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    have h2 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have h3 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h2' : 0 < n := by exact_mod_cast h2
    have h3' : n < 1 := by exact_mod_cast h3
    omega
  have hpi := Real.pi_pos
  have him : ∀ t : ℝ, (∃ n : ℤ, 3 * t = n * Real.pi) →
      ((raisedMeridian 3 (Circle.exp t) : Circle × Circle).1 : ℂ).im = 0 := fun t ⟨n, hn⟩ => by
    show ((Circle.exp t ^ 3 : Circle) : ℂ).im = 0
    rw [← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, hn, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im, Real.sin_int_mul_pi]
  have := h.unique ⟨hne Real.pi hpi le_rfl, him _ ⟨3, by norm_num⟩⟩
    ⟨hne (Real.pi / 3) (by positivity) (by linarith), him _ ⟨1, by push_cast; ring⟩⟩
  have h0 := congrArg (fun z : Circle => (z : ℂ).re) this
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi, Real.cos_pi_div_three] at h0
  norm_num at h0

/-- **A loop round the curve itself has no twist**: it is no half of a seam curve, as it goes round
no other end. -/
theorem not_isTwistAngle_raisedMeridian :
    ∀ (aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      ¬ IsTwistAngle torusIncl (fun _ : Unit => meridian) () (raisedMeridian 1) aL τ := by
  intro aL τ h
  obtain ⟨x, -⟩ := exists_map_turn_ne
  obtain ⟨p, hp, -, γ, -, g, z, -, ⟨δ, L, -, ⟨hδ, l, hl0, hl1, hl⟩, hdil⟩, δr, -, Rr, -,
    ⟨hδr, m, hm0, hm1, hm⟩, hfoot, -⟩ := FurtherTheory.IsTwistAngle.exists_mem h x
  obtain ⟨Δ, hΔ⟩ := hp.1
  have cov : IsCoveringMap fun w => p (g • w) :=
    (isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2).comp_homeomorph (Homeomorph.smul g)
  -- lower the raised curve
  let H : C(ℝ × ℝ, Surface.puncturedTorus) :=
    ⟨fun q => ⟨(Circle.exp (2 * Real.pi * q.1),
      Circle.exp (Real.pi + q.2 * (1 - (Circle.exp (2 * Real.pi * q.1) : ℂ).re))), fun h => by
        have h1 : Circle.exp (2 * Real.pi * q.1) = 1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [h1] at h2
        have := congrArg (fun w : Circle => (w : ℂ)) h2
        simp at this
        norm_num at this⟩, by fun_prop⟩
  obtain ⟨K, ⟨hK0, hK⟩, -⟩ := cov.existsUnique_continuousMap_lifts H (0, 0) z (by
    rw [← hl0]
    exact (hl 0).trans (Subtype.ext (Prod.ext rfl (by simp [H, meridian]))))
  have hK' : ∀ q, p (g • K q) = H q := congrFun hK
  have hline : ∀ (f f' : ℝ → ℍ), Continuous f → Continuous f' → (∀ s, p (g • f s) = p (g • f' s)) →
      f 0 = f' 0 → f 1 = f' 1 := fun f f' hf hf' h h0 =>
    congrFun (cov.eq_of_comp_eq hf hf' (funext h) 0 h0) 1
  have e0 : K (0, 1) = z := by
    rw [← hK0]
    exact hline (fun t => K (0, t)) (fun _ => K (0, 0)) (by fun_prop) continuous_const (fun t => by
      rw [hK', hK']
      simp [H]) rfl
  have e1 : K (1, 1) = K (1, 0) :=
    hline (fun t => K (1, t)) (fun _ => K (1, 0)) (by fun_prop) continuous_const (fun t => by
      rw [hK', hK']
      simp [H]) rfl
  have e2 : K (1, 0) = δ • z := by
    rw [← hl1]
    have e : ∀ s, H (s, 0) = meridian (Circle.exp (2 * Real.pi * s)) := fun s =>
      Subtype.ext (Prod.ext rfl (by simp [H, meridian]))
    exact hline (fun s => K (s, 0)) l (by fun_prop) l.continuous
      (fun s => (hK' _).trans ((e s).trans (hl s).symm)) (hK0.trans hl0.symm)
  have e3 : K (1, 1) = δr • z := by
    rw [← hm1]
    have e : ∀ s, H (s, 1) = raisedMeridian 1 (Circle.exp (2 * Real.pi * s)) := fun s =>
      Subtype.ext (Prod.ext (pow_one _).symm (by simp [H, raisedMeridian]))
    exact hline (fun s => K (s, 1)) m (by fun_prop) m.continuous
      (fun s => (hK' _).trans ((e s).trans (hm s).symm)) (e0.trans hm0.symm)
  have h2 : (fun w : ℍ => δr • w) = fun w : ℍ => δ • w := cov.eq_of_comp_eq
    (continuous_const_smul δr) (continuous_const_smul δ)
    (funext fun w => (hδr w).trans (hδ w).symm) z (e3.symm.trans (e1.trans e2))
  have h3 := (FurtherTheory.entries_of_smul_eq_mul (δ := δr) (L := L) fun w => by
    rw [show δr • w = δ • w from congrFun h2 w, hdil]).2.1
  have := hfoot.2
  rw [h3] at this
  simp at this

/-- The loop `a` run twice. -/
def twice {S : Type*} [TopologicalSpace S] (a : C(Circle, S)) : C(Circle, S) :=
  ⟨fun z => a (z * z), by fun_prop⟩

/-- **Once round the end**: run twice, a half of a seam curve names the same foot in every metric,
but it is no half of a seam curve. -/
theorem exists_isTwistAngle_not_twice :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL τ ∧
      ¬ IsTwistAngle torusIncl (fun _ : Unit => meridian) () (twice aR) aL τ := by
  obtain ⟨aR, aL, τ, hτ⟩ := exists_isTwistAngle_meridian
  refine ⟨aR, aL, τ, isTwistAngle_of_oriented hτ,
    fun ⟨_, _, ⟨A, _, ⟨h1, _, h3, _⟩, _⟩, _⟩ => h3 () (-1) (fun h => ?_) ?_⟩
  · have := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at this
  · refine ⟨1, h1.symm.trans ?_⟩
    show aR (1 * 1) = aR (-1 * -1)
    rw [one_mul, neg_mul_neg, one_mul]

/-- **Charts orient the surface**: a twist coordinate is none of a surface without charts. -/
theorem exists_isTwistAngle_not_oriented_empty :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      IsTwistAngle torusIncl (fun _ : Unit => meridian) () aR aL τ ∧
      ¬ IsOrientedTwistFunction torusIncl ∅ (fun _ : Unit => meridian) () aR aL τ := by
  obtain ⟨aR, aL, τ, hτ⟩ := exists_isTwistAngle_meridian
  refine ⟨aR, aL, τ, isTwistAngle_of_oriented hτ, fun h => ?_⟩
  obtain ⟨e, he, -⟩ := h.2.2.1.1 (meridian 1)
  exact he

/-- **A ray seam is simple**: a ray with a double point that runs off to a puncture is no seam. -/
theorem not_isSeamFoot_pinched_ray :
    ¬ IsSeamFoot (fun z : ℍ => (z : OnePoint ℍ)) pinch ∅ 1 ⟨1, one_pos⟩ := by
  rintro (⟨hinj, -, -⟩ | ⟨L, -, -, -, ⟨g, hg, -⟩, -⟩)
  · have hid : pinch (radialPoint ⟨1, one_pos⟩ (1 / 4)) = radialPoint ⟨1, one_pos⟩ (1 / 4) :=
      Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by
        have := (radialPoint_eq h).2
        norm_num at this
    have hmid : pinch (radialPoint ⟨1, one_pos⟩ (1 / 2)) = radialPoint ⟨1, one_pos⟩ (1 / 4) :=
      Function.Injective.extend_apply (fun _ _ _ => rfl) _ _ ()
    have : (1 / 2 : ℝ) = 1 / 4 := hinj (by norm_num) (by norm_num) (by
      show pinch (radialPoint _ _) = pinch (radialPoint _ _)
      rw [one_mul, one_mul, hmid, hid])
    norm_num at this
  · exact hg ⟨1, one_pos⟩

/-- **A ray seam ends at a puncture**: a ray tending to a point of the surface is no seam. -/
theorem not_isSeamFoot_ray_into_surface :
    ¬ IsSeamFoot (id : ℂ → ℂ) (fun w : ℍ => (w : ℂ)) ∅ 1 ⟨1, one_pos⟩ := by
  rintro (⟨-, -, v, hv, -⟩ | ⟨L, -, -, -, ⟨g, hg, -⟩, -⟩)
  · exact hv ⟨v, rfl⟩
  · exact hg ⟨1, one_pos⟩

/-- **A curve that crosses itself has no oriented twist.** -/
theorem not_isOrientedTwistFunction_figureEight (aR aL : C(Circle, twicePuncturedPlane))
    (τ : FiniteAreaSpace twicePuncturedPlane → ℝ) :
    ¬ IsOrientedTwistFunction incl planeTriangulation (fun _ : Unit => figureEight) () aR aL τ :=
  fun h => not_isTwistAngle_figureEight aR aL τ (isTwistAngle_of_oriented h)

/-! ### Length and twist as coordinates -/

/-- Shorter horocycles multiply all lambda lengths by one number. -/
theorem exists_torusLambda_smul (x : DecoratedSpace torusIncl) {r : ℝ} (hr : 0 < r) :
    ∃ x' : DecoratedSpace torusIncl, x'.forget = x.forget ∧ torusLambda x' = r • torusLambda x := by
  obtain ⟨-, hex, -, -⟩ := exists_homeomorph_lambdaLength isPuncturedSurface_torusIncl
    Surface.IdealTriangulation.puncturedTorus
  let x' : DecoratedSpace torusIncl :=
    ⟨x.forget, fun q => ⟨x.horocycleLength q / r, div_pos (x.horocycleLength q).2 hr⟩⟩
  refine ⟨x', rfl, funext fun e => ?_⟩
  obtain ⟨-, q₀, q₁, -, -, -, -, h⟩ := DecoratedSpace.HasSignedLength.exists_change (hex x e).1
  have hlog : ∀ q, Real.log (x'.horocycleLength q) =
      Real.log (x.horocycleLength q) - Real.log r := fun q =>
    Real.log_div (x.horocycleLength q).2.ne' hr.ne'
  have e1 : DecoratedSpace.signedLength x' (Surface.IdealTriangulation.puncturedTorus.edgeSet e) =
      DecoratedSpace.signedLength x (Surface.IdealTriangulation.puncturedTorus.edgeSet e) +
        2 * Real.log r := by
    rw [← (hex x' e).2 _ (h x' rfl), hlog, hlog]
    ring
  rw [Pi.smul_apply, smul_eq_mul, torusLambda, torusLambda, e1, Real.exp_add, ← mul_assoc,
    Real.sqrt_mul (by positivity), two_mul (Real.log r), Real.exp_add, Real.exp_log hr,
    Real.sqrt_mul_self hr.le, mul_comm]

/-- Lambda lengths are positive. -/
theorem torusLambda_pos (x : DecoratedSpace torusIncl) (e : Fin 3) : 0 < torusLambda x e :=
  Real.sqrt_pos.2 (by positivity)

/-- Length and twist along the meridian of the punctured torus, in lambda lengths. -/
theorem exists_torusTwist_iff :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aL τ ∧
      ∀ (x : DecoratedSpace torusIncl) (l θ : ℝ), 0 < l →
        (FiniteAreaSpace.lengthFunction meridian x.forget = l ∧ τ x.forget = θ ↔
          torusLambda x = (torusLambda x 0 / Real.sinh (l / 2)) • ![Real.sinh (l / 2),
            Real.cosh (l * θ / (4 * Real.pi)), Real.cosh (l / 2 + l * θ / (4 * Real.pi))]) := by
  obtain ⟨aR, aL, τ, hτ, hval⟩ := FurtherTheory.exists_torusTwist isPuncturedSurface_torusIncl
    (fun _ : Unit => meridian) fun _ => rfl
  refine ⟨aR, aL, τ, hτ, fun x l θ hl => ?_⟩
  have h1 : FiniteAreaSpace.lengthFunction meridian x.forget =
    FurtherTheory.torusLength (torusLambda x) := (hval x).1
  have h2 : FiniteAreaSpace.lengthFunction meridian x.forget * τ x.forget / (2 * Real.pi) =
    FurtherTheory.torusTwist (torusLambda x) := (hval x).2.1
  rw [← FurtherTheory.torus_eq_iff (torusLambda_pos x) (half_pos hl), ← h1, ← h2,
    mul_div_cancel₀ _ two_ne_zero]
  refine and_congr_right fun h => ?_
  rw [h]
  have := Real.pi_pos
  constructor
  · rintro rfl
    ring
  · intro h
    field_simp at h
    linarith

/-- **Length and twist are coordinates**, as in the source's theorem: along the meridian of the
punctured torus they take every pair of a positive and a real value, each at one point. -/
theorem exists_length_twist_coordinates :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aL τ ∧
      ∀ l θ : ℝ, 0 < l → ∃! x, FiniteAreaSpace.lengthFunction meridian x = l ∧ τ x = θ := by
  obtain ⟨aR, aL, τ, hτ, hiff⟩ := exists_torusTwist_iff
  obtain ⟨-, hlam, -, -⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants
    isPuncturedSurface_torusIncl Surface.IdealTriangulation.puncturedTorus
    (fun _ : Unit => meridian) isPantsSystem_meridian
  obtain ⟨X, hX⟩ := exists_torusChart
  refine ⟨aR, aL, τ, hτ, fun l θ hl => ?_⟩
  have hs : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.2 (half_pos hl)
  obtain ⟨x, hx⟩ := hlam ![Real.sinh (l / 2), Real.cosh (l * θ / (4 * Real.pi)),
    Real.cosh (l / 2 + l * θ / (4 * Real.pi))] fun e => by
      fin_cases e
      exacts [hs, Real.cosh_pos _, Real.cosh_pos _]
  have hx : torusLambda x = _ := hx
  refine ⟨x.forget, (hiff x l θ hl).2 ?_, fun x' h' => ?_⟩
  · rw [hx]
    show _ = (Real.sinh (l / 2) / Real.sinh (l / 2)) • _
    rw [div_self hs.ne', one_smul]
  · have h := (hiff ⟨x', fun _ => ⟨1, one_pos⟩⟩ l θ hl).1 h'
    set r := torusLambda ⟨x', fun _ => ⟨1, one_pos⟩⟩ 0 / Real.sinh (l / 2)
    have hr : 0 < r := div_pos (torusLambda_pos _ 0) hs
    obtain ⟨x'', e1, e2⟩ := exists_torusLambda_smul ⟨x', fun _ => ⟨1, one_pos⟩⟩ (inv_pos.2 hr)
    rw [h, inv_smul_smul₀ hr.ne', ← hx] at e2
    rw [← hX x, ← e2, hX x'', e1]

/-- The Dehn twist `(z, w) ↦ (z / w, w)` takes the lambda lengths `a`, `b`, `c` to `a`, `c` and
`(a² + c²) / b`. -/
theorem torusLambda_map_torusTwist (x : DecoratedSpace torusIncl) :
    torusLambda (x.map FurtherTheory.PtolemyRepresentation.torusTwist) = ![torusLambda x 0,
      torusLambda x 2, (torusLambda x 0 ^ 2 + torusLambda x 2 ^ 2) / torusLambda x 1] := by
  classical
  set D := FurtherTheory.PtolemyRepresentation.torusTwist
  have hS := isPuncturedSurface_torusIncl
  have hlam : ∀ (y : DecoratedSpace torusIncl) e, torusLambda y e = Real.sqrt 2 *
      Real.exp (DecoratedSpace.signedLength y
        (Surface.IdealTriangulation.puncturedTorus.edgeSet e) / 2) := fun y e => by
    rw [torusLambda, Real.sqrt_mul zero_le_two, Real.exp_half]
  have h0 : D '' Surface.IdealTriangulation.puncturedTorus.edgeSet 0 =
      Surface.IdealTriangulation.puncturedTorus.edgeSet 0 := by
    rw [D.image_eq_preimage_symm, Surface.IdealTriangulation.puncturedTorus_edgeSet_zero]
    rfl
  have h2 : D '' Surface.IdealTriangulation.puncturedTorus.edgeSet 2 =
      Surface.IdealTriangulation.puncturedTorus.edgeSet 1 := by
    rw [D.image_eq_preimage_symm, Surface.IdealTriangulation.puncturedTorus_edgeSet_one,
      Surface.IdealTriangulation.puncturedTorus_edgeSet_two]
    exact Set.ext fun p => mul_eq_right (b := (p : Circle × Circle).2)
  have h1 : D '' Surface.IdealTriangulation.puncturedTorus.edgeSet 1 =
      FurtherTheory.PtolemyRepresentation.torusDiagonal := by
    rw [D.image_eq_preimage_symm, Surface.IdealTriangulation.puncturedTorus_edgeSet_one]
    rfl
  have e0 : torusLambda (x.map D) 0 = torusLambda x 0 := by
    rw [hlam, hlam, ← DecoratedSpace.signedLength_map_image hS D x, h0]
  have e1 : torusLambda (x.map D) 1 = torusLambda x 2 := by
    rw [hlam, hlam, ← DecoratedSpace.signedLength_map_image hS D x, h2]
  have e2 : torusLambda (x.map D) 2 * torusLambda x 1 =
      torusLambda (x.map D) 0 * torusLambda (x.map D) 0 +
        torusLambda (x.map D) 1 * torusLambda (x.map D) 1 := by
    obtain ⟨h, -⟩ := DecoratedSpace.ptolemy_of_isDiagonalExchange hS
      Surface.IdealTriangulation.puncturedTorus FurtherTheory.PtolemyRepresentation.turnedTorus
      (by decide) FurtherTheory.PtolemyRepresentation.isDiagonalExchange_turnedTorus (x.map D)
    rw [FurtherTheory.PtolemyRepresentation.turnedTorus_edgeSet] at h
    rw [hlam x, ← DecoratedSpace.signedLength_map_image hS D x, h1]
    simp only [hlam (x.map D)]
    exact h
  funext e
  fin_cases e
  · exact e0
  · exact e1
  · refine (eq_div_iff (torusLambda_pos x 1).ne').2 (e2.trans ?_)
    rw [e0, e1, sq, sq]

/-- **A full turn is `2π`**: the Dehn twist `(z, w) ↦ (z / w, w)` along the meridian keeps its
length and adds `2π` to its twist, so metrics that differ by full turns are isometric and different
points. -/
theorem exists_twist_dehnTwist :
    ∃ (D : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus)
      (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      (∀ z, (D z : Circle × Circle) = ((z : Circle × Circle).1 / (z : Circle × Circle).2,
        (z : Circle × Circle).2)) ∧
      IsOrientedTwistFunction torusIncl Surface.IdealTriangulation.puncturedTorus
        (fun _ : Unit => meridian) () aR aL τ ∧
      ∀ x, FiniteAreaSpace.lengthFunction meridian (x.map D) =
        FiniteAreaSpace.lengthFunction meridian x ∧ τ (x.map D) = τ x + 2 * Real.pi := by
  obtain ⟨aR, aL, τ, hτ, hiff⟩ := exists_torusTwist_iff
  refine ⟨FurtherTheory.PtolemyRepresentation.torusTwist, aR, aL, τ,
    fun z => Prod.ext (div_eq_mul_inv _ _).symm rfl, hτ, fun x => ?_⟩
  let y : DecoratedSpace torusIncl := ⟨x, fun _ => ⟨1, one_pos⟩⟩
  have hl : 0 < FiniteAreaSpace.lengthFunction meridian x := (exists_twistValues_meridian x).1
  have h := (hiff y _ _ hl).1 ⟨rfl, rfl⟩
  refine (hiff (y.map FurtherTheory.PtolemyRepresentation.torusTwist) _ _ hl).2 ?_
  have hm := torusLambda_map_torusTwist y
  have hs : 0 < Real.sinh (FiniteAreaSpace.lengthFunction meridian x / 2) :=
    Real.sinh_pos_iff.2 (half_pos hl)
  set l := FiniteAreaSpace.lengthFunction meridian x
  set r := torusLambda y 0 / Real.sinh (l / 2)
  have hpi := Real.pi_pos
  have hb : l * (τ x + 2 * Real.pi) / (4 * Real.pi) = l / 2 + l * τ x / (4 * Real.pi) := by
    field_simp
    ring
  set b := l * τ x / (4 * Real.pi)
  have h0 : torusLambda y 0 = r * Real.sinh (l / 2) := congrFun h 0
  have h1 : torusLambda y 1 = r * Real.cosh b := congrFun h 1
  have h2 : torusLambda y 2 = r * Real.cosh (l / 2 + b) := congrFun h 2
  have hr : 0 < r := div_pos (torusLambda_pos y 0) hs
  rw [hm, hb]
  funext e
  fin_cases e
  · exact h0
  · exact h2
  · show (torusLambda y 0 ^ 2 + torusLambda y 2 ^ 2) / torusLambda y 1 =
      r * Real.cosh (l / 2 + (l / 2 + b))
    have e1 := Real.cosh_sub (l / 2 + b) (l / 2)
    have e2 := Real.cosh_add (l / 2) (l / 2 + b)
    rw [add_sub_cancel_left] at e1
    rw [h0, h1, h2, div_eq_iff (mul_pos hr (Real.cosh_pos b)).ne', e1, e2]
    linear_combination -r ^ 2 * (Real.sinh (l / 2) ^ 2 * Real.cosh_sq (l / 2 + b) +
      Real.cosh (l / 2 + b) ^ 2 * Real.cosh_sq (l / 2))

/-! ### Closed surfaces -/

/-- A hyperbolic surface is oriented by the charts in which its covering keeps the orientation. -/
theorem isOrientedAtlas_of_isFiniteAreaUniformization {S : Type*} [TopologicalSpace S] {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) :
    FurtherTheory.IsOrientedAtlas {e : OpenPartialHomeomorph S ℂ |
      ∀ z : ℍ, p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z} := by
  obtain ⟨⟨Δ, -, hq, hl, ho⟩, -⟩ := hp
  refine ⟨fun x => ?_, fun e he e' he' x hx => ?_⟩
  · obtain ⟨z, rfl⟩ := hq.surjective x
    obtain ⟨φ, hz, rfl⟩ := hl z
    refine ⟨φ.symm.trans (isOpenEmbedding_coe.toOpenPartialHomeomorph _), fun w hw => ?_,
      by simpa using φ.map_source hz⟩
    have hw' : φ w ∈ φ.target := by simpa using hw
    obtain ⟨δ, hδΔ, hδ⟩ := (ho w (φ.symm (φ w))).1 (φ.right_inv hw').symm
    have h0 : ∀ u : ℍ, HasDerivAt (fun y : ℂ => ((δ • ofComplex y : ℍ) : ℂ)) _ u := fun u =>
      (hasStrictDerivAt_smul (g := (δ : GL (Fin 2) ℝ)) (by simp) u).hasDerivAt
    refine (Complex.isOrientationPreservingAt_of_hasDerivAt (h0 w) ?_ ?_).congr ?_
    · simp [denom_ne_zero]
    · filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds w.im_pos] with y hy
      exact (h0 ⟨y, hy⟩).continuousAt
    · have hc : Tendsto (δ • (ofComplex : ℂ → ℍ)) (𝓝 w) (𝓝 (δ • w)) := by
        simpa using ((FurtherTheory.continuousAt_ofComplex w).const_smul δ).tendsto
      filter_upwards [hc.eventually (φ.open_source.mem_nhds (by
        rw [hδ]; exact φ.map_target hw'))] with y hy
      have := (ho (ofComplex y) (δ • ofComplex y)).2 ⟨δ, hδΔ, rfl⟩
      simpa [this] using (φ.left_inv hy).symm
  · obtain ⟨z, rfl⟩ := hq.surjective x
    obtain ⟨r, hr, -, hc, hi⟩ := FurtherTheory.exists_ball_continuousOn_injOn hl hx.1
    have h' : IsOrientationPreservingAt ((e' ∘ e.symm) ∘ (e ∘ p ∘ ofComplex)) z := by
      refine (he' z hx.2).congr ?_
      have hc := hl.continuous.continuousAt.comp (FurtherTheory.continuousAt_ofComplex z)
      filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds (by simpa using hx.1))] with w hw
      exact congrArg e' (e.left_inv hw).symm
    simpa using h'.of_comp_right (he z hx.1) Metric.isOpen_ball hc hi (Metric.mem_ball_self hr)

/-- **The source's closed surfaces**: one of genus `g ≥ 2` has an orientation and a hyperbolic
metric, `3 g - 3` curves cut it into pairs of pants, and every curve of every such system has a
twist coordinate in every orientation. -/
theorem exists_isOrientedTwistFunction_closed {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) :
    Nonempty (FiniteAreaSpace S) ∧ (∃ o, FurtherTheory.IsOrientedAtlas (S := S) o) ∧
      (∃ c : Fin (3 * g - 3) → C(Circle, S), IsPantsSystem c) ∧
      ∀ o, FurtherTheory.IsOrientedAtlas o → ∀ (κ : Type) (c : κ → C(Circle, S)),
        IsPantsSystem c → ∀ i, ∃ (aR aL : C(Circle, S)) (θ : FiniteAreaSpace S → ℝ),
          IsOrientedTwistFunction (id : S → S) o c i aR aL θ := by
  have hid : Surface.IsPuncturedSurface (id : S → S) g 0 :=
    ⟨hS, IsOpenEmbedding.id, by simp, by simp⟩
  obtain ⟨p, hp⟩ := GarsideBaxter.HigherTeichmuller.exists_isFiniteAreaUniformization hS hg
  refine ⟨⟨FiniteAreaSpace.mk p hp⟩, ⟨_, isOrientedAtlas_of_isFiniteAreaUniformization hp⟩, ?_,
    fun o ho κ c hc i => FurtherNotions.ClosedTwist.exists_isOrientedTwistFunction hid ho hc i⟩
  obtain ⟨m, c, hc⟩ := exists_isPantsSystem hid (by omega)
  have := card_add_three_of_isPantsSystem hc hS
  rw [Nat.card_fin] at this
  obtain rfl : m = 3 * g - 3 := by omega
  exact ⟨c, hc⟩

/-- **Twists on the closed surface of genus two**: each of its three curves has a twist coordinate,
an angle and a length, on a Teichmüller space that is not empty. -/
theorem exists_isTwistFunction_genusTwo :
    Nonempty (FiniteAreaSpace (Surface.standard 2)) ∧ ∀ i,
      ∃ (aR aL : C(Circle, Surface.standard 2)) (θ : FiniteAreaSpace (Surface.standard 2) → ℝ),
        IsTwistAngle (id : Surface.standard 2 → _) genusTwoCurves i aR aL θ ∧
          IsTwistFunction (id : Surface.standard 2 → _) genusTwoCurves i aR aL
            (twistLength (genusTwoCurves i) θ) := by
  obtain ⟨h, ⟨o, ho⟩, -, h'⟩ :=
    exists_isOrientedTwistFunction_closed isPantsSystem_genusTwo.1 le_rfl
  refine ⟨h, fun i => ?_⟩
  obtain ⟨aR, aL, θ, hθ⟩ := h' o ho _ _ isPantsSystem_genusTwo.2.1 i
  exact ⟨aR, aL, θ, isTwistAngle_of_oriented hθ, θ, isTwistAngle_of_oriented hθ, rfl⟩

/-! ### The twist as a length -/

/-- The twist angle of an oriented surface gives the twist as a length. -/
theorem isTwistFunction_twistLength {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {o : Set (OpenPartialHomeomorph S ℂ)} {c : κ → C(Circle, S)} {i : κ}
    {aR aL : C(Circle, S)} {θ : FiniteAreaSpace S → ℝ}
    (h : IsOrientedTwistFunction ι o c i aR aL θ) :
    IsTwistFunction ι c i aR aL (twistLength (c i) θ) :=
  ⟨θ, isTwistAngle_of_oriented h, rfl⟩

/-- **The displacement itself**: the twist as a length is the one displacement between the feet of
the seams that the metrics of a point give. -/
theorem isTwistFunction_iff {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {c : κ → C(Circle, S)} {i : κ} {aR aL : C(Circle, S)}
    {τ : FiniteAreaSpace S → ℝ} :
    IsTwistFunction ι c i aR aL τ ↔ IsPantsSystem c ∧ (∃ g n, Surface.IsPuncturedSurface ι g n) ∧
      (∃ A, FurtherTheory.IsSeamSystem c A ∧ FurtherTheory.IsHalfSeam c i A aR ∧
        FurtherTheory.IsHalfSeam c i A aL) ∧
      ∀ x, {t | ∃ p hp, FiniteAreaSpace.mk p hp = x ∧ t ∈ auxiliaryTwists ι p c i aR aL} =
        {τ x} := by
  refine ⟨?_, fun ⟨hc, ⟨g, n, hS⟩, hA, h⟩ => ?_⟩
  · rintro ⟨θ, h, rfl⟩
    exact h
  · obtain ⟨θ, rfl⟩ := FurtherTheory.exists_twistLength_eq hS fun x => (h x).superset rfl
    exact ⟨θ, ⟨hc, ⟨g, n, hS⟩, hA, h⟩, rfl⟩

end Teichmuller.TwistCoordinateSanity

end
