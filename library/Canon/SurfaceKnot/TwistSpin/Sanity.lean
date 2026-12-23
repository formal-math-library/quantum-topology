/-
Tests for twist spinning.
-/
import Canon.SurfaceKnot.TwistSpin
import Canon.SurfaceKnot.Basic.Sanity
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.SurfaceKnot.RectangleKnot
import Canon.Lemmas.SurfaceKnot.SameRange
import Canon.Lemmas.SurfaceKnot.TwistSpun.ExampleModel

/-!
# Tests for twist spinning

* A rounded rectangle is an arc for twist spinning, and the sphere that it sweeps out is an
  `m`-twist spin of it for every `m`, with either orientation.
* With a hump on its top side it is an arc that leaves the axis; the sphere that it sweeps out
  while the hump turns once is a `1`-twist spin of it and no `0`-twist spin.
* A sphere in the hyperplane `x₃ = 0` is no twist spin.
* There is an arc whose closure is a left trefoil, a knotted one, and it has a `2`-twist spin.
* A twist spin of an arc is determined up to equivalence and the orientation, and the choice of
  the orientation matters for the trefoil: the two have state sums `3 + 6t²` and `3 + 6t`.
* The oriented twist spin is got back from the orientation of the sweep `(θ, t)`: exactly one of
  `K` and `K.reverse` is positively swept, two positively swept twist spins of one arc are
  equivalent, and the positively swept `2`-twist spin of the left trefoil arc has `3 + 6t²`.
* Values of the turn about the axis of the ball and of the spin about the boundary plane; the
  ends of an arc are on the boundary plane and its knotted part stays near the axis.
-/

noncomputable section

namespace SurfaceKnot

namespace TwistSpinSanity

open scoped Manifold ContDiff Topology
open Real Set Filter Manifold BasicSanity RoundedRectangle

attribute [local instance] fact_finrank_euclideanSpace_succ

/-! ### The rounded rectangle, flat or with a hump -/

/-- The rectangle with a hump of height `b` as an arc for twist spinning. -/
def humpArc (b : ℝ) (hb : |b| ≤ 1 / 4) : TwistSpinArc where
  knot := rectangleKnot b 0
  arc_pos := rectangle_pos b le_rfl
  closing_neg := rectangle_neg b le_rfl
  vertical := rectangle_vertical b 0
  mem_ball := rectangle_mem_ball hb 0
  not_mem_ball := rectangle_not_mem_ball b 0
  planar := rectangle_planar b 0
  pole_neg := rectangle_pole_neg b 0
  pole_pos := rectangle_pole_pos b 0
  axial := rectangle_axial b 0

/-- The flat rectangle as an arc for twist spinning. -/
def rectangleArc : TwistSpinArc := humpArc 0 (by norm_num)

/-- There are arcs for twist spinning. -/
theorem nonempty_twistSpinArc : Nonempty TwistSpinArc := ⟨rectangleArc⟩

/-- Turning by `m θ` and spinning by `θ` puts the point of the arc on its latitude, when the hump
is flat or `m = 1`. -/
theorem spinPoint_ballTurn_hump {b : ℝ} (hb : |b| ≤ 1 / 4) {m : ℤ} (hm : b = 0 ∨ m = 1) (θ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 π) :
    spinPoint θ (ballTurn ((m : ℝ) * θ) ((humpArc b hb).knot 0 t)) =
      spunMap b !₂[-cos t, sin t * cos θ, sin t * sin θ] := by
  rw [spunMap_latitude b θ ht, ballTurn, show (humpArc b hb).knot = rectangleKnot b 0 from rfl]
  split_ifs with h
  · have hw : t ∈ Ioo (π / 3) (2 * π / 3) := by
      by_contra hn
      exact rectangle_not_mem_ball b 0 t ⟨ht, hn⟩ h
    have hc : cos t ^ 2 ≤ 2 / 5 := by
      rw [← sq_abs]
      nlinarith [(mem_window_iff ht).1 hw, abs_nonneg (cos t)]
    rw [rectangleKnot_eq_top b 0 ht hc, xProfile_of_sq_le (by linarith),
      mul_zWeight_of_le (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
        (by linarith [sin_sq_add_cos_sq t])]
    ext i
    rcases hm with rfl | rfl <;> fin_cases i <;> simp [spinPoint, axisRotation]
  · have hS : b * swell (sin t ^ 2) = 0 := by
      by_contra hS
      refine h (rectangle_mem_ball hb 0 t ((mem_window_iff ht).2 ?_))
      by_contra hc
      refine hS ?_
      rw [swell_eq_zero, mul_zero]
      nlinarith [sin_sq_add_cos_sq t, sq_abs (cos t), not_lt.1 hc]
    rw [rectangleKnot_apply, rectangle, hump_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2),
      hS]
    ext i
    fin_cases i <;> simp [spinPoint]

/-- The sphere with hump `b` is an `m`-twist spin of its arc, when the hump is flat or `m = 1`. -/
theorem isTwistSpin_spunSphere_of {b : ℝ} (hb : |b| ≤ 1 / 4) {m : ℤ} (hm : b = 0 ∨ m = 1) :
    IsTwistSpin m (humpArc b hb) (spunSphere b hb) := by
  rw [IsTwistSpin, range_spunSphere hb]
  exact image_congr fun x hx => (spinPoint_ballTurn_hump hb hm x.1 hx.2).symm

/-- For every `m` the flat spun sphere is an `m`-twist spin of the rounded rectangle. -/
theorem isTwistSpin_spunSphere (m : ℤ) :
    IsTwistSpin m rectangleArc (spunSphere 0 (by norm_num)) :=
  isTwistSpin_spunSphere_of _ (.inl rfl)

/-- The reversed spun sphere is a twist spin of the same arc. -/
theorem isTwistSpin_reverse_spunSphere (m : ℤ) :
    IsTwistSpin m rectangleArc (spunSphere 0 (by norm_num)).reverse :=
  isTwistSpin_spunSphere m

/-- The sphere with a turned hump is a `1`-twist spin of the humped arc. -/
theorem isTwistSpin_one_hump :
    IsTwistSpin 1 (humpArc (1 / 4) (by norm_num [abs_of_pos]))
      (spunSphere (1 / 4) (by norm_num [abs_of_pos])) :=
  isTwistSpin_spunSphere_of _ (.inr rfl)

/-! ### Spheres that are no twist spins, and values -/

/-- The round sphere in the hyperplane `x₃ = 0` is a twist spin of no arc: every twist spin
contains the turned pole `(1, 0, 0, 2)`. -/
theorem not_isTwistSpin_flatSphere (m : ℤ) (c : TwistSpinArc) :
    ¬ IsTwistSpin m c (flatSphere 0) := by
  intro h
  have hp := pi_pos
  have hmem : (!₂[1, 0, 0, 2] : EuclideanSpace ℝ (Fin 4)) ∈ range (flatSphere 0).toFun := by
    rw [h]
    refine ⟨(π / 2, 2 * π / 3), ⟨trivial, ⟨by positivity, by linarith⟩⟩, ?_⟩
    have hout : c.knot 0 (2 * π / 3) ∉ Metric.ball twistCentre 1 :=
      c.not_mem_ball _ ⟨⟨by positivity, by linarith⟩, fun hh => lt_irrefl _ hh.2⟩
    simp only [ballTurn, if_neg hout, c.pole_pos]
    ext i
    fin_cases i <;> simp [spinPoint]
  obtain ⟨a, ha⟩ := hmem
  have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) ha
  simp [flatSphere_apply] at this

/-- A twist spin contains the arc itself, in the half-space of the angle `0`. -/
theorem arc_mem_range {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M]
    [T2Space M] {m : ℤ} {c : TwistSpinArc} {K : SurfaceKnot M} (h : IsTwistSpin m c K) {t : ℝ}
    (ht : t ∈ Icc 0 π) : !₂[c.knot 0 t 0, c.knot 0 t 1, c.knot 0 t 2, 0] ∈ range K.toFun := by
  rw [h]
  refine ⟨(0, t), ⟨trivial, ht⟩, ?_⟩
  have e : ballTurn ((m : ℝ) * 0) (c.knot 0 t) = c.knot 0 t := by
    rw [mul_zero, ballTurn]
    split_ifs
    · ext i
      fin_cases i <;> simp [axisRotation]
    · rfl
  simp only [e]
  ext i
  fin_cases i <;> simp [spinPoint]

/-- A turn by a right angle about the axis takes `(x, 1/2, 2)` to `(x, 0, 5/2)`. -/
theorem axisRotation_quarter (x : ℝ) :
    axisRotation (π / 2) !₂[x, 1 / 2, 2] = !₂[x, 0, 5 / 2] := by
  ext i
  fin_cases i <;> simp [axisRotation]
  norm_num

/-- A right angle about the axis takes `(0, 1/2, 2)`, inside the ball, to `(0, 0, 5/2)` and
leaves `(0, 1, 2)`, on its boundary, alone. -/
theorem ballTurn_values :
    ballTurn (π / 2) !₂[0, 1 / 2, 2] = !₂[0, 0, 5 / 2] ∧
      ballTurn (π / 2) !₂[0, 1, 2] = !₂[0, 1, 2] := by
  constructor
  · rw [ballTurn, if_pos, axisRotation_quarter]
    rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp [twistCentre]
    norm_num
  · rw [ballTurn, if_neg]
    rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp [twistCentre]

/-- Turning the half-space by a right angle puts its height into the last coordinate and keeps the
boundary plane. -/
theorem spinPoint_values (x y z : ℝ) :
    spinPoint (π / 2) !₂[x, y, z] = !₂[x, y, 0, z] ∧
      spinPoint π !₂[x, y, z] = !₂[x, y, -z, 0] := by
  constructor <;> ext i <;> fin_cases i <;> simp [spinPoint]

/-- In an `m`-twist spin the part in the ball has turned by `m` right angles when the half-space
has turned by one. -/
theorem quarter_mem_range :
    ∀ (m : ℤ) (c : TwistSpinArc)
      (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), IsTwistSpin m c K →
      ∀ t ∈ Ioo (π / 3) (2 * π / 3),
        spinPoint (π / 2) (axisRotation ((m : ℝ) * (π / 2)) (c.knot 0 t)) ∈ range K.toFun := by
  intro m c K h t ht
  rw [h]
  refine ⟨(π / 2, t), ⟨trivial, ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩⟩, ?_⟩
  simp [ballTurn, c.mem_ball t ht]

/-- The sphere with a turned hump is no `0`-twist spin of the humped arc. -/
theorem not_isTwistSpin_zero_hump :
    ¬ IsTwistSpin 0 (humpArc (1 / 4) (by norm_num [abs_of_pos]))
      (spunSphere (1 / 4) (by norm_num [abs_of_pos])) := by
  intro h
  have hp := pi_pos
  obtain ⟨a, ha⟩ := quarter_mem_range 0 _ _ h (π / 2) ⟨by linarith, by linarith⟩
  have hv := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) ha
  have e : (humpArc (1 / 4) (by norm_num [abs_of_pos])).knot 0 (π / 2) = !₂[0, 1 / 4, 2] := by
    show rectangleKnot (1 / 4) 0 0 (π / 2) = _
    rw [rectangleKnot_eq_top _ _ ⟨by linarith, by linarith⟩ (by norm_num)]
    simp [swell, cutOff_eq_one (show (81 / 100 : ℝ) < 1 by norm_num) le_rfl]
  rw [e] at hv
  have y := hv 1
  have z := hv 2
  simp [spunSphere, spunMap, spinPoint, axisRotation] at y z
  rcases z with (z | z) | z
  · simp [z] at y
  · exact (zWeight_pos _).ne' z
  · linarith [three_fourths_le_factor (b := 1 / 4) (by norm_num [abs_of_pos]) a]

/-- The two ends of an arc are on the boundary plane. -/
theorem ends_on_plane : ∀ c : TwistSpinArc, c.knot 0 0 2 = 0 ∧ c.knot 0 π 2 = 0 := by
  intro c
  have hp := pi_pos
  have hc : Continuous fun t => c.knot 0 t 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (c.knot.contMDiff 0).continuous
  have hper : ∀ t, c.knot 0 (t + 2 * π) 2 = c.knot 0 t 2 := fun t => by
    rw [c.knot.periodic 0 t]
  have hu : ∀ t ∈ Icc 0 π, 0 ≤ c.knot 0 t 2 := by
    rw [← closure_Ioo hp.ne]
    exact closure_minimal (fun t ht => (c.arc_pos t ht).le) (isClosed_le continuous_const hc)
  have hl : ∀ t ∈ Icc π (2 * π), c.knot 0 t 2 ≤ 0 := by
    rw [← closure_Ioo (show π ≠ 2 * π by linarith)]
    exact closure_minimal (fun t ht => (c.closing_neg t ht).le) (isClosed_le hc continuous_const)
  refine ⟨le_antisymm ?_ (hu 0 ⟨le_rfl, hp.le⟩),
    le_antisymm (hl π ⟨le_rfl, by linarith⟩) (hu π ⟨hp.le, le_rfl⟩)⟩
  rw [← hper 0, zero_add]
  exact hl _ ⟨by linarith, le_rfl⟩

/-- The knotted part stays within distance `1` of the axis in the horizontal direction. -/
theorem abs_knotted_lt_one :
    ∀ c : TwistSpinArc, ∀ t ∈ Ioo (π / 3) (2 * π / 3), |c.knot 0 t 1| < 1 := by
  intro c t ht
  have h := (PiLp.norm_apply_le (c.knot 0 t - twistCentre) 1).trans_lt
    (mem_ball_iff_norm.1 (c.mem_ball t ht))
  simpa [twistCentre] using h

/-- The closure of an arc meets the half-space in the arc alone. -/
theorem knot_nonneg_iff (c : TwistSpinArc) {t : ℝ} (ht : t ∈ Ioo 0 (2 * π)) (h : t ≠ π) :
    0 < c.knot 0 t 2 ↔ t < π := by
  refine ⟨fun hz => ?_, fun hlt => c.arc_pos t ⟨ht.1, hlt⟩⟩
  by_contra hn
  exact not_lt.2 (c.closing_neg t ⟨lt_of_le_of_ne (not_lt.1 hn) (Ne.symm h), ht.2⟩).le hz

/-! ### A knotted arc and the two orientations -/

/-- There is an arc whose closure is a left trefoil, and a left trefoil is knotted. -/
theorem exists_trefoil_arc :
    ∃ c : TwistSpinArc, c.knot.IsotopicB Knot.leftTrefoil ∧
      ¬ Knot.leftTrefoil.IsotopicB Knot.unknot :=
  ⟨TwistSpun.exampleArc, TwistSpun.exampleArc_isotopicB, Knot.not_isotopic_leftTrefoil_unknot⟩

/-- An arc whose closure is a left trefoil has a `2`-twist spin. -/
theorem exists_isTwistSpin_trefoil :
    ∃ (c : TwistSpinArc) (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      c.knot.IsotopicB Knot.leftTrefoil ∧ IsTwistSpin 2 c K :=
  let ⟨K, _, h, _⟩ := TwistSpun.exists_isModel_exampleArc
  ⟨_, K, TwistSpun.exampleArc_isotopicB, h⟩

/-- The reversed surface-knot of a twist spin is a twist spin of the same arc. -/
theorem isTwistSpin_reverse : ∀ (m : ℤ) (c : TwistSpinArc)
    (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
    IsTwistSpin m c K → IsTwistSpin m c K.reverse :=
  fun _ _ _ h => h

/-- Two `m`-twist spins of one arc are equivalent up to the orientation. -/
theorem isTwistSpin_unique : ∀ (m : ℤ) (c : TwistSpinArc)
    (K K' : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
    IsTwistSpin m c K → IsTwistSpin m c K' → K.Equivalent K' ∨ K.reverse.Equivalent K' := by
  intro m c K K' h h'
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one).isPreconnected
  exact equivalent_or_reverse_equivalent_of_range_eq (h.trans h'.symm)

-- The numerals are those of the ring `ZMod 3`, not of the field.
attribute [local instance 10] DivisionRing.toRing DivisionSemiring.toSemiring
  Semifield.toCommSemiring

open Quandle Multiplicative in
/-- The orientation matters: of the two `2`-twist spins of a trefoil arc one is equivalent to a
surface-knot with generic projection and state sum `3 + 6t²` and the other to one with `3 + 6t`. -/
theorem exists_isTwistSpin_values :
    ∃ (c : TwistSpinArc) (K L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      c.knot.IsotopicB Knot.leftTrefoil ∧ IsTwistSpin 2 c K ∧ IsTwistSpin 2 c K.reverse ∧
        K.Equivalent L ∧ K.reverse.Equivalent L.reverse ∧
        L.HasGenericProjection ∧ L.reverse.HasGenericProjection ∧
        L.stateSum dihedralThreeCocycle =
          MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3) ^ 2) 6 ∧
        L.reverse.stateSum dihedralThreeCocycle =
          MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3)) 6 :=
  let ⟨K, L, h, e⟩ := TwistSpun.exists_stateSum_exampleArc
  ⟨_, K, L, TwistSpun.exampleArc_isotopicB, h, h, e⟩

/-! ### The oriented twist spin

The rotation angle `θ` and the parameter `t` of the arc, in this order, orient the swept sphere.
-/

section Sweep

/-- The middle `(θ, t) = (0, π/2)` of the knotted part. -/
def sweepCentre : EuclideanSpace ℝ (Fin 2) := !₂[0, π / 2]

/-- The point swept at the angle `θ = q 0` by the point of the arc with parameter `t = q 1`. -/
def sweep (m : ℤ) (c : TwistSpinArc) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  spinPoint (q 0) (ballTurn ((m : ℝ) * q 0) (c.knot 0 (q 1)))

/-- The sweep in the knotted part. -/
def turnedSweep (m : ℤ) (c : TwistSpinArc) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  spinPoint (q 0) (axisRotation ((m : ℝ) * q 0) (c.knot 0 (q 1)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- The oriented `m`-twist spin of `c`: a twist spin of which the sweep `(θ, t)`, lifted to the
surface near the middle of the knotted part, preserves the orientation. -/
def IsSweptPositively (m : ℤ) (c : TwistSpinArc) (K : SurfaceKnot M) : Prop :=
  IsTwistSpin m c K ∧ ∃ σ : EuclideanSpace ℝ (Fin 2) → M,
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ σ sweepCentre ∧ K.toFun ∘ σ =ᶠ[𝓝 sweepCentre] sweep m c ∧
      (Manifold.Orientation.euclidean 2).PreservesAt K.orientation σ sweepCentre

theorem sweep_eventuallyEq (m : ℤ) (c : TwistSpinArc) :
    sweep m c =ᶠ[𝓝 sweepCentre] turnedSweep m c := by
  have hp := pi_pos
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin 2) => q 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have h : ∀ᶠ q in 𝓝 sweepCentre, q 1 ∈ Ioo (π / 3) (2 * π / 3) :=
    (hc.tendsto _).eventually (Ioo_mem_nhds (by simp [sweepCentre]; linarith)
      (by simp [sweepCentre]; linarith))
  filter_upwards [h] with q hq
  simp [sweep, turnedSweep, ballTurn, c.mem_ball _ hq]

theorem contDiff_turnedSweep (m : ℤ) (c : TwistSpinArc) : ContDiff ℝ ∞ (turnedSweep m c) := by
  have hk : ∀ i, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => c.knot 0 (q 1) i := fun i =>
    (contDiff_euclidean.1 (c.knot.contDiff 0) i).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have hq : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => q 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
  fin_cases i <;> simp [turnedSweep, spinPoint, axisRotation] <;> fun_prop

/-- The two velocities of the sweep at the middle are independent. -/
theorem injective_fderiv_turnedSweep (m : ℤ) (c : TwistSpinArc) :
    Function.Injective (fderiv ℝ (turnedSweep m c) sweepCentre) := by
  have hp := pi_pos
  set L := fderiv ℝ (turnedSweep m c) sweepCentre
  have hL : HasFDerivAt (turnedSweep m c) L sweepCentre :=
    ((contDiff_turnedSweep m c).differentiable (by simp) _).hasFDerivAt
  have line : ∀ (e : EuclideanSpace ℝ (Fin 2)) (i : Fin 4),
      HasDerivAt (fun s : ℝ => turnedSweep m c (sweepCentre + s • e) i) (L e i) 0 := fun e i => by
    have h1 : HasDerivAt (fun s : ℝ => sweepCentre + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add sweepCentre
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hL.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp))
  have hz : 0 < c.knot 0 (π / 2) 2 := c.arc_pos _ ⟨by linarith, by linarith⟩
  have hs3 : L (EuclideanSpace.single 0 1) 3 = c.knot 0 (π / 2) 2 := by
    refine (line _ 3).unique ?_
    have hlin : HasDerivAt (fun s : ℝ => (m : ℝ) * s) (m : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (m : ℝ)
    have hrot := ((hlin.sin.mul_const (c.knot 0 (π / 2) 1)).const_add 2).add
      (hlin.cos.mul_const (c.knot 0 (π / 2) 2 - 2))
    refine (((hasDerivAt_id (0 : ℝ)).sin.mul hrot).congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    simp [turnedSweep, spinPoint, axisRotation, sweepCentre]
  have ht3 : L (EuclideanSpace.single 1 1) 3 = 0 := by
    refine (line _ 3).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_))
    simp [turnedSweep, spinPoint, axisRotation, sweepCentre]
  have ht : ∀ i : Fin 3, L (EuclideanSpace.single 1 1) i.castSucc =
      deriv (c.knot 0) (π / 2) i := fun i => by
    refine (line _ i.castSucc).unique ?_
    have hk := ((c.knot.contDiff 0).differentiable (by simp) (π / 2)).hasDerivAt
    have hsh : HasDerivAt (fun s : ℝ => π / 2 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (π / 2)
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hk.scomp_of_eq (0 : ℝ) hsh (by simp))
    refine (hc.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    fin_cases i <;> simp [turnedSweep, spinPoint, axisRotation, sweepCentre]
  have hne : deriv (c.knot 0) (π / 2) ≠ 0 := TwistSpun.deriv_knot_ne_zero c _
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have hv' : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  have hi : ∀ i, v 0 * L (EuclideanSpace.single 0 1) i +
      v 1 * L (EuclideanSpace.single 1 1) i = 0 := fun i => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i)
      ((congrArg L hv').symm.trans hv)
    simpa using this
  have h0 : v 0 = 0 := by
    have := hi 3
    rw [hs3, ht3, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hz.ne'
  have h1 : v 1 = 0 := by
    by_contra h
    refine hne (PiLp.ext fun i => ?_)
    have := hi i.castSucc
    rw [h0, zero_mul, zero_add, ht] at this
    simpa using (mul_eq_zero.1 this).resolve_left h
  rw [hv', h0, h1]
  simp

/-- A twist spin has a lift of the sweep near the middle, and it is regular there. -/
theorem exists_sweepLift {m : ℤ} {c : TwistSpinArc} {K : SurfaceKnot M}
    (h : IsTwistSpin m c K) : ∃ σ : EuclideanSpace ℝ (Fin 2) → M,
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ σ sweepCentre ∧ K.toFun ∘ σ =ᶠ[𝓝 sweepCentre] sweep m c ∧
        Function.Bijective (mfderiv (𝓡 2) (𝓡 2) σ sweepCentre) := by
  have hp := pi_gt_three
  let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q =>
    !₂[q 0, π / 2 + sin (q 1 - π / 2) / 2]
  let r' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q =>
    !₂[q 0, π / 2 + arcsin (2 * (q 1 - π / 2))]
  have hr : ∀ q, turnedSweep m c (r q) ∈ range K.toFun := fun q => by
    have hb := abs_le.1 (abs_sin_le_one (q 1 - π / 2))
    have hw : r q 1 ∈ Ioo (π / 3) (2 * π / 3) := by
      constructor <;> simp [r] <;> linarith [hb.1, hb.2]
    rw [h]
    refine ⟨(r q 0, r q 1), ⟨trivial, ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩, ?_⟩
    simp [turnedSweep, ballTurn, c.mem_ball _ hw]
  choose Φ hΦ using hr
  have hrd : ContDiff ℝ ∞ r := by
    refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
    fin_cases i <;> simp [r] <;> fun_prop
  have hΦs : ContMDiff (𝓡 2) (𝓡 2) ∞ Φ :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv K.contMDiff K.injective
      K.mfderiv_injective ((contDiff_turnedSweep m c).comp hrd).contMDiff hΦ
  have hr'd : ContDiffAt ℝ ∞ r' sweepCentre := by
    refine (contDiffAt_euclidean (𝕜 := ℝ)).2 fun i => ?_
    have hc : ∀ j, ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => q j) sweepCentre := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
    fin_cases i <;> simp [r']
    · exact hc 0
    · exact contDiffAt_const.add ((contDiffAt_arcsin (by simp [sweepCentre])
        (by simp [sweepCentre])).comp _ (contDiffAt_const.mul ((hc 1).sub contDiffAt_const)))
  have hσ : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (Φ ∘ r') sweepCentre :=
    (hΦs _).comp _ hr'd.contMDiffAt
  have he : K.toFun ∘ (Φ ∘ r') =ᶠ[𝓝 sweepCentre] turnedSweep m c := by
    have hc : Continuous fun q : EuclideanSpace ℝ (Fin 2) => 2 * (q 1 - π / 2) :=
      continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub
        continuous_const)
    have hev : ∀ᶠ q in 𝓝 sweepCentre, 2 * (q 1 - π / 2) ∈ Icc (-1 : ℝ) 1 :=
      (hc.tendsto _).eventually (Icc_mem_nhds (by simp [sweepCentre]) (by simp [sweepCentre]))
    filter_upwards [hev] with q hq
    show K.toFun (Φ (r' q)) = _
    rw [hΦ]
    congr 1
    ext i
    fin_cases i <;> simp [r, r', sin_arcsin hq.1 hq.2]
  refine ⟨Φ ∘ r', hσ, he.trans (sweep_eventuallyEq m c).symm, ?_⟩
  have hd : mfderiv (𝓡 2) (𝓡 4) (K.toFun ∘ (Φ ∘ r')) sweepCentre =
      mfderiv (𝓡 2) (𝓡 4) (turnedSweep m c) sweepCentre := he.mfderiv_eq
  rw [mfderiv_comp _ (K.contMDiff.mdifferentiable (by simp) _) (hσ.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv (f := turnedSweep m c)] at hd
  set T := mfderiv (𝓡 2) (𝓡 2) (Φ ∘ r') sweepCentre with hT
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun v hv => ?_
    refine (injective_iff_map_eq_zero _).1 (injective_fderiv_turnedSweep m c) v ?_
    refine (DFunLike.congr_fun hd v).symm.trans ?_
    show mfderiv (𝓡 2) (𝓡 4) K.toFun _ (T v) = 0
    rw [hv]
    exact map_zero _
  let T₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := T.toLinearMap
  have hi₀ : Function.Injective T₀ := hi
  have hs₀ : Function.Surjective T₀ := LinearMap.injective_iff_surjective.1 hi₀
  exact ⟨hi, hs₀⟩

/-- **The unoriented spin is the oriented one or its reverse.** -/
theorem isTwistSpin_iff_positively (m : ℤ) (c : TwistSpinArc) (K : SurfaceKnot M) :
    IsTwistSpin m c K ↔ IsSweptPositively m c K ∨ IsSweptPositively m c K.reverse := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => h.1) fun h => h.1⟩
  obtain ⟨σ, hσ, he, hb⟩ := exists_sweepLift h
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 2) K.orientation
    hb with hp | hp
  · exact Or.inl ⟨h, σ, hσ, he, hp⟩
  · exact Or.inr ⟨h, σ, hσ, he, hp⟩

/-- **Only one orientation is positively swept.** -/
theorem not_isSweptPositively_reverse (m : ℤ) (c : TwistSpinArc) (K : SurfaceKnot M)
    (h : IsSweptPositively m c K) : ¬ IsSweptPositively m c K.reverse := by
  rintro ⟨-, σ', -, he', hp'⟩
  obtain ⟨-, σ, -, he, hp⟩ := h
  refine hp.not_neg (hp'.congr_of_eventuallyEq ?_)
  filter_upwards [he, he'] with q e e'
  exact K.injective (e'.trans e.symm)

/-- **The oriented twist spin is unique up to equivalence.** -/
theorem isSweptPositively_unique [PreconnectedSpace M] (m : ℤ) (c : TwistSpinArc)
    (K K' : SurfaceKnot M) (h : IsSweptPositively m c K) (h' : IsSweptPositively m c K') :
    K.Equivalent K' := by
  have hr : range K.toFun = range K'.toFun := h.1.trans h'.1.symm
  choose g hg using fun u => (hr ▸ mem_range_self u : K.toFun u ∈ range K'.toFun)
  choose g' hg' using fun u => (hr.symm ▸ mem_range_self u : K'.toFun u ∈ range K.toFun)
  let Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M :=
    { toFun := g
      invFun := g'
      left_inv := fun u => K.injective (by rw [hg', hg])
      right_inv := fun u => K'.injective (by rw [hg, hg'])
      contMDiff_toFun := Manifold.contMDiff_of_comp_eq_of_injective_mfderiv K'.contMDiff
        K'.injective K'.mfderiv_injective K.contMDiff hg
      contMDiff_invFun := Manifold.contMDiff_of_comp_eq_of_injective_mfderiv K.contMDiff
        K.injective K.mfderiv_injective K'.contMDiff hg' }
  have hp := Manifold.Orientation.preserves_comap K'.orientation Φ
    (Φ.contMDiff.of_le (by simp)) fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  rcases Manifold.Orientation.eq_or_eq_neg K.orientation _ with ho | ho
  · refine ⟨Diffeomorph.refl _ _ _, Φ, fun x => ?_, ho ▸ hp, funext fun u => (hg u).symm⟩
    rw [Diffeomorph.coe_refl, fderiv_id]
    simp [ContinuousLinearMap.det]
  · exfalso
    obtain ⟨-, σ, hσ, he, hpσ⟩ := h
    obtain ⟨-, σ', -, he', hpσ'⟩ := h'
    have hn := (Manifold.Orientation.neg_neg _).symm.trans (congrArg Neg.neg ho.symm)
    rw [hn, Manifold.Orientation.neg_preserves_iff] at hp
    refine hpσ'.not_neg (((hp (σ sweepCentre)).comp hpσ (Φ.contMDiff.mdifferentiableAt (by simp))
      (hσ.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_)
    filter_upwards [he, he'] with q e e'
    exact K'.injective (((hg (σ q)).trans e).trans e'.symm)

open Quandle Multiplicative in
/-- **The orientation of the source's value.**  The positively swept `2`-twist spin of the left
trefoil arc is equivalent to a diagram with state sum `3 + 6t²`, and its reverse, which is not
positively swept, to one with `3 + 6t`. -/
theorem exists_isSweptPositively_value :
    ∃ K L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      TwistSpun.exampleArc.knot.IsotopicB Knot.leftTrefoil ∧
      IsSweptPositively 2 TwistSpun.exampleArc K ∧
      ¬ IsSweptPositively 2 TwistSpun.exampleArc K.reverse ∧
        K.Equivalent L ∧ K.reverse.Equivalent L.reverse ∧
        L.HasGenericProjection ∧ L.reverse.HasGenericProjection ∧
        L.stateSum dihedralThreeCocycle =
          MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3) ^ 2) 6 ∧
        L.reverse.stateSum dihedralThreeCocycle =
          MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3)) 6 := by
  obtain ⟨γ, K, L, hγ, hK, ho, htw, hKL, hKL', hL, hL'⟩ := TwistSpun.exists_isModel_spun
  have hplus := hL.stateSum_eq (pos := true) (by simp)
  have hminus := hL'.stateSum_eq (pos := false) (by simp)
  simp only [if_true, Bool.false_eq_true, if_false] at hplus hminus
  suffices hpos : IsSweptPositively 2 TwistSpun.exampleArc K from
    ⟨K, L, TwistSpun.exampleArc_isotopicB, hpos, not_isSweptPositively_reverse _ _ _ hpos, hKL,
      hKL', hL.hasGenericProjection, hL'.hasGenericProjection, hplus, hminus⟩
  let w : ℝ → ℝ := fun t => (3 - 2 * cos t) * π / 6
  let σ : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun q =>
    TwistSpun.spherePoint (q 0) (w (q 1))
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[-cos (w (q 1)), sin (w (q 1)) * cos (q 0), sin (w (q 1)) * sin (q 0)]
  have hf : ContDiff ℝ ∞ f := by
    refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
    fin_cases i <;> simp [f, w] <;> fun_prop
  have hσ : ContMDiff (𝓡 2) (𝓡 2) ∞ σ :=
    hf.contMDiff.codRestrict_sphere (n := 2) fun q => (σ q).2
  have hw : w (π / 2) = π / 2 := by simp [w]; ring
  refine ⟨htw, σ, hσ _, ?_, ?_⟩
  · have hpi := pi_pos
    have hc1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) => q 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hev : ∀ᶠ q in 𝓝 sweepCentre, q 1 ∈ Ioo (π / 3) (2 * π / 3) :=
      (hc1.tendsto _).eventually (Ioo_mem_nhds (by simp [sweepCentre]; linarith)
        (by simp [sweepCentre]; linarith))
    filter_upwards [hev] with q hq
    have ha : cos (q 1) < 1 / 2 := by
      have := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hq.2]) hq.1
      rwa [cos_pi_div_three] at this
    have hb : -(1 / 2) < cos (q 1) := by
      have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [hq.1])
        (by linarith : 2 * π / 3 ≤ π) hq.2
      rwa [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
    have hs : 0 < sin (q 1) := sin_pos_of_pos_of_lt_pi (by linarith [hq.1]) (by linarith [hq.2])
    have hwm : w (q 1) ∈ Icc (π / 3) (2 * π / 3) := by
      constructor <;> simp only [w] <;> nlinarith
    have hγw : γ (w (q 1)) = TwistSpun.exampleArc.knot 0 (q 1) := by
      rw [hγ.eq_ballArc.self_of_nhdsSet _ hwm]
      show _ = TwistSpun.exampleKnot 0 (q 1)
      rw [TwistSpun.exampleKnot_apply,
        TwistSpun.exampleCurve_eq_topArc hs (abs_lt.2 ⟨by linarith, by linarith⟩),
        TwistSpun.topArc]
      congr 1
      simp only [w, TwistSpun.windowParam]
      field_simp
      ring
    show K.toFun (σ q) = _
    rw [hK, hγ.isSpinProfile.spun_spherePoint _
      ⟨by linarith [hwm.1], by linarith [hwm.2]⟩, TwistSpun.spunPoint, hγw, sweep, Int.cast_ofNat]
  · rw [ho, Manifold.preservesAt_euclidean_sphereOrientation_iff 2
      ((hσ _).mdifferentiableAt (by simp))]
    have hd : ∀ (e : EuclideanSpace ℝ (Fin 2)) (d : EuclideanSpace ℝ (Fin 3)),
        HasDerivAt (fun s : ℝ => f (sweepCentre + s • e)) d 0 →
          fderiv ℝ f sweepCentre e = d := fun e d he => by
      have h1 : HasDerivAt (fun s : ℝ => sweepCentre + s • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add sweepCentre
      exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
        (by simp)).unique he
    have e0 : fderiv ℝ f sweepCentre (EuclideanSpace.single 0 1) = !₂[0, 0, 1] := by
      refine hd _ _ ?_
      refine ((TwistSpun.hasDerivAt_vec3 (hasDerivAt_const (0 : ℝ) (-cos (w (π / 2))))
        ((hasDerivAt_cos (0 : ℝ)).const_mul (sin (w (π / 2))))
        ((hasDerivAt_sin (0 : ℝ)).const_mul (sin (w (π / 2))))).congr_deriv
          (by ext i; fin_cases i <;> simp [hw])).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun s => ?_)
      simp [f, sweepCentre]
    have e1 : fderiv ℝ f sweepCentre (EuclideanSpace.single 1 1) = !₂[π / 3, 0, 0] := by
      have hsh : HasDerivAt (fun s : ℝ => π / 2 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (π / 2)
      have hw' : HasDerivAt (fun s : ℝ => w (π / 2 + s)) (π / 3) 0 := by
        refine ((((hsh.cos.const_mul 2).const_sub 3).mul_const π).div_const 6).congr_deriv ?_
        simp
        ring
      refine hd _ _ ?_
      refine ((TwistSpun.hasDerivAt_vec3 hw'.cos.neg (hw'.sin.mul_const (cos 0))
        (hw'.sin.mul_const (sin 0))).congr_deriv
          (by ext i; fin_cases i <;> simp [hw])).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => ?_)
      simp [f, sweepCentre]
    show 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (Fin.cons (f sweepCentre) fun j => fderiv ℝ f sweepCentre (EuclideanSpace.single j 1))
    have hv : (fun j => fderiv ℝ f sweepCentre (EuclideanSpace.single j 1)) =
        ![!₂[0, 0, 1], !₂[π / 3, 0, 0]] := funext fun j => by
      fin_cases j
      · exact e0
      · exact e1
    have h0 : f sweepCentre = !₂[0, 1, 0] := by
      ext i
      fin_cases i <;> simp [f, sweepCentre, hw]
    rw [hv, h0, Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply]
    positivity

open Quandle Multiplicative in
/-- **The oriented value, for every choice.**  Every positively swept `2`-twist spin of the left
trefoil arc is equivalent to a diagram with state sum `3 + 6t²`. -/
theorem isSweptPositively_value
    (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hK : IsSweptPositively 2 TwistSpun.exampleArc K) :
    ∃ L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      K.Equivalent L ∧ L.HasGenericProjection ∧ L.stateSum dihedralThreeCocycle =
        MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3) ^ 2) 6 := by
  obtain ⟨K₀, L, -, h₀, -, hKL, -, hg, -, hv, -⟩ := exists_isSweptPositively_value
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one).isPreconnected
  obtain ⟨h, g, hh, hg₁, hhg⟩ := isSweptPositively_unique _ _ _ _ hK h₀
  obtain ⟨h', g', hh', hg₂, hhg'⟩ := hKL
  refine ⟨L, ⟨h.trans h', g.trans g', fun x => ?_,
    hg₂.comp hg₁ (g'.contMDiff.mdifferentiable (by simp)) (g.contMDiff.mdifferentiable (by simp)),
    funext fun a => ?_⟩, hg, hv⟩
  · rw [Diffeomorph.coe_trans,
      fderiv_comp x ((contMDiff_iff_contDiff.1 h'.contMDiff).differentiable (by simp) _)
        ((contMDiff_iff_contDiff.1 h.contMDiff).differentiable (by simp) _),
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hh' _) (hh x)
  · show h' (h (K.toFun a)) = _
    rw [show h (K.toFun a) = K₀.toFun (g a) from congrFun hhg a]
    exact congrFun hhg' (g a)

end Sweep

end TwistSpinSanity

end SurfaceKnot

end
