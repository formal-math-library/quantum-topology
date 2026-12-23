/-
Tests for closures of sutured manifolds.
-/
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.Lemmas.GaugeAnalysis.Closure.Exists
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Exists
import Canon.Lemmas.Knot.EssentialDiscLongitude
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Sutured.GluingConnected
import Canon.Lemmas.Sutured.GluingDual
import Canon.Lemmas.Sutured.Reversal
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Sutured.Basic.Sanity
import Canon.Sutured.Closure
import Canon.Sutured.Models.BallClosureCurves
import Canon.Sutured.Models.ConcentricSutures
import Canon.Sutured.Models.PlanarClosure
import Canon.Lemmas.GaugeAnalysis.KnotClosure.ClosureData
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Sphere
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Sutured.ClosureCurve
import Canon.Sutured.Models.SolidTorusClosure

/-!
# Tests for closures

The ball with one suture has a closure on `S¹ × S²`, of genus zero and without a non-separating
curve, and one on `S¹ × T²`, of genus one and with one.  A planar surface closes the solid torus
with two concentric sutures; there `R̄` is a torus, but no curve will do: every curve of the planar
surface separates at the bottom, though one does not separate at the top.  Every balanced sutured
manifold has closures that meet both conditions of the source.  In every closure the interior of `M`
misses `R̄`, the two copies of `∂T` lie on `R̄`, and the manifold is connected when `M` is, so a
disconnected manifold carries no closure of the ball.

The closures for positive `g` are those that meet the two conditions.  For `g = 1` the exterior of a
knot has one by an annulus, of genus one, while a closure of genus one without the curve is none.
The surface `R̄` is closed, connected and non-separating; it is a torus over a point of the circle
in `S¹ × T²`, and a torus in the closure of a knot exterior by an annulus.  It has the topology of
the closed surface at the top and of that at the bottom, so these are identified by a homeomorphism.

The function to the circle is no further choice: whenever the two pieces are glued to a closed
manifold such that the surface is smooth, there is one, and two of them are homotopic.
-/

namespace Sutured.Test

open scoped Manifold ContDiff
open Set Topology Manifold Metric

noncomputable section

attribute [local instance] finrank_real_complex_fact'

/-- An orientation of `S¹ × S²` compatible with the ball. -/
theorem exists_sphereOrientation_ball :
    ∃ o : Manifold.Orientation (𝓡∂ 3) (CircleTimes (OverHalfSpace 2 UnitSphere2)),
      ∀ x ∈ ballSutured.cornersᶜ,
        (ClosedBall.orientation 3).PreservesAt o (ballInclusion spherePlane) x := by
  obtain ⟨o, -, h⟩ := exists_orientation_ballInclusion circleSphereOrientation
    contMDiff_spherePlane injective_mfderiv_spherePlane
  exact ⟨o, h⟩

/-- An orientation of `S¹ × T²` compatible with the ball. -/
theorem exists_torusOrientation_ball :
    ∃ o : Manifold.Orientation (𝓡∂ 3) (CircleTimes TorusOverHalfSpace),
      ∀ x ∈ ballSutured.cornersᶜ,
        (ClosedBall.orientation 3).PreservesAt o (ballInclusion torusPlane) x := by
  obtain ⟨o, -, h⟩ := exists_orientation_ballInclusion
    (EuclideanProdOverHalfSpace.orientation circleSphereCoord circleSphereCoord_inr_zero
      (Surface.circleOrientation.prod TorusOverHalfSpace.orientation))
    contMDiff_torusPlane injective_mfderiv_torusPlane
  exact ⟨o, h⟩

/-- Example: the closure of the ball on `S¹ × S²`. -/
def sphereClosure : ballSutured.Closure exists_sphereOrientation_ball.choose :=
  ballClosure isOpenEmbedding_spherePlane contMDiff_spherePlane isOfType_sphereOverHalfSpace
    isPlanarAt_sphereOverHalfSpace _ exists_sphereOrientation_ball.choose_spec

/-- Example: the closure of the ball on `S¹ × T²`. -/
def torusClosure : ballSutured.Closure exists_torusOrientation_ball.choose :=
  ballClosure isOpenEmbedding_torusPlane contMDiff_torusPlane Surface.isOfType_torusOverHalfSpace
    isPlanarAt_torusOverHalfSpace _ exists_torusOrientation_ball.choose_spec

theorem eulerCharacteristic_level {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) :
    AlgebraicTopology.eulerCharacteristic
      {y : CircleTimes S | (circleTimesCoord y).1 = Circle.exp Real.pi} = 2 - 2 * g := by
  rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
    (levelHomeomorph S), hS.eulerCharacteristic_eq_of_punctured]
  simp

/-- `R̄` is a sphere in the first closure. -/
theorem genus_sphereClosure : sphereClosure.genus = 0 := by
  unfold SuturedManifold.Closure.genus sphereClosure
  rw [surface_ballClosure, eulerCharacteristic_level isOfType_sphereOverHalfSpace]
  simp

/-- `R̄` is a torus in the second closure. -/
theorem genus_torusClosure : torusClosure.genus = 1 := by
  unfold SuturedManifold.Closure.genus torusClosure
  rw [surface_ballClosure, eulerCharacteristic_level Surface.isOfType_torusOverHalfSpace]
  norm_num

/-- The meridian gives the second condition in the closure on `S¹ × T²`. -/
theorem hasNonseparatingCurve_torusClosure : torusClosure.HasNonseparatingCurve := by
  have hcon : ∀ σ : ℝ, σ ^ 2 = 1 → IsConnected ({y : CircleTimes TorusOverHalfSpace |
      (circleTimesCoord y).1 = Circle.exp Real.pi} \
        sideInclusion torusPlane '' {p | (p.1 : ℝ) = σ ∧ p.2 ∈ range torusMeridian}) := by
    intro σ hσ
    rw [surface_diff_eq hσ]
    exact isConnected_compl_torusMeridian.image _
      (contMDiff_circleTimesMk.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn
  refine ⟨torusMeridian, ?_, ?_, ?_, ?_⟩
  · refine (torusMeridian.continuous.isClosedEmbedding fun z z' h => ?_).isEmbedding
    exact congrArg Prod.snd (TorusOverHalfSpace.ofProd.injective (congrArg Subtype.val h))
  · rw [torusClosure.boundary_eq, disjoint_left]
    rintro _ ⟨z, rfl⟩ hmem
    obtain ⟨i, w, hw⟩ := mem_iUnion.1 hmem
    exact meridian_notMem_range z ⟨w, congrArg Subtype.val hw⟩
  all_goals
    rw [show torusClosure.surface = _ from surface_ballClosure isOpenEmbedding_torusPlane
      contMDiff_torusPlane Surface.isOfType_torusOverHalfSpace isPlanarAt_torusOverHalfSpace _
      exists_torusOrientation_ball.choose_spec]
  exacts [hcon 1 (one_pow 2), hcon (-1) (by norm_num)]

/-- Every curve in the disc separates the sphere, so the first closure fails the condition. -/
theorem not_hasNonseparatingCurve_sphereClosure : ¬ sphereClosure.HasNonseparatingCurve := by
  rintro ⟨c, hc, -, h, -⟩
  rw [show sphereClosure.surface = _ from surface_ballClosure isOpenEmbedding_spherePlane
    contMDiff_spherePlane isOfType_sphereOverHalfSpace isPlanarAt_sphereOverHalfSpace _
    exists_sphereOrientation_ball.choose_spec] at h
  let c' : C(Circle, DiscComplement spherePlane) := ⟨fun z => c z, c.continuous⟩
  have hc' : IsEmbedding c' := hc
  change IsConnected ({y | (circleTimesCoord y).1 = Circle.exp Real.pi} \
    sideInclusion spherePlane '' {p | (p.1 : ℝ) = 1 ∧ p.2 ∈ range c'}) at h
  rw [surface_diff_eq (one_pow 2)] at h
  refine not_isConnected_sphere_diff c' hc' ?_
  have h2 := h.image (fun y => (circleTimesCoord y).2)
    (continuous_snd.comp contMDiff_circleTimesCoord.continuous).continuousOn
  rwa [← image_comp, show (fun y => (circleTimesCoord y).2) ∘
    (fun s => circleTimesMk (Circle.exp Real.pi, s)) = id from funext fun s => by simp,
    image_id] at h2

/-- The ball has a closure of genus one in which it sits as the product of the disc and an arc,
and the dual map is minus the projection to the circle. -/
theorem exists_closure_standard :
    ∃ o, ∃ C : ballSutured.Closure (o : Manifold.Orientation (𝓡∂ 3)
        (CircleTimes TorusOverHalfSpace)),
      ⇑C.inclM = ballInclusion torusPlane ∧ C.dual = ballDual :=
  ⟨_, torusClosure, rfl, rfl⟩

/-- Some closure has the pullback of its dual map increasing outwards at a point of `R₊`. -/
theorem exists_closure_winding :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Z) (_ : IsManifold (𝓡∂ 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (_ : BoundarylessManifold (𝓡∂ 3) Z)
      (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
      (γ : SuturedManifold o) (C : γ.Closure oZ) (x : X) (ν : TangentSpace (𝓡∂ 3) x),
      x ∈ γ.rPlus \ γ.annuli ∧ Manifold.IsOutwardPointing (𝓡∂ 3) x ν ∧
        0 < Manifold.angularForm (𝓡∂ 3) (C.dual ∘ C.inclM) x (fun _ => ν) := by
  set x : ClosedBall 3 := ClosedBall.mk !₂[0, 0, 1]
    (norm_eq_one_of_sum_sq (by simp)).le with hx
  have hval : x.val = !₂[0, 0, 1] := rfl
  have hcap : x ∈ cap 1 := by
    refine ⟨hval ▸ norm_eq_one_of_sum_sq (by simp), ?_⟩
    simp [hval]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  have hann : x ∉ ballSutured.annuli := by
    rw [annuli_ballSutured]
    intro h
    have h2 := h.2
    simp [hval] at h2
    have : (Real.sqrt 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).2 (by norm_num))
    linarith
  have hc : x ∈ drumSmoothSet := fun h => by
    have := (mem_edgeCircles_iff x).1 h
    simp [drumDisc, drumRadiusSq, hval] at this
    norm_num at this
  have hν := ClosedBall.isOutwardPointing_outward (p := x) hcap.1
  refine ⟨ClosedBall 3, CircleTimes TorusOverHalfSpace, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, _, ballSutured, torusClosure, x,
    ClosedBall.outward x, ⟨hcap, hann⟩, hν, ?_⟩
  show 0 < Manifold.angularForm (𝓡∂ 3) (ballDual ∘ ballInclusion torusPlane) x _
  rw [show ballDual ∘ ballInclusion torusPlane = fun y : ClosedBall 3 =>
      -Complex.exp ((Real.pi * drumHeight y.val : ℝ) * Complex.I) from
      funext fun y => ballDual_drumInclusion _,
    angularForm_neg_exp (h := fun y : ClosedBall 3 => drumHeight y.val)
      ((((contDiffAt_drumHeight (drumDisc_pos hc) (drumDen_pos x.norm_val_le)).contMDiffAt.comp x
        (ClosedBall.contMDiff_val x))).mdifferentiableAt (by simp))]
  exact half_pos (mvfderiv_drumHeight_pos hcap hc _ hν)

/-- In some closure the function that gives `R̄` turns anticlockwise where one leaves `M` through
`R₊`: the surface has the orientation of `R₊`. -/
theorem exists_closure_dualForm_pos :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Z) (_ : IsManifold (𝓡∂ 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (_ : BoundarylessManifold (𝓡∂ 3) Z)
      (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
      (γ : SuturedManifold o) (C : γ.Closure oZ) (x : X) (ν : TangentSpace (𝓡∂ 3) x),
      x ∈ γ.rPlus \ γ.annuli ∧ Manifold.IsOutwardPointing (𝓡∂ 3) x ν ∧
        0 < C.fibreSurface.dualForm (C.inclM x) fun _ => mfderiv (𝓡∂ 3) (𝓡∂ 3) C.inclM x ν := by
  obtain ⟨X, Z, _, _, _, _, _, _, _, _, _, _, _, o, oZ, γ, C, x, ν, hx, hν, -⟩ :=
    exists_closure_winding
  exact ⟨X, Z, _, _, _, ‹_›, ‹_›, _, _, _, ‹_›, ‹_›, ‹_›, o, oZ, γ, C, x, ν, hx, hν,
    C.dual_outward x hx ν hν⟩

/-- A torus as `R̄` has genus one. -/
theorem exists_closure_torus_genus :
    ∃ o, ∃ C : ballSutured.Closure (o : Manifold.Orientation (𝓡∂ 3)
        (CircleTimes TorusOverHalfSpace)),
      AlgebraicTopology.eulerCharacteristic C.surface = 0 ∧ C.genus = 1 := by
  refine ⟨_, torusClosure, ?_, genus_torusClosure⟩
  unfold torusClosure
  rw [surface_ballClosure, eulerCharacteristic_level Surface.isOfType_torusOverHalfSpace]
  norm_num

/-- A sphere as `R̄` has genus zero. -/
theorem exists_closure_sphere_genus :
    ∃ o, ∃ C : ballSutured.Closure (o : Manifold.Orientation (𝓡∂ 3)
        (CircleTimes (OverHalfSpace 2 UnitSphere2))),
      AlgebraicTopology.eulerCharacteristic C.surface = 2 ∧ C.genus = 0 := by
  refine ⟨_, sphereClosure, ?_, genus_sphereClosure⟩
  unfold sphereClosure
  rw [surface_ballClosure, eulerCharacteristic_level isOfType_sphereOverHalfSpace]
  simp

/-- Some closure has a sphere as `R̄`, and its genus is zero. -/
theorem exists_closure_genus_zero :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Z) (_ : IsManifold (𝓡∂ 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (_ : BoundarylessManifold (𝓡∂ 3) Z)
      (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
      (γ : SuturedManifold o) (C : γ.Closure oZ),
      AlgebraicTopology.eulerCharacteristic C.surface = 2 ∧ C.genus = 0 := by
  obtain ⟨oY, C, h⟩ := exists_closure_sphere_genus
  exact ⟨ClosedBall 3, CircleTimes (OverHalfSpace 2 UnitSphere2), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, oY, ballSutured, C, h⟩

/-- A planar surface closes a manifold with two sutures and `χ(R₊) = 0` up with genus one. -/
theorem genus_eq_one_of_planar {X Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    {γ : SuturedManifold o} {oZ : Manifold.Orientation (𝓡 3) Z} (C : γ.Closure oZ)
    {d : GaugeAnalysis.Closure.Discs 0 γ.numAnnuli} (φ : C.T ≃ₜ d.body) (hn : γ.numAnnuli = 2)
    (hχ : AlgebraicTopology.eulerCharacteristic γ.rPlus = 0) : C.genusT = 0 ∧ C.genus = 1 := by
  have hT : C.genusT = 0 := by
    have h₁ := C.isOfType.eulerCharacteristic_eq_of_compact.2
    rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph φ,
      d.isOfType_body.eulerCharacteristic_eq_of_compact.2] at h₁
    omega
  rw [C.genus_eq, hT, hχ, hn]
  exact ⟨rfl, rfl⟩

/-- The part `R₊` of the solid torus with two concentric sutures is an annulus. -/
theorem eulerCharacteristic_rPlus_concentric :
    AlgebraicTopology.eulerCharacteristic SolidTorusExample.concentric.rPlus = 0 := by
  obtain ⟨a, b, hab, ⟨e⟩⟩ := SolidTorusExample.exists_homeomorph_rPlus
  have : ContractibleSpace (Icc a b) := (convex_Icc a b).contractibleSpace ⟨a, left_mem_Icc.2 hab⟩
  rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e]
  exact (Manifold.eulerCharacteristic_circle_prod_eq_zero
    AlgebraicTopology.isHomologyFinite_of_contractibleSpace).2

/-- A closure of the solid torus with two concentric sutures by a planar surface has genus one: `R̄`
is made of two annuli. -/
theorem genus_concentric {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    {oZ : Manifold.Orientation (𝓡 3) Z} (C : SolidTorusExample.concentric.Closure oZ)
    {d : GaugeAnalysis.Closure.Discs 0 2} (φ : C.T ≃ₜ d.body) : C.genusT = 0 ∧ C.genus = 1 :=
  genus_eq_one_of_planar C φ rfl eulerCharacteristic_rPlus_concentric

/-- **The genus is that of `R̄`, not of the auxiliary surface**: a planar surface closes the solid
torus with two concentric sutures, and `R̄` is a torus. -/
theorem exists_closure_planar_genus_one :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (o : Manifold.Orientation (𝓡∂ 3) X)
      (oZ : Manifold.Orientation (𝓡 3) Z) (γ : SuturedManifold o) (C : γ.Closure oZ),
      C.genusT = 0 ∧ C.genus = 1 := by
  obtain ⟨Z, _, _, _, _, _, oZ, C, d, φ, -⟩ :=
    PlanarClosure.exists_closure SolidTorusExample.isBalanced_concentric
  exact ⟨_, Z, _, _, inferInstance, inferInstance, inferInstance, _, _, ‹_›, ‹_›, ‹_›, _, oZ, _, C,
    genus_concentric C φ⟩

/-- **The genus from the pieces**: `R₊` and the auxiliary surface, glued along `n` circles, make a
surface of genus `g(T) - (χ(R₊) - n) / 2`. -/
theorem genus_eq_genusT_sub {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    {γ : SuturedManifold o} {oY : Manifold.Orientation (𝓡 3) Y} (C : γ.Closure oY) :
    C.genus =
      C.genusT - (AlgebraicTopology.eulerCharacteristic γ.rPlus - γ.numAnnuli) / 2 :=
  C.genus_eq

/-- A closure with a suture can fail the condition on curves: the one on `S¹ × S²` does. -/
theorem exists_closure_without_nonseparatingCurve :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Z) (_ : IsManifold (𝓡∂ 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (_ : BoundarylessManifold (𝓡∂ 3) Z)
      (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
      (γ : SuturedManifold o) (C : γ.Closure oZ),
      0 < γ.numAnnuli ∧ ¬ C.HasNonseparatingCurve :=
  ⟨ClosedBall 3, CircleTimes (OverHalfSpace 2 UnitSphere2), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, _, ballSutured, sphereClosure, Nat.one_pos,
    not_hasNonseparatingCurve_sphereClosure⟩

/-- The south pole is the one point of the sphere outside the plane. -/
theorem compl_southPlane_zero : {southPlane 0}ᶜ = range spherePlane := by
  ext p
  obtain ⟨q, rfl⟩ : ∃ q, OverHalfSpace.diffeomorph 2 UnitSphere2 ∞ q = p :=
    ⟨_, (OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).apply_symm_apply p⟩
  have hS : southPlane 0 = OverHalfSpace.diffeomorph 2 UnitSphere2 ∞
      ⟨!₂[0, 0, -1], mem_sphere_zero_iff_norm.2 (norm_eq_one_of_sum_sq (by simp))⟩ := by
    refine congrArg _ (Subtype.ext ?_)
    ext i; fin_cases i <;> simp [spherePlaneVec]
  rw [mem_compl_iff, mem_singleton_iff, hS]
  have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 :=
    sum_sq_of_norm_eq_one (norm_eq_of_mem_sphere q)
  constructor
  · intro h
    have : -1 < q.1 2 := by
      by_contra hlt
      refine h (congrArg _ (Subtype.ext ?_))
      have h2 : q.1 2 = -1 := by nlinarith
      ext i
      fin_cases i <;> simp <;> nlinarith
    obtain ⟨w, hw⟩ : q ∈ range spherePlaneS := by rw [range_spherePlaneS]; exact this
    exact ⟨w, congrArg _ hw⟩
  · rintro ⟨w, hw⟩ h
    have hw' : q ∈ range spherePlaneS :=
      ⟨w, (OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).injective hw⟩
    rw [range_spherePlaneS, (OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).injective h] at hw'
    simp at hw'

/-- A point is no curve: a closure may fail the condition although the complement of the two
copies of an interior point of the auxiliary surface is connected in `R̄`. -/
theorem exists_closure_point_not_curve :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Z) (_ : IsManifold (𝓡∂ 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (_ : BoundarylessManifold (𝓡∂ 3) Z)
      (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
      (γ : SuturedManifold o) (C : γ.Closure oZ) (y : C.T),
      ¬ C.HasNonseparatingCurve ∧ y ∉ TopManifold.boundary 2 C.T ∧
        IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = 1 ∧ p.2 ∈ ({y} : Set C.T)}) ∧
        IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = -1 ∧ p.2 ∈ ({y} : Set C.T)}) := by
  have hpole : southPlane 0 ∈ ((⋃ _ : Fin 1, spherePlane '' Metric.ball (0 : ℂ) 1) ∪
      (∅ : Set (OverHalfSpace 2 UnitSphere2)))ᶜ :=
    southPlane_image_closedBall ▸ mem_image_of_mem _ (by simp)
  have hout : southPlane 0 ∉ range spherePlane := by
    rw [← compl_southPlane_zero]
    simp
  let y : DiscComplement spherePlane := ⟨southPlane 0, hpole⟩
  have hcon : ∀ σ : ℝ, σ ^ 2 = 1 →
      IsConnected ({x : CircleTimes (OverHalfSpace 2 UnitSphere2) |
        (circleTimesCoord x).1 = Circle.exp Real.pi} \
          sideInclusion spherePlane '' {p | (p.1 : ℝ) = σ ∧ p.2 ∈ ({y} : Set _)}) := fun σ hσ => by
    rw [surface_diff_eq hσ, image_singleton, compl_southPlane_zero]
    exact (isConnected_range contMDiff_spherePlane.continuous).image _
      (contMDiff_circleTimesMk.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, _, _, sphereClosure, y, not_hasNonseparatingCurve_sphereClosure, ?_, ?_, ?_⟩
  · rw [sphereClosure.boundary_eq]
    intro h
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
    exact hout ⟨z, congrArg Subtype.val hz⟩
  all_goals
    rw [show sphereClosure.surface = _ from surface_ballClosure isOpenEmbedding_spherePlane
      contMDiff_spherePlane isOfType_sphereOverHalfSpace isPlanarAt_sphereOverHalfSpace _
      exists_sphereOrientation_ball.choose_spec]
  exacts [hcon 1 (one_pow 2), hcon (-1) (by norm_num)]

/-- Both copies of the curve count.  In the solid torus with two concentric sutures `R₊` is
connected, while each suture has its own piece of `R₋`; a closure then fails the condition, although
its auxiliary surface has a curve whose copy at the top does not separate. -/
theorem exists_closure_separating_bottom :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (o : Manifold.Orientation (𝓡∂ 3) X)
      (oZ : Manifold.Orientation (𝓡 3) Z) (γ : SuturedManifold o) (C : γ.Closure oZ)
      (c : C(Circle, C.T)), IsEmbedding c ∧ Disjoint (range c) (TopManifold.boundary 2 C.T) ∧
        IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = 1 ∧ p.2 ∈ range c}) ∧
        ¬ C.HasNonseparatingCurve := by
  obtain ⟨Z, _, _, _, _, _, oZ, C, d, φ, hφ⟩ :=
    PlanarClosure.exists_closure SolidTorusExample.isBalanced_concentric
  obtain ⟨c, hc, hb, h⟩ := PlanarClosure.exists_isConnected_face C.isFace_plus hφ
    SolidTorusExample.isConnected_rPlus_concentric le_rfl
  exact ⟨_, Z, _, _, inferInstance, inferInstance, inferInstance, _, _, ‹_›, ‹_›, ‹_›, _, oZ, _, C,
    c, hc, hb, h, fun ⟨_, hc', hb', _, h'⟩ => PlanarClosure.not_isConnected_face C.isFace_minus hφ
      SolidTorusExample.isClosed_piece SolidTorusExample.pairwise_disjoint_piece
      SolidTorusExample.rMinus_concentric SolidTorusExample.collar_mem_piece (0 : Fin 2) hc' hb' h'⟩

/-- The same upside down: the copy at the bottom may be non-separating alone. -/
theorem exists_closure_separating_top :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (o : Manifold.Orientation (𝓡∂ 3) X)
      (oZ : Manifold.Orientation (𝓡 3) Z) (γ : SuturedManifold o) (C : γ.Closure oZ)
      (c : C(Circle, C.T)), IsEmbedding c ∧ Disjoint (range c) (TopManifold.boundary 2 C.T) ∧
        IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = -1 ∧ p.2 ∈ range c}) ∧
        ¬ C.HasNonseparatingCurve := by
  have hγ := SolidTorusExample.isBalanced_concentric
  have hγ' : SolidTorusExample.concentric.reversed.IsBalanced :=
    ⟨hγ.1, hγ.2.1.symm,
      SolidTorusExample.concentric.isReversal_reversed.annuli_eq.symm ▸ hγ.2.2⟩
  obtain ⟨Z, _, _, _, _, _, oZ, C, d, φ, hφ⟩ := PlanarClosure.exists_closure hγ'
  obtain ⟨c, hc, hb, h⟩ := PlanarClosure.exists_isConnected_face C.isFace_minus hφ
    SolidTorusExample.isConnected_rPlus_concentric le_rfl
  exact ⟨_, Z, _, _, inferInstance, inferInstance, inferInstance, _, _, ‹_›, ‹_›, ‹_›, _, oZ, _, C,
    c, hc, hb, h, fun ⟨_, hc', hb', h', _⟩ => PlanarClosure.not_isConnected_face C.isFace_plus hφ
      SolidTorusExample.isClosed_piece SolidTorusExample.pairwise_disjoint_piece
      SolidTorusExample.rMinus_concentric SolidTorusExample.collar_mem_piece (0 : Fin 2) hc' hb' h'⟩

/-- **The closures of the source exist**: every balanced sutured manifold has a closure whose
surface has genus at least two and whose auxiliary surface has a non-separating curve. -/
theorem exists_closure_two_le_genus {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) (hγ : γ.IsBalanced) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z)
      (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z) (_ : CompactSpace Z)
      (oZ : Manifold.Orientation (𝓡 3) Z) (C : γ.Closure oZ),
        2 ≤ C.genus ∧ C.HasNonseparatingCurve := by
  obtain ⟨Z, _, _, _, _, _, oZ, C, -, h, h', -⟩ :=
    GaugeAnalysis.Closure.exists_closure_genus_curve γ hγ
  exact ⟨Z, _, _, ‹_›, ‹_›, ‹_›, oZ, C, h, h'⟩

/-- Closures with the same gluing maps have the same curves. -/
theorem hasNonseparatingCurve_of_inclT_eq {X Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {o : Manifold.Orientation (𝓡∂ 3) X} {oZ : Manifold.Orientation (𝓡 3) Z} {γ : SuturedManifold o}
    {C : γ.Closure oZ} {C' : γ.Closure oZ 1} (hM : C'.inclM = C.inclM) (e : C'.T ≃ₜ C.T)
    (he : ∀ p, C'.inclT p = C.inclT (p.1, e p.2)) : C.HasNonseparatingCurve := by
  obtain ⟨c, hc, hb, h, h'⟩ := C'.exists_nonseparating one_pos
  have him : ∀ s : Set (Icc (-1 : ℝ) 1 × C.T),
      C'.inclT '' ((fun p => (p.1, e p.2)) ⁻¹' s) = C.inclT '' s := fun s => by
    rw [show ⇑C'.inclT = C.inclT ∘ fun p => (p.1, e p.2) from funext he, image_comp,
      image_preimage_eq _ fun p => ⟨(p.1, e.symm p.2), by simp⟩]
  have hp : ∀ t : ℝ, (fun p : Icc (-1 : ℝ) 1 × C'.T => (p.1, e p.2)) ⁻¹' {p | (p.1 : ℝ) = t ∧
      p.2 ∈ range fun z => e (c z)} = {p | (p.1 : ℝ) = t ∧ p.2 ∈ range c} := fun t => by
    ext p
    simp
  refine ⟨⟨fun z => e (c z), e.continuous.comp c.continuous⟩, e.isEmbedding.comp hc,
    disjoint_left.2 ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨Φ, h1, h2⟩
    exact disjoint_left.1 hb (mem_range_self z)
      ⟨e.toOpenPartialHomeomorph.trans Φ, ⟨mem_univ _, h1⟩, h2⟩
  all_goals
    rw [SuturedManifold.Closure.surface, ← him, ← him, ← hM]
  exacts [hp 1 ▸ h, hp (-1) ▸ h']

/-- Both copies of the curve count for positive `g` too: the solid torus with two concentric sutures
has a closure of genus one that is none for `g = 1`, although its auxiliary surface has a curve
whose copy at the top does not separate. -/
theorem exists_closure_not_of_pos :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (o : Manifold.Orientation (𝓡∂ 3) X)
      (oZ : Manifold.Orientation (𝓡 3) Z) (γ : SuturedManifold o) (C : γ.Closure oZ)
      (c : C(Circle, C.T)), γ.IsBalanced ∧ C.genus = 1 ∧
        IsEmbedding c ∧ Disjoint (range c) (TopManifold.boundary 2 C.T) ∧
        IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = 1 ∧ p.2 ∈ range c}) ∧
        ∀ C' : γ.Closure oZ 1, C'.inclM = C.inclM →
          ∀ e : C'.T ≃ₜ C.T, ∃ p, C'.inclT p ≠ C.inclT (p.1, e p.2) := by
  obtain ⟨Z, _, _, _, _, _, oZ, C, d, φ, hφ⟩ :=
    PlanarClosure.exists_closure SolidTorusExample.isBalanced_concentric
  obtain ⟨c, hc, hb, h⟩ := PlanarClosure.exists_isConnected_face C.isFace_plus hφ
    SolidTorusExample.isConnected_rPlus_concentric le_rfl
  refine ⟨_, Z, _, _, inferInstance, inferInstance, inferInstance, _, _, ‹_›, ‹_›, ‹_›, _, oZ, _, C,
    c, SolidTorusExample.isBalanced_concentric, (genus_concentric C φ).2, hc, hb, h,
    fun C' hM e => ?_⟩
  by_contra! he
  obtain ⟨_, hc', hb', -, h'⟩ := hasNonseparatingCurve_of_inclT_eq hM e he
  exact PlanarClosure.not_isConnected_face C.isFace_minus hφ
    SolidTorusExample.isClosed_piece SolidTorusExample.pairwise_disjoint_piece
    SolidTorusExample.rMinus_concentric SolidTorusExample.collar_mem_piece (0 : Fin 2) hc' hb' h'

/-- The same upside down: for positive `g` a curve whose copy at the bottom does not separate is not
enough. -/
theorem exists_closure_not_of_pos_top :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (o : Manifold.Orientation (𝓡∂ 3) X)
      (oZ : Manifold.Orientation (𝓡 3) Z) (γ : SuturedManifold o) (C : γ.Closure oZ)
      (c : C(Circle, C.T)), γ.IsBalanced ∧ C.genus = 1 ∧
        IsEmbedding c ∧ Disjoint (range c) (TopManifold.boundary 2 C.T) ∧
        IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = -1 ∧ p.2 ∈ range c}) ∧
        ∀ C' : γ.Closure oZ 1, C'.inclM = C.inclM →
          ∀ e : C'.T ≃ₜ C.T, ∃ p, C'.inclT p ≠ C.inclT (p.1, e p.2) := by
  have hγ := SolidTorusExample.isBalanced_concentric
  have hγ' : SolidTorusExample.concentric.reversed.IsBalanced :=
    ⟨hγ.1, hγ.2.1.symm,
      SolidTorusExample.concentric.isReversal_reversed.annuli_eq.symm ▸ hγ.2.2⟩
  obtain ⟨Z, _, _, _, _, _, oZ, C, d, φ, hφ⟩ := PlanarClosure.exists_closure hγ'
  obtain ⟨c, hc, hb, h⟩ := PlanarClosure.exists_isConnected_face C.isFace_minus hφ
    SolidTorusExample.isConnected_rPlus_concentric le_rfl
  refine ⟨_, Z, _, _, inferInstance, inferInstance, inferInstance, _, _, ‹_›, ‹_›, ‹_›, _, oZ, _, C,
    c, hγ', (genus_eq_one_of_planar C φ rfl
      (hγ.2.1.symm.trans eulerCharacteristic_rPlus_concentric)).2, hc, hb, h, fun C' hM e => ?_⟩
  by_contra! he
  obtain ⟨_, hc', hb', h', -⟩ := hasNonseparatingCurve_of_inclT_eq hM e he
  exact PlanarClosure.not_isConnected_face C.isFace_plus hφ
    SolidTorusExample.isClosed_piece SolidTorusExample.pairwise_disjoint_piece
    SolidTorusExample.rMinus_concentric SolidTorusExample.collar_mem_piece (0 : Fin 2) hc' hb' h'

/-- Some closure has a suture. -/
theorem exists_closure_suture :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Z) (_ : IsManifold (𝓡∂ 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (_ : BoundarylessManifold (𝓡∂ 3) Z)
      (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
      (γ : SuturedManifold o), Nonempty (γ.Closure oZ) ∧ Nonempty (Fin γ.numAnnuli) :=
  ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, _, _, ⟨sphereClosure⟩, ⟨⟨0, Nat.one_pos⟩⟩⟩

/-- That the curve lies off the boundary of `T` is no restriction: a simple closed curve anywhere on
`T` with non-separating copies can be pushed into the interior. -/
theorem hasNonseparatingCurve_iff_exists {X Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    [T2Space Z] {o : Manifold.Orientation (𝓡∂ 3) X} {oZ : Manifold.Orientation (𝓡 3) Z}
    {γ : SuturedManifold o} (C : γ.Closure oZ) :
    C.HasNonseparatingCurve ↔ ∃ c : C(Circle, C.T), IsEmbedding c ∧
      IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = 1 ∧ p.2 ∈ range c}) ∧
      IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = -1 ∧ p.2 ∈ range c}) :=
  C.hasNonseparatingCurve_iff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {γ : SuturedManifold o}
  {oY : Manifold.Orientation I Y} (C : γ.Closure oY)

/-- The auxiliary surface is never empty. -/
theorem nonempty_auxiliary : Nonempty C.T :=
  have := C.isOfType.connectedSpace
  inferInstance

/-- The same when the closure lives on a manifold of the type of `M`. -/
theorem nonempty_auxiliary_small (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    [BoundarylessManifold (𝓡∂ 3) X] (o oY : Manifold.Orientation (𝓡∂ 3) X)
    (γ : SuturedManifold o) (C : γ.Closure oY) : Nonempty C.T :=
  nonempty_auxiliary C

/-- The interior of `M` misses `R̄`. -/
theorem inclM_notMem_surface {x : M} (hx : x ∉ (𝓡∂ 3).boundary M) :
    C.inclM x ∉ C.surface := by
  have hp : γ.rPlus ⊆ (𝓡∂ 3).boundary M := fun y hy => by
    rw [γ.boundary_eq]; exact Or.inl (Or.inl (Or.inl hy))
  have hm : γ.rMinus ⊆ (𝓡∂ 3).boundary M := fun y hy => by
    rw [γ.boundary_eq]; exact Or.inl (Or.inl (Or.inr hy))
  rintro (⟨y, hy, h⟩ | ⟨⟨t, y⟩, ht, h⟩)
  · exact hx (C.injOn_inclM_plus (fun h' => disjoint_left.1 γ.disjoint_rPlus_rMinus hy h')
      (fun h' => hx (hm h')) h ▸ hp hy)
  · obtain ⟨i, z, -, rfl⟩ := C.meet_plus x (fun h' => hx (hm h')) t
      (by rw [show (t : ℝ) = 1 from ht]; norm_num) y h.symm
    exact hx (γ.collar_subset i (mem_range_self _))

/-- The boundary circles of both copies of `T` lie on `R̄`. -/
theorem inclT_edge_mem_surface (i : Fin γ.numAnnuli) (z : Circle) :
    C.inclT (⟨1, by norm_num⟩, C.edge i z) ∈ C.surface ∧
      C.inclT (⟨-1, by norm_num⟩, C.edge i z) ∈ C.surface :=
  ⟨Or.inr (mem_image_of_mem _ rfl),
    C.top_eq_bottom.symm.subset (Or.inr (mem_image_of_mem _ rfl))⟩

/-- The annulus is glued height to height: the top circle of `[-1, 1] × ∂T` is the edge next
to `R₊`. -/
theorem inclT_top_edge (i : Fin γ.numAnnuli) (z : Circle) :
    C.inclT (⟨1, by norm_num⟩, C.edge i z) ∈ C.inclM '' γ.rPlus :=
  ⟨γ.collar i (z, 1), (γ.mem_rPlus_iff i _).2 le_rfl, (C.glue i z ⟨1, by norm_num⟩).symm⟩

/-- **The closure has the orientation of `M`**: off the corners the map of `M` preserves it. -/
theorem preservesAt_inclM {x : M} (hx : x ∉ γ.corners) : o.PreservesAt oY C.inclM x := by
  obtain ⟨b, b', hb, hb', h⟩ := C.positive x hx
  let A := b.equiv b' (.refl _)
  have hA : b.map A = b' := by ext j; simp [A]
  refine ⟨A, fun v => ?_, ?_⟩
  · have h1 : (A : TangentSpace (𝓡∂ 3) x →ₗ[ℝ] TangentSpace I (C.inclM x)) =
        (mfderiv (𝓡∂ 3) I C.inclM x).toLinearMap := b.ext fun j => by
      simpa [A] using h j
    exact LinearMap.congr_fun h1 v
  · rw [← hb', ← hA, ← hb, Module.Basis.orientation_map]
    exact DFunLike.congr_fun (_root_.Orientation.reindex_refl ..) _

/-- In some closure the map of `M` preserves the orientation at a point off the corners. -/
theorem exists_closure_preservesAt :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Z) (_ : IsManifold (𝓡∂ 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (_ : BoundarylessManifold (𝓡∂ 3) Z)
      (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
      (γ : SuturedManifold o) (C : γ.Closure oZ) (x : X),
      x ∉ γ.corners ∧ o.PreservesAt oZ C.inclM x := by
  obtain ⟨X, Z, _, _, _, _, _, _, _, _, _, _, _, o, oZ, γ, C, x, ν, hx, -⟩ :=
    exists_closure_winding
  have hc : x ∉ γ.corners := fun hc => hx.2 <| by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hc
    refine mem_iUnion.2 ⟨i, p, ?_, rfl⟩
    rcases hp with h | h <;> simp [h]
  exact ⟨X, Z, _, _, _, ‹_›, ‹_›, _, _, _, ‹_›, ‹_›, ‹_›, o, oZ, γ, C, x, hc,
    preservesAt_inclM C hc⟩

/-- **The function to the circle always exists**: if the two pieces are glued to a closed manifold
and the common image of their tops and bottoms is a smooth surface, then this is a closure. -/
theorem exists_closure_toGluing [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y]
    (G : γ.Gluing oY) : ∃ C : γ.Closure oY, C.toGluing = G := by
  obtain ⟨R, h⟩ := G.exists_isFibre
  exact ⟨G.toClosure R h, rfl⟩

/-- **The function to the circle is unique up to homotopy**: two closures with the same maps have
functions that differ by an angle, and the angle is zero on `R̄`. -/
theorem exists_angle_of_toGluing_eq [T2Space Y] [BoundarylessManifold I Y] {C C' : γ.Closure oY}
    (hn : 0 < γ.numAnnuli) (h : C'.toGluing = C.toGluing) :
    ∃ f : Y → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y ∈ C.surface, f y = 0) ∧
      ∀ y, C'.dual y = C.dual y * Complex.exp (f y * Complex.I) :=
  SuturedManifold.Gluing.IsFibre.exists_angle C.isFibre_fibreSurface
    (R' := C'.fibreSurface) (h ▸ C'.isFibre_fibreSurface) hn

/-- The surface `R̄` does not separate the closure of a connected sutured manifold that has a
suture. -/
theorem isConnected_compl_surface [ConnectedSpace M] (h : γ.numAnnuli ≠ 0) :
    IsConnected C.surfaceᶜ :=
  C.toGluing.isConnected_compl_surface h

/-- A closure of a connected sutured manifold with a suture is connected. -/
theorem preconnectedSpace_closure [ConnectedSpace M] (i : Fin γ.numAnnuli)
    (C : γ.Closure oY) : PreconnectedSpace Y := by
  have : ConnectedSpace C.T := C.isOfType.connectedSpace
  refine ⟨C.cover ▸ IsPreconnected.union' ?_ (isPreconnected_range C.inclM.continuous) ?_⟩
  · exact ⟨C.inclM (γ.collar i (1, 0)), mem_range_self _,
      (⟨0, by norm_num⟩, C.edge i 1), C.glue i 1 ⟨0, by norm_num⟩⟩
  · have : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    exact isPreconnected_range C.inclT.continuous

/-- A disconnected manifold carries no closure of the ball with one suture. -/
theorem isEmpty_closure_of_not_preconnected (hY : ¬ PreconnectedSpace Y) :
    IsEmpty (ballSutured.Closure oY) :=
  ⟨fun C => by
    have : ConnectedSpace (ClosedBall 3) := inferInstance
    exact hY (preconnectedSpace_closure ⟨0, Nat.one_pos⟩ C)⟩

/-- A closure for any `g` is one for the default. -/
def relax {g : ℕ} (C : γ.Closure oY g) : γ.Closure oY :=
  { C with
    le_genus := by simp
    exists_nonseparating := by simp
    balanced := by simp
    closed := by simp }

/-- **Agreement with the source**: on a closed manifold the closures for positive `g` are those of
balanced sutured manifolds whose surface has genus at least `g` and whose auxiliary surface has a
non-separating curve. -/
theorem exists_relax_eq_iff [CompactSpace Y] [T2Space Y] [BoundarylessManifold I Y] {g : ℕ}
    (hg : 0 < g) : (∃ C' : γ.Closure oY g, relax C' = C) ↔
      γ.IsBalanced ∧ (g : ℤ) ≤ C.genus ∧ C.HasNonseparatingCurve :=
  ⟨fun ⟨C', h⟩ => h ▸ ⟨C'.balanced hg, C'.le_genus hg, C'.exists_nonseparating hg⟩,
    fun ⟨hγ, h, h'⟩ => ⟨{ C with
        le_genus := fun _ => h
        exists_nonseparating := fun _ => h'
        balanced := fun _ => hγ
        closed := fun _ => ⟨‹_›, ‹_›, ‹_›⟩ }, rfl⟩⟩

/-- A Hausdorff manifold has the topology of the gluing: it is a quotient of the pieces. -/
theorem isQuotientMap_sumElim [T2Space Y] : IsQuotientMap (Sum.elim C.inclM C.inclT) := by
  have := C.isOfType.compactSpace
  refine .of_surjective_continuous (range_eq_univ.1 ?_)
    (C.inclM.continuous.sumElim C.inclT.continuous)
  rw [Set.Sum.elim_range, C.cover]

/-- **The two closed surfaces are identified by a homeomorphism**: `R̄` has the quotient topology of
the pieces `R₊` and `{1} × T` at the top and that of `R₋` and `{-1} × T` at the bottom. -/
theorem exists_isQuotientMap_surface [T2Space Y] :
    ∃ (f : γ.rPlus ⊕ C.T → C.surface) (f' : γ.rMinus ⊕ C.T → C.surface),
      IsQuotientMap f ∧ IsQuotientMap f' ∧ (∀ x, (f (.inl x) : Y) = C.inclM x) ∧
        (∀ y, (f (.inr y) : Y) = C.inclT (⟨1, by norm_num⟩, y)) ∧
        (∀ x, (f' (.inl x) : Y) = C.inclM x) ∧
        ∀ y, (f' (.inr y) : Y) = C.inclT (⟨-1, by norm_num⟩, y) := by
  have := C.isOfType.compactSpace
  have := isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact
  have := isCompact_iff_compactSpace.1 γ.isClosed_rMinus.isCompact
  have key : ∀ (R : Set M) [CompactSpace R] (s : Icc (-1 : ℝ) 1)
      (_ : C.surface = C.inclM '' R ∪ C.inclT '' {p | (p.1 : ℝ) = s}),
      ∃ f : R ⊕ C.T → C.surface, IsQuotientMap f ∧ (∀ x, (f (.inl x) : Y) = C.inclM x) ∧
        ∀ y, (f (.inr y) : Y) = C.inclT (s, y) := fun R _ s h => by
    have hm : ∀ p : R ⊕ C.T, Sum.elim (fun x : R => C.inclM x) (fun y => C.inclT (s, y)) p ∈
        C.surface := by
      rw [h]
      rintro (x | y)
      · exact Or.inl (mem_image_of_mem _ x.2)
      · exact Or.inr (mem_image_of_mem _ rfl)
    refine ⟨fun p => ⟨_, hm p⟩, .of_surjective_continuous ?_ ?_, fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨z, hz⟩
      rcases h ▸ hz with ⟨x, hx, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr y, Subtype.ext (congrArg (fun t => C.inclT (t, y)) (Subtype.ext ht).symm)⟩
    · exact ((C.inclM.continuous.comp continuous_subtype_val).sumElim
        (C.inclT.continuous.comp (by fun_prop))).subtype_mk _
  obtain ⟨f, h1, h2, h3⟩ := key γ.rPlus ⟨1, by norm_num⟩ rfl
  obtain ⟨f', h1', h2', h3'⟩ := key γ.rMinus ⟨-1, by norm_num⟩ C.top_eq_bottom
  exact ⟨f, f', h1, h1', h2, h3, h2', h3'⟩

/-- For positive `g` the manifold is Hausdorff, so it has the topology of the gluing. -/
theorem isQuotientMap_sumElim_of_pos {g : ℕ} (hg : 0 < g) (C : γ.Closure oY g) :
    IsQuotientMap (Sum.elim C.inclM C.inclT) :=
  have := (C.closed hg).2.1
  isQuotientMap_sumElim (relax C)

/-- **Closed pieces are excluded**: a nonempty closed manifold is not balanced, so it has no closure
for `g = 1`, although without sutures any closed surface would close it up. -/
theorem isEmpty_closure_of_boundaryless (X Z : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    [BoundarylessManifold (𝓡∂ 3) X] [Nonempty X] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 3) Z] [IsManifold (𝓡∂ 3) ∞ Z]
    (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
    (γ : SuturedManifold o) : IsEmpty (γ.Closure oZ 1) :=
  ⟨fun C => by
    obtain ⟨y, -, hy⟩ := (C.balanced one_pos).1 (Classical.arbitrary X)
    rwa [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy⟩

/-- **A handle suffices for the second condition**: an auxiliary surface of positive genus has a
curve as asked for, if the sutured manifold is balanced. -/
theorem hasNonseparatingCurve_of_one_le_genusT {X Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {o : Manifold.Orientation (𝓡∂ 3) X} {oZ : Manifold.Orientation (𝓡 3) Z} {γ : SuturedManifold o}
    (hγ : γ.IsBalanced) (C : γ.Closure oZ) (h : 1 ≤ C.genusT) : C.HasNonseparatingCurve := by
  obtain ⟨c, hc, hd, hT⟩ := C.isOfType.exists_isEmbedding_isConnected_compl h
  exact C.hasNonseparatingCurve_of_isConnected_compl hγ.2.2 c hc hd hT

/-- Every balanced sutured manifold has a closure for `g = 2`. -/
theorem exists_closure_two {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) (hγ : γ.IsBalanced) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z)
      (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z) (_ : CompactSpace Z)
      (oZ : Manifold.Orientation (𝓡 3) Z), Nonempty (γ.Closure oZ 2) := by
  obtain ⟨Z, _, _, _, _, _, oZ, C, h⟩ := exists_closure_two_le_genus γ hγ
  obtain ⟨C', -⟩ := (exists_relax_eq_iff C two_pos).2 ⟨hγ, h⟩
  exact ⟨Z, _, _, ‹_›, ‹_›, ‹_›, oZ, ⟨C'⟩⟩

/-- The genus asked for is a lower bound: some closures for `g = 1` have greater genus. -/
theorem exists_closure_one_two_le_genus :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (o : Manifold.Orientation (𝓡∂ 3) X)
      (oZ : Manifold.Orientation (𝓡 3) Z) (γ : SuturedManifold o) (C : γ.Closure oZ 1),
      2 ≤ C.genus := by
  obtain ⟨Z, _, _, _, _, _, oZ, C, h, h'⟩ :=
    exists_closure_two_le_genus _ SolidTorusExample.isBalanced_concentric
  obtain ⟨C', rfl⟩ := (exists_relax_eq_iff C one_pos).2
    ⟨SolidTorusExample.isBalanced_concentric, one_le_two.trans h, h'⟩
  exact ⟨_, Z, _, _, inferInstance, inferInstance, inferInstance, _, _, ‹_›, ‹_›, ‹_›, _, oZ, _, C',
    h⟩

/-- The closure of the ball on `S¹ × T²` is one for `g = 1` and for no greater `g`. -/
theorem exists_relax_eq_torusClosure_iff {g : ℕ} (hg : 0 < g) :
    (∃ C, relax (g := g) C = torusClosure) ↔ g = 1 := by
  rw [exists_relax_eq_iff _ hg, genus_torusClosure, and_iff_left hasNonseparatingCurve_torusClosure,
    and_iff_right isBalanced_ballSutured]
  omega

/-- The first condition excludes closures: the surface of one for `g = 1` need not be that of any for
`g = 2`. -/
theorem exists_closure_one_not_two :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Z) (_ : IsManifold (𝓡∂ 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (_ : BoundarylessManifold (𝓡∂ 3) Z)
      (o : Manifold.Orientation (𝓡∂ 3) X) (oZ : Manifold.Orientation (𝓡∂ 3) Z)
      (γ : SuturedManifold o) (C : γ.Closure oZ 1),
      ∀ C' : γ.Closure oZ 2, C'.surface ≠ C.surface := by
  obtain ⟨C, h⟩ := (exists_relax_eq_torusClosure_iff one_pos).2 rfl
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, inferInstance,
    inferInstance, inferInstance, inferInstance, _, _, _, C, fun C' hC => ?_⟩
  have h2 : (2 : ℤ) ≤ C'.genus := C'.le_genus two_pos
  have h1 : C.genus = 1 := (congrArg (fun C => C.genus) h).trans genus_torusClosure
  rw [SuturedManifold.Closure.genus, hC] at h2
  rw [SuturedManifold.Closure.genus] at h1
  omega

/-- The closure of the ball on `S¹ × S²` is one for no positive `g`. -/
theorem relax_ne_sphereClosure {g : ℕ} (hg : 0 < g) (C) : relax (g := g) C ≠ sphereClosure :=
  fun h => not_hasNonseparatingCurve_sphereClosure ((exists_relax_eq_iff _ hg).1 ⟨C, h⟩).2.2

/-- The exterior of a knot of the 3-sphere with two meridional sutures is balanced if it has a
closure. -/
theorem isBalanced_of_isKnotExterior {X Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} {γ : SuturedManifold o} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    {oZ : Manifold.Orientation (𝓡 3) Z} (C : γ.Closure oZ)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {j : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : γ.IsKnotExterior K j) :
    γ.IsBalanced := by
  obtain ⟨T, hj, -, -, hr, hn, -⟩ := h
  have := K.pathConnectedSpace_complement_knot
  have := T.pathConnectedSpace_exterior
  let e : X ≃ₜ T.exterior := hj.toHomeomorph.trans (.setCongr hr)
  have := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have h : (𝓡∂ 3).boundary X = e ⁻¹' TopManifold.boundary 3 T.exterior := by
    rw [TopManifold.preimage_boundary, TopManifold.boundary_eq_modelBoundary]
  let f := ((e.sets h).trans T.boundaryHomeomorph.symm).symm
  have hB := (isConnected_iff_connectedSpace.2 (f.surjective.connectedSpace f.continuous)).2
  let i : Fin γ.numAnnuli := ⟨0, hn ▸ Nat.two_pos⟩
  have hi : γ.collar i (1, 0) ∈ (𝓡∂ 3).boundary X := γ.collar_subset i (mem_range_self _)
  refine ⟨fun x => ⟨_, ?_, hi⟩, C.eulerCharacteristic_rPlus_eq_rMinus, fun x hx =>
    ⟨_, ?_, mem_iUnion.2 ⟨i, (1, 0), by simp, rfl⟩⟩⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  · rwa [hB.connectedComponentIn hx]

/-- An annulus and genus one suffice for `g = 1`: the exterior of the unknot has such a closure. -/
theorem exists_closure_annulus :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (o : Manifold.Orientation (𝓡∂ 3) X)
      (oZ : Manifold.Orientation (𝓡 3) Z) (γ : SuturedManifold o) (C : γ.Closure oZ 1),
      C.genusT = 0 ∧ C.genus = 1 := by
  obtain ⟨K, hg, hT, -⟩ := GaugeAnalysis.KnotClosure.exists_knotClosure Knot.SphereTube.greatCircle
  obtain ⟨C, h⟩ := (exists_relax_eq_iff K.closure one_pos).2
    ⟨isBalanced_of_isKnotExterior K.closure K.isKnotExterior, hg.ge, K.hasNonseparatingCurve⟩
  refine ⟨K.M, K.Y, _, _, inferInstance, inferInstance, inferInstance, _, _, inferInstance,
    inferInstance, inferInstance, _, _, K.sutures, C, ?_, ?_⟩
  · exact (congrArg (fun C => C.genusT) h).trans hT
  · exact (congrArg (fun C => C.genus) h).trans hg

/-- **A simple closed curve in the interior of a planar surface separates it.** -/
theorem not_isConnected_compl_of_planar {T : Type*} [TopologicalSpace T] {n : ℕ}
    (hT : Surface.IsOfType T 0 n 0) (c : C(Circle, T)) (hc : IsEmbedding c)
    (hb : Disjoint (range c) (TopManifold.boundary 2 T)) : ¬ IsConnected (range c)ᶜ := by
  intro hcon
  obtain ⟨y₀, hy₀⟩ := hcon.nonempty
  obtain ⟨D, P, hD, hd, hDP, hP, ⟨e⟩⟩ := hT
  obtain rfl := Finset.card_eq_zero.1 hP
  let f : T → Surface.standard 0 := fun y => e y
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hfi : Function.Injective f := Subtype.val_injective.comp e.injective
  have hmem : ∀ q, q ∉ ⋃ j, D j '' ball 0 1 → q ∈ range f := fun q hq =>
    ⟨e.symm ⟨q, by simpa using hq⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hpl : ∀ x : Surface.standard 0, Surface.IsPlanarAt x := Surface.StandardModel.exists_chart 0
  have hbd : ∀ y, y ∈ TopManifold.boundary 2 T ↔ f y ∈ ⋃ j, D j '' sphere 0 1 := fun y => by
    rw [← e.injective.mem_set_image, TopManifold.image_boundary,
      Surface.mem_boundary_compl_discs_iff D _ hpl hD hd
        (Finset.finite_toSet _) (by simp)]
  have hDc : ∀ j, D j '' closedBall 0 1 ⊆ (range (f ∘ c))ᶜ := by
    rintro j _ ⟨u, hu, rfl⟩ ⟨z, hz⟩
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h | h
    · exact (e (c z)).2 (Or.inl (mem_iUnion.2 ⟨j, u, mem_ball_zero_iff.2 h, hz.symm⟩))
    · exact disjoint_left.1 hb (mem_range_self z)
        ((hbd _).2 (mem_iUnion.2 ⟨j, u, mem_sphere_zero_iff_norm.2 h, hz.symm⟩))
  have key : ∀ U V : Set (Surface.standard 0), IsOpen U → IsOpen V → Disjoint U V →
      U ∪ V = (range (f ∘ c))ᶜ → U.Nonempty → ((range c)ᶜ ∩ f ⁻¹' U).Nonempty := by
    intro U V hU hV hUV hcov ⟨q, hq⟩
    have hout : ∀ y, f y ∈ U → y ∈ (range c)ᶜ := fun y hy ⟨z, hz⟩ =>
      (hcov ▸ Or.inl hy : f y ∈ (range (f ∘ c))ᶜ) ⟨z, congrArg f hz⟩
    by_cases hqf : q ∈ range f
    · obtain ⟨y, rfl⟩ := hqf
      exact ⟨y, hout y hq, hq⟩
    · obtain ⟨j, u, hu, rfl⟩ : ∃ j, q ∈ D j '' ball 0 1 :=
        mem_iUnion.1 (not_not.1 (mt (hmem q) hqf))
      have hsub : D j '' closedBall 0 1 ⊆ U :=
        ((convex_closedBall _ _).isPreconnected.image _ (hD j).continuous.continuousOn
          ).subset_left_of_subset_union hU hV hUV (hcov ▸ hDc j)
          ⟨_, ⟨u, ball_subset_closedBall hu, rfl⟩, hq⟩
      have hv : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
      obtain ⟨y, hy⟩ := hmem (D j (EuclideanSpace.single 0 1)) fun h => by
        obtain ⟨i, w, hw, hwv⟩ := mem_iUnion.1 h
        obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hd hij)
          ⟨w, ball_subset_closedBall hw, hwv⟩ ⟨_, mem_closedBall_zero_iff.2 hv.le, rfl⟩
        rw [(hD i).injective hwv, mem_ball_zero_iff, hv] at hw
        exact lt_irrefl _ hw
      have hyU : f y ∈ U := hy ▸ hsub ⟨_, mem_closedBall_zero_iff.2 hv.le, rfl⟩
      exact ⟨y, hout y hyU, hyU⟩
  obtain ⟨U, V, hU, hV, hUV, hcov, hUn, hVn⟩ := PlanarClosure.exists_separation (c := f ∘ c)
    (hf.comp c.continuous) (hfi.comp hc.injective) (p := f y₀) fun ⟨z, hz⟩ => hy₀ ⟨z, hfi hz⟩
  obtain ⟨y, -, hyU, hyV⟩ := hcon.isPreconnected (f ⁻¹' U) (f ⁻¹' V) (hU.preimage hf)
    (hV.preimage hf) (fun y hy => by
      rw [← preimage_union, hcov]
      exact fun ⟨z, hz⟩ => hy ⟨z, hfi hz⟩)
    (key U V hU hV hUV hcov hUn) (key V U hV hU hUV.symm (union_comm V U ▸ hcov) hVn)
  exact disjoint_left.1 hUV hyU hyV

/-- **The curve may separate `T`**: for `g = 1` an annulus suffices, though every curve separates it;
only the two copies in `R̄` count. -/
theorem exists_closure_one_planar :
    ∃ (X Z : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (o : Manifold.Orientation (𝓡∂ 3) X)
      (oZ : Manifold.Orientation (𝓡 3) Z) (γ : SuturedManifold o) (C : γ.Closure oZ 1),
      C.genusT = 0 ∧ C.HasNonseparatingCurve ∧ ∀ c : C(Circle, C.T), IsEmbedding c →
        Disjoint (range c) (TopManifold.boundary 2 C.T) → ¬ IsConnected (range c)ᶜ := by
  obtain ⟨X, Z, _, _, _, _, _, _, _, _, _, _, o, oZ, γ, C, h, -⟩ := exists_closure_annulus
  exact ⟨X, Z, _, _, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, ‹_›, o, oZ, γ, C, h,
    C.exists_nonseparating one_pos, not_isConnected_compl_of_planar (h ▸ C.isOfType)⟩

/-- **`R̄` is a closed, connected, non-separating surface** when the sutured manifold is balanced,
connected and has a suture. -/
theorem isConnected_fibreSurface {X Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    [IsManifold (𝓡 3) ∞ Z] {o : Manifold.Orientation (𝓡∂ 3) X}
    {oZ : Manifold.Orientation (𝓡 3) Z} {γ : SuturedManifold o} (hγ : γ.IsBalanced)
    (hn : γ.numAnnuli ≠ 0) (C : γ.Closure oZ) :
    IsCompact C.fibreSurface.carrier ∧ IsConnected C.fibreSurface.carrier ∧
      IsConnected C.fibreSurface.carrierᶜ := by
  rw [C.carrier_fibreSurface]
  exact ⟨C.isCompact_surface, C.isConnected_surface hγ.2.2, isConnected_compl_surface C hn⟩

/-- In the closure of the ball on `S¹ × T²` it is the torus over `-1`. -/
theorem carrier_torusClosure :
    torusClosure.fibreSurface.carrier = {y | (circleTimesCoord y).1 = Circle.exp Real.pi} := by
  rw [torusClosure.carrier_fibreSurface]
  exact surface_ballClosure isOpenEmbedding_torusPlane contMDiff_torusPlane
    Surface.isOfType_torusOverHalfSpace isPlanarAt_torusOverHalfSpace _
    exists_torusOrientation_ball.choose_spec

open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior in
/-- The closure of a knot exterior by an annulus has a piece `F × S¹` in the 3-torus, where `F` is a
torus with a hole, and `R̄` is the product of a circle in `F` with `S¹`. -/
theorem carrier_annulusClosure {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [T2Space X] [CompactSpace X]
    {K : Knot.Link (𝓡 3) X 1} {T : Knot.Tube K} {o : Manifold.Orientation (𝓡 3) X}
    (hT : T.PreservesOrientation o) {oZ : Manifold.Orientation (𝓡 3) (Closed T)}
    (hZ : (o.restrictOpens (exteriorInterior T)).Preserves oZ (gluing T).inl) :
    (annulusClosure hT hZ).fibreSurface.carrier =
      (gluing T).inr '' {y | torusCoord 2 y.1 = Circle.exp Real.pi} := by
  rw [SuturedManifold.Closure.carrier_fibreSurface, surface_annulusClosure]

end

end Sutured.Test
