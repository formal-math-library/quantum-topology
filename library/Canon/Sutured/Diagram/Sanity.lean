import Canon.Geometry.Manifold.Bordism.NormalSide.Open
import Canon.Lemmas.FurtherTheory.SuturedDiagram.Components
import Canon.Lemmas.FurtherTheory.SuturedGraded.SurfaceComponents
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.IntegralCurve.HeightIncrease
import Canon.Lemmas.Sutured.CappedDiagram.Basic
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.DiagramSurface
import Canon.Sutured.Basic.Sanity
import Canon.Sutured.Diagram
import Canon.Sutured.Models.BallDisc
import Canon.Sutured.Models.ClosedReducible
import Canon.Sutured.Models.ShellDiagram
import Mathlib.LinearAlgebra.Trace
import Canon.Lemmas.Sutured.LevelNearBoundary
import Canon.Sutured.Models.BallField

/-!
# Tests for balanced diagrams

The ball with one suture has a balanced diagram without circles, whose surface is the open
equatorial disc, oriented counterclockwise seen from above, with boundary the suture.  It is
admissible, as is every diagram without circles.  The shell `S² × I` with one suture on each
sphere has diagrams with one circle of each kind on the equatorial annulus: two circles that cross
twice give an admissible one, two parallel circles one that is not admissible, the annulus between
them being a periodic domain without negative multiplicities.  A closed manifold has no diagram.
The field and the height of a diagram determine its circles up to their parametrisation.
-/

namespace Sutured.Test

open scoped Manifold ContDiff RealInnerProductSpace
open Module Set Manifold Topology
open FurtherTheory.SuturedDiagram FurtherTheory.SuturedGraded

noncomputable section

attribute [local instance] finrank_real_complex_fact'

theorem isGradientLike_ball :
    IsGradientLike ballSutured (d := 0) ballFlow ballHeight Fin.elim0 Fin.elim0 := by
  obtain ⟨hm, hp, hs⟩ := ballHeight_boundary
  refine ⟨contMDiff_ballFlow, contMDiff_ballHeight,
    ⟨fun i => i.elim0, fun i => i.elim0, by simp [Set.range_eq_empty]⟩, fun q => ?_,
    fun i => i.elim0, fun i => i.elim0, ⟨abs_ballHeight_le, hm, hp, hs⟩,
    fun q hq _ => ballHeight_increases hq, isBoundaryVector_ballFlow⟩
  simp [ballFlow_ne_zero q]

/-- Example: the ball with one suture has a balanced diagram without circles. -/
def ballDiagram : BalancedDiagram ballSutured where
  size := 0
  Surface := ℂ
  inclusion := equatorDisc
  lower := Fin.elim0
  upper := Fin.elim0
  field := ballFlow
  height := ballHeight
  lowerZero := Fin.elim0
  upperZero := Fin.elim0
  tori_eq_empty := rfl
  isGradientLike := isGradientLike_ball
  isEmbedding := isEmbedding_equatorDisc
  contMDiff := contMDiff_equatorDisc
  injective_mfderiv := injective_mfderiv_equatorDisc
  range_inclusion := by
    rw [range_equatorDisc]
    ext q
    simp [mem_interior_iff, ballHeight_eq_zero_iff]
  positive := positive_equatorDisc
  lower_isSmoothEmbedding i := i.elim0
  upper_isSmoothEmbedding i := i.elim0
  range_lower i := i.elim0
  range_upper i := i.elim0
  transverse i := i.elim0
  lower_reaches p _ := by
    simpa [Manifold3.circleSet, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      using closure_equatorDisc_meets_boundary
  upper_reaches p _ := by
    simpa [Manifold3.circleSet, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      using closure_equatorDisc_meets_boundary

/-- Example: the surface of a diagram of the ball has the field as its positive normal: in space
the field followed by a positive basis of the surface has positive determinant, as does the upward
vector followed by the first two basis vectors. -/
theorem exists_det_normal_pos :
    ∃ (D : BalancedDiagram ballSutured) (z : D.Surface),
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
        mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)) (D.inclusion z)
          (![D.field (D.inclusion z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z (1 : ℂ),
            mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z Complex.I] i) := by
  obtain ⟨b, hb, ho⟩ := positive_equatorDisc 0
  refine ⟨ballDiagram, (0 : ℂ), ?_⟩
  convert (ClosedBall.orientation_eq_iff_det_pos _ b).1 ho using 2
  funext i
  show _ = mvfderiv (𝓡∂ 3) ClosedBall.val (equatorDisc 0)
    (b (Fin.cast finrank_euclideanSpace_fin.symm i))
  rw [hb]
  rfl

/-- Example: a positive basis of the surface followed by the field, its positive normal, is a
positive basis of the manifold. -/
theorem exists_normal_last_positive :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ)
      (z : D.Surface), IsPositiveFrame o (D.inclusion z)
        ![mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z Complex.I, D.field (D.inclusion z)] := by
  obtain ⟨D, z, h⟩ := exists_det_normal_pos
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballSutured, D, z, exists_basis_orientation_eq _ ?_⟩
  refine lt_of_lt_of_eq h ?_
  set v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i =>
    mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) (D.inclusion z)
      (![D.field (D.inclusion z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z Complex.I] i)
  rw [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (v ∘ finRotate 3) from by
    rw [AlternatingMap.map_perm]; simp]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> rfl

/-- Without circles the whole surface is one outer region. -/
theorem outerRegions_ballDiagram (p : ballDiagram.Surface) : p ∈ ballDiagram.outerRegions := by
  have hl : Manifold3.circleSet ballDiagram.lower = ∅ := iUnion_eq_empty.2 fun i => i.elim0
  have hu : Manifold3.circleSet ballDiagram.upper = ∅ := iUnion_eq_empty.2 fun i => i.elim0
  refine ⟨by simp [hl, hu], ?_⟩
  simp only [hl, hu, union_empty, compl_empty, connectedComponentIn_univ]
  have : connectedComponent p = (univ : Set ballDiagram.Surface) :=
    (show PreconnectedSpace ℂ from inferInstance).connectedComponent_eq_univ p
  rw [this, image_univ]
  exact closure_equatorDisc_meets_boundary

/-- Example: the diagram of the ball is admissible. -/
theorem isAdmissible_ballDiagram : ballDiagram.IsAdmissible := fun _ h _ y _ =>
  h.2.1 y (outerRegions_ballDiagram y)

/-- The conditions on the field and on the surface give the injectivity of the differential of the
inclusion: it holds wherever the field is the positive normal. -/
theorem injective_mfderiv_of_positive {X S : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [TopologicalSpace S]
    [ChartedSpace ℂ S] {o : Manifold.Orientation (𝓡∂ 3) X} {ι : S → X} {z : S}
    {w : TangentSpace (𝓡∂ 3) (ι z)}
    (h : IsPositiveFrame o (ι z) ![w, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I]) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z) :=
  injective_of_isPositiveFrame h

/-- The field and the height determine the surface as an oriented surface in the manifold: the
surfaces of two diagrams with the same field and height differ by a diffeomorphism over the
manifold that keeps the orientation. -/
theorem exists_diffeomorph_surface :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
      [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] (o : Manifold.Orientation (𝓡∂ 3) X)
      (γ : SuturedManifold o) (D D' : BalancedDiagram γ), D.field = D'.field →
        D.height = D'.height → ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
          (∀ p, D'.inclusion (e p) = D.inclusion p) ∧
            ∀ p, 0 < (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p).det := by
  intro X _ _ _ _ _ o γ D D' hw hf
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_range_eq D.contMDiff D'.contMDiff D.isEmbedding
    D'.isEmbedding D.injective_mfderiv D'.injective_mfderiv
    (by rw [D.range_inclusion, D'.range_inclusion, hf])
  refine ⟨e, he, fun p => ?_⟩
  have hp := D.positive p
  have hι : D.inclusion = D'.inclusion ∘ e := funext fun x => (he x).symm
  rw [hw, hι] at hp
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p
  let L : ℂ →L[ℝ] TangentSpace (𝓡∂ 3) (D'.inclusion (e p)) :=
    mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D'.inclusion (e p)
  have hL : ∀ v : ℂ, L v = v.re • L 1 + v.im • L Complex.I := fun v => by
    rw [← L.map_smul, ← L.map_smul, ← L.map_add]
    simp [Complex.re_add_im]
  have hc : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D'.inclusion ∘ e) p = L.comp A :=
    mfderiv_comp p ((D'.contMDiff _).mdifferentiableAt (by simp))
      ((e.contMDiff p).mdifferentiableAt (by simp))
  rw [hc] at hp
  change IsPositiveFrame _ _ ![_, L (A 1), L (A Complex.I)] at hp
  rw [hL (A 1), hL (A Complex.I)] at hp
  have hd := (isPositiveFrame_combine_iff (D'.positive (e p))).1 hp
  show 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simpa [LinearMap.toMatrix_apply, mul_comm] using hd

/-- The surface of a balanced diagram lies on the level zero of its height. -/
theorem exists_height_inclusion_eq_zero :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ)
      (z : D.Surface), D.height (D.inclusion z) = 0 :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, ballDiagram, (0 : ℂ), (ballDiagram.range_inclusion.le (mem_range_self (0 : ℂ))).2⟩

/-- A diagram without circles can be admissible: its one region reaches the boundary. -/
theorem exists_isAdmissible_size_zero :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ),
        D.size = 0 ∧ Nonempty D.Surface ∧ D.IsAdmissible :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, ballDiagram, rfl, inferInstanceAs (Nonempty ℂ), isAdmissible_ballDiagram⟩

/-- A diagram with a closed region is not automatically admissible: on a surface with no outer
point a positive constant is a periodic domain. -/
theorem not_isAdmissibleDiagram_of_empty :
    ¬ Manifold3.IsAdmissibleDiagram (univ : Set ℂ) (Fin.elim0 : Fin 0 → Circle → ℂ) Fin.elim0 ∅ := by
  intro h
  have := h (fun _ => 1) ⟨fun _ _ _ _ => rfl, fun _ hy => hy.elim, fun p hp => by
    simp [Manifold3.circleSet] at hp⟩ (fun _ _ => zero_le_one) 0 (by simp [Manifold3.circleSet])
  exact one_ne_zero this

/-! ### Diagrams with circles -/

section Circles

open Sutured.Shell (diagram equatorCircle logRadius cosArg)

/-- Example: the shell with one suture on each sphere has a diagram with one circle of each kind,
two circles that cross transversally at the two points `± i` of the annulus. -/
theorem inter_circles_crossed :
    (Shell.diagram 1 0 (by simp)).size = 1 ∧
      Manifold3.circleSet (Shell.diagram 1 0 (by simp)).lower ∩
          Manifold3.circleSet (Shell.diagram 1 0 (by simp)).upper =
        {w : Shell.Equator | (w : ℂ) = Complex.I ∨ (w : ℂ) = -Complex.I} :=
  ⟨rfl, Shell.circleSet_inter_eq (a := 1) (by simp)⟩

/-- Example: the parallel circles of the shell at the radii `e` and `e⁻¹` are disjoint. -/
theorem disjoint_circles_parallel :
    Disjoint (Manifold3.circleSet (Shell.diagram 0 1 (by simp)).lower)
      (Manifold3.circleSet (Shell.diagram 0 1 (by simp)).upper) := by
  show Disjoint (Manifold3.circleSet fun _ : Fin 1 => equatorCircle 0 1)
    (Manifold3.circleSet fun _ : Fin 1 => equatorCircle (-0) (-1))
  rw [disjoint_left, Shell.circleSet_equatorCircle, Shell.circleSet_equatorCircle]
  rintro _ ⟨s, rfl⟩ ⟨t, h⟩
  have := (Shell.equatorCircle_eq_neg h.symm).2
  norm_num at this

/-- There are diagrams with circles. -/
theorem exists_size_pos :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ),
        0 < D.size :=
  ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, Shell.diagram 1 0 (by simp), Nat.one_pos⟩

/-- Non-example of admissibility: the annulus between two parallel circles is a periodic domain
without negative multiplicities, away from the boundary of the surface. -/
theorem exists_not_isAdmissible :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ),
        ¬ D.IsAdmissible :=
  ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, Shell.diagram 0 1 (by simp), Shell.not_isAdmissible_parallel one_pos⟩

/-- Example: the crossed circles give an admissible diagram with circles, so one manifold has
admissible and non-admissible diagrams. -/
theorem exists_isAdmissible_size_pos :
    ∃ D D' : BalancedDiagram Shell.sutures,
      0 < D.size ∧ D.IsAdmissible ∧ 0 < D'.size ∧ ¬ D'.IsAdmissible :=
  ⟨Shell.diagram 1 0 (by simp), Shell.diagram 0 1 (by simp), Nat.one_pos,
    Shell.isAdmissible_crossed, Nat.one_pos, Shell.not_isAdmissible_parallel one_pos⟩

/-- The crossed circles of the shell cross with opposite signs at their two common points. -/
theorem exists_crossings_of_opposite_sign :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ)
      (i j : Fin D.size) (s t : Circle), D.lower i s = D.upper j s ∧ D.lower i t = D.upper j t ∧
        ((starRingEnd ℂ) (HeegaardFloer.velocity (D.lower i) s) *
          HeegaardFloer.velocity (D.upper j) s).im < 0 ∧
        0 < ((starRingEnd ℂ) (HeegaardFloer.velocity (D.lower i) t) *
          HeegaardFloer.velocity (D.upper j) t).im := by
  have key : ∀ s : Circle, (s : ℂ).re = 0 →
      Shell.equatorCircle 1 0 s = Shell.equatorCircle (-1) (-0) s ∧
      ((starRingEnd ℂ) (HeegaardFloer.velocity (Shell.equatorCircle 1 0) s) *
          HeegaardFloer.velocity (Shell.equatorCircle (-1) (-0)) s).im = -(2 * (s : ℂ).im) := by
    intro s hs
    have he : ∀ a : ℝ, Shell.graphCircle a 0 s = s := fun a => by simp [Shell.graphCircle, hs]
    refine ⟨Subtype.ext (by simp [Shell.coe_equatorCircle, he]), ?_⟩
    rw [Shell.velocity_equatorCircle, Shell.velocity_equatorCircle, neg_zero, he, he, map_mul,
      mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul,
      Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp [Complex.mul_im]
    ring
  let s : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩
  let t : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.2 ((norm_neg _).trans Complex.norm_I)⟩
  have hs := key s Complex.I_re
  have ht := key t (neg_eq_zero.2 Complex.I_re)
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, Shell.diagram 1 0 (by simp), (0 : Fin 1), (0 : Fin 1), s, t, hs.1, ht.1,
    hs.2.trans_lt ?_, lt_of_lt_of_eq ?_ ht.2.symm⟩
  · simp [s]
  · simp [t]

end Circles

/-! ### Zeros of linear fields -/

section Saddles

open Filter

theorem mfderiv_coe_halfSpace (q : EuclideanHalfSpace 3) (v : TangentSpace (𝓡∂ 3) q) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun r : EuclideanHalfSpace 3 => r.1) q v = v := by
  have h := (𝓡∂ 3).hasMFDerivAt (x := q)
  exact congrArg (fun L => L v) h.mfderiv

theorem mem_interior_halfSpace {p : EuclideanHalfSpace 3} (hp : 0 < p.1 0) :
    p ∈ (𝓡∂ 3).interior (EuclideanHalfSpace 3) := by
  show (𝓡∂ 3).IsInteriorPoint p
  rw [ModelWithCorners.IsInteriorPoint, extChartAt, chartAt_self_eq,
    interior_range_modelWithCornersEuclideanHalfSpace]
  exact hp

theorem hasStandardZero_linear {p : EuclideanHalfSpace 3} (hp : 0 < p.1 0) (k : ℕ) :
    HasStandardZero (M := EuclideanHalfSpace 3)
      (fun q => WithLp.toLp 2 fun i : Fin 3 =>
        (if (i : ℕ) < k then -1 else 1) * (q.1 i - p.1 i)) p k :=
  ⟨mem_interior_halfSpace hp, OpenPartialHomeomorph.refl _,
    StructureGroupoid.id_mem_maximalAtlas _, mem_univ _, fun q _ => mfderiv_coe_halfSpace q _⟩

/-- The linear map with the diagonal entries `c`. -/
def diagMap (c : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Matrix.diagonal c))

theorem diagMap_apply (c : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    diagMap c v = WithLp.toLp 2 fun i => c i * v i := by
  ext i
  simp [diagMap, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    Pi.single_apply]

theorem trace_diagMap (c : Fin 3 → ℝ) :
    LinearMap.trace ℝ _ (diagMap c).toLinearMap = c 0 + c 1 + c 2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [diagMap, Matrix.trace, Fin.sum_univ_three]

theorem comp_eq_comp_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {A D : E →L[ℝ] E} {x₀ : E} (hg : ContDiffAt ℝ 2 g x₀)
    (h : (fun x => fderiv ℝ g x (A (x - x₀))) =ᶠ[𝓝 x₀] fun x => D (g x - g x₀)) :
    (fderiv ℝ g x₀).comp A = D.comp (fderiv ℝ g x₀) := by
  have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x₀) x₀ :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun x => A (x - x₀)) A x₀ :=
    A.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)
  have hL := h1.clm_apply h2
  have hR : HasFDerivAt (fun x => D (g x - g x₀)) (D.comp (fderiv ℝ g x₀)) x₀ :=
    D.hasFDerivAt.comp x₀ ((hg.differentiableAt (by simp)).hasFDerivAt.sub_const (g x₀))
  rw [← hL.unique (hR.congr_of_eventuallyEq h)]
  ext u
  simp

/-- The index is read from the linearisation at the zero. -/
theorem sum_eq_of_hasStandardZero {p : EuclideanHalfSpace 3} {c : Fin 3 → ℝ} {k : ℕ}
    (h : HasStandardZero (M := EuclideanHalfSpace 3)
      (fun q => WithLp.toLp 2 fun i : Fin 3 => c i * (q.1 i - p.1 i)) p k) :
    c 0 + c 1 + c 2 = (if 0 < k then -1 else 1) + (if 1 < k then -1 else 1) +
      (if 2 < k then -1 else 1) := by
  obtain ⟨hp, e, he, hpe, hw⟩ := h
  set I := 𝓡∂ 3
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => (e (I.symm x)).1
  set l : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => (e.symm (I.symm y)).1
  have hsm := contMDiffOn_of_mem_maximalAtlas he
  have hsm' := contMDiffOn_symm_of_mem_maximalAtlas he
  have hep : e p ∈ e.target := e.map_source hpe
  have hp0 : (p.1 : EuclideanSpace ℝ (Fin 3)) ∈ interior (range I) := by
    have h' : I.IsInteriorPoint p := hp
    rw [ModelWithCorners.IsInteriorPoint, extChartAt, chartAt_self_eq] at h'
    exact h'
  have hU : ∀ᶠ x in 𝓝 p.1, x ∈ range I ∧ I.symm x ∈ e.source := by
    filter_upwards [I.continuous_symm.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (show I.symm (I p) ∈ e.source by rwa [I.left_inv])),
      isOpen_interior.mem_nhds hp0] with x hx hx'
    exact ⟨interior_subset hx', hx⟩
  have hval : ∀ q : EuclideanHalfSpace 3, I.symm q.1 = q := I.left_inv
  have hcoe : ∀ {x}, x ∈ range I → (I.symm x).1 = x := fun hx => I.right_inv hx
  have hg : ContDiffAt ℝ ∞ g p.1 := by
    have h1 := (hsm.contMDiffAt (e.open_source.mem_nhds hpe))
    rw [contMDiffAt_iff] at h1
    have h2 := h1.2
    simp only [extChartAt, chartAt_self_eq, mfld_simps] at h2
    exact h2.contDiffAt (mem_interior_iff_mem_nhds.1 hp0)
  have hinj : Function.Injective (fderiv ℝ g p.1) := by
    have h1 := hsm'.contMDiffAt (e.open_target.mem_nhds hep)
    rw [contMDiffAt_iff] at h1
    have h2 := h1.2
    simp only [extChartAt, chartAt_self_eq, mfld_simps] at h2
    have hgp : g p.1 = (e p).1 := by simp [g, hval]
    have hl : DifferentiableWithinAt ℝ l (range I) (g p.1) :=
      hgp ▸ h2.differentiableWithinAt (by simp)
    have hid : (fun x => l (g x)) =ᶠ[𝓝 p.1] id := by
      filter_upwards [hU] with x hx
      simp [l, g, hval, e.left_inv hx.2, hcoe hx.1]
    have hgr : ∀ᶠ x in 𝓝 p.1, g x ∈ range I := .of_forall fun x => mem_range_self _
    have h3 : HasFDerivAt (fun x => l (g x))
        ((fderivWithin ℝ l (range I) (g p.1)).comp (fderiv ℝ g p.1)) p.1 :=
      hl.hasFDerivWithinAt.comp_hasFDerivAt _ ((hg.differentiableAt (by simp)).hasFDerivAt) hgr
    have h4 := h3.unique ((hasFDerivAt_id p.1).congr_of_eventuallyEq hid)
    intro u v huv
    have := congrArg (fun L => L u - L v) h4
    simp only [ContinuousLinearMap.comp_apply, huv, sub_self, ContinuousLinearMap.id_apply] at this
    exact sub_eq_zero.1 this.symm
  set d : Fin 3 → ℝ := fun i => if (i : ℕ) < k then -1 else 1 with hd
  have heq : (fun x => fderiv ℝ g x (diagMap c (x - p.1))) =ᶠ[𝓝 p.1]
      fun x => diagMap d (g x - g p.1) := by
    filter_upwards [hU, eventually_mem_nhds_iff.2 (hU.mono fun x h => h),
      (isOpen_interior.mem_nhds hp0)] with x hx hx2 hxi
    have h1 := hw (I.symm x) hx.2
    have h2 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e r).1) (I.symm x) :=
      (I.hasMFDerivAt.mdifferentiableAt).comp _
        ((hsm.contMDiffAt (e.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
    have h3 : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e r).1) (I.symm x) =
        fderiv ℝ g x := by
      rw [h2.mfderiv]
      simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
      rw [show I (I.symm x) = x from hcoe hx.1]
      exact fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxi)
    rw [h3] at h1
    simp only [hcoe hx.1] at h1
    simp only [diagMap_apply, g, hval]
    exact h1
  have hcomm := comp_eq_comp_of_eventuallyEq (hg.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) heq
  let L := LinearEquiv.ofInjectiveEndo (fderiv ℝ g p.1).toLinearMap hinj
  have hconj : (diagMap d).toLinearMap = L.conj (diagMap c).toLinearMap := by
    ext1 v
    have := congrArg (fun T => T (L.symm v)) hcomm
    have hv : fderiv ℝ g p.1 (L.symm v) = v := L.apply_symm_apply v
    simp only [ContinuousLinearMap.comp_apply, hv] at this
    simpa [L, LinearEquiv.conj_apply] using this.symm
  have := congrArg (LinearMap.trace ℝ _) hconj
  rw [LinearMap.trace_conj', trace_diagMap, trace_diagMap] at this
  simpa [hd] using this.symm

/-- Example: the radial field has a zero of index zero at its centre. -/
theorem hasStandardZero_radial : ∀ p : EuclideanHalfSpace 3, 0 < p.1 0 → HasStandardZero (M := EuclideanHalfSpace 3)
      (fun q => WithLp.toLp 2 fun i : Fin 3 => 1 * (q.1 i - p.1 i)) p 0 := fun p hp => by
  simpa using hasStandardZero_linear hp 0

/-- Example: a linear zero of index one at negative height. -/
theorem isLowerSaddle_linear : ∀ p : EuclideanHalfSpace 3, 0 < p.1 0 → IsLowerSaddle (M := EuclideanHalfSpace 3)
      (fun q => WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < 1 then -1 else 1) * (q.1 i - p.1 i))
      (fun _ => -1) p := fun _ hp =>
  ⟨hasStandardZero_linear hp 1, by norm_num⟩

/-- Example: a linear zero of index two at positive height. -/
theorem isUpperSaddle_linear : ∀ p : EuclideanHalfSpace 3, 0 < p.1 0 → IsUpperSaddle (M := EuclideanHalfSpace 3)
      (fun q => WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < 2 then -1 else 1) * (q.1 i - p.1 i))
      (fun _ => 1) p := fun _ hp =>
  ⟨hasStandardZero_linear hp 2, by norm_num⟩

/-- Non-example: a sink is no upper saddle. -/
theorem not_isUpperSaddle_sink : ∀ p : EuclideanHalfSpace 3, 0 < p.1 0 → ¬ IsUpperSaddle (M := EuclideanHalfSpace 3)
      (fun q => WithLp.toLp 2 fun i : Fin 3 => (-1) * (q.1 i - p.1 i)) (fun _ => 1) p := fun _ _ h => by
  have := sum_eq_of_hasStandardZero h.1
  norm_num at this

theorem mfderiv_coord_halfSpace (q : EuclideanHalfSpace 3) (v : TangentSpace (𝓡∂ 3) q) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun r : EuclideanHalfSpace 3 => r.1 0) q v =
      (show EuclideanSpace ℝ (Fin 3) from v) 0 :=
  congrArg (fun L => L v) (((EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp q
      ((𝓡∂ 3).hasMFDerivAt (x := q))).mfderiv

/-- Example: the first coordinate increases along its unit vector. -/
theorem increasesAlong_coord : ∀ p : EuclideanHalfSpace 3, IncreasesAlong (M := EuclideanHalfSpace 3)
      (fun _ => !₂[1, 0, 0]) (fun q => q.1 0) {p} := fun p q _ _ => by
  exact lt_of_lt_of_eq
    (show (0 : ℝ) < (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 by simp)
    (mfderiv_coord_halfSpace q _).symm

end Saddles

section Extremum

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A height that increases along the field has no local maximum at a standard zero of index at
most two: it increases along the last coordinate axis. -/
theorem not_isLocalMax_of_hasStandardZero {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) {p : M} {k : ℕ} (hk : k ≤ 2)
    (h : HasStandardZero w p k)
    (hinc : ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q))) :
    ¬ IsLocalMax f p := by
  obtain ⟨hp, e, he, hpe, hw⟩ := h
  intro hmax
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ) with hv
  set G : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => f (e.symm ((𝓡∂ 3).symm y))
  set x₀ : EuclideanSpace ℝ (Fin 3) := (e p).1 with hx₀
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    (e.extend (𝓡∂ 3)).target ∩ interior (range (𝓡∂ 3))
  have hx₀U : U ∈ 𝓝 x₀ := by
    have hpi : x₀ ∈ interior (e.extend (𝓡∂ 3)).target :=
      e.mem_interior_extend_target (e.map_source hpe)
        ((NormalSide.isInteriorPoint_iff_of_mem_maximalAtlas (by simp) he hpe).1 hp)
    exact Filter.inter_mem (mem_interior_iff_mem_nhds.1 hpi)
      (isOpen_interior.mem_nhds (interior_mono e.extend_target_subset_range hpi))
  have hline : Continuous fun t : ℝ => x₀ + t • v := by fun_prop
  obtain ⟨T, hT, hTU⟩ : ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Icc 0 T, x₀ + t • v ∈ U := by
    obtain ⟨T, hT, hball⟩ := Metric.eventually_nhds_iff.1
      ((hline.tendsto' 0 x₀ (by simp)).eventually_mem hx₀U)
    exact ⟨T / 2, by positivity, fun t ht => hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])⟩
  have hG : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ G (x₀ + t • v) ∧
      (e.symm ((𝓡∂ 3).symm (x₀ + t • v)) ∈ e.source ∧
        (e (e.symm ((𝓡∂ 3).symm (x₀ + t • v)))).1 = x₀ + t • v) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hTU t ht
    have h1' : (𝓡∂ 3).symm (x₀ + t • v) ∈ e.target := by
      rw [e.extend_target] at h1
      exact h1.1
    have h3 : (e (e.symm ((𝓡∂ 3).symm (x₀ + t • v)))).1 = x₀ + t • v := by
      rw [e.right_inv h1']
      exact (𝓡∂ 3).right_inv (interior_subset h2)
    refine ⟨?_, e.map_target h1', h3⟩
    have hs := ((hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds h1'))
    rw [contMDiffAt_iff] at hs
    have h4 := hs.2
    simp only [extChartAt, chartAt_self_eq, mfld_simps] at h4
    rw [(𝓡∂ 3).right_inv (interior_subset h2)] at h4
    exact (h4.contDiffAt (mem_interior_iff_mem_nhds.1 h2)).differentiableAt (by simp)
  have hpos : ∀ t ∈ Ioo 0 T, 0 < fderiv ℝ G (x₀ + t • v) v := by
    intro t ht
    obtain ⟨hd, hqs, hqe⟩ := hG t (Ioo_subset_Icc_self ht)
    set q := e.symm ((𝓡∂ 3).symm (x₀ + t • v))
    set g : M → EuclideanSpace ℝ (Fin 3) := fun r => (e r).1
    have hgd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g q :=
      ((𝓡∂ 3).hasMFDerivAt.mdifferentiableAt).comp _
        (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
          (e.open_source.mem_nhds hqs)).mdifferentiableAt (by simp))
    have hwq : mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g q (w q) = t • v := by
      refine (hw q hqs).trans ?_
      ext i
      rw [hqe]
      fin_cases i <;> simp [hv, show ¬ (2 < k) by omega]
    have hne : w q ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hwq
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) hwq.symm
      simp [hv] at this
      exact ht.1.ne' this
    have hfg : f =ᶠ[𝓝 q] G ∘ g := by
      filter_upwards [e.open_source.mem_nhds hqs] with r hr
      show f r = f (e.symm ((𝓡∂ 3).symm ((𝓡∂ 3) (e r))))
      rw [(𝓡∂ 3).left_inv, e.left_inv hr]
    have hgq : g q = x₀ + t • v := hqe
    have hGg : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (G ∘ g) q =
        (fderiv ℝ G (x₀ + t • v)).comp (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g q) := by
      rw [← hgq] at hd
      rw [mfderiv_comp q hd.mdifferentiableAt hgd, mfderiv_eq_fderiv, hgq]
      rfl
    have hmul : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) =
        t * fderiv ℝ G (x₀ + t • v) v := by
      refine (congrArg (fun L => L (w q)) (hfg.mfderiv_eq.trans hGg)).trans ?_
      exact (congrArg (fderiv ℝ G (x₀ + t • v)) hwq).trans (map_smul _ _ _)
    have := hinc q hne
    rw [hmul] at this
    exact pos_of_mul_pos_right this ht.1.le
  have hder : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun t : ℝ => G (x₀ + t • v)) (fderiv ℝ G (x₀ + t • v) v) t := fun t ht => by
    refine (hG t ht).1.hasFDerivAt.comp_hasDerivAt_of_eq t ?_ rfl
    simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
  have hmono : StrictMonoOn (fun t : ℝ => G (x₀ + t • v)) (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hder t (Ioo_subset_Icc_self ht)).deriv]
    exact hpos t ht
  have hG0 : G x₀ = f p := by
    show f (e.symm ((𝓡∂ 3).symm ((𝓡∂ 3) (e p)))) = f p
    rw [(𝓡∂ 3).left_inv, e.left_inv hpe]
  have hlim : Filter.Tendsto (fun t : ℝ => e.symm ((𝓡∂ 3).symm (x₀ + t • v))) (𝓝[>] 0) (𝓝 p) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h1 : (𝓡∂ 3).symm x₀ = e p := (𝓡∂ 3).left_inv _
    have h2 : e.symm (e p) = p := e.left_inv hpe
    refine (e.symm.continuousAt (e.map_source hpe)).tendsto.congr (fun _ => rfl) |>.comp ?_
      |>.trans (by rw [h2])
    exact ((𝓡∂ 3).continuous_symm.comp hline).tendsto' 0 (e p) (by simp [h1])
  obtain ⟨t, ⟨ht0, htT⟩, hle⟩ :=
    ((Filter.eventually_iff_exists_mem.2 ⟨Ioo 0 T, Ioo_mem_nhdsGT hT, fun _ h => h⟩).and
      (hlim.eventually hmax)).exists
  have := hmono (left_mem_Icc.2 hT.le) ⟨ht0.le, htT.le⟩ ht0
  simp only [zero_smul, add_zero, hG0] at this
  exact absurd (show G (x₀ + t • v) ≤ f p from hle) (not_le.2 this)

end Extremum

/-- Non-example: a closed manifold, here `S¹ × S²` with the empty decoration, has no balanced
diagram: the height would have a maximum, where it cannot increase. -/
theorem isEmpty_balancedDiagram_closedReducible : IsEmpty (BalancedDiagram closedReducible) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨-, hf, -, hzero, hlow, hup, -, hinc, -⟩ := D.isGradientLike
  have hinc' : ∀ q, D.field q ≠ 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (D.field q)) :=
    fun q hq => hinc q (fun ⟨i, _⟩ => i.elim0) hq
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn
    (@univ_nonempty CircleSphere (Nonempty.intro ((1 : Circle),
      (⟨EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))))
    hf.continuous.continuousOn
  have hmax : IsLocalMax D.height q := Filter.Eventually.of_forall fun r => hq (mem_univ r)
  by_cases hw : D.field q = 0
  · rcases (hzero q).1 hw with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact not_isLocalMax_of_hasStandardZero hf one_le_two (hlow i).1 hinc' hmax
    · exact not_isLocalMax_of_hasStandardZero hf le_rfl (hup j).1 hinc' hmax
  · have h0 := Manifold.HalfSpace.mfderiv_eq_zero_of_isLocalExtr
      (BoundarylessManifold.isInteriorPoint (I := 𝓡∂ 3)) ((hf q).mdifferentiableAt (by simp))
      (Or.inr hmax)
    have := hinc' q hw
    rw [h0] at this
    exact lt_irrefl (0 : ℝ) this

/-- Every component of the boundary of a manifold with a balanced diagram contains an annulus, as
in a balanced sutured manifold. -/
theorem exists_annulus_of_boundary_component :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
      [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] (o : Manifold.Orientation (𝓡∂ 3) X)
      (γ : SuturedManifold o), Nonempty (BalancedDiagram γ) → ∀ x ∈ (𝓡∂ 3).boundary X,
        (connectedComponentIn ((𝓡∂ 3).boundary X) x ∩ γ.annuli).Nonempty :=
  fun _ _ _ _ _ _ _ _ ⟨D⟩ _ hx => connectedComponentIn_inter_annuli_nonempty D hx

/-- The components of the surface of a balanced diagram are those of the manifold. -/
theorem mem_component_surface_iff {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} {γ : SuturedManifold o} (D : BalancedDiagram γ)
    (p q : D.Surface) :
    D.inclusion q ∈ connectedComponent (D.inclusion p) ↔ q ∈ connectedComponent p :=
  ⟨mem_connectedComponent_of_inclusion D, fun h =>
    D.isEmbedding.continuous.image_connectedComponent_subset p (mem_image_of_mem _ h)⟩

section Properties

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A diagram of a sutured manifold with a suture has a surface, not the empty one. -/
theorem nonempty_surface_of_suture (hγ : 0 < γ.numAnnuli) (D : BalancedDiagram γ) :
    Nonempty D.Surface :=
  D.nonempty_surface_of_numAnnuli_pos hγ

/-- The circles of a diagram lie on its surface, at height zero in the interior of `M`. -/
theorem height_lower (D : BalancedDiagram γ) (i : Fin D.size) (z : Circle) :
    D.height (D.inclusion (D.lower i z)) = 0 :=
  (D.range_inclusion.subset (mem_range_self _)).2

/-- The field and the height determine the circles up to their parametrisation: two diagrams that
have them and a zero of index one in common have the same lower circle there. -/
theorem exists_homeomorph_lower {D D' : BalancedDiagram γ} {i : Fin D.size} {i' : Fin D'.size}
    (hf : D'.field = D.field) (hh : D'.height = D.height) (hi : D'.lowerZero i' = D.lowerZero i) :
    ∃ φ : Circle ≃ₜ Circle, ∀ z, D'.inclusion (D'.lower i' (φ z)) = D.inclusion (D.lower i z) := by
  have e := D.isEmbedding.comp (D.lower_isSmoothEmbedding i).isEmbedding
  have e' := D'.isEmbedding.comp (D'.lower_isSmoothEmbedding i').isEmbedding
  have hr : range (D.inclusion ∘ D.lower i) = range (D'.inclusion ∘ D'.lower i') := by
    rw [range_comp, range_comp, D.range_lower, D'.range_lower, D.range_inclusion,
      D'.range_inclusion, hf, hh, hi]
  refine ⟨e.toHomeomorph.trans ((Homeomorph.setCongr hr).trans e'.toHomeomorph.symm), fun z => ?_⟩
  exact congrArg Subtype.val (e'.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr hr (e.toHomeomorph z)))

/-- The circles of each family of a balanced diagram are pairwise disjoint, as the definition of a
diagram asks: trajectories from different zeros of one index do not meet. -/
theorem pairwise_disjoint_circles (D : BalancedDiagram γ) :
    (Pairwise fun i j => Disjoint (range (D.lower i)) (range (D.lower j))) ∧
      Pairwise fun i j => Disjoint (range (D.upper i)) (range (D.upper j)) :=
  ⟨D.lower_pairwise_disjoint, D.upper_pairwise_disjoint⟩

/-- The lower and upper circles have finitely many points in common. -/
theorem finite_crossings (D : BalancedDiagram γ) :
    (Manifold3.circleSet D.lower ∩ Manifold3.circleSet D.upper).Finite := by
  have := D.t2Space_surface
  exact FloerAnalysis.finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.transverse

/-- A manifold with a toral component has no balanced diagram. -/
theorem isEmpty_balancedDiagram_of_tori (h : γ.tori.Nonempty) : IsEmpty (BalancedDiagram γ) :=
  ⟨fun D => h.ne_empty D.tori_eq_empty⟩

/-- The height does not fall along a forward trajectory from the surface, so no such trajectory
tends to a zero of index one: the lower circles are met by the backward ones. -/
theorem not_tendsto_lowerZero_of_forward (D : BalancedDiagram γ) (i : Fin D.size)
    {c : ℝ → M} (hc : IsMIntegralCurveOn c D.field (Ici 0))
    (h0 : c 0 ∈ range D.inclusion) :
    ¬ Filter.Tendsto c Filter.atTop (𝓝 (D.lowerZero i)) := by
  obtain ⟨-, hf, -, -, hlow, -, ⟨-, hminus, hplus, -⟩, hinc, -⟩ := D.isGradientLike
  intro h
  refine not_lt.2 (hc.nonneg_of_tendsto_of_increases (hf.mdifferentiable (by simp)) one_pos
    (fun q hq hw => hinc q ?_ hw) (D.range_inclusion.subset h0).2.ge h) (hlow i).2
  rintro ⟨j, z, rfl | rfl⟩
  · exact hq.1.ne' (hminus _ ((γ.mem_rMinus_iff j _).2 le_rfl))
  · have : D.height (γ.collar j (z, 1)) = 1 := hplus _ ((γ.mem_rPlus_iff j _).2 le_rfl)
    linarith [hq.2]

/-- No component of the surface of a balanced diagram is closed. -/
theorem not_isCompact_component_surface (D : BalancedDiagram γ) (p : D.Surface) :
    ¬ IsCompact (connectedComponent p) :=
  D.not_isCompact_connectedComponent p

/-- No component of a manifold with a balanced diagram is closed. -/
theorem component_meets_boundary (D : BalancedDiagram γ) (x : M) :
    (connectedComponent x ∩ (𝓡∂ 3).boundary M).Nonempty :=
  connectedComponent_inter_boundary_nonempty D x

/-- A diagram all of whose regions reach the boundary of the surface is admissible. -/
theorem isAdmissible_of_all_outer (D : BalancedDiagram γ)
    (h : ∀ p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, p ∈ D.outerRegions) :
    D.IsAdmissible :=
  fun φ hφ _ y hy => hφ.2.1 y (h y hy.2)

/-- Along the vertical lines of an annulus the height of a gradient-like field rises. -/
theorem strictMonoOn_height_collar {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
    {a b : Fin d → M} (h : IsGradientLike γ w f a b) (i : Fin γ.numAnnuli) (z : Circle) :
    StrictMonoOn (fun t : ℝ => f (γ.collar i (z, t))) (Icc (-1) 1) := by
  obtain ⟨-, hf, -, hzero, hlow, hup, -, hinc, hbd⟩ := h
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun s : ℝ => γ.collar i (z, s) :=
    (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hf.continuous.comp hc.continuous).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  have hq : γ.collar i (z, t) ∈ (𝓡∂ 3).boundary M := γ.collar_subset i ⟨_, rfl⟩
  have hw : w (γ.collar i (z, t)) ≠ 0 := fun h0 => by
    refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_ hq
    rcases (hzero _).1 h0 with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hj ▸ (hlow j).1.1
    · exact hj ▸ (hup j).1.1
  have hedge : γ.collar i (z, t) ∉
      {p | ∃ j x, p = γ.collar j (x, -1) ∨ p = γ.collar j (x, 1)} := by
    rintro ⟨j, x, he⟩
    obtain rfl : i = j := by
      by_contra hij
      rcases he with he | he <;>
        exact disjoint_left.1 (γ.collar_disjoint hij) ⟨_, rfl⟩ ⟨_, he.symm⟩
    rcases he with he | he <;> have := congrArg Prod.snd ((γ.collar_isEmbedding i).injective he) <;>
      simp only at this <;> rw [this] at ht <;> exact absurd ht (by norm_num)
  obtain ⟨r, hr, hv⟩ := (hbd _).2.2 i z t (Ioo_subset_Icc_self ht) rfl
  have hd : deriv (fun s : ℝ => f (γ.collar i (z, s))) t = (show ℝ from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (γ.collar i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ))) := by
    have h1 := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp t ((hf (γ.collar i (z, t))).mdifferentiableAt (by simp))
        ((hc t).mdifferentiableAt (by simp)))
    rw [← fderiv_apply_one_eq_deriv]
    rw [mfderiv_eq_fderiv] at h1
    exact h1
  change (w (γ.collar i (z, t)) : EuclideanSpace ℝ (Fin 3)) =
    r • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) at hv
  rw [hd]
  refine pos_of_mul_pos_right (a := r) (lt_of_lt_of_eq (hinc _ hedge hw) ?_) hr.le
  rw [hv]
  exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (γ.collar i (z, t))).map_smul r _

/-- On the boundary of a sutured manifold without tori the height of a gradient-like field is zero
on the sutures and nowhere else. -/
theorem boundary_level_eq (hT : γ.tori = ∅) {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    {f : M → ℝ} {a b : Fin d → M} (h : IsGradientLike γ w f a b) :
    {q | q ∈ (𝓡∂ 3).boundary M ∧ f q = 0} = ⋃ i, range (γ.suture i) := by
  obtain ⟨-, hm, hp, hs⟩ := h.2.2.2.2.2.2.1
  ext q
  refine ⟨fun ⟨hq, h0⟩ => ?_, fun hq => ?_⟩
  · rw [γ.boundary_eq, hT, union_empty] at hq
    rcases hq with (hq | hq) | hq
    · simp [hp q hq] at h0
    · simp [hm q hq] at h0
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hq
      obtain rfl : t = 0 := (strictMonoOn_height_collar h i z).injOn (Ioo_subset_Icc_self ht)
        (by norm_num) (h0.trans (hs i z).symm)
      exact mem_iUnion.2 ⟨i, z, rfl⟩
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hq
    exact ⟨γ.collar_subset i ⟨_, rfl⟩, hs i z⟩

/-- The boundary of the surface of a balanced diagram consists of the sutures. -/
theorem closure_surface_inter_boundary (D : BalancedDiagram γ) :
    closure (range D.inclusion) ∩ (𝓡∂ 3).boundary M = ⋃ i, range (γ.suture i) := by
  rw [← boundary_level_eq D.tori_eq_empty D.isGradientLike]
  ext q
  refine ⟨fun ⟨hq, hb⟩ => ⟨hb, ?_⟩, fun ⟨hb, h0⟩ => ⟨?_, hb⟩⟩
  · exact closure_minimal (t := {q | D.height q = 0}) (D.range_inclusion.le.trans fun q hq => hq.2)
      (isClosed_eq D.isGradientLike.2.1.continuous continuous_const) hq
  · refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨U, -, -, hUN, -, K, -, hKU, -, -, -, y, hy, -⟩ := D.exists_slit_surface hb h0 hN
    exact ⟨y, hUN (hKU hy), hy.2⟩

end Properties

/-- Example: every diagram of the shell with the field of the crossed circles has the same lower
circle, run through once. -/
theorem exists_lower_determined :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ)
      (i : Fin D.size), Function.Injective (D.lower i) ∧
        ∀ (D' : BalancedDiagram γ) (i' : Fin D'.size), D'.field = D.field → D'.height = D.height →
          D'.lowerZero i' = D.lowerZero i → ∃ φ : Circle ≃ₜ Circle,
            ∀ z, D'.inclusion (D'.lower i' (φ z)) = D.inclusion (D.lower i z) :=
  ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, Shell.diagram 1 0 (by simp), (0 : Fin 1),
    ((Shell.diagram 1 0 (by simp)).lower_isSmoothEmbedding _).isEmbedding.injective,
    fun _ _ hf hh hi => exists_homeomorph_lower hf hh hi⟩

/-- On the ball every height of the vertical field is zero on the boundary exactly on the suture,
so that the suture bounds the surface. -/
theorem exists_field_boundary_level :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (w : ∀ q : X, TangentSpace (𝓡∂ 3) q),
        0 < γ.numAnnuli ∧ (∃ f, IsGradientLike γ (d := 0) w f Fin.elim0 Fin.elim0) ∧
          ∀ f, IsGradientLike γ (d := 0) w f Fin.elim0 Fin.elim0 →
            {q | q ∈ (𝓡∂ 3).boundary X ∧ f q = 0} = ⋃ i, range (γ.suture i) :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, ballFlow, Nat.one_pos, ⟨ballHeight, isGradientLike_ball⟩,
    fun _ h => boundary_level_eq rfl h⟩

end

end Sutured.Test
