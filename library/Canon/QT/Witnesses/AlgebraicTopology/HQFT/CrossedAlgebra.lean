import Canon.AlgebraicTopology.HQFT.CrossedAlgebra
import Canon.AlgebraicTopology.HQFT.CrossedAlgebra.Sanity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Trace

open Set Filter Topology Bundle
open scoped Manifold ContDiff
open scoped TensorProduct Real

noncomputable section

namespace QT.Witnesses
namespace HQFTCrossedAlgebra

open HQFT

/-- The single real number that determines a vector of `ℝ¹`. -/
def coord (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0

theorem smul_single_eq (x : EuclideanSpace ℝ (Fin 1)) :
    x 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = x := by
  have expansion := (EuclideanSpace.basisFun (Fin 1) ℝ).sum_repr x
  rw [Fin.sum_univ_one, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] at expansion
  exact expansion

theorem eq_zero_of_coord {x : EuclideanSpace ℝ (Fin 1)} (hx : coord x = 0) : x = 0 :=
  calc
    x = x 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := (smul_single_eq x).symm
    _ = (0 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
      rw [show x 0 = 0 from hx]
    _ = 0 := zero_smul ℝ _

theorem coord_ne_zero {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) : coord x ≠ 0 :=
  fun vanishes => hx (eq_zero_of_coord vanishes)

theorem continuous_coord : Continuous coord := by
  show Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0
  exact PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0

/-- An endomorphism of `ℝ¹` scales the coordinate by its determinant. -/
theorem coord_apply_eq_det_mul
    (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) :
    coord (A x) = LinearMap.det
      (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) * coord x := by
  -- the determinant is the only entry of the `1 × 1` matrix of `A`
  have entry : LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      A (EuclideanSpace.single 0 1) 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis,
      Matrix.det_unique, LinearMap.toMatrix_apply, Fin.default_eq_zero,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rfl
  calc
    coord (A x) =
        coord (A (x 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))) := by
      rw [smul_single_eq]
    _ = x 0 * A (EuclideanSpace.single 0 1) 0 := by
      rw [map_smul, coord, PiLp.smul_apply, smul_eq_mul]
    _ = LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) *
        coord x := by
      rw [entry]
      exact mul_comm _ _

/-- The real-number sign computation behind coherence of the chart signs. -/
theorem sign_aux {p q r s : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hq : q = s * r) (hpr : 0 < p * r) :
    0 < (if 0 < p then (1 : ℝ) else -1) * (if 0 < q then (1 : ℝ) else -1) * s := by
  subst hq
  rcases lt_or_gt_of_ne hp with hp | (hp : 0 < p)
  · rcases lt_or_gt_of_ne hr with hr | (hr : 0 < r)
    · rcases lt_or_gt_of_ne hs with hs | (hs : 0 < s)
      · rw [if_neg (not_lt.2 hp.le), if_pos (mul_pos_of_neg_of_neg hs hr)]
        linarith
      · rw [if_neg (not_lt.2 hp.le), if_neg (not_lt.2 (mul_neg_of_pos_of_neg hs hr).le)]
        linarith
    · exact absurd hpr (not_lt.2 (mul_neg_of_neg_of_pos hp hr).le)
  · rcases lt_or_gt_of_ne hr with hr | (hr : 0 < r)
    · exact absurd hpr (not_lt.2 (mul_neg_of_pos_of_neg hp hr).le)
    · rcases lt_or_gt_of_ne hs with hs | (hs : 0 < s)
      · rw [if_pos hp, if_neg (not_lt.2 (mul_neg_of_neg_of_pos hs hr).le)]
        linarith
      · rw [if_pos hp, if_pos (mul_pos hs hr)]
        linarith

theorem cast_ite_sign (P : Prop) [Decidable P] :
    ((((if P then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) : ℝ) = if P then (1 : ℝ) else -1 := by
  by_cases hP : P <;> simp [hP]

/-- The map `c(t) = exp(2πit)`, Turaev's standard parametrisation of the circle with its base
point and orientation. -/
def circleParam (x : ℝ) : Circle :=
  Circle.exp (2 * π * x)

theorem circleParam_zero : circleParam 0 = 1 := by rw [circleParam, mul_zero, Circle.exp_zero]

theorem circleParam_add (x y : ℝ) : circleParam (x + y) = circleParam x * circleParam y := by
  simp only [circleParam, mul_add, Circle.exp_add]

theorem circleParam_periodic : Function.Periodic circleParam 1 := by
  intro x
  simp only [circleParam, mul_add, mul_one, Circle.exp_add_two_pi]

theorem circleParam_injOn : InjOn circleParam (Ico 0 1) := fun x hx y hy hxy => by
  have hpos : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hmem : ∀ r : ℝ, r ∈ Ico (0 : ℝ) 1 → 2 * π * r ∈ Ico (0 : ℝ) (2 * π) := fun r hr =>
    ⟨mul_nonneg hpos.le hr.1, by nlinarith [mul_pos hpos (sub_pos.2 hr.2)]⟩
  have hexp : Circle.exp (2 * π * x) = Circle.exp (2 * π * y) := hxy
  have hangle := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith)
    (hmem x hx) (hmem y hy) hexp
  exact mul_left_cancel₀ hpos.ne' hangle

theorem circleParam_surjective : Function.Surjective circleParam := by
  intro w
  have hne : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨Complex.arg (w : ℂ) / (2 * π), ?_⟩
  rw [circleParam, mul_div_cancel₀ _ hne, Circle.exp_arg]

/-- `c` is of class `C^k` for each `k`. -/
theorem circleParam_contMDiff (k : WithTop ℕ∞) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) k circleParam := by
  have hlin : ContDiff ℝ k (fun x : ℝ => 2 * π * x) := contDiff_const.mul contDiff_id
  exact contMDiff_circleExp.comp (contMDiff_iff_contDiff.2 hlin)

theorem hasMFDerivAt_circleParam (x : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) circleParam x (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam x) := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) circleParam x :=
    (circleParam_contMDiff 1).mdifferentiableAt one_ne_zero
  exact hdiff.hasMFDerivAt

/-- The tangent vector `ċ(0)` at the base point, an element of `T₁S¹ = ℝ¹`. -/
def expGen : EuclideanSpace ℝ (Fin 1) := (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam 0) 1

attribute [local instance]
  finrank_real_complex_fact'

/-- The value at `0` of the derivative of `t ↦ exp(2πit)`, regarded as a `ℂ`-valued function of a
real variable. -/
def expDerivValue : ℂ :=
  Complex.exp (((2 * π * 0 : ℝ) : ℂ) * Complex.I) *
    (((2 * π * 1 : ℝ) : ℂ) * Complex.I)

theorem expDerivValue_ne_zero : expDerivValue ≠ 0 :=
  have speed : ((2 * π * 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero speed Complex.I_ne_zero)

theorem hasDerivAt_coe_circleParam : HasDerivAt
    (fun x : ℝ => ((circleParam x : Circle) : ℂ)) expDerivValue 0 := by
  have hangle : HasDerivAt (fun x : ℝ => ((2 * π * x : ℝ) : ℂ) * Complex.I)
      (((2 * π * 1 : ℝ) : ℂ) * Complex.I) 0 := by
    have hlin : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_mul (2 * π)
    exact hlin.ofReal_comp.mul_const Complex.I
  exact hangle.cexp

/-- The velocity `ċ(0)` does not vanish, since its image under the inclusion `S¹ → ℂ` is
`2πi ≠ 0`. -/
theorem expGen_ne_zero : expGen ≠ 0 := fun hzero => by
  have hsmooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun w : Circle => (w : ℂ)) := contMDiff_coe_sphere
  have hincl : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (circleParam 0) :=
    hsmooth.mdifferentiableAt one_ne_zero
  -- the image of `ċ(0)` vanishes by linearity
  have hnull :
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (circleParam 0)) expGen = 0 := by
    rw [hzero]
    exact (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ))
      (circleParam 0)).map_zero
  -- and the chain rule computes the same image as the derivative of the exponential
  have hchain := HasMFDerivAt.comp (0 : ℝ) hincl.hasMFDerivAt (hasMFDerivAt_circleParam 0)
  have hdirect : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun w : Circle => (w : ℂ)) ∘ circleParam) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight expDerivValue) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hasDerivAt_coe_circleParam.hasFDerivAt
  have hmaps := hchain.mfderiv.symm.trans hdirect.mfderiv
  have hval : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (circleParam 0)) expGen =
      (1 : ℝ) • expDerivValue :=
    DFunLike.congr_fun hmaps (1 : ℝ)
  rw [one_smul] at hval
  exact expDerivValue_ne_zero (hval.symm.trans hnull)

/-- The vector field on `S¹` obtained by left translation of `ċ(0)`: its value at `z` is
`d(L_z)₁ ċ(0)`, an element of `T_z S¹ = ℝ¹`. -/
def circleField (z : Circle) : EuclideanSpace ℝ (Fin 1) :=
  mulInvariantVectorField (I := 𝓡 1) (G := Circle) expGen z

/-- The translated field has no zeros, because `d(L_z)₁` has the left inverse `d(L_{z⁻¹})_z`. -/
theorem circleField_ne_zero (z : Circle) : circleField z ≠ 0 := by
  intro hzero
  have hL : ∀ b y : Circle, MDifferentiableAt (𝓡 1) (𝓡 1) (b * ·) y := fun b y =>
    (contMDiff_mul_left (I := 𝓡 1) (n := 1) (G := Circle) (a := b)).mdifferentiableAt one_ne_zero
  have hpush : mfderiv (𝓡 1) (𝓡 1) (z * ·) (1 : Circle) expGen = 0 := hzero
  have hback : mfderiv (𝓡 1) (𝓡 1) (z⁻¹ * ·) (z * 1)
      (mfderiv (𝓡 1) (𝓡 1) (z * ·) (1 : Circle) expGen) = 0 := by
    rw [hpush]
    exact map_zero _
  have hcomp : HasMFDerivAt (𝓡 1) (𝓡 1) ((z⁻¹ * ·) ∘ (z * ·)) (1 : Circle)
      ((mfderiv (𝓡 1) (𝓡 1) (z⁻¹ * ·) (z * 1)).comp (mfderiv (𝓡 1) (𝓡 1) (z * ·) 1)) :=
    HasMFDerivAt.comp (1 : Circle) (hL z⁻¹ (z * 1)).hasMFDerivAt (hL z 1).hasMFDerivAt
  have hid : HasMFDerivAt (𝓡 1) (𝓡 1) id (1 : Circle)
      ((mfderiv (𝓡 1) (𝓡 1) (z⁻¹ * ·) (z * 1)).comp (mfderiv (𝓡 1) (𝓡 1) (z * ·) 1)) :=
    hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y => (inv_mul_cancel_left z y).symm)
  have hmaps := hid.mfderiv
  rw [mfderiv_id] at hmaps
  have hgen := DFunLike.congr_fun hmaps expGen
  simp only [id_eq] at hgen
  exact expGen_ne_zero (hgen.trans hback)

/-- The velocity of `c` at time `x` is `d(L_{c(x)})₁ ċ(0)`, as one sees by taking the derivative
of `c(x + y) = c(x) c(y)` in `y` at `y = 0`. -/
theorem mfderiv_circleParam_one (x : ℝ) :
    (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam x) 1 = circleField (circleParam x) := by
  -- the right-hand side of the functional equation
  have htrans : HasMFDerivAt (𝓡 1) (𝓡 1) (circleParam x * ·) (circleParam 0)
      (mfderiv (𝓡 1) (𝓡 1) (circleParam x * ·) 1) := by
    rw [circleParam_zero]
    have hmul := contMDiff_mul_left (I := 𝓡 1) (n := 1) (G := Circle) (a := circleParam x)
    exact (hmul.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hprod : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) ((circleParam x * ·) ∘ circleParam) 0
      ((mfderiv (𝓡 1) (𝓡 1) (circleParam x * ·) 1).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam 0)) :=
    HasMFDerivAt.comp (0 : ℝ) htrans (hasMFDerivAt_circleParam 0)
  have hright : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (circleParam ∘ fun y : ℝ => x + y) 0
      ((mfderiv (𝓡 1) (𝓡 1) (circleParam x * ·) 1).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam 0)) :=
    hprod.congr_of_eventuallyEq (Eventually.of_forall fun y => circleParam_add x y)
  -- the left-hand side, a time shift followed by `c`
  have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => x + y) 0
      (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const_add_iff x).2 (hasFDerivAt_id 0))
  have hparam : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) circleParam (x + 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam x) := by
    rw [add_zero]
    exact hasMFDerivAt_circleParam x
  have hleft : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (circleParam ∘ fun y : ℝ => x + y) 0
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam x).comp (ContinuousLinearMap.id ℝ ℝ)) :=
    HasMFDerivAt.comp (0 : ℝ) hparam hshift
  have hmaps := hleft.mfderiv.symm.trans hright.mfderiv
  exact DFunLike.congr_fun hmaps (1 : ℝ)

/-- `circleField` packaged as a map from `S¹` to the total space of its tangent bundle. -/
def fieldSection (z : Circle) : TangentBundle (𝓡 1) Circle :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) z (circleField z)

/-- The value of the field at `q`, expressed in the coordinates of the preferred chart at `p`. -/
def fieldIn (p q : Circle) : EuclideanSpace ℝ (Fin 1) :=
  tangentCoordChange (𝓡 1) q p q (circleField q)

theorem fieldIn_self (p : Circle) : fieldIn p p = circleField p := by
  have hp := mem_extChartAt_source (I := 𝓡 1) p
  exact tangentCoordChange_self hp

theorem fieldIn_comp {p q : Circle} (hq : q ∈ (extChartAt (𝓡 1) p).source) :
    tangentCoordChange (𝓡 1) p q q (fieldIn p q) = circleField q := by
  have hself : q ∈ (extChartAt (𝓡 1) q).source := mem_extChartAt_source (I := 𝓡 1) q
  rw [fieldIn, tangentCoordChange_comp ⟨⟨hself, hq⟩, hself⟩, tangentCoordChange_self hself]

/-- The field in the coordinates at `p` is continuous at `p`. Indeed it is the fibre component of
the continuous section `fieldSection` under the trivialisation at `p`. -/
theorem continuousAt_fieldIn (p : Circle) : ContinuousAt (fieldIn p) p := by
  have hfibre : fieldIn p = Prod.snd ∘
      ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) p) ∘ fieldSection) := rfl
  have hsec : Continuous fieldSection := (contMDiff_mulInvariantVectorField
    (I := 𝓡 1) (G := Circle) expGen).continuous
  have hsource : fieldSection p ∈
      (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) p).source := by
    rw [Trivialization.mem_source]
    exact mem_chart_source _ _
  have htriv : ContinuousAt
      ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) p) ∘ fieldSection) p := by
    refine ContinuousAt.comp (f := fieldSection) (x := p) ?_ hsec.continuousAt
    refine (Trivialization.continuousOn _).continuousAt
      ((trivializationAt _ _ p).open_source.mem_nhds hsource)
  rw [hfibre]
  exact continuous_snd.continuousAt.comp htriv

/-- The sign attached to the preferred chart at `z`, namely that of the coordinate of
`d(L_z)₁ ċ(0)` in this chart. -/
def circleSign (z : Circle) : ℤˣ :=
  if 0 < coord (circleField z) then 1 else -1

/-- The orientation that `t ↦ exp(2πit)` induces on `S¹ ⊂ ℂ`, given by chart signs: the preferred
chart at `p` receives the sign of `d(L_p)₁ ċ(0)` in it. For coherence, take `q` close to `p`. By
continuity the field at `q`, in the coordinates at `p`, has the same sign as the field at `p`;
passing to the coordinates at `q` then multiplies it by the determinant of the coordinate
change. -/
def circleOrientation :
    ManifoldOrientation (𝓡 1) Circle where
  sign := circleSign
  eventually_coherent p := by
    have hp : coord (circleField p) ≠ 0 := coord_ne_zero (circleField_ne_zero p)
    have hcont : ContinuousAt (fun q => coord (circleField p) * coord (fieldIn p q)) p :=
      continuousAt_const.mul (continuous_coord.continuousAt.comp (continuousAt_fieldIn p))
    have hpos : 0 < coord (circleField p) * coord (fieldIn p p) := by
      rw [fieldIn_self]
      exact mul_self_pos.2 hp
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 1) p, hcont.eventually (lt_mem_nhds hpos)]
      with q hq hsame
    have hchange : coord (circleField q) =
        LinearMap.det (tangentCoordChange (𝓡 1) p q q :
          EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) * coord (fieldIn p q) := by
      rw [← fieldIn_comp hq]
      exact coord_apply_eq_det_mul _ _
    -- both factors are nonzero because their product is
    have hne := coord_ne_zero (circleField_ne_zero q)
    rw [hchange] at hne
    simp only [cast_ite_sign, circleSign, Int.cast_mul, Units.val_mul]
    exact sign_aux hp (right_ne_zero_of_mul hne) (left_ne_zero_of_mul hne) hchange hsame

/-- The circle `S¹`, oriented as above and pointed at `1`, as a closed pointed `1`-manifold. -/
def pointedCircle :
    PointedClosedManifold.{0} 1 where
  M := Circle
  orientation := circleOrientation
  basepoints := {1}
  existsUnique_basepoint z := by
    refine ⟨1, ⟨Set.mem_singleton 1, ?_⟩, fun q hq => hq.1⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ 1

/-- The pointed circle together with the identity `S¹ → S¹ = K(ℤ, 1)` as characteristic map.
This `(S¹, 1)`-manifold represents the generator of `π₁(S¹) = ℤ`. -/
def circleX :
    HQFT.XManifold.{0} Circle 1 1 :=
  { pointedCircle with
    charMap := ContinuousMap.id Circle
    charMap_basepoint := fun _ hq => hq }

/-- The parametrisation `c` is orientation-preserving: the velocity `ċ(t) = d(L_{c(t)})₁ ċ(0)`
and the chart at `c(t)` carry the same sign. -/
theorem circleParam_orientation (s : ℝ) : 0 <
    ((circleSign (circleParam s) : ℤ) : ℝ) * (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam s) 1 0 := by
  rw [mfderiv_circleParam_one]
  change 0 < ((circleSign (circleParam s) : ℤ) : ℝ) * coord (circleField (circleParam s))
  have hnz : coord (circleField (circleParam s)) ≠ 0 := coord_ne_zero (circleField_ne_zero _)
  rw [circleSign, cast_ite_sign]
  split_ifs with hsign
  · rwa [one_mul]
  · have hneg := lt_of_le_of_ne (not_lt.1 hsign) hnz
    linarith

/-- The map `c(t) = exp(2πit)` as an oriented based parametrisation, in Turaev's sense, of the
standard circle `(S¹, 1)` (§4.5, where a connected 1-dimensional X-manifold has an underlying
pointed oriented circle; §5.2, Step 1). -/
def circleParamX :
    circleX.CircleParam :=
  { toFun := circleParam, contMDiff := circleParam_contMDiff ∞
    periodic := circleParam_periodic, injOn := circleParam_injOn
    surjective := circleParam_surjective, orientation := circleParam_orientation
    basepoint_mem := by
      change circleParam 0 ∈ ({1} : Set Circle)
      exact Set.mem_singleton_iff.2 circleParam_zero }

/-- Pointwise, the loop attached to the standard parametrisation is `t ↦ exp(2πit)`, the loop
generating `π₁(S¹, 1)`. -/
theorem circleParamX_loop_apply (s : unitInterval) : circleParamX.loop s =
    Circle.exp (2 * π * (s : ℝ)) :=
  rfl

/-- The crossed algebra of the trivial group given by the ground ring: `L = L₁ = ℚ` with
`η(a, b) = a b` and the trivial action (the crossed π-algebra `K` of Turaev §3.1 at `π = 1`). -/
def groundRing :
    CrossedGroupAlgebraCat.{0} Unit ℚ where
  carrier := ℚ
  grading _ := ⊤
  form := LinearMap.mul ℚ ℚ
  action := 1
  isCrossed :=
    { independent := iSupIndep_subsingleton _, iSup_eq_top := iSup_const
      one_mem := Submodule.mem_top
      mul_mem _ _ _ _ _ _ := Submodule.mem_top
      projective _ := inferInstance
      finite := fun _ => inferInstance
      isSymm := ⟨fun x y => by simp [mul_comm]⟩
      orthogonal := fun _ _ hne => absurd (Subsingleton.elim _ _) hne
      isPerfPair := fun _ => by
        have hinj : Function.Injective (LinearMap.mul ℚ ℚ) := by
          intro x y hxy
          have hone := LinearMap.congr_fun hxy 1
          simpa only [LinearMap.mul_apply', mul_one] using hone
        have hsurj : Function.Surjective (LinearMap.mul ℚ ℚ) := by
          intro φ
          refine ⟨φ 1, LinearMap.ext_ring ?_⟩
          simp only [LinearMap.mul_apply', mul_one]
        have hbij : Function.Bijective (LinearMap.mul ℚ ℚ) := ⟨hinj, hsurj⟩
        have hperf := LinearMap.IsPerfPair.of_bijective _ hbij
        exact LinearMap.IsPerfPair.congr
          (LinearMap.mul ℚ ℚ) Submodule.topEquiv Submodule.topEquiv _ (by ext; simp)
      assoc := fun x y z => by simp [mul_assoc]
      map_mem _ _ _ _ := Submodule.mem_top
      form_map := fun _ _ _ => by simp
      map_eq_self _ _ _ := by simp
      map_mul_eq := fun _ _ x y _ _ => by simp [mul_comm]
      trace_eq := by
        intro α β c _ _ _ _ _ h₁ h₂
        cases α
        cases β
        congr 1 }

theorem groundRing_discMinusValue (q : ℚ) :
    groundRing.discMinusValue q = q := by
  change q * 1 = q
  exact mul_one q

/-- The trivial HQFT over the point: every module `A_M` is `ℚ`, and every `f_#` and every `τ(W)`
is the identity map. -/
def trivialHQFTUnit :
    HQFT.{0} Unit () 1 ℚ where
  space _ := ModuleCat.of ℚ ℚ
  act _ := LinearEquiv.refl ℚ ℚ
  τ _ := LinearMap.id
  projective := fun _ => inferInstanceAs (Module.Projective ℚ ℚ)
  finite := fun _ => inferInstanceAs (Module.Finite ℚ ℚ)
  act_comp _ _ _ _ := rfl
  act_isotopic _ _ _ := rfl
  tensorIso := fun _ => (TensorProduct.lid ℚ ℚ).symm
  tensorIso_natural := fun _ _ _ _ _ _ _ => by
    ext
    simp only [LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.comp_id,
      LinearMap.id_comp, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply]
  tensorIso_swap _ _ _ _ := by
    ext
    simp
  tensorIso_assoc _ _ _ _ _ _ _ := by
    ext
    simp
  unitIso := fun _ _ => LinearEquiv.refl ℚ ℚ
  tensorIso_unit_right _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.lid_symm_apply,
      TensorProduct.map_id, LinearMap.id_apply, TensorProduct.rid_tmul, one_smul]
  tensorIso_unit_left _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.lid_symm_apply,
      TensorProduct.map_id, LinearMap.id_apply, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  τ_natural _ := rfl
  τ_disjointUnion _ := by
    ext
    simp only [TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp, LinearEquiv.coe_coe,
      TensorProduct.lid_symm_apply]
  τ_gluing _ _ := rfl
  τ_cylinder _ := rfl
  τ_homotopy := fun _ _ _ _ _ _ _ _ _ => rfl

/-- The one-point space is a `K(1, 1)`: it is its own contractible cover via the identity. -/
theorem isEilenbergMacLaneOne_unit :
    IsEilenbergMacLaneOne Unit Unit where
  pathConnectedSpace := inferInstanceAs (PathConnectedSpace Unit)
  nonempty_mulEquiv p := by
    have := uniqueOfSubsingleton (1 : FundamentalGroup Unit p)
    exact Nonempty.intro MulEquiv.ofUnique
  exists_contractible_cover := ⟨Unit, inferInstance, id,
    .of_discreteTopology id, inferInstance⟩

/-- The identity of `ℚ`, seen as the state map `A_M → L` of the degenerate realisation. -/
def stateMapUnit (N : XManifold.{0} Unit () 1) : trivialHQFTUnit.space N →ₗ[ℚ]
    groundRing.carrier where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A degenerate realisation: over the point `X = Unit = K(1, 1)`, the trivial HQFT realises the
ground ring `ℚ = L₁` of the trivial group. Each circle is assigned `ℚ = L₁`, and each state map is
the identity. It is degenerate because the target is `Unit`; the realisation for a nontrivial `π`
is Turaev's Theorem 4.1 (§5.2, Steps 1–9), which is not constructed here. -/
def realizationUnit :
    groundRing.Realization.{0} Unit () :=
  { trivialHQFTUnit with
    isEilenbergMacLaneOne :=
      isEilenbergMacLaneOne_unit
    fundamentalGroupEquiv :=
      haveI trivialLoops := uniqueOfSubsingleton (1 : FundamentalGroup Unit ())
      MulEquiv.ofUnique
    stateMap := fun N _ => stateMapUnit N
    stateMap_injective := fun _ _ _ _ hxy => hxy
    range_stateMap := fun N _ => by
      change LinearMap.range (stateMapUnit N) = ⊤
      exact LinearMap.range_eq_top.2 fun x => ⟨x, rfl⟩
    stateMap_act := by
      intros
      exact LinearMap.ext fun _ => rfl
    τ_discPlus := by
      intros
      rfl
    τ_discMinus := by
      intros
      rename_i x
      exact (mul_one (@id ℚ x)).symm
    τ_annulus := by
      intros
      rename_i x
      exact (AlgEquiv.one_apply (@id ℚ x)).symm
    τ_pants := by
      intros
      rfl }

/-- Any map whose domain is empty is a closed embedding. -/
theorem isClosedEmbedding_of_isEmpty {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [IsEmpty E] (g : E → F) :
    IsClosedEmbedding g := by
  refine .of_continuous_injective_isClosedMap (continuous_iff_continuousAt.2 isEmptyElim)
    (fun a => isEmptyElim a) fun s _ => ?_
  rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
  exact isClosed_empty

/-- The empty set as a pointed closed `1`-manifold. -/
def emptyPointedOne :
    PointedClosedManifold.{0} 1 :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) PEmpty.{1} :=
    ChartedSpace.empty _ _
  { M := PEmpty.{1}
    orientation := ⟨fun x => x.elim, fun x => x.elim⟩
    basepoints := ∅
    existsUnique_basepoint := fun x => x.elim }

/-- The empty set as an X-surface with target `(S¹, 1)`. -/
def emptyXSurface :
    XSurface.{0} Circle 1 :=
  letI : ChartedSpace (EuclideanHalfSpace 2) PEmpty.{1} :=
    ChartedSpace.empty _ _
  haveI noPoints : IsEmpty emptyPointedOne.M :=
    inferInstanceAs (IsEmpty PEmpty)
  { W := PEmpty.{1}
    orientation := ⟨fun x => x.elim, fun x => x.elim⟩
    base₀ := emptyPointedOne
    base₁ := emptyPointedOne
    incl₀ := fun x => PEmpty.elim x
    incl₁ := fun x => PEmpty.elim x
    isClosedEmbedding₀ := isClosedEmbedding_of_isEmpty _, contMDiff₀ := fun x => PEmpty.elim x
    isClosedEmbedding₁ := isClosedEmbedding_of_isEmpty _, contMDiff₁ := fun x => PEmpty.elim x
    disjoint_range := Set.disjoint_left.2 fun x => PEmpty.elim x
    range_union := Set.ext fun x => PEmpty.elim x
    orientation₀ := fun x => PEmpty.elim x
    orientation₁ := fun x => PEmpty.elim x
    charMap := ContinuousMap.const _ 1
    charMap_basepoint₀ := fun x => PEmpty.elim x
    charMap_basepoint₁ := fun x => PEmpty.elim x }

/-- A degenerate splitting system: no loops at all, on the empty X-surface (in Turaev §5.2,
Step 8, the empty family splits `∅`). A non-degenerate example would require a non-degenerate
X-surface. -/
def emptySplittingSystem :
    emptyXSurface.SplittingSystem where
  N := 0
  loop := Fin.elim0
  isEmbedding := fun k => k.elim0
  range_subset_interior := fun k => k.elim0
  pairwise_disjoint := fun k => k.elim0
  isPiece := fun x => PEmpty.elim x

end HQFTCrossedAlgebra

namespace AlgebraicTopology.HQFT.CrossedAlgebra

open _root_.HQFT
open _root_.CrossedGroupAlgebra FundamentalGroup

section GroupRing

variable {G : Type*} [Group G]
variable {K : Type*} [Field K]

/-- The projective trace agrees with Mathlib's trace for free modules of finite rank. -/
theorem projectiveTrace_eq_trace (V : Type*) [AddCommGroup V] [Module K V]
    [Module.Free K V] [Module.Finite K V] :
    LinearMap.projectiveTrace K V = LinearMap.trace K V := by
  rw [LinearMap.trace_eq_contract']
  rfl

/-- Under the induced inner product, `a · α` and `b · α⁻¹` pair to `η a b`. -/
theorem inducedForm_single_inv (B : LinearMap.BilinForm K K) (g : G) (r s : K) :
    inducedForm B G (MonoidAlgebra.single g r) (MonoidAlgebra.single g⁻¹ s) = B r s := by
  simp [inducedForm]

/-- Acting by `β` conjugates the group element: `a · α` goes to `a · βαβ⁻¹`. -/
theorem action_single (k g : G) (r : K) : groupAlgebraAction K K G k
    (MonoidAlgebra.single g r) = MonoidAlgebra.single (k * g * k⁻¹) r := by
  simp [MulAut.conj_apply, groupAlgebraAction]

/-- Axiom (3.2.3) for `K[G]`: if `x ∈ K·α` and `y ∈ K·β`, then `φβ(x) y = y x`. -/
theorem groupAlgebraAction_mul_eq {g k : G} {p q : MonoidAlgebra K G}
    (hp : p ∈ MonoidAlgebra.grade K G g) (hq : q ∈ MonoidAlgebra.grade K G k) :
    groupAlgebraAction K K G k p * q = q * p := by
  rcases LinearMap.mem_range.1 hp with ⟨r, rfl⟩
  rcases LinearMap.mem_range.1 hq with ⟨s, rfl⟩
  simp only [MonoidAlgebra.lsingle_apply, groupAlgebraAction, MonoidHom.coe_comp,
    Function.comp_apply, MonoidAlgebra.domCongrAut_apply,
    MonoidAlgebra.domCongr_single, MulAut.conj_apply,
    MonoidAlgebra.single_mul_single, inv_mul_cancel_right, mul_comm r s]

/-- Values of the induced form of `K[G]` on multiples of group elements: `η (a · α, b · β)` is
`a b` when `α β = 1` and `0` otherwise. -/
theorem inducedForm_mul_single [DecidableEq G] (g k : G) (r s : K) :
    inducedForm (LinearMap.mul K K) G (MonoidAlgebra.single g r) (MonoidAlgebra.single k s) =
      if g * k = 1 then r * s else 0 := by
  split_ifs with hgk
  · rw [eq_inv_of_mul_eq_one_right hgk, inducedForm_single_inv, LinearMap.mul_apply']
  · have hne : g⁻¹ ≠ k := fun e => hgk (by rw [← e, mul_inv_cancel])
    simp [inducedForm, hne]

/-- For `K[G]`, the induced form of `x` and `y` reads off the coefficient of `1` in `x y`. -/
theorem inducedForm_mul_apply (p q : MonoidAlgebra K G) :
    inducedForm (LinearMap.mul K K) G p q = (p * q).coeff 1 := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero =>
    simp [MonoidAlgebra.coeff_zero]
  | add u v hu hv => simp [add_mul, MonoidAlgebra.coeff_add, hu, hv]
  | single g r =>
    induction q using MonoidAlgebra.induction_linear with
    | zero =>
      simp [MonoidAlgebra.coeff_zero]
    | add u v hu hv => simp [mul_add, MonoidAlgebra.coeff_add, hu, hv]
    | single k s =>
      rw [MonoidAlgebra.single_mul_single, inducedForm_mul_single,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The products `x y` and `y x` have the same coefficient at `1`. -/
theorem coeff_one_mul_comm (p q : MonoidAlgebra K G) :
    (p * q).coeff 1 = (q * p).coeff 1 := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero =>
    simp [MonoidAlgebra.coeff_zero]
  | add u v hu hv => simp [add_mul, mul_add, MonoidAlgebra.coeff_add, hu, hv]
  | single g r =>
    induction q using MonoidAlgebra.induction_linear with
    | zero =>
      simp [MonoidAlgebra.coeff_zero]
    | add u v hu hv => simp [add_mul, mul_add, MonoidAlgebra.coeff_add, hu, hv]
    | single k s =>
      rw [← inducedForm_mul_apply, ← inducedForm_mul_apply, inducedForm_mul_single,
        inducedForm_mul_single, mul_comm s r]
      refine if_congr ?_ rfl rfl
      exact mul_eq_one_comm

omit [Group G] in
/-- The map `a ↦ a · α` from `K` to `K[G]` is one-to-one. -/
theorem lsingle_injective (g : G) :
    Function.Injective (MonoidAlgebra.lsingle (R := K) (S := K) g) := by
  have hcoeff := (MonoidAlgebra.coeffLinearEquiv K (S := K) (M := G)).symm.injective
  exact hcoeff.comp (Finsupp.single_injective g)

/-- The linear isomorphism of `K` with the homogeneous piece `K · α` of `K[G]`. -/
def gradeEquiv (g : G) :
    K ≃ₗ[K] MonoidAlgebra.grade K (A := K) G g :=
  LinearEquiv.ofInjective _ (lsingle_injective g)

instance (g : G) :
    Module.Free K (MonoidAlgebra.grade K (A := K) G g) :=
  Module.Free.of_equiv (gradeEquiv g)

instance (g : G) :
    Module.Finite K (MonoidAlgebra.grade K (A := K) G g) :=
  Module.Finite.equiv (gradeEquiv g)

/-- Each homogeneous piece `K · α` of the group ring is one-dimensional. -/
theorem finrank_grade (g : G) :
    Module.finrank K (MonoidAlgebra.grade K (A := K) G g) = 1 :=
  (gradeEquiv g).finrank_eq.symm.trans (Module.finrank_self K)

/-- The decomposition of `K[G]` into the lines `Lα = K · α` makes it a `G`-algebra. -/
theorem groupRing_isGroupGradedAlgebra : IsGroupGradedAlgebra
    (MonoidAlgebra.grade K (A := K) G) := by
  -- carry the coordinate lines of `G →₀ K` over to the group ring
  let e : (G →₀ K) ≃ₗ[K] MonoidAlgebra K G :=
    (MonoidAlgebra.coeffLinearEquiv K (S := K) (M := G)).symm
  have piece_eq : ∀ g : G, MonoidAlgebra.grade K (A := K) G g =
      (LinearMap.range (Finsupp.lsingle (R := K) (M := K) g)).map e.toLinearMap :=
    fun _ => LinearMap.range_comp _ _
  have lines_indep : iSupIndep (MonoidAlgebra.grade K (A := K) G) := by
    rw [show MonoidAlgebra.grade K (A := K) G = _ from funext piece_eq]
    exact e.toLinearMap.iSupIndep_map e.injective (iSupIndep_range_lsingle G K K)
  have lines_span : ⨆ g, MonoidAlgebra.grade K (A := K) G g = ⊤ := by
    rw [iSup_congr piece_eq, ← Submodule.map_iSup, Finsupp.iSup_lsingle_range,
      Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  refine
    { independent := lines_indep
      iSup_eq_top := lines_span
      one_mem := LinearMap.mem_range.mpr ⟨(1 : K), rfl⟩
      mul_mem := fun _ _ _ _ hp hq => ?_
      projective := fun g => Module.Projective.of_equiv (gradeEquiv g)
      finite := fun g => Module.Finite.equiv (gradeEquiv g) }
  rcases LinearMap.mem_range.1 hp with ⟨r, rfl⟩
  rcases LinearMap.mem_range.1 hq with ⟨s, rfl⟩
  exact LinearMap.mem_range.2 ⟨r * s, by simp⟩

/-- The induced form turns the `G`-algebra `K[G]` into a Frobenius `G`-algebra. -/
theorem groupRing_isGroupGradedFrobenius : IsGroupGradedFrobenius
    (MonoidAlgebra.grade K (A := K) G) (inducedForm (LinearMap.mul K K) G) := by
  classical
  -- multiplication of the field is a perfect pairing of `K` with itself
  have mul_bij : Function.Bijective (LinearMap.mul K K) :=
    ⟨fun r s hrs => by simpa using LinearMap.congr_fun hrs 1,
      fun l => ⟨l 1, LinearMap.ext_ring (by simp)⟩⟩
  have perfect := LinearMap.IsPerfPair.of_bijective _ mul_bij
  have graded : IsGroupGradedAlgebra (MonoidAlgebra.grade K (A := K) G) :=
    groupRing_isGroupGradedAlgebra
  refine
    { graded with
      isSymm := ⟨fun u v => ?_⟩
      orthogonal := fun g k hgk p hp q hq => ?_
      isPerfPair := fun g => ?_
      assoc := fun u v w => by rw [inducedForm_mul_apply, inducedForm_mul_apply, mul_assoc] }
  · exact (inducedForm_mul_apply u v).trans
      ((coeff_one_mul_comm u v).trans (inducedForm_mul_apply v u).symm)
  · rcases LinearMap.mem_range.1 hp with ⟨r, rfl⟩
    rcases LinearMap.mem_range.1 hq with ⟨s, rfl⟩
    rw [MonoidAlgebra.lsingle_apply, MonoidAlgebra.lsingle_apply]
    exact (inducedForm_mul_single g k r s).trans (if_neg hgk)
  · refine LinearMap.IsPerfPair.congr (LinearMap.mul K K) (gradeEquiv g).symm
      (gradeEquiv g⁻¹).symm _ ?_
    ext
    change inducedForm (LinearMap.mul K K) G
      (MonoidAlgebra.single g 1) (MonoidAlgebra.single g⁻¹ 1) = 1 * 1
    exact (inducedForm_mul_single g g⁻¹ 1 1).trans (if_pos (mul_inv_cancel g))

/-- Conjugating the basis of `K[G]` leaves the coefficient of `1` unchanged. -/
theorem coeff_one_action (k : G) (p : MonoidAlgebra K G) :
    (groupAlgebraAction K K G k p).coeff 1 = p.coeff 1 := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero =>
    simp [MonoidAlgebra.coeff_zero]
  | add u v hu hv => simp [MonoidAlgebra.coeff_add, hu, hv]
  | single g r =>
    have conj_iff : k * g * k⁻¹ = 1 ↔ g = 1 := by simp
    rw [action_single, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr conj_iff rfl rfl

/-- For `c = r · gkg⁻¹k⁻¹`, the endomorphism `a ↦ c φₖ(a)` of `K · g` on the left of (3.2.4) is
the scalar `r`. -/
theorem restrict_left_eq (g k : G) (r : K)
    (stable : ∀ p ∈ MonoidAlgebra.grade K (A := K) G g,
      MonoidAlgebra.lsingle (R := K) (S := K) (g * k * g⁻¹ * k⁻¹) r *
        groupAlgebraAction K K G k p ∈ MonoidAlgebra.grade K (A := K) G g) :
    (LinearMap.mulLeft K
        (MonoidAlgebra.lsingle (R := K) (S := K) (g * k * g⁻¹ * k⁻¹) r) ∘ₗ
      (groupAlgebraAction K K G k).toLinearMap).restrict stable = r • LinearMap.id := by
  have word : g * k * g⁻¹ * k⁻¹ * (k * g * k⁻¹) = g := by group
  refine LinearMap.ext fun v => Subtype.ext ?_
  obtain ⟨s, hs⟩ := LinearMap.mem_range.1 v.2
  change MonoidAlgebra.lsingle (R := K) (S := K) (g * k * g⁻¹ * k⁻¹) r *
      groupAlgebraAction K K G k (v : MonoidAlgebra K G) = r • (v : MonoidAlgebra K G)
  rw [← hs]
  simp only [MonoidAlgebra.lsingle_apply, action_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.smul_single', word]

/-- For `c = r · gkg⁻¹k⁻¹`, the endomorphism `b ↦ φ_{g⁻¹}(c b)` of `K · k` on the right of (3.2.4)
is the scalar `r`. -/
theorem restrict_right_eq (g k : G) (r : K)
    (stable : ∀ q ∈ MonoidAlgebra.grade K (A := K) G k,
      groupAlgebraAction K K G g⁻¹
        (MonoidAlgebra.lsingle (R := K) (S := K) (g * k * g⁻¹ * k⁻¹) r * q) ∈
          MonoidAlgebra.grade K (A := K) G k) :
    ((groupAlgebraAction K K G g⁻¹).toLinearMap ∘ₗ LinearMap.mulLeft K
        (MonoidAlgebra.lsingle (R := K) (S := K) (g * k * g⁻¹ * k⁻¹) r)).restrict stable =
      r • LinearMap.id := by
  have word : g⁻¹ * (g * k * g⁻¹ * k⁻¹ * k) * g⁻¹⁻¹ = k := by group
  refine LinearMap.ext fun v => Subtype.ext ?_
  obtain ⟨s, hs⟩ := LinearMap.mem_range.1 v.2
  change groupAlgebraAction K K G g⁻¹
      (MonoidAlgebra.lsingle (R := K) (S := K) (g * k * g⁻¹ * k⁻¹) r *
        (v : MonoidAlgebra K G)) = r • (v : MonoidAlgebra K G)
  rw [← hs]
  simp only [MonoidAlgebra.lsingle_apply, MonoidAlgebra.single_mul_single, action_single,
    MonoidAlgebra.smul_single', word]

/-- Since `K · g` has rank one, the scalar endomorphism `r` of it has projective trace `r`. -/
theorem projectiveTrace_smul_id (g : G)
    [Module.Finite K (MonoidAlgebra.grade K (A := K) G g)]
    [Module.Projective K (MonoidAlgebra.grade K (A := K) G g)] (r : K) :
    LinearMap.projectiveTrace K (MonoidAlgebra.grade K (A := K) G g)
      (r • LinearMap.id) = r := by
  rw [projectiveTrace_eq_trace, map_smul, LinearMap.trace_id, finrank_grade, Nat.cast_one,
    smul_eq_mul, mul_one]

variable (K G) in
/-- The group ring `K[G]` as a crossed `G`-algebra (Turaev, end of §3.2): the pieces are
`Lα = K · α`, the form is `η (a, b) = (a b)₁`, and `G` acts by conjugating the basis. -/
theorem groupRing_isCrossedGroupAlgebra : IsCrossedGroupAlgebra
    (MonoidAlgebra.grade K (A := K) G)
    (inducedForm (LinearMap.mul K K) G) (groupAlgebraAction K K G) := by
  have frobenius : IsGroupGradedFrobenius (MonoidAlgebra.grade K (A := K) G)
      (inducedForm (LinearMap.mul K K) G) := groupRing_isGroupGradedFrobenius
  refine
    { frobenius with
      map_mem := fun k g p hp => ?_
      form_map := fun k p q => ?_
      map_eq_self := fun k p hp => ?_
      map_mul_eq := fun g k p q hp hq => groupAlgebraAction_mul_eq hp hq
      trace_eq := fun g k c hc _ _ _ _ _ _ => ?_ }
  · rcases LinearMap.mem_range.1 hp with ⟨r, rfl⟩
    exact LinearMap.mem_range.2 ⟨r, by simp only [MonoidAlgebra.lsingle_apply, action_single]⟩
  · rw [inducedForm_mul_apply, inducedForm_mul_apply, ← map_mul, coeff_one_action]
  · rcases LinearMap.mem_range.1 hp with ⟨r, rfl⟩
    simp only [MonoidAlgebra.lsingle_apply, action_single, mul_inv_cancel_right]
  · -- both sides are the same scalar on a line
    rcases LinearMap.mem_range.1 hc with ⟨r, rfl⟩
    rw [restrict_left_eq, projectiveTrace_smul_id, restrict_right_eq, projectiveTrace_smul_id]

end GroupRing

/-- The Laurent polynomials `ℚ[ℤ]` as a crossed `ℤ`-algebra (Turaev, end of §3.2; it is also the
`L^θ` of §3.3 for the trivial cocycle). Here `L_n = ℚ · tⁿ`, the form `η (a, b)` reads off the
coefficient of `1` in `a b`, and the conjugation action is trivial. -/
def laurentCrossed :
    CrossedGroupAlgebraCat.{0} (Multiplicative ℤ) ℚ where
  carrier :=
    MonoidAlgebra ℚ (Multiplicative ℤ)
  grading :=
    MonoidAlgebra.grade ℚ (A := ℚ) (Multiplicative ℤ)
  form :=
    inducedForm (LinearMap.mul ℚ ℚ) (Multiplicative ℤ)
  action :=
    groupAlgebraAction ℚ ℚ (Multiplicative ℤ)
  isCrossed :=
    groupRing_isCrossedGroupAlgebra (Multiplicative ℤ) ℚ

/-- The subgroup `2πℤ ⊆ ℝ`, which is the deck group of `Circle.exp : ℝ → S¹`, is isomorphic
to `ℤ`. -/
def zmultiplesTwoPiEquivInt :
    AddSubgroup.zmultiples (2 * π) ≃+ ℤ :=
  ((AddMonoidHom.ofInjective (f := zmultiplesHom ℝ (2 * π)) fun m n hmn => by
      simpa [zmultiplesHom_apply, Real.pi_ne_zero] using hmn).trans <|
    AddEquiv.addSubgroupCongr <| AddSubgroup.range_zmultiplesHom (2 * π)).symm

/-- The isomorphism `π₁(S¹, z) ≅ ℤ` given by monodromy in the universal cover
`Circle.exp : ℝ → S¹`. -/
def fundamentalGroupCircleEquiv (w : Circle) :
    FundamentalGroup Circle w ≃* Multiplicative ℤ :=
  let above : Circle.exp ⁻¹' {w} :=
    ⟨(Circle.exp_surjective w).choose,
      (Circle.exp_surjective w).choose_spec⟩
  (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv above).trans <|
    MulOpposite.opMulEquiv.symm.trans <|
      AddEquiv.toMultiplicative zmultiplesTwoPiEquivInt

/-- `π₁(S¹, 1) = ℤ` for Turaev's order of multiplication; the opposite is harmless because `ℤ` is
commutative. -/
def circleClassEquiv :
    (FundamentalGroup Circle 1)ᵐᵒᵖ ≃* Multiplicative ℤ :=
  (MulEquiv.op (fundamentalGroupCircleEquiv 1)).trans <|
    MulOpposite.opMulEquiv.symm

/-- `S¹` is a `K(ℤ, 1)`, because it is covered by the contractible space `ℝ`. -/
theorem isEilenbergMacLaneOne_circle :
    IsEilenbergMacLaneOne (Multiplicative ℤ) Circle where
  pathConnectedSpace := inferInstanceAs (PathConnectedSpace Circle)
  nonempty_mulEquiv p := Nonempty.intro (fundamentalGroupCircleEquiv p)
  exists_contractible_cover := ⟨ℝ, inferInstance, Circle.exp,
    Circle.isCoveringMap_exp, inferInstance⟩

section PathClass

variable {T : Type*} [TopologicalSpace T] {x : T}
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- If `f` sends both ends of the path `γ` to `x`, then `f ∘ γ` is a loop; this is its class in
`π₁(T, x)`. -/
def pathClass (f : C(E, T)) {a b : E} (γ : Path a b)
    (ha : f a = x) (hb : f b = x) : Concat T x :=
  Concat.mk <| (γ.map f.continuous).cast ha.symm hb.symm

theorem mk_cast_trans {p q r : T} (γ : Path p q) (δ : Path q r)
    (hp : x = p) (hq : x = q) (hr : x = r) :
    Concat.mk ((γ.trans δ).cast hp hr) =
      Concat.mk (γ.cast hp hq) * Concat.mk (δ.cast hq hr) := by
  subst hr hq hp
  simp only [Path.cast_rfl_rfl]
  exact (Concat.mk_mul_mk γ δ).symm

theorem mk_cast_symm {p q : T} (γ : Path p q)
    (hp : x = p) (hq : x = q) :
    Concat.mk (γ.symm.cast hq hp) = (Concat.mk (γ.cast hp hq))⁻¹ := by
  subst hq hp
  simp only [Path.cast_rfl_rfl]
  exact (Concat.inv_mk γ).symm

theorem mk_cast_congr {p q : T} {γ δ : Path p q}
    (hom : γ.Homotopic δ) (hp : x = p) (hq : x = q) :
    Concat.mk (γ.cast hp hq) = Concat.mk (δ.cast hp hq) := by
  subst hq hp
  have same_class := (FundamentalGroupoid.fromPath_eq_iff_homotopic γ δ).2 hom
  simp only [Path.cast_rfl_rfl]
  exact congrArg MulOpposite.op same_class

theorem pathClass_trans (f : C(E, T)) {a b c : E} (γ : Path a b) (δ : Path b c)
    (ha : f a = x) (hb : f b = x) (hc : f c = x) :
    pathClass f (γ.trans δ) ha hc =
      pathClass f γ ha hb * pathClass f δ hb hc := by
  unfold pathClass
  rw [Path.map_trans]
  exact mk_cast_trans _ _ ha.symm hb.symm hc.symm

theorem pathClass_symm (f : C(E, T)) {a b : E} (γ : Path a b)
    (ha : f a = x) (hb : f b = x) :
    pathClass f γ.symm hb ha = (pathClass f γ ha hb)⁻¹ := by
  unfold pathClass
  rw [← Path.map_symm]
  exact mk_cast_symm _ ha.symm hb.symm

theorem pathClass_congr (f : C(E, T)) {a b : E} {γ δ : Path a b}
    (hom : γ.Homotopic δ) (ha : f a = x) (hb : f b = x) :
    pathClass f γ ha hb = pathClass f δ ha hb :=
  mk_cast_congr (hom.map f) ha.symm hb.symm

theorem pathClass_eq_of_apply (f : C(E, T)) (f' : C(F, T)) {a b : E} {c d : F}
    (γ : Path a b) (δ : Path c d) (ha : f a = x) (hb : f b = x)
    (hc : f' c = x) (hd : f' d = x) (agree : ∀ s, f (γ s) = f' (δ s)) :
    pathClass f γ ha hb = pathClass f' δ hc hd := by
  unfold pathClass
  refine congrArg Concat.mk ?_
  ext s
  exact agree s

/-- The class is trivial when `f` is constantly `x` along the path. -/
theorem pathClass_const (f : C(E, T)) {a b : E} (γ : Path a b)
    (ha : f a = x) (hb : f b = x) (const : ∀ s, f (γ s) = x) :
    pathClass f γ ha hb = 1 := by
  unfold pathClass
  rw [Concat.one_eq_mk_refl]
  refine congrArg Concat.mk ?_
  ext s
  exact const s

/-- Loops in a simply connected source have trivial class. -/
theorem pathClass_simplyConnected [SimplyConnectedSpace E] (f : C(E, T))
    {a : E} (γ : Path a a) (ha : f a = x) :
    pathClass f γ ha ha = 1 := by
  rw [pathClass_congr f (SimplyConnectedSpace.paths_homotopic γ (Path.refl a)) ha ha]
  exact pathClass_const f _ ha ha fun _ => ha

end PathClass

/-- The primitive HQFT of Turaev over the target `S¹`, for the trivial cocycle: every circle
X-manifold `M` gets `A_M = ℚ`, and every `f_#` and every `τ(W)` is the identity map. -/
def primitiveHQFT :
    _root_.HQFT.{0} Circle 1 1 ℚ where
  space _ := ModuleCat.of ℚ ℚ
  act _ := LinearEquiv.refl ℚ ℚ
  τ _ := LinearMap.id
  projective := fun _ => inferInstanceAs (Module.Projective ℚ ℚ)
  finite := fun _ => inferInstanceAs (Module.Finite ℚ ℚ)
  act_comp _ _ _ _ := rfl
  act_isotopic _ _ _ := rfl
  tensorIso := fun _ => (TensorProduct.lid ℚ ℚ).symm
  tensorIso_natural := fun _ _ _ _ _ _ _ => by
    ext
    simp only [LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.comp_id,
      LinearMap.id_comp, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply]
  tensorIso_swap _ _ _ _ := by
    ext
    simp
  tensorIso_assoc _ _ _ _ _ _ _ := by
    ext
    simp
  unitIso := fun _ _ => LinearEquiv.refl ℚ ℚ
  tensorIso_unit_right _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, TensorProduct.map_id,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.id_apply,
      TensorProduct.lid_symm_apply, TensorProduct.rid_tmul, one_smul]
  tensorIso_unit_left _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, TensorProduct.map_id,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.id_apply,
      TensorProduct.lid_symm_apply, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  τ_natural _ := rfl
  τ_disjointUnion _ := by
    ext
    simp only [TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp, LinearEquiv.coe_coe,
      TensorProduct.lid_symm_apply]
  τ_gluing _ _ := rfl
  τ_cylinder _ := rfl
  τ_homotopy := fun _ _ _ _ _ _ _ _ _ => rfl

/-- The integer `α ∈ ℤ = π₁(S¹, 1)` represented by a circle X-manifold with a parametrisation. -/
def cls (N : XManifold.{0} Circle 1 1)
    (d : N.CircleParam) : Multiplicative ℤ :=
  circleClassEquiv <| pathClass N.charMap d.loop
    (N.charMap_basepoint _ d.basepoint_mem) (N.charMap_basepoint _ d.basepoint_mem)

/-- The map `A_M = ℚ → ℚ[ℤ]` attached to a parametrised circle: a scalar `q` goes to `q · tᵅ`, with
`α` the class of the parametrisation. -/
def primStateMap (N : XManifold.{0} Circle 1 1)
    (p : N.CircleParam) : primitiveHQFT.space N →ₗ[ℚ] laurentCrossed.carrier :=
  MonoidAlgebra.lsingle (R := ℚ) (S := ℚ) <| cls N p

theorem primStateMap_apply (N : XManifold.{0} Circle 1 1)
    (p : N.CircleParam) (q : ℚ) :
    primStateMap N p q = MonoidAlgebra.single (cls N p) q := by
  rfl

/-- If an X-homeomorphism takes one parametrisation to another, the two have the same class. -/
theorem cls_act {P Q : XManifold.{0} Circle 1 1}
    (φ : P.XHomeomorph Q) (p : P.CircleParam) (q : Q.CircleParam)
    (carries : ∀ s, q.toFun s = φ.toDiffeomorph (p.toFun s)) :
    cls Q q = cls P p := by
  unfold cls
  congr 1
  refine pathClass_eq_of_apply _ _ _ _ _ _ _ _ fun s => ?_
  show Q.charMap (q.toFun (s : ℝ)) = P.charMap (p.toFun (s : ℝ))
  rw [carries, φ.charMap_comp]

/-- The surface underlying an X-disc is simply connected, being contractible. -/
theorem simplyConnected_of_isDisc {S : XSurface.{0} Circle 1}
    (disc : S.IsDisc) : SimplyConnectedSpace S.W := by
  rcases disc with ⟨φ⟩
  haveI : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    refine (convex_closedBall _ _).contractibleSpace ?_
    exact ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  haveI : ContractibleSpace S.W := φ.contractibleSpace
  infer_instance

/-- If an X-disc has its boundary circle outgoing, that circle has class `0 ∈ ℤ`. -/
theorem cls_xBase₁_of_isDisc {S : XSurface.{0} Circle 1}
    (disc : S.IsDisc) (p : S.xBase₁.CircleParam) :
    cls S.xBase₁ p = 1 := by
  haveI := simplyConnected_of_isDisc disc
  have based : S.charMap (S.incl₁ (p.toFun 0)) = 1 :=
    S.xBase₁.charMap_basepoint _ p.basepoint_mem
  have push := pathClass_eq_of_apply S.xBase₁.charMap S.charMap p.loop
    (p.loop.map S.isClosedEmbedding₁.continuous)
    (S.xBase₁.charMap_basepoint _ p.basepoint_mem)
    (S.xBase₁.charMap_basepoint _ p.basepoint_mem) based based fun _ => rfl
  unfold cls
  rw [push, pathClass_simplyConnected, map_one]

/-- If an X-disc has its boundary circle incoming, that circle has class `0 ∈ ℤ`. -/
theorem cls_xBase₀_of_isDisc {S : XSurface.{0} Circle 1}
    (disc : S.IsDisc) (p : S.xBase₀.CircleParam) :
    cls S.xBase₀ p = 1 := by
  haveI := simplyConnected_of_isDisc disc
  have based : S.charMap (S.incl₀ (p.toFun 0)) = 1 :=
    S.xBase₀.charMap_basepoint _ p.basepoint_mem
  have push := pathClass_eq_of_apply S.xBase₀.charMap S.charMap p.loop
    (p.loop.map S.isClosedEmbedding₀.continuous)
    (S.xBase₀.charMap_basepoint _ p.basepoint_mem)
    (S.xBase₀.charMap_basepoint _ p.basepoint_mem) based based fun _ => rfl
  unfold cls
  rw [push, pathClass_simplyConnected, map_one]

/-- In an X-annulus `C−+(α; β)` the classes of the two ends are conjugate, hence equal since `ℤ` is
abelian. -/
theorem cls_annulus (S : XSurface.{0} Circle 1)
    (p : S.xBase₀.CircleParam) (q : S.xBase₁.CircleParam)
    (γ : Path (S.incl₀ (p.toFun 0)) (S.incl₁ (q.toFun 0)))
    (hom : (q.loop.map S.isClosedEmbedding₁.continuous).Homotopic
      ((γ.symm.trans (p.loop.map S.isClosedEmbedding₀.continuous)).trans γ)) :
    cls S.xBase₁ q = cls S.xBase₀ p := by
  have hin : S.charMap (S.incl₀ (p.toFun 0)) = 1 :=
    S.xBase₀.charMap_basepoint _ p.basepoint_mem
  have hout : S.charMap (S.incl₁ (q.toFun 0)) = 1 :=
    S.xBase₁.charMap_basepoint _ q.basepoint_mem
  have pushIn := pathClass_eq_of_apply S.xBase₀.charMap S.charMap p.loop
    (p.loop.map S.isClosedEmbedding₀.continuous)
    (S.xBase₀.charMap_basepoint _ p.basepoint_mem)
    (S.xBase₀.charMap_basepoint _ p.basepoint_mem) hin hin fun _ => rfl
  have pushOut := pathClass_eq_of_apply S.xBase₁.charMap S.charMap q.loop
    (q.loop.map S.isClosedEmbedding₁.continuous)
    (S.xBase₁.charMap_basepoint _ q.basepoint_mem)
    (S.xBase₁.charMap_basepoint _ q.basepoint_mem) hout hout fun _ => rfl
  unfold cls
  rw [pushIn, pushOut, pathClass_congr S.charMap hom hout hout,
    pathClass_trans _ _ _ hout hin hout, pathClass_trans _ _ _ hout hin hin, pathClass_symm,
    map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]

/-- For an X-disc with two holes `D−−+(α, β; 1, 1)`, the class of the outgoing circle is the product
`α β` of the incoming ones. -/
theorem cls_pants (S : XSurface.{0} Circle 1)
    {A B : XManifold.{0} Circle 1 1} (U : A.DisjointUnion B S.xBase₀)
    (a : A.CircleParam) (b : B.CircleParam) (c : S.xBase₁.CircleParam)
    (α : Path (S.incl₁ (c.toFun 0)) (S.incl₀ (U.i (a.toFun 0))))
    (β : Path (S.incl₁ (c.toFun 0)) (S.incl₀ (U.j (b.toFun 0))))
    (hα : ∀ s, S.charMap (α s) = 1)
    (hβ : ∀ s, S.charMap (β s) = 1)
    (hom : (c.loop.map S.isClosedEmbedding₁.continuous).Homotopic
      ((α.trans ((a.loop.map (S.isClosedEmbedding₀.continuous.comp
          U.isLocalDiffeomorph_i.contMDiff.continuous)).trans α.symm)).trans
        (β.trans ((b.loop.map (S.isClosedEmbedding₀.continuous.comp
          U.isLocalDiffeomorph_j.contMDiff.continuous)).trans β.symm)))) :
    cls S.xBase₁ c = cls A a * cls B b := by
  have atC : S.charMap (S.incl₁ (c.toFun 0)) = 1 :=
    S.xBase₁.charMap_basepoint _ c.basepoint_mem
  have atA : S.charMap (S.incl₀ (U.i (a.toFun 0))) = 1 :=
    (U.charMap_i _).trans (A.charMap_basepoint _ a.basepoint_mem)
  have atB : S.charMap (S.incl₀ (U.j (b.toFun 0))) = 1 :=
    (U.charMap_j _).trans (B.charMap_basepoint _ b.basepoint_mem)
  -- Move the three loops into the surface.
  have pushC := pathClass_eq_of_apply S.xBase₁.charMap S.charMap c.loop
    (c.loop.map S.isClosedEmbedding₁.continuous)
    (S.xBase₁.charMap_basepoint _ c.basepoint_mem)
    (S.xBase₁.charMap_basepoint _ c.basepoint_mem) atC atC fun _ => rfl
  have pushA := pathClass_eq_of_apply A.charMap S.charMap a.loop
    (a.loop.map (S.isClosedEmbedding₀.continuous.comp
      U.isLocalDiffeomorph_i.contMDiff.continuous))
    (A.charMap_basepoint _ a.basepoint_mem)
    (A.charMap_basepoint _ a.basepoint_mem) atA atA fun _ => (U.charMap_i _).symm
  have pushB := pathClass_eq_of_apply B.charMap S.charMap b.loop
    (b.loop.map (S.isClosedEmbedding₀.continuous.comp
      U.isLocalDiffeomorph_j.contMDiff.continuous))
    (B.charMap_basepoint _ b.basepoint_mem)
    (B.charMap_basepoint _ b.basepoint_mem) atB atB fun _ => (U.charMap_j _).symm
  unfold cls
  rw [pushC, pushA, pushB, pathClass_congr S.charMap hom atC atC,
    pathClass_trans _ _ _ atC atC atC,
    pathClass_trans _ _ _ atC atA atC, pathClass_trans _ _ _ atA atA atC,
    pathClass_trans _ _ _ atC atB atC, pathClass_trans _ _ _ atB atB atC,
    pathClass_symm, pathClass_symm, pathClass_const S.charMap α atC atA hα,
    pathClass_const S.charMap β atC atB hβ]
  simp only [mul_one, one_mul, inv_one]
  exact map_mul _ _ _

/-- The crossed `ℤ`-algebra `ℚ[ℤ]` realised by an HQFT, after Turaev (Theorem 4.1, §5.2; this is the
primitive HQFT of the trivial cocycle, and its crossed algebra is the group ring). The target is
`S¹ = K(ℤ, 1)`, every `A_M` is `ℚ`, every `τ` is the identity, and a circle of class `α` has state
map `v ↦ v · tᵅ`. Boundaries of discs have class `0`, so `τ(B±)` gives `1` and the counit; the ends
of an annulus have equal class, and a disc with two holes multiplies classes, which yields (5.1.b)
and (4.7.a). -/
def realizeZ :
    laurentCrossed.Realization.{0} Circle 1 :=
  { primitiveHQFT with
    isEilenbergMacLaneOne :=
      isEilenbergMacLaneOne_circle
    fundamentalGroupEquiv :=
      circleClassEquiv
    stateMap := primStateMap
    stateMap_injective := fun N p => lsingle_injective (K := ℚ) (cls N p)
    range_stateMap := fun _ _ => rfl
    stateMap_act := by
      intro M N f p p' hp
      refine LinearMap.ext fun (q : ℚ) => ?_
      show MonoidAlgebra.single (cls N p') q = MonoidAlgebra.single (cls M p) q
      rw [cls_act f p p' hp]
    τ_discPlus := by
      intro W hW _ p
      show MonoidAlgebra.single (cls W.xBase₁ p) (1 : ℚ) = 1
      rw [cls_xBase₁_of_isDisc hW.1 p]
      rfl
    τ_discMinus := by
      intro W hW _ p (q : ℚ)
      show q = inducedForm (LinearMap.mul ℚ ℚ) (Multiplicative ℤ)
        (MonoidAlgebra.single (cls W.xBase₀ p) q) (MonoidAlgebra.single 1 1)
      classical
      rw [cls_xBase₀_of_isDisc hW.1 p, inducedForm_mul_single, if_pos (mul_one 1), mul_one]
    τ_annulus := by
      intro W _ p₀ p₁ γ hγ (q : ℚ)
      show MonoidAlgebra.single (cls W.xBase₁ p₁) q = groupAlgebraAction ℚ ℚ (Multiplicative ℤ) _
        (MonoidAlgebra.single (cls W.xBase₀ p₀) q)
      rw [action_single, mul_inv_cancel_comm, cls_annulus W p₀ p₁ γ hγ]
    τ_pants := by
      intro W _ Y Z D pY pZ pT ρ δ hρ hδ hT (q : ℚ) (r : ℚ)
      show MonoidAlgebra.single (cls W.xBase₁ pT) ((TensorProduct.lid ℚ ℚ) (q ⊗ₜ r)) =
        MonoidAlgebra.single (cls Y pY) q * MonoidAlgebra.single (cls Z pZ) r
      rw [cls_pants W D pY pZ pT ρ δ hρ hδ hT, TensorProduct.lid_tmul, smul_eq_mul,
        MonoidAlgebra.single_mul_single] }

section Annulus

open Set Filter Topology

open Filter Topology

instance :
    Fact ((0 : ℝ) < 1) where
  out := one_pos

/-- The additive circle of length one, `ℝ/ℤ`. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- The unique representative in `[cut, cut + 1)` of a point `z ∈ ℝ/ℤ`. -/
def L (cut : ℝ) (z : Circ) : ℝ :=
  (AddCircle.equivIco 1 cut z : ℝ)

theorem L_mem (a : ℝ) (x : Circ) : L a x ∈ Ico a (a + 1) :=
  (AddCircle.equivIco 1 a x).property

theorem coe_L (a : ℝ) (x : Circ) : ((L a x : ℝ) : Circ) = x :=
  AddCircle.coe_equivIco

theorem L_coe {a r : ℝ} (hr : r ∈ Ico a (a + 1)) : L a r = r :=
  AddCircle.equivIco_coe_of_mem hr

theorem L_coe_eq (cut t : ℝ) :
    L cut t = t - toIcoDiv one_pos cut t := by
  simp [AddCircle.equivIco, L, ← self_sub_toIcoDiv_zsmul,
    QuotientAddGroup.equivIcoMod_coe]

theorem L_ne {a : ℝ} {x : Circ} (hx : x ≠ a) : L a x ≠ a := by
  intro heq
  apply hx
  rw [← coe_L a x, heq]

variable {a : ℝ} {x : Circ} in
theorem continuousAt_L (away : x ≠ a) :
    ContinuousAt (L a) x :=
  continuous_subtype_val.continuousAt.comp <|
    AddCircle.continuousAt_equivIco 1 a away

variable {a r : ℝ} in
theorem coe_ne_of_mem (inside : r ∈ Ioo a (a + 1)) :
    (r : Circ) ≠ a := by
  have left_end : a ∈ Ico a (a + 1) := ⟨le_rfl, by linarith⟩
  intro heq
  exact inside.1.ne'
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self inside) left_end).1 heq)

variable {a r₀ : ℝ} in
/-- Away from `a mod ℤ`, the function `r ↦ L a r` is locally a translation of the real line. -/
theorem L_eventually (away : (r₀ : Circ) ≠ a) :
    ∃ shift : ℝ, ∀ᶠ t : ℝ in 𝓝 r₀, L a (t : Circ) = t - shift := by
  have hloc := eventuallyEq_toIcoDiv_nhds one_pos a
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 away)
  refine ⟨toIcoDiv one_pos a r₀, ?_⟩
  filter_upwards [hloc] with s hs
  rw [L_coe_eq, hs]

/-- Where the preferred chart at `z ∈ ℝ/ℤ` is cut open: a parameter of the point opposite `z`. -/
def base (z : Circ) : ℝ :=
  L 0 z + 1 / 2

theorem ne_base (z : Circ) :
    z ≠ ((base z : ℝ) : Circ) := by
  intro heq
  have hhalf : ((1 / 2 : ℝ) : Circ) = 0 := by
    have hsum : ((L 0 z : ℝ) : Circ) + ((1 / 2 : ℝ) : Circ) = (L 0 z : ℝ) := by
      rw [← AddCircle.coe_add, ← base, ← heq, coe_L]
    simpa using hsum
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by norm_num, by norm_num⟩] at hhalf
  norm_num at hhalf

/-- The chart of `ℝ/ℤ` that omits `cut mod ℤ` and takes values in the interval
`(cut, cut + 1)`. -/
def cchart (cut : ℝ) :
    OpenPartialHomeomorph Circ (EuclideanSpace ℝ (Fin 1)) where
  toFun z := WithLp.toLp 2 fun _ ↦ L cut z
  invFun v := ((v 0 : ℝ) : Circ)
  source := {z | z ≠ cut}
  target := {v | v 0 ∈ Ioo cut (cut + 1)}
  map_source' z hz := ⟨lt_of_le_of_ne (L_mem cut z).1 (Ne.symm (L_ne hz)), (L_mem cut z).2⟩
  map_target' v hv := coe_ne_of_mem hv
  left_inv' z _ := coe_L cut z
  right_inv' v hv := by
    ext j
    rw [Subsingleton.elim j 0]
    exact L_coe (Ioo_subset_Ico_self hv)
  open_source := isOpen_ne
  open_target :=
    isOpen_Ioo.preimage <| PiLp.continuous_apply 2 _ 0
  continuousOn_toFun z hz := ((PiLp.continuous_toLp 2 _).continuousAt.comp
    (continuousAt_pi.2 fun _ ↦ continuousAt_L hz)).continuousWithinAt
  continuousOn_invFun :=
    ((AddCircle.continuous_mk' 1).comp
      (PiLp.continuous_apply 2 _ 0)).continuousOn

instance circCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circ where
  atlas := range cchart
  chartAt z := cchart (base z)
  mem_chart_source z := ne_base z
  chart_mem_atlas z := ⟨base z, rfl⟩

theorem ctrans_eventuallyEq (cut cut' : ℝ)
    {v : EuclideanSpace ℝ (Fin 1)} (away : ((v 0 : ℝ) : Circ) ≠ cut') :
    ∃ shift, (fun u ↦ cchart cut' ((cchart cut).symm u)) =ᶠ[𝓝 v]
      fun u ↦ u + shift := by
  rcases L_eventually away with ⟨m, hm⟩
  refine ⟨WithLp.toLp 2 fun _ ↦ -m, ?_⟩
  filter_upwards [(PiLp.continuous_apply 2 _ 0).continuousAt.eventually hm] with u hu
  ext j
  rw [Subsingleton.elim j 0]
  show L cut' ((u 0 : ℝ) : Circ) = u 0 + -m
  rw [hu, sub_eq_add_neg]

instance circManifold :
    IsManifold (𝓡 1) ∞ Circ := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ u ⟨hu, -⟩
  rw [OpenPartialHomeomorph.trans_source] at hu
  obtain ⟨d, hd⟩ := ctrans_eventuallyEq a b (v := u) hu.2
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hd).contDiffWithinAt

/-- The circle oriented so that all charts are positive, which is coherent because the transition
maps are translations. -/
def circOrientation :
    HQFT.ManifoldOrientation (𝓡 1) Circ where
  sign _ := 1
  eventually_coherent x := by
    refine Eventually.of_forall fun z ↦ ?_
    obtain ⟨d, hd⟩ := ctrans_eventuallyEq (base x) (base z)
      (v := extChartAt (𝓡 1) x z)
      (by show ((L (base x) z : ℝ) : Circ) ≠ _; rw [coe_L]; exact ne_base z)
    have hder : tangentCoordChange (𝓡 1) x z z = ContinuousLinearMap.id ℝ _ := by
      rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
      change fderiv ℝ (fun w ↦ cchart (base z) ((cchart (base x)).symm w)) _ = _
      rw [hd.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    rw [hder, ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num

theorem isPreconnected_univ_circ :
    IsPreconnected (univ : Set Circ) := by
  have himg : (fun r : ℝ ↦ (r : Circ)) '' Icc 0 1 = (univ : Set Circ) := by
    refine eq_univ_of_forall fun z ↦ ?_
    exact ⟨L 0 z, Ico_subset_Icc_self (by simpa using L_mem 0 z), coe_L 0 z⟩
  rw [← himg]
  refine isPreconnected_Icc.image _ ?_
  exact (AddCircle.continuous_mk' 1).continuousOn

/-- `ℝ/ℤ` regarded as a closed oriented `1`-manifold, pointed at `0`. -/
def circleManifold :
    HQFT.PointedClosedManifold.{0} 1 where
  M := Circ
  orientation := circOrientation
  basepoints := {0}
  existsUnique_basepoint z := ⟨0, ⟨rfl, isPreconnected_univ_circ.subset_connectedComponent
      (mem_univ z) (mem_univ 0)⟩, fun _ hz ↦ hz.1⟩

/-- The standard annulus, the product of `ℝ/ℤ` with `[0, 1]`. -/
abbrev Ann := Circ × unitInterval

/-- The coordinate normal to the boundary: it is `u` at the end `S¹ × 0` (`e = false`) and `1 - u`
at the end `S¹ × 1`. -/
def fs (e : Bool) (u : ℝ) : ℝ :=
  if e then 1 - u else u

/-- The coordinate along the boundary; its sign is flipped at the end `S¹ × 1`, which makes the
orientations of all charts agree. -/
def fl (e : Bool) (u : ℝ) : ℝ :=
  if e then -u else u

@[simp]
theorem fs_false (u : ℝ) : fs false u = u :=
  rfl

@[simp]
theorem fs_true (u : ℝ) : fs true u = 1 - u :=
  rfl

@[simp]
theorem fl_false (u : ℝ) : fl false u = u :=
  rfl

@[simp]
theorem fl_true (u : ℝ) : fl true u = -u :=
  rfl

@[simp]
theorem fs_fs (e : Bool) (u : ℝ) : fs e (fs e u) = u := by
  cases e with
  | false => rfl
  | true => rw [fs_true, fs_true, sub_sub_cancel]

@[simp]
theorem fl_fl (e : Bool) (u : ℝ) : fl e (fl e u) = u := by
  cases e with
  | false => rfl
  | true => rw [fl_true, fl_true, neg_neg]

theorem fs_mem {e : Bool} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    fs e u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hu0, hu1⟩ := hu
  cases e with
  | false => exact ⟨hu0, hu1⟩
  | true =>
    rw [fs_true]
    exact ⟨by linarith, by linarith⟩

theorem continuous_fs (e : Bool) :
    Continuous (fs e) := by
  cases e with
  | false =>
    show Continuous fun u : ℝ ↦ u
    fun_prop
  | true =>
    show Continuous fun u : ℝ ↦ 1 - u
    fun_prop

theorem continuous_fl (e : Bool) :
    Continuous (fl e) := by
  cases e with
  | false =>
    show Continuous fun u : ℝ ↦ u
    fun_prop
  | true =>
    show Continuous fun u : ℝ ↦ -u
    fun_prop

/-- The point of the Euclidean plane with the two given coordinates. -/
def vec (x₀ x₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀, x₁]

@[simp]
theorem vec_zero (x₀ x₁ : ℝ) : vec x₀ x₁ 0 = x₀ :=
  rfl

@[simp]
theorem vec_one (x₀ x₁ : ℝ) : vec x₀ x₁ 1 = x₁ :=
  rfl

theorem vec_eta (v : EuclideanSpace ℝ (Fin 2)) :
    vec (v 0) (v 1) = v := by
  ext j
  fin_cases j
  · rfl
  · rfl

theorem continuous_vec : Continuous fun p : ℝ × ℝ ↦ vec p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · exact continuous_fst
  · exact continuous_snd

/-- A boundary chart of the annulus: it covers a collar of `S¹ × 0` when `e = false` and of
`S¹ × 1` when `e = true`, with the segment `{cut} × [0, 1]` removed. In formulas it is
`(z, u) ↦ (fs e u, fl e (L cut z + 1 - cut))`. -/
def achart (cut : ℝ) (e : Bool) :
    OpenPartialHomeomorph Ann (EuclideanHalfSpace 2) where
  toFun q := ⟨vec (fs e q.2) (fl e (L cut q.1 + 1 - cut)), (fs_mem q.2.2).1⟩
  invFun v := (((fl e (v.1 1) - 1 + cut : ℝ) : Circ),
    projIcc 0 1 zero_le_one (fs e (v.1 0)))
  source := {q | q.1 ≠ cut ∧ fs e q.2 < 1}
  target := {v | v.1 0 < 1 ∧ fl e (v.1 1) ∈ Ioo 1 2}
  map_source' q hq := by
    have hne := L_ne hq.1
    have hlow : cut < L cut q.1 := lt_of_le_of_ne (L_mem cut q.1).1 (Ne.symm hne)
    have hupp : L cut q.1 < cut + 1 := (L_mem cut q.1).2
    refine ⟨hq.2, ?_, ?_⟩ <;> simp only [vec_one, fl_fl] <;> linarith
  map_target' v hv := by
    have hmem : fs e (v.1 0) ∈ Icc (0 : ℝ) 1 := fs_mem ⟨v.2, hv.1.le⟩
    refine ⟨coe_ne_of_mem ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩, ?_⟩
    simp only [projIcc_of_mem _ hmem, fs_fs]
    exact hv.1
  left_inv' q _ := by
    have hL : L cut q.1 + 1 - cut - 1 + cut = L cut q.1 := by ring
    show ((((fl e (fl e (L cut q.1 + 1 - cut)) - 1 + cut : ℝ)) : Circ),
      projIcc 0 1 zero_le_one (fs e (fs e q.2))) = q
    simp only [projIcc_val, fs_fs, fl_fl]
    rw [hL, coe_L]
  right_inv' v hv := by
    have hmem : fs e (v.1 0) ∈ Icc (0 : ℝ) 1 := fs_mem ⟨v.2, hv.1.le⟩
    have hIco : fl e (v.1 1) - 1 + cut ∈ Ico cut (cut + 1) :=
      ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩
    have hring : fl e (v.1 1) - 1 + cut + 1 - cut = fl e (v.1 1) := by ring
    apply Subtype.ext
    show vec (fs e (projIcc 0 1 zero_le_one (fs e (v.1 0)) : ℝ))
      (fl e (L cut ((fl e (v.1 1) - 1 + cut : ℝ) : Circ) + 1 - cut)) = v.1
    rw [projIcc_of_mem _ hmem, L_coe hIco, hring]
    simp only [fs_fs, fl_fl]
    exact vec_eta v.1
  open_source :=
    (isOpen_ne_fun continuous_fst continuous_const).inter <|
      isOpen_lt ((continuous_fs e).comp (continuous_subtype_val.comp continuous_snd))
        continuous_const
  open_target := by
    have hfst : Continuous fun v : EuclideanHalfSpace 2 ↦ v.1 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val
    have hsnd : Continuous fun v : EuclideanHalfSpace 2 ↦ fl e (v.1 1) :=
      (continuous_fl e).comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val)
    exact (isOpen_lt hfst continuous_const).inter (isOpen_Ioo.preimage hsnd)
  continuousOn_toFun := by
    intro q hq
    have hnormal : ContinuousAt (fun z : Ann ↦ fs e z.2) q :=
      ((continuous_fs e).comp (continuous_subtype_val.comp continuous_snd)).continuousAt
    have htangent : ContinuousAt (fun z : Ann ↦ fl e (L cut z.1 + 1 - cut)) q :=
      (continuous_fl e).continuousAt.comp
        ((((continuousAt_L hq.1).comp continuous_fst.continuousAt).add continuousAt_const).sub
          continuousAt_const)
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.codRestrict (t := {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0}) _
      (continuous_vec.continuousAt.comp (hnormal.prodMk htangent))
  continuousOn_invFun := by
    have hfst : Continuous fun v : EuclideanHalfSpace 2 ↦ v.1 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val
    have hsnd : Continuous fun v : EuclideanHalfSpace 2 ↦ fl e (v.1 1) :=
      (continuous_fl e).comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val)
    have hangle : Continuous fun v : EuclideanHalfSpace 2 ↦ fl e (v.1 1) - 1 + cut :=
      (hsnd.sub continuous_const).add continuous_const
    apply Continuous.continuousOn
    refine Continuous.prodMk ?_ ?_
    · exact (AddCircle.continuous_mk' 1).comp hangle
    · exact continuous_projIcc.comp ((continuous_fs e).comp hfst)

/-- Which end of the annulus the preferred chart at `q` belongs to: `true` from the middle circle
upwards. -/
def side (q : Ann) : Bool :=
  decide ((1 / 2 : ℝ) ≤ q.2)

theorem fs_side_lt (q : Ann) :
    fs (side q) q.2 < 1 := by
  by_cases upper : (1 / 2 : ℝ) ≤ q.2
  · have hside : side q = true := decide_eq_true upper
    rw [hside, fs_true]
    linarith
  · have hside : side q = false := decide_eq_false upper
    rw [hside, fs_false]
    linarith [not_le.1 upper]

instance annCharted :
    ChartedSpace (EuclideanHalfSpace 2) Ann where
  atlas := range fun i : ℝ × Bool ↦ achart i.1 i.2
  chartAt q := achart (base q.1) (side q)
  mem_chart_source q := ⟨ne_base q.1, fs_side_lt q⟩
  chart_mem_atlas q := ⟨(base q.1, side q), rfl⟩

theorem symm_val {w : EuclideanSpace ℝ (Fin 2)} (hw : 0 ≤ w 0) : ((𝓡∂ 2).symm w).1 = w := by
  have hrange : w ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hw
  exact (𝓡∂ 2).right_inv hrange

/-- The affine map `v ↦ ±v + const` that changes coordinates between two charts of the annulus. -/
def aff (e e' : Bool) (d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (if e = e' then v else -v) + vec (fs e' (fs e 0)) (fl e' d)

theorem aff_eq (e e' : Bool) (d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    aff e e' d v = vec (fs e' (fs e (v 0))) (fl e' (fl e (v 1) + d)) := by
  ext j
  fin_cases j <;> cases e <;> cases e' <;>
    simp [aff, fs, fl, vec] <;> ring

theorem hasFDerivAt_aff (e e' : Bool) (d : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (aff e e' d)
      (if e = e' then ContinuousLinearMap.id ℝ _ else -ContinuousLinearMap.id ℝ _) u := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) u
  unfold aff
  split_ifs
  · exact hid.add_const _
  · exact hid.neg.add_const _

theorem contDiff_aff (e e' : Bool) (d : ℝ) :
    ContDiff ℝ ∞ (aff e e' d) := by
  have hid : ContDiff ℝ ∞
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := contDiff_id
  unfold aff
  split_ifs
  · exact hid.add contDiff_const
  · exact hid.neg.add contDiff_const

/-- Restricted to the half-plane, a change of charts of the annulus agrees locally with one of the
affine maps `aff`. -/
theorem trans_eventuallyEq (cut cut' : ℝ) (e e' : Bool)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 < 1)
    (away : ((fl e (v 1) - 1 + cut : ℝ) : Circ) ≠ cut') :
    ∃ d, (fun u ↦ ((achart cut' e') ((achart cut e).symm ((𝓡∂ 2).symm u))).1)
      =ᶠ[𝓝[{u | 0 ≤ u 0}] v] aff e e' d := by
  obtain ⟨k, hk⟩ := L_eventually away
  have hlim : Tendsto (fun u : EuclideanSpace ℝ (Fin 2) ↦ fl e (u 1) - 1 + cut) (𝓝 v)
      (𝓝 (fl e (v 1) - 1 + cut)) :=
    ((((continuous_fl e).comp (PiLp.continuous_apply 2 _ 1)).sub continuous_const).add
      continuous_const).tendsto v
  have hlt : ∀ᶠ u : EuclideanSpace ℝ (Fin 2) in 𝓝 v, u 0 < 1 :=
    (PiLp.continuous_apply 2 _ 0).continuousAt.eventually (gt_mem_nhds hv)
  refine ⟨cut - k - cut', ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt,
    nhdsWithin_le_nhds (hlim.eventually hk)] with u hu0 hu1 huL
  have hsymm := symm_val (w := u) hu0
  have hmem : fs e (u 0) ∈ Icc (0 : ℝ) 1 := fs_mem ⟨hu0, hu1.le⟩
  rw [aff_eq]
  show vec (fs e' (projIcc 0 1 zero_le_one (fs e (((𝓡∂ 2).symm u).1 0)) : ℝ))
    (fl e' (L cut' ((fl e (((𝓡∂ 2).symm u).1 1) - 1 + cut : ℝ) : Circ) + 1 - cut')) = _
  rw [hsymm, projIcc_of_mem _ hmem, huL]
  congr 2
  ring

theorem range_eq_halfSpace :
    range (𝓡∂ 2) =
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} := by
  exact range_modelWithCornersEuclideanHalfSpace 2

instance annManifold :
    IsManifold (𝓡∂ 2) ∞ Ann := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨cut, e⟩, rfl⟩ ⟨⟨cut', e'⟩, rfl⟩ w ⟨hw, hwr⟩
  rw [OpenPartialHomeomorph.trans_source] at hw
  obtain ⟨htarget, hsource⟩ := hw
  have hinv := (𝓡∂ 2).right_inv hwr
  simp only [modelWithCornersEuclideanHalfSpace_toFun] at hinv
  have hlt : w 0 < 1 := by
    rw [← hinv]
    exact htarget.1
  obtain ⟨d, hd⟩ := trans_eventuallyEq cut cut' e e' (v := w) hlt
    (by have := hsource.1; rwa [← hinv])
  rw [range_eq_halfSpace] at hwr
  have hsmooth : ContDiffWithinAt ℝ ∞
      (fun u ↦ ((achart cut' e') ((achart cut e).symm ((𝓡∂ 2).symm u))).1)
      {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0} w :=
    (((contDiff_aff e e' d).contDiffAt (x := w)).contDiffWithinAt).congr_of_eventuallyEq hd
      (hd.eq_of_nhdsWithin hwr)
  refine hsmooth.mono fun u hu ↦ ?_
  have hur := hu.2
  rwa [range_eq_halfSpace] at hur

theorem det_aff (e e' : Bool) :
    LinearMap.det
      ((if e = e' then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) else
          -ContinuousLinearMap.id ℝ _ :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] _) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = 1 := by
  split_ifs
  · rw [ContinuousLinearMap.coe_id]
    exact LinearMap.det_id
  · rw [ContinuousLinearMap.toLinearMap_neg]
    rw [ContinuousLinearMap.coe_id, ← neg_one_smul ℝ LinearMap.id, LinearMap.det_smul]
    rw [LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num

theorem extChart_mem {p q : Ann}
    (hq : q ∈ (chartAt (EuclideanHalfSpace 2) p).source) :
    (extChartAt (𝓡∂ 2) p q) 0 < 1 ∧
      0 ≤ (extChartAt (𝓡∂ 2) p q) 0 ∧
      ((fl (side p) ((extChartAt (𝓡∂ 2) p q) 1) - 1 + base p.1 : ℝ) : Circ) ≠ base q.1 := by
  have hL : L (base p.1) q.1 + 1 - base p.1 - 1 + base p.1 = L (base p.1) q.1 := by ring
  refine ⟨hq.2, (fs_mem q.2.2).1, ?_⟩
  show ((fl (side p) (fl (side p) (L (base p.1) q.1 + 1 - base p.1)) - 1 + base p.1 : ℝ) :
    Circ) ≠ _
  rw [fl_fl, hL, coe_L]
  exact ne_base q.1

/-- The annulus oriented by declaring all charts positive; this is coherent because each change of
charts has the form `v ↦ ±v + const`, whose linear part has determinant `1` in the plane. -/
def annOrientation :
    HQFT.ManifoldOrientation (𝓡∂ 2) Ann where
  sign _ := 1
  eventually_coherent p := by
    have hnhds := (chartAt (EuclideanHalfSpace 2) p).open_source.mem_nhds (mem_chart_source _ p)
    filter_upwards [hnhds] with q hq
    obtain ⟨hlt, hnonneg, hne⟩ := extChart_mem hq
    obtain ⟨d, hd⟩ := trans_eventuallyEq (base p.1) (base q.1) (side p) (side q) hlt hne
    rw [← range_eq_halfSpace] at hd
    have hrange : extChartAt (𝓡∂ 2) p q ∈ range (𝓡∂ 2) := by
      rw [range_eq_halfSpace]
      exact hnonneg
    have hderiv :=
      ((hasFDerivAt_aff (side p) (side q) d (extChartAt (𝓡∂ 2) p q)).hasFDerivWithinAt
        (s := range (𝓡∂ 2))).congr_of_eventuallyEq hd (hd.eq_of_nhdsWithin hrange)
    have hcoord : tangentCoordChange (𝓡∂ 2) p q q = _ :=
      hderiv.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ hrange)
    rw [hcoord, det_aff]
    norm_num

/-- For surfaces the determinant defining the boundary orientation is the negative of the second
coordinate of the image of the unit tangent vector. -/
theorem boundaryOrientationDet_eq
    (T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    boundaryOrientationDet T = -(T (EuclideanSpace.single 0 1)) 1 := by
  simp [Matrix.det_fin_two, boundaryOrientationDet]

/-- If the chart expression of a continuous map is affine near a point, then the map is smooth at
that point and its derivative is the linear part of the affine expression. -/
theorem contMDiffAt_of_affine {V X N V' X' N' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
    [TopologicalSpace N] [ChartedSpace X N]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace X']
    [TopologicalSpace N'] [ChartedSpace X' N']
    {I : ModelWithCorners ℝ V X} {I' : ModelWithCorners ℝ V' X'}
    (hrange : range I = univ) {f : N → N'} {x : N}
    (hcont : ContinuousAt f x) (A : V →L[ℝ] V') (d : V')
    (haff : (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm)
      =ᶠ[𝓝 (extChartAt I x x)] fun v ↦ A v + d) :
    ContMDiffAt I I' ∞ f x ∧
      mfderiv I I' f x = A := by
  have hsmooth : ContMDiffAt I I' ∞ f x := by
    refine contMDiffAt_iff.2 ⟨hcont, ?_⟩
    rw [hrange, contDiffWithinAt_univ]
    exact (A.contDiff.add contDiff_const).contDiffAt.congr_of_eventuallyEq haff
  constructor
  · exact hsmooth
  · rw [(hsmooth.mdifferentiableAt (by simp)).mfderiv, hrange, fderivWithin_univ]
    exact ((A.hasFDerivAt.add_const d).congr_of_eventuallyEq haff).fderiv

/-- The boundary of the annulus consists of the two end circles `S¹ × {0, 1}`. -/
theorem boundary_ann :
    (𝓡∂ 2).boundary Ann = {q | (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1} := by
  ext q
  show (𝓡∂ 2).IsBoundaryPoint q ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  show (0 : ℝ) = fs (side q) q.2 ↔ _
  have hq0 := q.2.2.1
  have hq1 := q.2.2.2
  unfold side
  by_cases upper : (1 / 2 : ℝ) ≤ q.2
  · simp only [upper, decide_true, fs_true, mem_ofPred_eq]
    refine ⟨fun heq ↦ Or.inr (by linarith), ?_⟩
    rintro (heq | heq)
    · linarith
    · linarith
  · simp only [upper, decide_false, fs_false, mem_ofPred_eq]
    refine ⟨fun heq ↦ Or.inl (by linarith), ?_⟩
    rintro (heq | heq)
    · linarith
    · exact absurd (by linarith) upper

/-- The circle at height `u` in the annulus, as the map `z ↦ (z, u)`. -/
def incl (u : unitInterval) (z : Circ) : Ann :=
  (z, u)

theorem side_zero (z : Circ) :
    side (z, 0) = false := by
  norm_num [side]

theorem side_one (z : Circ) :
    side (z, 1) = true := by
  norm_num [side]

/-- The endpoint of the unit interval belonging to side `e`. -/
def endpt (e : Bool) : unitInterval :=
  if e then 1 else 0

theorem side_endpt (e : Bool) (z : Circ) :
    side (z, endpt e) = e := by
  cases e with
  | false => exact side_zero z
  | true => exact side_one z

theorem fs_endpt (e : Bool) :
    fs e (endpt e) = 0 := by
  cases e <;> simp [endpt]

/-- In charts the inclusion of the lower boundary circle, `incl 0`, reads `w ↦ (0, w₀ + c)`, and that
of the upper one, `incl 1`, reads `w ↦ (0, -w₀ + c)`. -/
theorem incl_affine (e : Bool) (z : Circ) :
    ContMDiffAt (𝓡 1) (𝓡∂ 2) ∞ (incl (endpt e)) z ∧
      mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt e)) z =
        (ContinuousLinearMap.toSpanSingleton ℝ
          (vec 0 (fl e 1))).comp (EuclideanSpace.proj (0 : Fin 1)) := by
  have hfull := ModelWithCorners.range_eq_univ (𝓡 1)
  obtain ⟨k, hk⟩ := L_eventually (a := base z) (r₀ := L (base z) z)
    (by rw [coe_L]; exact ne_base z)
  refine contMDiffAt_of_affine hfull
    (continuous_id.prodMk continuous_const).continuousAt _ (vec 0 (fl e (-k + 1 - base z))) ?_
  filter_upwards [(PiLp.continuous_apply 2 _ 0).continuousAt.eventually hk] with u hu
  show vec (fs (side (((u 0 : ℝ) : Circ), endpt e)) (endpt e))
    (fl (side (((u 0 : ℝ) : Circ), endpt e)) (L (base z) ((u 0 : ℝ) : Circ) + 1 - base z)) = _
  rw [side_endpt, fs_endpt, hu]
  ext i
  fin_cases i <;> cases e <;>
    simp [ContinuousLinearMap.toSpanSingleton_apply, fl, vec] <;> ring

/-- The covering of the boundary circle on side `e` by the real line: `x ↦ (x mod 1, endpt e)`. -/
def loopFun (e : Bool) (x : ℝ) : Ann :=
  incl (endpt e) (x : Circ)

theorem loop_affine (e : Bool) (x : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (loopFun e) x ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (loopFun e) x =
        ContinuousLinearMap.toSpanSingleton ℝ (vec 0 (fl e 1)) := by
  have hfull := ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ)
  obtain ⟨k, hk⟩ := L_eventually (a := base (x : Circ)) (r₀ := x) (ne_base _)
  refine contMDiffAt_of_affine hfull
    ((continuous_id.prodMk continuous_const).comp
      (AddCircle.continuous_mk' 1)).continuousAt
    _ (vec 0 (fl e (-k + 1 - base (x : Circ)))) ?_
  filter_upwards [hk] with y hy
  show vec (fs (side ((y : Circ), endpt e)) (endpt e))
    (fl (side ((y : Circ), endpt e)) (L (base (x : Circ)) (y : Circ) + 1 - base (x : Circ))) = _
  rw [side_endpt, fs_endpt, hy]
  ext i
  fin_cases i <;> cases e <;>
    simp [ContinuousLinearMap.toSpanSingleton_apply, fl, vec] <;> ring

theorem param_affine (x : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun y : ℝ ↦ (y : Circ)) x ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun y : ℝ ↦ (y : Circ)) x =
        ContinuousLinearMap.toSpanSingleton ℝ
          (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) := by
  have hfull := ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ)
  obtain ⟨k, hk⟩ := L_eventually (a := base (x : Circ)) (r₀ := x) (ne_base _)
  have hquot : Continuous fun y : ℝ ↦ (y : Circ) := AddCircle.continuous_mk' 1
  refine contMDiffAt_of_affine hfull hquot.continuousAt _ (WithLp.toLp 2 fun _ ↦ -k) ?_
  filter_upwards [hk] with y hy
  ext i
  show L (base (x : Circ)) (y : Circ) = _
  rw [hy]
  simp [ContinuousLinearMap.toSpanSingleton_apply]; ring

/-- The annulus `ℝ/ℤ × [0, 1]` as a cobordism from the circle `S¹ × 0` to the circle `S¹ × 1`. -/
def annulus :
    HQFT.Cobordism.{0} 1 where
  W := Ann
  chartedSpace := annCharted
  isManifold := annManifold
  orientation := annOrientation
  base₀ := circleManifold
  base₁ := circleManifold
  incl₀ := incl (endpt false)
  incl₁ := incl (endpt true)
  isClosedEmbedding₀ :=
    (continuous_id.prodMk continuous_const).isClosedEmbedding fun _ _ heq ↦ congrArg Prod.fst heq
  isClosedEmbedding₁ :=
    (continuous_id.prodMk continuous_const).isClosedEmbedding fun _ _ heq ↦ congrArg Prod.fst heq
  contMDiff₀ z := (incl_affine false z).1
  contMDiff₁ z := (incl_affine true z).1
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hzz'⟩
    have heights : ((endpt true : unitInterval) : ℝ) = ((endpt false : unitInterval) : ℝ) :=
      congrArg (fun q : Ann ↦ (q.2 : ℝ)) hzz'
    simp [endpt] at heights
  range_union := by
    rw [boundary_ann]
    ext p
    constructor
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) <;> simp [incl, endpt]
    · rintro (hp | hp)
      · have bottom : (endpt false : ℝ) = p.2 := by simp [endpt, hp]
        exact Or.inl ⟨p.1, Prod.ext rfl (Subtype.ext bottom)⟩
      · have top : (endpt true : ℝ) = p.2 := by simp [endpt, hp]
        exact Or.inr ⟨p.1, Prod.ext rfl (Subtype.ext top)⟩
  orientation₀ z := by
    show (((1 * 1 : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt false)) z) < 0
    rw [(incl_affine false z).2, boundaryOrientationDet_eq]
    simp [vec, fl]
  orientation₁ z := by
    show 0 < (((1 * 1 : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt true)) z)
    rw [(incl_affine true z).2, boundaryOrientationDet_eq]
    simp [vec, fl]

/-- The annulus as an X-surface over `(ℝ/ℤ, 0)`. The characteristic map is the projection to the
circle, so that `g|C⁰` is a generator of `π₁(S¹) = ℤ`. -/
def annulusX :
    XSurface.{0} Circ 0 :=
  { annulus with
    charMap := ⟨fun p : Ann ↦ p.1, continuous_fst⟩
    charMap_basepoint₀ := fun _ hz ↦ hz
    charMap_basepoint₁ := fun _ hz ↦ hz }

/-- The homeomorphism from `ℝ/ℤ` to the unit circle `S¹` in `ℝ²`. -/
def circHomeo :
    Circ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans <|
    (Complex.orthonormalBasisOneI.repr.toHomeomorph).subtype fun c ↦ by
      change c ∈ Metric.sphere (0 : ℂ) 1 ↔ _
      simp

/-- The point `1/2` in the middle of the unit interval. -/
def half : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- The core `S¹ × {1/2}` of the annulus, parametrised by the unit circle. -/
def coreLoop (c : Circle) : Ann :=
  ((AddCircle.homeomorphCircle one_ne_zero).symm c, half)

theorem continuous_coreLoop :
    Continuous coreLoop :=
  (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.prodMk
    continuous_const

theorem isEmbedding_coreLoop : IsEmbedding coreLoop := by
  have injective : Function.Injective coreLoop := fun _ _ heq =>
    (AddCircle.homeomorphCircle one_ne_zero).symm.injective (congrArg Prod.fst heq)
  exact (continuous_coreLoop.isClosedEmbedding injective).isEmbedding

theorem range_coreLoop :
    range coreLoop = {q : Ann | (q.2 : ℝ) = 1 / 2} := by
  ext p
  constructor
  · rintro ⟨c, rfl⟩
    rfl
  · intro hp
    have height : (p.2 : ℝ) = 1 / 2 := hp
    refine ⟨AddCircle.homeomorphCircle one_ne_zero p.1, Prod.ext ?_ (Subtype.ext height.symm)⟩
    exact (AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply p.1

/-- The complement of the core circle consists of the lower and the upper half-open annulus. -/
theorem compl_range_core :
    (⋃ _ : Fin 1, range coreLoop)ᶜ =
      {q : Ann | (q.2 : ℝ) < 1 / 2} ∪ {q : Ann | 1 / 2 < (q.2 : ℝ)} := by
  rw [iUnion_const, range_coreLoop]
  ext p
  simp only [mem_union, mem_compl_iff, mem_ofPred_eq]
  constructor
  · intro hp
    exact lt_or_gt_of_ne hp
  · rintro (hp | hp) heq <;> linarith

/-- When a set is split into two disjoint open sets, a preconnected one of the two is the connected
component of every point in it. -/
theorem component_eq {S A B : Set Ann} (hS : S = A ∪ B)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hconn : IsPreconnected A) {q : Ann} (hq : q ∈ A) :
    connectedComponentIn S q = A := by
  subst hS
  have hqAB : q ∈ A ∪ B := Or.inl hq
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hB hAB
      (connectedComponentIn_subset _ q) ⟨q, mem_connectedComponentIn hqAB, hq⟩
  · exact hconn.subset_connectedComponentIn hq subset_union_left

theorem isPreconnected_lower :
    IsPreconnected {q : Ann | (q.2 : ℝ) < 1 / 2} := by
  have hbox : {q : Ann | (q.2 : ℝ) < 1 / 2} = univ ×ˢ Iio half := by
    ext p
    constructor
    · intro hp
      exact ⟨mem_univ _, hp⟩
    · intro hp
      exact hp.2
  rw [hbox]
  exact IsPreconnected.prod isPreconnected_univ_circ isPreconnected_Iio

theorem isPreconnected_upper :
    IsPreconnected {q : Ann | 1 / 2 < (q.2 : ℝ)} := by
  have hbox : {q : Ann | 1 / 2 < (q.2 : ℝ)} = univ ×ˢ Ioi half := by
    ext p
    constructor
    · intro hp
      exact ⟨mem_univ _, hp⟩
    · intro hp
      exact hp.2
  rw [hbox]
  exact IsPreconnected.prod isPreconnected_univ_circ isPreconnected_Ioi

/-- The standard piece `{3/4 < ‖v‖ ≤ 1}`: the closed unit disc with a hole of radius `3/4`, without
the circle around the hole. -/
def pieceSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | 3 / 4 < ‖v‖ ∧ ‖v‖ ≤ 1}

/-- The map to the plane sending the point `(z, x)` of the annulus to the point at distance `R(x)`
from the origin in direction `z`. -/
def radial (R : ℝ → ℝ) (q : Ann) : EuclideanSpace ℝ (Fin 2) :=
  R q.2 • (circHomeo q.1 : EuclideanSpace ℝ (Fin 2))

theorem norm_radial (R : ℝ → ℝ) (q : Ann) (hR : 0 ≤ R q.2) :
    ‖radial R q‖ = R q.2 := by
  have unit : ‖(circHomeo q.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (circHomeo q.1).2
  rw [radial, norm_smul, unit, mul_one, Real.norm_of_nonneg hR]

/-- If `R` is injective and positive on `[0, 1]` and takes every value in `(3/4, 1]` there, then the
points of the annulus with `R(x) ∈ (3/4, 1]` form a space homeomorphic to the standard piece. -/
theorem piece_homeo (R : ℝ → ℝ) (hR : Continuous R) (hRinj : InjOn R (Icc 0 1))
    (hRpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < R x)
    (hRsurj : ∀ r ∈ Ioc (3 / 4 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, R x = r) :
    Nonempty ({q : Ann | R q.2 ∈ Ioc (3 / 4 : ℝ) 1} ≃ₜ pieceSet) := by
  have radius : ∀ q : Ann, ‖radial R q‖ = R q.2 :=
    fun q => norm_radial R q (hRpos _ q.2.2).le
  have injective : Function.Injective (radial R) := by
    intro q q' heq
    have hq : 0 < R q.2 := hRpos _ q.2.2
    have hrad : R q.2 = R q'.2 := (radius q).symm.trans ((congrArg norm heq).trans (radius q'))
    have hheight : q.2 = q'.2 := Subtype.ext (hRinj q.2.2 q'.2.2 hrad)
    have hdir : R q.2 • (circHomeo q.1 : EuclideanSpace ℝ (Fin 2)) =
        R q.2 • (circHomeo q'.1 : EuclideanSpace ℝ (Fin 2)) :=
      calc R q.2 • (circHomeo q.1 : EuclideanSpace ℝ (Fin 2))
          = R q'.2 • (circHomeo q'.1 : EuclideanSpace ℝ (Fin 2)) := heq
        _ = R q.2 • (circHomeo q'.1 : EuclideanSpace ℝ (Fin 2)) := by rw [hrad]
    exact Prod.ext
      (circHomeo.injective (Subtype.ext (smul_right_injective _ hq.ne' hdir))) hheight
  have continuous : Continuous (radial R) :=
    (hR.comp (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp
        (circHomeo.continuous.comp continuous_fst))
  have embedding : IsEmbedding
      (radial R ∘ (Subtype.val : {q : Ann | R q.2 ∈ Ioc (3 / 4 : ℝ) 1} → Ann)) :=
    (continuous.isClosedEmbedding injective).isEmbedding.comp IsEmbedding.subtypeVal
  have image : range (radial R ∘
      (Subtype.val : {q : Ann | R q.2 ∈ Ioc (3 / 4 : ℝ) 1} → Ann)) = pieceSet := by
    ext v
    constructor
    · rintro ⟨⟨q, hq⟩, rfl⟩
      show 3 / 4 < ‖radial R q‖ ∧ ‖radial R q‖ ≤ 1
      rw [radius q]
      exact hq
    · rintro ⟨hinner, houter⟩
      obtain ⟨x, hx, hxv⟩ := hRsurj ‖v‖ ⟨hinner, houter⟩
      have hvpos : 0 < ‖v‖ := lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hinner
      have hv : ‖v‖ ≠ 0 := hvpos.ne'
      let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        ⟨‖v‖⁻¹ • v, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hv]⟩
      refine ⟨⟨(circHomeo.symm w, ⟨x, hx⟩), ?_⟩, ?_⟩
      · show R x ∈ Ioc (3 / 4 : ℝ) 1
        rw [hxv]
        exact ⟨hinner, houter⟩
      · show R x • ((circHomeo (circHomeo.symm w) : EuclideanSpace ℝ (Fin 2))) = v
        rw [Homeomorph.apply_symm_apply, hxv]
        show ‖v‖ • (‖v‖⁻¹ • v) = v
        rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  exact ⟨embedding.toHomeomorph.trans (Homeomorph.setCongr image)⟩

/-- The half-open annulus `S¹ × [0, 1/2)` is homeomorphic to the standard piece, through the radius
`1 - x/2`. -/
theorem lower_homeo :
    Nonempty ({q : Ann | (q.2 : ℝ) < 1 / 2} ≃ₜ pieceSet) := by
  have hradii : {q : Ann | (q.2 : ℝ) < 1 / 2} =
      {q : Ann | (fun x : ℝ => 1 - x / 2) q.2 ∈ Ioc (3 / 4 : ℝ) 1} := by
    ext p
    obtain ⟨hp0, hp1⟩ := p.2.2
    simp only [mem_ofPred_eq, mem_Ioc]
    exact ⟨fun hp => ⟨by linarith, by linarith⟩, fun hp => by linarith [hp.1]⟩
  rw [hradii]
  refine piece_homeo (fun x : ℝ => 1 - x / 2) (by fun_prop)
    (fun a _ b _ hab => by
      have heq : 1 - a / 2 = 1 - b / 2 := hab
      linarith)
    (fun x hx => by linarith [hx.2])
    fun t ht => ⟨2 * (1 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring⟩

/-- The half-open annulus `S¹ × (1/2, 1]` is homeomorphic to the standard piece, through the radius
`(1 + x)/2`. -/
theorem upper_homeo :
    Nonempty ({q : Ann | 1 / 2 < (q.2 : ℝ)} ≃ₜ pieceSet) := by
  have hradii : {q : Ann | 1 / 2 < (q.2 : ℝ)} =
      {q : Ann | (fun x : ℝ => (1 + x) / 2) q.2 ∈ Ioc (3 / 4 : ℝ) 1} := by
    ext p
    obtain ⟨hp0, hp1⟩ := p.2.2
    simp only [mem_ofPred_eq, mem_Ioc]
    exact ⟨fun hp => ⟨by linarith, by linarith⟩, fun hp => by linarith [hp.1]⟩
  rw [hradii]
  refine piece_homeo (fun x : ℝ => (1 + x) / 2) (by fun_prop)
    (fun a _ b _ hab => by
      have heq : (1 + a) / 2 = (1 + b) / 2 := hab
      linarith)
    (fun x hx => by linarith [hx.1])
    fun t ht => ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩

/-- A splitting system of loops in Turaev's sense (§5.2, Step 8) for the annulus `ℝ/ℤ × [0, 1]`
regarded as an X-surface over `(ℝ/ℤ, 0)`. It has one loop, the core circle `S¹ × {1/2}`. Removing
it leaves `S¹ × [0, 1/2)` and `S¹ × (1/2, 1]`, and each of these is a disc with one hole, of radius
`3/4`, without the boundary circle of the hole (the circle along which we cut). -/
def ssA :
    annulusX.SplittingSystem where
  N := 1
  loop _ := coreLoop
  isEmbedding := fun _ => isEmbedding_coreLoop
  range_subset_interior _ := by
    rintro _ ⟨c, rfl⟩
    -- the core has height `1/2`, whereas boundary points have height `0` or `1`
    have avoids : coreLoop c ∉ (𝓡∂ 2).boundary Ann := by
      rw [boundary_ann]
      intro onEdge
      rcases (show (half : ℝ) = 0 ∨ (half : ℝ) = 1 from onEdge) with bottom | top
      · norm_num [half] at bottom
      · norm_num [half] at top
    rewrite [← ModelWithCorners.compl_boundary]
    exact avoids
  pairwise_disjoint i j distinct := absurd (Subsingleton.elim i j) distinct
  isPiece x hx := by
    -- the height function is continuous, so both halves are open
    have height : Continuous fun p : Ann => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have openLo : IsOpen {p : Ann | (p.2 : ℝ) < 1 / 2} := isOpen_lt height continuous_const
    have openHi : IsOpen {p : Ann | 1 / 2 < (p.2 : ℝ)} := isOpen_lt continuous_const height
    have disj : Disjoint {p : Ann | (p.2 : ℝ) < 1 / 2} {p : Ann | 1 / 2 < (p.2 : ℝ)} :=
      disjoint_left.2 fun p lo hi =>
        lt_irrefl (p.2 : ℝ)
          (lt_trans (show (p.2 : ℝ) < 1 / 2 from lo) (show 1 / 2 < (p.2 : ℝ) from hi))
    have side : x ∈ {p : Ann | (p.2 : ℝ) < 1 / 2} ∪ {p : Ann | 1 / 2 < (p.2 : ℝ)} :=
      compl_range_core ▸ hx
    -- the component of `x` is the half containing it, hence a model piece
    have model : Nonempty (connectedComponentIn (⋃ _i : Fin 1, range coreLoop)ᶜ x ≃ₜ
        pieceSet) := by
      rcases side with lo | hi
      · rw [component_eq compl_range_core openLo openHi disj isPreconnected_lower lo]
        exact lower_homeo
      · rw [component_eq (compl_range_core.trans (union_comm _ _)) openHi openLo disj.symm
          isPreconnected_upper hi]
        exact upper_homeo
    obtain ⟨φ⟩ := model
    refine ⟨1, fun _ => 0, fun _ => 3 / 4, {some 0}, ?_, ?_, ?_, ?_⟩
    · norm_num
    · intro _
      refine ⟨by norm_num, ?_⟩
      exact Metric.closedBall_subset_ball (by norm_num)
    · exact fun i j distinct => absurd (Subsingleton.elim i j) distinct
    · refine ⟨φ.trans (Homeomorph.setCongr ?_)⟩
      -- it remains to match the two descriptions of `{3/4 < ‖v‖ ≤ 1}`
      ext v
      simp only [Set.mem_sdiff, mem_iUnion, mem_singleton_iff, mem_ofPred_eq, pieceSet,
        Metric.mem_ball, Metric.mem_closedBall, Metric.mem_sphere, dist_zero_right,
        exists_const, exists_eq_left, exists_prop, Option.elim]
      constructor
      · intro h
        exact ⟨⟨h.2, not_lt.2 h.1.le⟩, h.1.ne'⟩
      · rintro ⟨⟨outer, inner⟩, off⟩
        exact ⟨(lt_or_eq_of_le (not_lt.1 inner)).resolve_right fun h => off h.symm, outer⟩

end Annulus

end CrossedAlgebra
end QT.Witnesses.AlgebraicTopology.HQFT

end
