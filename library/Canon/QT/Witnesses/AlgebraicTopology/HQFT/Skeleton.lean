/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/Instances/Sphere.lean
  Copyright (c) 2021 Heather Macbeth. Authors: Heather Macbeth
-/
import Canon.AlgebraicTopology.HQFT.Skeleton
import Canon.AlgebraicTopology.HQFT.Skeleton.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

open Set Filter Topology Bundle
open scoped Manifold ContDiff

noncomputable section

open HQFT

namespace QT.Witnesses.AlgebraicTopology.HQFT.Skeleton

/-- Reads off the only component of a vector in `ℝ¹`. -/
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
    x = coord x • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) :=
      (smul_single_eq x).symm
    _ = 0 := by rw [hx, zero_smul]

theorem coord_ne_zero {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    coord x ≠ 0 :=
  fun hcoord => hx (eq_zero_of_coord hcoord)

theorem continuous_coord : Continuous coord := by
  change Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0
  exact PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0

theorem coord_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    coord (r • x) = r * coord x := by
  change (r • x) 0 = r * x 0
  rw [PiLp.smul_apply, smul_eq_mul]

/-- On a line, a linear endomorphism is multiplication by its determinant. -/
theorem coord_apply_eq_det_mul
    (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) :
    coord (A x) =
      LinearMap.det
        (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) * coord x := by
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      coord (A (EuclideanSpace.single 0 1)) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis,
      Matrix.det_unique, LinearMap.toMatrix_apply, Fin.default_eq_zero,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rfl
  rw [hdet]
  calc
    coord (A x) = coord (A (x 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))) := by
      rw [smul_single_eq]
    _ = x 0 * coord (A (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) := by
      rw [map_smul, coord_smul]
    _ = coord (A (EuclideanSpace.single 0 1)) * coord x := mul_comm _ _

/-- The bookkeeping of real signs on which the coherence condition rests. -/
theorem sign_aux {x y z m : ℝ} (hx : x ≠ 0) (hz : z ≠ 0) (hm : m ≠ 0)
    (hy : y = m * z) (hxz : 0 < x * z) :
    0 < (if 0 < x then (1 : ℝ) else -1) *
      (if 0 < y then (1 : ℝ) else -1) * m := by
  subst hy
  rcases lt_or_gt_of_ne hx with hx' | hx' <;>
    rcases lt_or_gt_of_ne hz with hz' | hz' <;>
    rcases lt_or_gt_of_ne hm with hm' | hm' <;>
    split_ifs with h₁ h₂ <;>
    nlinarith

theorem cast_ite_sign (P : Prop) [Decidable P] :
    ((((if P then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) : ℝ) =
      if P then (1 : ℝ) else -1 := by
  by_cases h : P <;> simp [h]

/-- The standard unit vector of `T₁S¹ = ℝ¹`, used as a nonzero generator of the Lie algebra of
the circle. -/
def circleGen :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

theorem circleGen_ne_zero : circleGen ≠ 0 := by
  intro hgen
  have hcomponent : circleGen 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := by rw [hgen]
  simp [circleGen] at hcomponent

/-- The left-invariant field on `S¹` with value `e₁` at the identity, evaluated at `z`. This is
`d(L_z)₁ e₁`, seen as an element of `T_z S¹ = ℝ¹`. -/
def circleField (z : Circle) :
    EuclideanSpace ℝ (Fin 1) :=
  mulInvariantVectorField (I := 𝓡 1) (G := Circle) circleGen z

/-- Left multiplication on the circle is differentiable everywhere. -/
theorem mdifferentiableAt_mul_left (p z : Circle) :
    MDifferentiableAt (𝓡 1) (𝓡 1) (p * ·) z := by
  have htranslation := contMDiff_mul_left (I := 𝓡 1) (n := 1) (G := Circle) (a := p)
  exact htranslation.mdifferentiableAt one_ne_zero

/-- The left-invariant field vanishes nowhere: `d(L_{z⁻¹})_z` undoes `d(L_z)₁`. -/
theorem circleField_ne_zero (z : Circle) :
    circleField z ≠ 0 := by
  intro hvanish
  have hround : HasMFDerivAt (𝓡 1) (𝓡 1) ((z⁻¹ * ·) ∘ (z * ·)) (1 : Circle)
      ((mfderiv (𝓡 1) (𝓡 1) (z⁻¹ * ·) (z * 1)).comp (mfderiv (𝓡 1) (𝓡 1) (z * ·) 1)) :=
    HasMFDerivAt.comp (1 : Circle) (mdifferentiableAt_mul_left z⁻¹ (z * 1)).hasMFDerivAt
      (mdifferentiableAt_mul_left z 1).hasMFDerivAt
  have hidentity : HasMFDerivAt (𝓡 1) (𝓡 1) id (1 : Circle)
      ((mfderiv (𝓡 1) (𝓡 1) (z⁻¹ * ·) (z * 1)).comp (mfderiv (𝓡 1) (𝓡 1) (z * ·) 1)) :=
    hround.congr_of_eventuallyEq (Eventually.of_forall fun w => (inv_mul_cancel_left z w).symm)
  have hmaps := hidentity.mfderiv
  rw [mfderiv_id] at hmaps
  have hvalue := DFunLike.congr_fun hmaps circleGen
  simp only [ContinuousLinearMap.coe_id', id_eq] at hvalue
  have hfirst : mfderiv (𝓡 1) (𝓡 1) (z * ·) (1 : Circle) circleGen = 0 := hvanish
  have hsecond : mfderiv (𝓡 1) (𝓡 1) (z⁻¹ * ·) (z * 1)
      (mfderiv (𝓡 1) (𝓡 1) (z * ·) (1 : Circle) circleGen) = 0 := by
    rw [hfirst]
    exact map_zero _
  exact circleGen_ne_zero (hvalue.trans hsecond)

/-- The left-invariant field as a section, that is, with values in the total space of `TS¹`. -/
def fieldSection (z : Circle) :
    TangentBundle (𝓡 1) Circle :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) z (circleField z)

/-- The vector of the field at `z`, written in the preferred chart at `p`. -/
def fieldIn (p z : Circle) :
    EuclideanSpace ℝ (Fin 1) :=
  tangentCoordChange (𝓡 1) z p z (circleField z)

theorem fieldIn_self (p : Circle) :
    fieldIn p p = circleField p :=
  tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 1) p)

theorem fieldIn_comp {p z : Circle} (hz : z ∈ (extChartAt (𝓡 1) p).source) :
    tangentCoordChange (𝓡 1) p z z (fieldIn p z) = circleField z := by
  have hown := mem_extChartAt_source (I := 𝓡 1) z
  rw [fieldIn, tangentCoordChange_comp ⟨⟨hown, hz⟩, hown⟩, tangentCoordChange_self hown]

/-- Written in the chart at `p`, the field is continuous at `p`: it is what the local
trivialisation at `p` gives as fibre component of the continuous section `fieldSection`. -/
theorem continuousAt_fieldIn (p : Circle) :
    ContinuousAt (fieldIn p) p := by
  have hsection : Continuous fieldSection :=
    (contMDiff_mulInvariantVectorField
      (I := 𝓡 1) (G := Circle) circleGen).continuous
  have hmem : fieldSection p ∈
      (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) p).source := by
    rw [Trivialization.mem_source]
    exact mem_chart_source _ _
  have hlocal : ContinuousAt
      ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) p) ∘ fieldSection) p := by
    refine ContinuousAt.comp (f := fieldSection) (x := p) ?_ hsection.continuousAt
    exact
      (Trivialization.continuousOn _).continuousAt
        ((trivializationAt _ _ p).open_source.mem_nhds hmem)
  have hfibre : fieldIn p = Prod.snd ∘
      ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) p) ∘ fieldSection) :=
    rfl
  rw [hfibre]
  exact continuous_snd.continuousAt.comp hlocal

/-- The derivative of `exp : ℝ → S¹` at `0`, typed explicitly as a continuous linear map
`ℝ → ℝ¹`. -/
def expDeriv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0

/-- The derivative of the translation `L_z` at `1`, typed explicitly as a continuous linear
endomorphism of `ℝ¹`. -/
def mulDeriv (z : Circle) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  mfderiv (𝓡 1) (𝓡 1) (z * ·) 1

theorem mulDeriv_circleGen (z : Circle) :
    mulDeriv z circleGen = circleField z :=
  rfl

/-- The velocity at time `0` of `t ↦ exp(it)`. It lies in `T₁S¹`, which is `ℝ¹` by way of the
chart at `1`. -/
def expVelocity :
    EuclideanSpace ℝ (Fin 1) :=
  expDeriv 1

/-- The coordinate `κ` of the initial velocity of `exp` in the chart at `1`. It is not zero, but
whether it is positive depends on a `Classical.choice` inside Mathlib's stereographic chart. -/
def κ : ℝ := coord expVelocity

theorem expVelocity_eq :
    expVelocity = κ • circleGen :=
  (smul_single_eq expVelocity).symm

theorem expDeriv_two_pi : expDeriv (2 * Real.pi) = (2 * Real.pi) • expVelocity :=
  calc
    expDeriv (2 * Real.pi) = expDeriv ((2 * Real.pi) • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = (2 * Real.pi) • expVelocity := map_smul expDeriv (2 * Real.pi) (1 : ℝ)

/-- At a point `u` known to equal `0`, the map `exp` has its derivative at `0` as derivative. -/
theorem hasMFDerivAt_exp_of_eq {u : ℝ} (hzero : u = 0) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp u
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0) := by
  subst hzero
  have hexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 Circle.exp := contMDiff_circleExp
  exact (hexp.mdifferentiableAt one_ne_zero).hasMFDerivAt

/-- At a point `q` known to equal `1`, the map `L_z` has its derivative at `1` as derivative. -/
theorem hasMFDerivAt_mul_left_of_eq (z : Circle) {q : Circle} (hone : q = 1) :
    HasMFDerivAt (𝓡 1) (𝓡 1) (z * ·) q
      (mfderiv (𝓡 1) (𝓡 1) (z * ·) 1) := by
  subst hone
  exact (mdifferentiableAt_mul_left z 1).hasMFDerivAt

/-- `ℂ` has real dimension `1 + 1`. Stated this way, and used as a local instance, it opens the
sphere API to the circle. -/
theorem finrank_real_complex_fact' :
    Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  Complex.finrank_real_complex_fact

attribute [local instance]
  finrank_real_complex_fact'

/-- The inclusion of the circle in `ℂ` is continuously differentiable. -/
theorem contMDiff_coe_circle :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun w : Circle => (w : ℂ)) :=
  contMDiff_coe_sphere

/-- The derivative of the inclusion `S¹ ↪ ℂ` at `exp 0`, typed explicitly as a continuous linear
map `ℝ¹ → ℂ`. -/
def coeDeriv :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
  mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (Circle.exp 0)

/-- Viewed in `ℂ`, the curve `t ↦ exp(it)` has derivative `i` at `0`. -/
theorem hasDerivAt_coe_exp :
    HasDerivAt (fun r : ℝ => ((Circle.exp r : Circle) : ℂ))
      Complex.I 0 := by
  have hformula : (fun r : ℝ => ((Circle.exp r : Circle) : ℂ)) =
      fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I) :=
    funext fun r => Circle.coe_exp r
  have hentire : HasDerivAt (fun w : ℂ => Complex.exp (w * Complex.I))
      (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I))
      ((0 : ℝ) : ℂ) :=
    (Complex.hasDerivAt_exp _).comp _
      ((hasDerivAt_id _).mul_const Complex.I)
  have hrestricted := hentire.comp_ofReal
  rw [hformula]
  simpa using hrestricted

/-- The number `κ` is nonzero. If it were zero, the chain rule for `exp` followed by `S¹ ↪ ℂ`
would give `i = 0`. -/
theorem κ_ne_zero : κ ≠ 0 := by
  intro hvanish
  have hstill : expDeriv 1 = 0 := eq_zero_of_coord hvanish
  have hcurve := hasMFDerivAt_exp_of_eq (u := (0 : ℝ)) rfl
  have hcoe : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (Circle.exp 0)
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (Circle.exp 0)) :=
    MDifferentiableAt.hasMFDerivAt (contMDiff_coe_circle.mdifferentiableAt one_ne_zero)
  have hcomposite : HasFDerivAt (fun r : ℝ => ((Circle.exp r : Circle) : ℂ))
      (coeDeriv.comp expDeriv) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hcoe.comp (0 : ℝ) hcurve)
  have himag : (coeDeriv.comp expDeriv) 1 = Complex.I :=
    hcomposite.hasDerivAt.unique hasDerivAt_coe_exp
  refine Complex.I_ne_zero ?_
  calc
    Complex.I = coeDeriv (expDeriv 1) := himag.symm
    _ = coeDeriv 0 := by rw [hstill]
    _ = 0 := map_zero coeDeriv

/-- The sign given to the preferred chart at `z`. It says whether the rotation `t ↦ z · exp(it)`
sets off in the positive direction of that chart, where its velocity has coordinate `κ` times the
coordinate of `d(L_z)₁ e₁`. -/
def loopSign (z : Circle) : ℤˣ :=
  if 0 < κ * coord (circleField z) then 1 else -1

/-- The orientation of `S¹`, as a choice of chart signs, for which `t ↦ exp(2πit)` is a positive
loop. Coherence holds because the left-invariant field, written in the chart at `p`, keeps its sign
near `p`, while a change of chart multiplies it by the determinant of the coordinate change. The
constant factor `κ` plays no part in this. -/
def loopOrientation :
    ManifoldOrientation (𝓡 1) Circle where
  sign := loopSign
  eventually_coherent p := by
    have hp : κ * coord (circleField p) ≠ 0 :=
      mul_ne_zero κ_ne_zero (coord_ne_zero (circleField_ne_zero p))
    have hproduct : ContinuousAt
        (fun z => (κ * coord (circleField p)) * (κ * coord (fieldIn p z))) p :=
      continuousAt_const.mul
        (continuousAt_const.mul (continuous_coord.continuousAt.comp (continuousAt_fieldIn p)))
    have hstart : 0 < (κ * coord (circleField p)) * (κ * coord (fieldIn p p)) := by
      rw [fieldIn_self]
      exact mul_self_pos.2 hp
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 1) p,
      hproduct.eventually (lt_mem_nhds hstart)] with z hz hagree
    have htransition : coord (circleField z) =
        LinearMap.det (tangentCoordChange (𝓡 1) p z z :
          EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) * coord (fieldIn p z) := by
      rw [← fieldIn_comp hz]
      exact coord_apply_eq_det_mul _ _
    have hfactors := coord_ne_zero (circleField_ne_zero z)
    rw [htransition] at hfactors
    have hweighted : κ * coord (circleField z) =
        LinearMap.det (tangentCoordChange (𝓡 1) p z z :
          EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) * (κ * coord (fieldIn p z)) := by
      rw [htransition]
      ring
    simp only [cast_ite_sign, Int.cast_mul, Units.val_mul, loopSign]
    exact sign_aux hp (mul_ne_zero κ_ne_zero (right_ne_zero_of_mul hfactors))
      (left_ne_zero_of_mul hfactors) hweighted hagree

/-- The loop `t ↦ exp(2πit)`, defined for every real time. -/
def loopMap (r : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * r)

theorem loopMap_eq (a b : ℝ) :
    loopMap b = loopMap a * Circle.exp (2 * Real.pi * (b - a)) := by
  unfold loopMap
  rw [← Circle.exp_add]
  exact congrArg Circle.exp (by ring)

/-- The derivative of the loop at time `a`, read in charts and typed explicitly as a continuous
linear map `ℝ → ℝ¹`. -/
def loopDeriv (a : ℝ) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (mulDeriv (loopMap a)).comp (expDeriv.comp
    (ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.pi)))

theorem hasMFDerivAt_loopMap (a : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) loopMap a (loopDeriv a) := by
  -- `loopMap` is `r ↦ loopMap a * exp (2π(r - a))`; its three factors follow, outermost first
  have hrotate : HasMFDerivAt (𝓡 1) (𝓡 1) (loopMap a * ·)
      (Circle.exp (2 * Real.pi * (a - a))) (mfderiv (𝓡 1) (𝓡 1) (loopMap a * ·) 1) :=
    hasMFDerivAt_mul_left_of_eq _ (by simp only [sub_self, mul_zero, Circle.exp_zero])
  have hwrap : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp
      (2 * Real.pi * (a - a)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0) :=
    hasMFDerivAt_exp_of_eq (by simp only [sub_self, mul_zero])
  have hphase : HasDerivAt (fun r : ℝ => 2 * Real.pi * (r - a)) (2 * Real.pi) a := by
    have hscaled := ((hasDerivAt_id a).sub_const a).const_mul (2 * Real.pi)
    simpa using hscaled
  have hphase' := hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_iff_hasFDerivAt.1 hphase)
  have hcomposite := hrotate.comp a (hwrap.comp a hphase')
  exact hcomposite.congr_of_eventuallyEq (Eventually.of_forall fun r => loopMap_eq a r)

/-- In the chart at `loopMap a`, the loop has velocity `2π κ · coord (circleField (loopMap a))`. -/
theorem coord_loopDeriv_one (a : ℝ) : coord (loopDeriv a 1) =
    2 * Real.pi * (κ * coord (circleField (loopMap a))) :=
  calc
    coord (loopDeriv a 1) = coord (mulDeriv (loopMap a) (expDeriv (2 * Real.pi))) := by
      rw [loopDeriv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    _ = coord ((2 * Real.pi) • κ • mulDeriv (loopMap a) circleGen) := by
      rw [expDeriv_two_pi, map_smul, expVelocity_eq, map_smul]
    _ = 2 * Real.pi * (κ * coord (circleField (loopMap a))) := by
      rw [coord_smul, coord_smul, mulDeriv_circleGen]

/-- The preferred chart at `z`, differentiated at `z` itself and regarded as a plain continuous
linear map. It is the identity. -/
def chartDeriv (z : Circle) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  mfderiv (𝓡 1) (𝓡 1)
    (chartAt (EuclideanSpace ℝ (Fin 1)) z) z

theorem chartDeriv_apply (z : Circle) (v : EuclideanSpace ℝ (Fin 1)) :
    chartDeriv z v = v := by
  have hown := mem_extChartAt_source (I := 𝓡 1) z
  have hchange := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 1)
    (mem_chart_source (EuclideanSpace ℝ (Fin 1)) z)
  rw [chartDeriv, hchange]
  exact tangentCoordChange_self hown

/-- Read in the chart at `loopMap a`, the loop is differentiable at `a`, and its derivative there
is the coordinate of `loopDeriv a 1`. -/
theorem hasDerivAt_chart_loopMap (a : ℝ) :
    HasDerivAt (fun r => extChartAt (𝓡 1) (loopMap a) (loopMap r) 0)
      (coord (loopDeriv a 1)) a := by
  have hsource := mem_chart_source (EuclideanSpace ℝ (Fin 1)) (loopMap a)
  have hchart := hasMFDerivAt_extChartAt (I := 𝓡 1) hsource
  have hread : HasFDerivAt (fun r : ℝ => extChartAt (𝓡 1) (loopMap a) (loopMap r))
      ((chartDeriv (loopMap a)).comp (loopDeriv a)) a := hasMFDerivAt_iff_hasFDerivAt.1 <|
    hchart.comp a (hasMFDerivAt_loopMap a)
  have hone : ((chartDeriv (loopMap a)).comp (loopDeriv a)) 1 = loopDeriv a 1 := by
    rw [ContinuousLinearMap.comp_apply, chartDeriv_apply]
  have hvelocity : HasDerivAt (fun r : ℝ => extChartAt (𝓡 1) (loopMap a) (loopMap r))
      (loopDeriv a 1) a := by
    have hraw := hread.hasDerivAt
    rwa [hone] at hraw
  exact (EuclideanSpace.proj (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt a hvelocity

/-- The loop runs in the positive direction of `loopOrientation`: just after time `a`, its
coordinate in the chart at `loopMap a`, multiplied by the loop sign, exceeds the value at `a`. -/
theorem eventually_pos (a : ℝ) :
    ∀ᶠ r in 𝓝[>] a, 0 < (((loopSign (loopMap a) : ℤˣ) : ℤ) : ℝ) *
      (extChartAt (𝓡 1) (loopMap a) (loopMap r) 0
        - extChartAt (𝓡 1) (loopMap a) (loopMap a) 0) := by
  have hspeed : 0 < (((loopSign (loopMap a) : ℤˣ) : ℤ) : ℝ) * coord (loopDeriv a 1) := by
    have hfield := mul_ne_zero κ_ne_zero
      (coord_ne_zero (circleField_ne_zero (loopMap a)))
    rw [coord_loopDeriv_one, loopSign, cast_ite_sign]
    split_ifs with hsign
    · rw [one_mul]
      exact mul_pos Real.two_pi_pos hsign
    · have hbackward := mul_neg_of_pos_of_neg Real.two_pi_pos
        (lt_of_le_of_ne (not_lt.1 hsign) hfield)
      linarith
  have hslope := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_chart_loopMap a)).const_mul
    (((loopSign (loopMap a) : ℤˣ) : ℤ) : ℝ)
  have hquotient : ∀ᶠ r in 𝓝[≠] a, 0 < (((loopSign (loopMap a) : ℤˣ) : ℤ) : ℝ) *
      slope (fun u => extChartAt (𝓡 1) (loopMap a) (loopMap u) 0) a r :=
    hslope.eventually (lt_mem_nhds hspeed)
  have hfiner : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_mono a fun r (hr : a < r) => ne_of_gt hr
  filter_upwards [hfiner hquotient, self_mem_nhdsWithin] with r hr hlater
  have hlength : (0 : ℝ) < r - a := sub_pos.2 hlater
  rw [slope_def_field, ← mul_div_assoc] at hr
  exact ((div_pos_iff.1 hr).resolve_right fun hboth => lt_asymm hboth.2 hlength).1

/-- `S¹` as a pointed closed manifold: base point `1`, oriented along the loop. -/
def pointedCircleLoop :
    PointedClosedManifold.{0} 1 where
  M := Circle
  orientation := loopOrientation
  basepoints := {1}
  existsUnique_basepoint _ :=
    ⟨1, ⟨Set.mem_singleton 1, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ 1⟩,
      fun _ hother => hother.1⟩

/-- The `(S¹, 1)`-manifold given by the loop-oriented circle and the identity
`S¹ → S¹ = K(ℤ, 1)` as characteristic map; its characteristic class is that of the loop. -/
def circleXLoop :
    XManifold.{0} Circle 1 1 :=
  { pointedCircleLoop with
    charMap := ContinuousMap.id Circle
    charMap_basepoint := fun _ hmem => hmem }

theorem circleXLoop_basepoints :
    circleXLoop.basepoints = ({1} : Set Circle) :=
  rfl

theorem coe_eq_one (p : circleXLoop.basepoints) : p.1 = (1 : Circle) := by
  have hmem : p.1 ∈ ({1} : Set Circle) := p.2
  exact Set.mem_singleton_iff.1 hmem

/-- The loop `t ↦ exp(2πit)` based at `1`, which generates the fundamental group. -/
def generatorLoop :
    Path (1 : Circle) 1 where
  toFun r := Circle.exp (2 * Real.pi * (r : ℝ))
  continuous_toFun := by
    have hphase : Continuous fun r : unitInterval => 2 * Real.pi * (r : ℝ) := by fun_prop
    exact Circle.exp.continuous.comp hphase
  source' := by simp
  target' := by simp

/-- The generator loop, transported to the base point `p`, which can only be `1`. -/
def loop (p : circleXLoop.basepoints) :
    Path (p : circleXLoop.M) p :=
  generatorLoop.cast
    (coe_eq_one p) (coe_eq_one p)

/-- The element `g ∈ π₁(S¹, 1)ᵐᵒᵖ` represented by the characteristic map along the loop. The
opposite group encodes Turaev's product; this is what the labels must multiply to in the
splitting condition of Step 1. -/
def loopClass (p : circleXLoop.basepoints) :
    (FundamentalGroup Circle 1)ᵐᵒᵖ :=
  MulOpposite.op <| FundamentalGroup.fromPath <| Path.Homotopic.Quotient.mk <|
    ((loop p).map circleXLoop.charMap.continuous).cast
      (circleXLoop.charMap_basepoint p p.2).symm
      (circleXLoop.charMap_basepoint p p.2).symm

/-- The times `1/3` and `2/3` at which the loop is split. -/
def splitTime (k : Fin 2) :
    unitInterval :=
  ⟨((k : ℕ) + 1) / 3, by positivity, by
    have hk : (k : ℕ) ≤ 1 := by have hbound := k.isLt; omega
    have hreal : ((k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hk
    linarith⟩

theorem splitTime_strictMono : StrictMono splitTime := by
  intro k l hkl
  have hcast : ((k : ℕ) : ℝ) < ((l : ℕ) : ℝ) := Nat.cast_lt.2 (Fin.lt_def.1 hkl)
  have hthirds : (((k : ℕ) : ℝ) + 1) / 3 < (((l : ℕ) : ℝ) + 1) / 3 := by linarith
  exact hthirds

theorem splitTime_pos (k : Fin 2) :
    0 < splitTime k := by
  have hthird : (0 : ℝ) < (((k : ℕ) : ℝ) + 1) / 3 := by positivity
  exact hthird

theorem splitTime_lt_one (k : Fin 2) :
    splitTime k < 1 := by
  have hk : (k : ℕ) ≤ 1 := Nat.le_of_lt_succ k.isLt
  have hreal : ((k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hk
  have hthird : (((k : ℕ) : ℝ) + 1) / 3 < 1 := by linarith
  exact hthird

/-- Before time `1` the loop never visits a point twice. -/
theorem loopMap_injOn :
    Set.InjOn (fun r : unitInterval => loopMap r) (Set.Iio 1) := by
  intro a ha b hb hab
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hab
  have ha1 : (a : ℝ) < 1 := by
    have hbound := Set.mem_Iio.1 ha
    exact_mod_cast hbound
  have hb1 : (b : ℝ) < 1 := by
    have hbound := Set.mem_Iio.1 hb
    exact_mod_cast hbound
  have ha0 := a.2.1
  have hb0 := b.2.1
  -- the two times differ by the integer `k`, which lies strictly between `-1` and `1`
  have hgap : (k : ℝ) = a - b := by
    have hturns : 2 * Real.pi * (k : ℝ) = 2 * Real.pi * ((a : ℝ) - b) := by
      linear_combination (-1 : ℝ) * hk
    exact mul_left_cancel₀ Real.two_pi_pos.ne' hturns
  have hk0 : k = 0 := by
    have habove : (k : ℝ) < 1 := by rw [hgap]; linarith
    have hbelow : (-1 : ℝ) < k := by rw [hgap]; linarith
    have habove' : k < 1 := by exact_mod_cast habove
    have hbelow' : -1 < k := by exact_mod_cast hbelow
    omega
  rw [hk0, Int.cast_zero] at hgap
  apply Subtype.ext
  linarith

/-- Every point of the circle lies on the loop. -/
theorem range_loopMap :
    Set.range (fun r : unitInterval => loopMap r) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  have hperiod : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨⟨Int.fract (x / (2 * Real.pi)),
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
  change Circle.exp (2 * Real.pi * Int.fract (x / (2 * Real.pi))) = Circle.exp x
  rw [Circle.exp_eq_exp]
  refine ⟨-⌊x / (2 * Real.pi)⌋, ?_⟩
  rw [← Int.self_sub_floor]
  push_cast
  field_simp
  ring

/-- `List.ofFn` applied to the pair `![x, y]` gives a list with product `x * y`. -/
theorem prod_ofFn_two {H : Type*} [Group H] (x y : H) :
    (List.ofFn ![x, y]).prod = x * y := by
  simp [List.ofFn_succ]

/-- A splitting of the circle (Turaev §8.5, Step 1). On the oriented circle `(S¹, 1, id)` the
positive loop passes first through `exp(2πi/3)` and then through `exp(4πi/3)`. With `g` the class
of the loop, these split points carry `h₁ = g⁻¹` and `h₂ = g²`, whose product `h₁ h₂ = g` is the
class of the characteristic map `S¹ → S¹`. -/
def circleSplitting :
    circleXLoop.Splitting where
  n _ := 2
  n_pos _ := by norm_num
  point p k := loop p (splitTime k)
  label p :=
    ![(loopClass p)⁻¹, loopClass p ^ 2]
  isSplit p := by
    refine ⟨loop p, splitTime, loopMap_injOn, ?_, ?_,
      splitTime_strictMono, fun k => ⟨splitTime_pos k, splitTime_lt_one k, rfl⟩, ?_⟩
    · -- the loop fills the component of the base point
      show Set.range (fun r : unitInterval => loopMap r) = @connectedComponent Circle _ p.1
      rw [coe_eq_one p, range_loopMap, PreconnectedSpace.connectedComponent_eq_univ]
    · -- the loop is positively oriented
      intro r _ _
      have hnear : Tendsto (fun v : unitInterval => (v : ℝ)) (𝓝[>] r) (𝓝 (r : ℝ)) :=
        continuous_subtype_val.continuousWithinAt
      have hinclusion : Tendsto (fun v : unitInterval => (v : ℝ)) (𝓝[>] r) (𝓝[>] (r : ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hnear, eventually_nhdsWithin_of_forall fun v hv =>
          Set.mem_Ioi.2 (Subtype.coe_lt_coe.2 (Set.mem_Ioi.1 hv))⟩
      exact hinclusion.eventually (eventually_pos (r : ℝ))
    · -- the labels multiply to the class of the loop
      show (List.ofFn ![(loopClass p)⁻¹, loopClass p ^ 2]).prod = loopClass p
      rw [prod_ofFn_two, sq, inv_mul_cancel_left]

/-- The splitting has two different split points, by injectivity of the loop on `[0, 1)`. -/
theorem circleSplitting_point_ne (p : circleXLoop.basepoints) :
    circleSplitting.point p (0 : Fin 2) ≠ circleSplitting.point p (1 : Fin 2) := by
  intro hsame
  have hfirst : splitTime 0 ∈ Set.Iio (1 : unitInterval) := Set.mem_Iio.2 (splitTime_lt_one 0)
  have hsecond : splitTime 1 ∈ Set.Iio (1 : unitInterval) := Set.mem_Iio.2 (splitTime_lt_one 1)
  have htimes := loopMap_injOn hfirst hsecond hsame
  have hindices : (0 : Fin 2) = 1 := splitTime_strictMono.injective htimes
  exact absurd hindices (by decide)

/-- The label at the first split point is the inverse of the loop class: `h₁ = g⁻¹`. -/
theorem circleSplitting_label_zero (p : circleXLoop.basepoints) :
    circleSplitting.label p (0 : Fin 2) = (loopClass p)⁻¹ :=
  rfl

namespace Torus

open Metric Manifold
open Topology.CWComplex

instance : Fact ((0 : ℝ) < 1) where
  out := one_pos

/-- The additive circle `ℝ/ℤ`. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- The torus `ℝ²/ℤ²`, as a product of two circles. -/
abbrev Tor := Circ × Circ

/-- The representative in `[0, 1)` of a class in `ℝ/ℤ`. -/
def lift (y : Circ) : ℝ :=
  (AddCircle.equivIco 1 0 y : ℝ)

lemma lift_mem (y : Circ) :
    lift y ∈ Ico (0 : ℝ) 1 := by
  have hupper : (AddCircle.equivIco 1 0 y : ℝ) < 0 + 1 := (AddCircle.equivIco 1 0 y).2.2
  exact ⟨(AddCircle.equivIco 1 0 y).2.1, hupper.trans_eq (zero_add 1)⟩

lemma coe_lift (y : Circ) :
    ((lift y : ℝ) : Circ) = y :=
  AddCircle.coe_equivIco

lemma lift_coe {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    lift t = t := by
  refine AddCircle.equivIco_coe_of_mem ?_
  simpa using ht

lemma lift_pos {x : Circ} (hx : x ≠ 0) :
    0 < lift x := by
  refine lt_of_le_of_ne (lift_mem x).1 fun hzero => hx ?_
  rw [← coe_lift x, ← hzero]
  simp

lemma continuousAt_lift {x : Circ} (hx : x ≠ 0) :
    ContinuousAt lift x := by
  refine continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco 1 0 fun hcut => hx ?_)
  simpa using hcut

lemma coe_ne_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : Circ) ≠ 0 := by
  intro hclass
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨ht.1.le, ht.2⟩] at hclass
  exact ht.1.ne' hclass

/-- The map `r ↦ (r + 1)/2 + c` wrapping `[-1, 1]` once around `ℝ/ℤ`, with both ends at `c`. -/
def arc (c : Circ) :
    PartialEquiv ℝ Circ where
  toFun r := (((r + 1) / 2 : ℝ) : Circ) + c
  invFun x := 2 * lift (x - c) - 1
  source := Ioo (-1) 1
  target := {c}ᶜ
  map_source' r hr := by
    simp only [add_eq_right, mem_singleton_iff, mem_compl_iff]
    exact coe_ne_zero ⟨by linarith [hr.1], by linarith [hr.2]⟩
  map_target' x hx := by
    have hbelow := lift_pos (sub_ne_zero.2 hx)
    have habove := (lift_mem (x - c)).2
    exact ⟨by linarith, by linarith⟩
  left_inv' r hr := by
    simp only [add_sub_cancel_right]
    rw [lift_coe ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    ring
  right_inv' x hx := by
    have hhalf : (2 * lift (x - c) - 1 + 1) / 2 = lift (x - c) := by ring
    show ((((2 * lift (x - c) - 1 + 1) / 2 : ℝ)) : Circ) + c = x
    rw [hhalf, coe_lift]
    abel

lemma arc_apply (c : Circ) (t : ℝ) :
    arc c t = (((t + 1) / 2 : ℝ) : Circ) + c :=
  rfl

lemma arc_symm_apply (c y : Circ) :
    (arc c).symm y = 2 * lift (y - c) - 1 :=
  rfl

lemma arc_neg_one (c : Circ) :
    arc c (-1) = c := by
  simp [arc_apply]

lemma arc_one (c : Circ) :
    arc c 1 = c := by
  simp [AddCircle.coe_period, arc_apply]

lemma continuous_arc (c : Circ) :
    Continuous (arc c) := by
  have hhalf : Continuous fun r : ℝ => (r + 1) / 2 := by fun_prop
  exact ((AddCircle.continuous_mk' 1).comp hhalf).add continuous_const

lemma continuousOn_arc_symm (c : Circ) :
    ContinuousOn (arc c).symm {c}ᶜ := by
  intro x hx
  have hlift : ContinuousAt lift (x - c) := continuousAt_lift (sub_ne_zero.2 hx)
  have hshift : ContinuousAt (fun z : Circ ↦ lift (z - c)) x :=
    ContinuousAt.comp (f := fun z ↦ z - c) hlift (continuous_sub_right c).continuousAt
  have hformula : ContinuousAt (fun z : Circ ↦ 2 * lift (z - c) - 1) x :=
    (continuousAt_const.mul hshift).sub continuousAt_const
  exact hformula.continuousWithinAt

lemma arc_mem_iff {c : Circ} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    arc c t = c ↔ t = -1 ∨ t = 1 := by
  refine ⟨fun hend => ?_, ?_⟩
  · by_contra hinner
    obtain ⟨hleft, hright⟩ := not_or.1 hinner
    have hopen : t ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 fun e => hleft e.symm, lt_of_le_of_ne ht.2 hright⟩
    exact (arc c).map_source hopen hend
  · rintro (rfl | rfl)
    exacts [arc_neg_one c, arc_one c]

lemma image_arc_Ioo (c : Circ) :
    arc c '' Ioo (-1) 1 = {c}ᶜ :=
  PartialEquiv.image_source_eq_target (arc c)

lemma image_arc_Icc (c : Circ) :
    arc c '' Icc (-1) 1 = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hz : z = c
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, (arc_one c).trans hz.symm⟩
  · have hmem : (arc c).symm z ∈ Ioo (-1 : ℝ) 1 := (arc c).map_target hz
    exact ⟨(arc c).symm z, Ioo_subset_Icc_self hmem, (arc c).right_inv hz⟩

lemma mem_ball_one {v : Fin 1 → ℝ} :
    v ∈ ball (0 : Fin 1 → ℝ) 1 ↔ v 0 ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  rw [Fin.forall_fin_one, Real.norm_eq_abs]
  exact abs_lt

lemma mem_closedBall_one {v : Fin 1 → ℝ} :
    v ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ v 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [Fin.forall_fin_one, Real.norm_eq_abs]
  exact abs_le

lemma mem_sphere_iff' {d : ℕ} {v : Fin d → ℝ} :
    v ∈ sphere (0 : Fin d → ℝ) 1 ↔
      v ∈ closedBall (0 : Fin d → ℝ) 1 ∧ v ∉ ball (0 : Fin d → ℝ) 1 := by
  constructor
  · intro h
    exact ⟨Metric.sphere_subset_closedBall h, fun hb ↦
      (Metric.mem_ball.1 hb).ne (Metric.mem_sphere.1 h)⟩
  · intro h
    have hfar : ¬ dist v 0 < 1 := fun hb ↦ h.2 (Metric.mem_ball.2 hb)
    exact Metric.mem_sphere.2 (le_antisymm (Metric.mem_closedBall.1 h.1) (not_lt.1 hfar))

lemma mem_sphere_one {v : Fin 1 → ℝ} :
    v ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ v 0 = -1 ∨ v 0 = 1 := by
  rw [mem_sphere_iff']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := mem_closedBall_one.1 h.1
    rcases eq_or_lt_of_le hc.1 with hend | hlow
    · exact Or.inl hend.symm
    · have hup : ¬ v 0 < 1 := fun hlt ↦ h.2 (mem_ball_one.2 ⟨hlow, hlt⟩)
      exact Or.inr (le_antisymm hc.2 (not_lt.1 hup))
  · rw [mem_closedBall_one, mem_ball_one]
    rcases h with hend | hend
    · rw [hend]
      norm_num
    · rw [hend]
      norm_num

lemma mem_ball_two {v : Fin 2 → ℝ} :
    v ∈ ball (0 : Fin 2 → ℝ) 1 ↔ v 0 ∈ Ioo (-1 : ℝ) 1 ∧ v 1 ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  rw [Fin.forall_fin_two, Real.norm_eq_abs, Real.norm_eq_abs]
  exact and_congr abs_lt abs_lt

lemma mem_closedBall_two {v : Fin 2 → ℝ} :
    v ∈ closedBall (0 : Fin 2 → ℝ) 1 ↔ v 0 ∈ Icc (-1 : ℝ) 1 ∧ v 1 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [Fin.forall_fin_two, Real.norm_eq_abs, Real.norm_eq_abs]
  exact and_congr abs_le abs_le

/-- The vertex of the grid, the single point `(c, c)`, as a 0-cell. -/
def c0 (c : Circ) :
    PartialEquiv (Fin 0 → ℝ) Tor where
  toFun _ := (c, c)
  invFun _ := 0
  source := ball 0 1
  target := {(c, c)}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self one_pos
  left_inv' v _ := Subsingleton.elim _ v
  right_inv' _ hp := (mem_singleton_iff.1 hp).symm

/-- The 1-cell running horizontally: the points `(x, c)` with `x ≠ c`. -/
def cH (c : Circ) :
    PartialEquiv (Fin 1 → ℝ) Tor where
  toFun v := (arc c (v 0), c)
  invFun q := fun _ ↦ (arc c).symm q.1
  source := ball 0 1
  target := {q | q.1 ≠ c ∧ q.2 = c}
  map_source' _ hv := ⟨(arc c).map_source (mem_ball_one.1 hv), rfl⟩
  map_target' _ hq := mem_ball_one.2 ((arc c).map_target hq.1)
  left_inv' v hv := by
    funext k
    fin_cases k
    exact (arc c).left_inv (mem_ball_one.1 hv)
  right_inv' _ hq := Prod.ext ((arc c).right_inv hq.1) hq.2.symm

/-- The 1-cell running vertically: the points `(c, y)` with `y ≠ c`. -/
def cV (c : Circ) :
    PartialEquiv (Fin 1 → ℝ) Tor where
  toFun v := (c, arc c (v 0))
  invFun q := fun _ ↦ (arc c).symm q.2
  source := ball 0 1
  target := {q | q.1 = c ∧ q.2 ≠ c}
  map_source' _ hv := ⟨rfl, (arc c).map_source (mem_ball_one.1 hv)⟩
  map_target' _ hq := mem_ball_one.2 ((arc c).map_target hq.2)
  left_inv' v hv := by
    funext k
    fin_cases k
    exact (arc c).left_inv (mem_ball_one.1 hv)
  right_inv' _ hq := Prod.ext hq.1.symm ((arc c).right_inv hq.2)

/-- The open 2-cell, the complement of both grid lines: `x ≠ c` and `y ≠ c`. -/
def c2 (c : Circ) :
    PartialEquiv (Fin 2 → ℝ) Tor where
  toFun v := (arc c (v 0), arc c (v 1))
  invFun q := ![(arc c).symm q.1, (arc c).symm q.2]
  source := ball 0 1
  target := {q | q.1 ≠ c ∧ q.2 ≠ c}
  map_source' _ hv :=
    ⟨(arc c).map_source (mem_ball_two.1 hv).1, (arc c).map_source (mem_ball_two.1 hv).2⟩
  map_target' _ hq := mem_ball_two.2 ⟨(arc c).map_target hq.1, (arc c).map_target hq.2⟩
  left_inv' v hv := by
    obtain ⟨hv0, hv1⟩ := mem_ball_two.1 hv
    funext k
    fin_cases k
    · exact (arc c).left_inv hv0
    · exact (arc c).left_inv hv1
  right_inv' _ hq := Prod.ext ((arc c).right_inv hq.1) ((arc c).right_inv hq.2)

lemma c0_ball (c : Circ) :
    c0 c '' ball 0 1 = {(c, c)} :=
  (c0 c).image_source_eq_target

lemma c0_closedBall (c : Circ) :
    c0 c '' closedBall 0 1 = {(c, c)} := by
  ext p
  constructor
  · rintro ⟨v, -, rfl⟩
    exact mem_singleton_iff.2 rfl
  · rintro rfl
    exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩

lemma sphere_zero_eq :
    sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
  refine subset_empty_iff.1 fun v hv ↦ ?_
  have hnorm := mem_sphere_zero_iff_norm.1 hv
  rw [Subsingleton.elim v 0, norm_zero] at hnorm
  exact absurd hnorm zero_ne_one

lemma cH_ball (c : Circ) :
    cH c '' ball 0 1 = {q | q.1 ≠ c ∧ q.2 = c} :=
  PartialEquiv.image_source_eq_target (cH c)

lemma cV_ball (c : Circ) :
    cV c '' ball 0 1 = {q | q.1 = c ∧ q.2 ≠ c} :=
  PartialEquiv.image_source_eq_target (cV c)

lemma c2_ball (c : Circ) :
    c2 c '' ball 0 1 = {q | q.1 ≠ c ∧ q.2 ≠ c} :=
  PartialEquiv.image_source_eq_target (c2 c)

lemma cH_closedBall (c : Circ) :
    cH c '' closedBall 0 1 = {q | q.2 = c} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨v, -, hv⟩
    exact (congrArg Prod.snd hv).symm
  · intro h
    have hy : y = c := h
    obtain ⟨r, hr, hx⟩ : x ∈ arc c '' Icc (-1) 1 :=
      (image_arc_Icc c).symm.subset (mem_univ x)
    exact ⟨fun _ ↦ r, mem_closedBall_one.2 hr, Prod.ext hx hy.symm⟩

lemma cV_closedBall (c : Circ) :
    cV c '' closedBall 0 1 = {q | q.1 = c} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨v, -, hv⟩
    exact (congrArg Prod.fst hv).symm
  · intro h
    have hx : x = c := h
    obtain ⟨r, hr, hy⟩ : y ∈ arc c '' Icc (-1) 1 :=
      (image_arc_Icc c).symm.subset (mem_univ y)
    exact ⟨fun _ ↦ r, mem_closedBall_one.2 hr, Prod.ext hx.symm hy⟩

lemma c2_closedBall (c : Circ) :
    c2 c '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall ?_
  rintro ⟨x, y⟩
  have hsurj : ∀ z : Circ, z ∈ arc c '' Icc (-1) 1 := fun z ↦
    (image_arc_Icc c).symm.subset (mem_univ z)
  obtain ⟨r, hr, hx⟩ := hsurj x
  obtain ⟨t, ht, hy⟩ := hsurj y
  exact ⟨![r, t], mem_closedBall_two.2 ⟨hr, ht⟩, Prod.ext hx hy⟩

lemma cH_sphere (c : Circ) :
    cH c '' sphere 0 1 = {(c, c)} := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h : arc c (v 0) = c :=
      (arc_mem_iff (mem_closedBall_one.1 (mem_sphere_iff'.1 hv).1)).2 (mem_sphere_one.1 hv)
    exact mem_singleton_iff.2 (Prod.ext h rfl)
  · rintro rfl
    exact ⟨fun _ ↦ 1, mem_sphere_one.2 (Or.inr rfl), Prod.ext (arc_one c) rfl⟩

lemma cV_sphere (c : Circ) :
    cV c '' sphere 0 1 = {(c, c)} := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h : arc c (v 0) = c :=
      (arc_mem_iff (mem_closedBall_one.1 (mem_sphere_iff'.1 hv).1)).2 (mem_sphere_one.1 hv)
    exact mem_singleton_iff.2 (Prod.ext rfl h)
  · rintro rfl
    exact ⟨fun _ ↦ 1, mem_sphere_one.2 (Or.inr rfl), Prod.ext rfl (arc_one c)⟩

lemma c2_sphere (c : Circ) :
    c2 c '' sphere 0 1 ⊆ {q | q.1 = c ∨ q.2 = c} := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨hc, hb⟩ := mem_sphere_iff'.1 hv
  obtain ⟨hc0, hc1⟩ := mem_closedBall_two.1 hc
  have key : ∀ r ∈ Icc (-1 : ℝ) 1, arc c r ≠ c → r ∈ Ioo (-1 : ℝ) 1 := fun r hr hne ↦
    ⟨lt_of_le_of_ne hr.1 fun h ↦ hne ((arc_mem_iff hr).2 (Or.inl h.symm)),
      lt_of_le_of_ne hr.2 fun h ↦ hne ((arc_mem_iff hr).2 (Or.inr h))⟩
  by_contra hcon
  have hcon' : ¬(arc c (v 0) = c ∨ arc c (v 1) = c) := hcon
  obtain ⟨h0, h1⟩ := not_or.1 hcon'
  exact hb (mem_ball_two.2 ⟨key _ hc0 h0, key _ hc1 h1⟩)

lemma continuous_cH (c : Circ) :
    Continuous (cH c) := by
  have h : Continuous fun v : Fin 1 → ℝ ↦ arc c (v 0) :=
    (continuous_arc c).comp (continuous_apply 0)
  exact h.prodMk continuous_const

lemma continuous_cV (c : Circ) :
    Continuous (cV c) := by
  have h : Continuous fun v : Fin 1 → ℝ ↦ arc c (v 0) :=
    (continuous_arc c).comp (continuous_apply 0)
  exact continuous_const.prodMk h

lemma continuous_c2 (c : Circ) :
    Continuous (c2 c) := by
  have h (k : Fin 2) : Continuous fun v : Fin 2 → ℝ ↦ arc c (v k) :=
    (continuous_arc c).comp (continuous_apply k)
  exact (h 0).prodMk (h 1)

lemma continuousOn_cH_symm (c : Circ) :
    ContinuousOn (cH c).symm (cH c).target := by
  refine continuousOn_pi.2 fun _ ↦ ?_
  exact (continuousOn_arc_symm c).comp continuous_fst.continuousOn fun _ hq ↦ hq.1

lemma continuousOn_cV_symm (c : Circ) :
    ContinuousOn (cV c).symm (cV c).target := by
  refine continuousOn_pi.2 fun _ ↦ ?_
  exact (continuousOn_arc_symm c).comp continuous_snd.continuousOn fun _ hq ↦ hq.2

lemma continuousOn_c2_symm (c : Circ) :
    ContinuousOn (c2 c).symm (c2 c).target := by
  rw [continuousOn_pi]
  intro k
  fin_cases k
  · exact (continuousOn_arc_symm c).comp continuous_fst.continuousOn fun _ hq ↦ hq.1
  · exact (continuousOn_arc_symm c).comp continuous_snd.continuousOn fun _ hq ↦ hq.2

/-- The index types of the cells of `T`: a vertex, two edges (`true` is the horizontal one and
`false` the vertical one), a single face, and nothing above dimension two. -/
def TCell : ℕ → Type
  | 0 => Unit
  | 1 => Bool
  | 2 => Unit
  | _ + 3 => Empty

/-- The characteristic maps of the grid whose lines cross at `(c, c)`. -/
def TMap (c : Circ) :
    (k : ℕ) → TCell k → PartialEquiv (Fin k → ℝ) Tor
  | 0, _ => c0 c
  | 1, b => cond b (cH c) (cV c)
  | 2, _ => c2 c
  | _ + 3, e => Empty.elim e

/-- The pair of propositions recording, for each coordinate of a point, whether it is `c`. The
open cell of the grid containing the point can be read off from it. -/
def code (c : Circ) (q : Tor) : Prop × Prop :=
  (q.1 = c, q.2 = c)

/-- The value that `code` takes on the points of a given open cell. -/
def tcode : (Σ k, TCell k) → Prop × Prop
  | ⟨0, _⟩ => (True, True)
  | ⟨1, true⟩ => (False, True)
  | ⟨1, false⟩ => (True, False)
  | ⟨2, _⟩ => (False, False)
  | ⟨_ + 3, e⟩ => Empty.elim e

lemma tcode_injective :
    Function.Injective tcode := by
  rintro ⟨k, a⟩ ⟨l, b⟩ hab
  match k, a, l, b, hab with
  | 0, (), 0, (), _ => rfl
  | 1, true, 1, true, _ => rfl
  | 1, false, 1, false, _ => rfl
  | 2, (), 2, (), _ => rfl
  | _ + 3, absent, _, _, _ => exact absent.elim
  | _, _, _ + 3, absent, _ => exact absent.elim
  | 0, (), 1, true, hab => simp [tcode] at hab
  | 1, true, 0, (), hab => simp [tcode] at hab
  | 0, (), 1, false, hab => simp [tcode] at hab
  | 1, false, 0, (), hab => simp [tcode] at hab
  | 0, (), 2, (), hab => simp [tcode] at hab
  | 2, (), 0, (), hab => simp [tcode] at hab
  | 1, true, 1, false, hab => simp [tcode] at hab
  | 1, false, 1, true, hab => simp [tcode] at hab
  | 1, true, 2, (), hab => simp [tcode] at hab
  | 2, (), 1, true, hab => simp [tcode] at hab
  | 1, false, 2, (), hab => simp [tcode] at hab
  | 2, (), 1, false, hab => simp [tcode] at hab

lemma code_eq (c : Circ) :
    ∀ σ : Σ k, TCell k, ∀ q ∈ TMap c σ.1 σ.2 '' ball 0 1, code c q = tcode σ
  | ⟨0, ()⟩, p, hp => by
    have hq : p ∈ c0 c '' ball 0 1 := hp
    rw [c0_ball, mem_singleton_iff] at hq
    rw [hq]
    simp [code, tcode]
  | ⟨1, true⟩, p, hp => by
    have hq : p ∈ cH c '' ball 0 1 := hp
    rw [cH_ball] at hq
    simp [code, tcode, hq.1, hq.2]
  | ⟨1, false⟩, p, hp => by
    have hq : p ∈ cV c '' ball 0 1 := hp
    rw [cV_ball] at hq
    simp [code, tcode, hq.1, hq.2]
  | ⟨2, ()⟩, p, hp => by
    have hq : p ∈ c2 c '' ball 0 1 := hp
    rw [c2_ball] at hq
    simp [code, tcode, hq.1, hq.2]
  | ⟨_ + 3, e⟩, _, _ => e.elim

lemma pairwiseDisjoint_T (c : Circ) (S : Set (Σ k, TCell k)) :
    S.PairwiseDisjoint (fun σ ↦ TMap c σ.1 σ.2 '' ball 0 1) := by
  intro σ _ τ _ hne
  refine Set.disjoint_left.2 fun q hσ hτ ↦ ?_
  have hcode : tcode σ = tcode τ := (code_eq c σ q hσ).symm.trans (code_eq c τ q hτ)
  exact hne (tcode_injective hcode)

lemma source_T (c : Circ) :
    ∀ (k : ℕ) (a : TCell k), (TMap c k a).source = ball 0 1
  | 0, _ => rfl
  | 1, false => rfl
  | 1, true => rfl
  | 2, _ => rfl
  | _ + 3, e => e.elim

lemma continuousOn_T (c : Circ) :
    ∀ (k : ℕ) (a : TCell k), ContinuousOn (TMap c k a) (closedBall 0 1)
  | 0, _ => continuousOn_const
  | 1, false => (continuous_cV c).continuousOn
  | 1, true => (continuous_cH c).continuousOn
  | 2, _ => (continuous_c2 c).continuousOn
  | _ + 3, e => e.elim

lemma continuousOn_symm_T (c : Circ) :
    ∀ (k : ℕ) (a : TCell k), ContinuousOn (TMap c k a).symm (TMap c k a).target
  | 0, _ => continuousOn_const
  | 1, false => continuousOn_cV_symm c
  | 1, true => continuousOn_cH_symm c
  | 2, _ => continuousOn_c2_symm c
  | _ + 3, e => e.elim

lemma finite_T :
    ∀ k : ℕ, Finite (TCell k)
  | 0 => (inferInstance : Finite Unit)
  | 1 => (inferInstance : Finite Bool)
  | 2 => (inferInstance : Finite Unit)
  | _ + 3 => (inferInstance : Finite Empty)

lemma mem_vertex (c : Circ) :
    (c, c) ∈ ⋃ (l : ℕ) (_ : l < 1) (b : TCell l), TMap c l b '' closedBall 0 1 := by
  have h : (c, c) ∈ c0 c '' closedBall 0 1 := by
    rw [c0_closedBall]
    exact mem_singleton (c, c)
  exact mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), h⟩⟩

lemma mapsTo_T (c : Circ) :
    ∀ (k : ℕ) (a : TCell k), MapsTo (TMap c k a) (sphere 0 1)
      (⋃ (l : ℕ) (_ : l < k) (b : TCell l), TMap c l b '' closedBall 0 1)
  | 0, _ => by
    rw [sphere_zero_eq]
    exact mapsTo_empty _ _
  | 1, true => fun v hv ↦ by
    have h := (cH_sphere c).subset (mem_image_of_mem _ hv)
    rw [mem_singleton_iff] at h
    exact h ▸ mem_vertex c
  | 1, false => fun v hv ↦ by
    have h := (cV_sphere c).subset (mem_image_of_mem _ hv)
    rw [mem_singleton_iff] at h
    exact h ▸ mem_vertex c
  | 2, _ => fun v hv ↦ by
    rcases c2_sphere c (mem_image_of_mem _ hv) with hx | hy
    · have hedge : c2 c v ∈ cV c '' closedBall 0 1 := (cV_closedBall c).symm.subset hx
      exact mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨false, hedge⟩⟩
    · have hedge : c2 c v ∈ cH c '' closedBall 0 1 := (cH_closedBall c).symm.subset hy
      exact mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨true, hedge⟩⟩
  | _ + 3, e => e.elim

/-- The CW structure `T` on the torus, given by the grid whose lines cross at `(0, 0)`. -/
instance cwT :
    CWComplex (univ : Set Tor) :=
  CWComplex.mkFinite
    univ TCell (TMap 0)
    (Filter.eventually_atTop.2 ⟨3, fun m hm ↦ by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [add_comm]
      exact inferInstanceAs (IsEmpty Empty)⟩)
    finite_T
    (source_T 0)
    (continuousOn_T 0)
    (continuousOn_symm_T 0)
    (pairwiseDisjoint_T 0 _)
    (mapsTo_T 0)
    (eq_univ_of_forall fun q ↦ mem_iUnion₂.2 ⟨2, (), by
      rw [show TMap 0 2 () = c2 0 from rfl, c2_closedBall]
      trivial⟩)

/-- The index types of the cells of the graph `Γ`: a single vertex with two loops attached. -/
def GCell : ℕ → Type
  | 0 => Unit
  | 1 => Bool
  | _ + 2 => Empty

/-- The characteristic maps of `Γ`, whose edges are the two grid lines meeting at `(c, c)`. -/
def GMap (c : Circ) :
    (k : ℕ) → GCell k → PartialEquiv (Fin k → ℝ) Tor
  | 0, _ => c0 c
  | 1, b => cond b (cH c) (cV c)
  | _ + 2, e => Empty.elim e

/-- The class of `1/2` in `ℝ/ℤ`. -/
def half : Circ :=
  ((1 / 2 : ℝ) : Circ)

/-- The subset of the torus underlying `Γ`: the union of the closed curves `y = 1/2` and
`x = 1/2`. -/
def G : Set Tor := {q | q.2 = half} ∪ {q | q.1 = half}

/-- Each cell of `Γ` viewed as a cell of the full grid, so that disjointness of the open cells of
`Γ` follows from the statement for `T`. -/
def GtoT : (Σ k, GCell k) → Σ k, TCell k
  | ⟨0, ()⟩ => ⟨0, ()⟩
  | ⟨1, b⟩ => ⟨1, b⟩
  | ⟨_ + 2, e⟩ => Empty.elim e

lemma GtoT_injective :
    Function.Injective GtoT := by
  rintro ⟨k, u⟩ ⟨l, w⟩ huw
  match k, u, l, w, huw with
  | 0, (), 0, (), _ => rfl
  | 1, u, 1, w, huw =>
    obtain rfl : u = w := eq_of_heq (Sigma.mk.inj huw).2
    rfl
  | _ + 2, absent, _, _, _ => exact absent.elim
  | _, _, _ + 2, absent, _ => exact absent.elim
  | 0, (), 1, _, huw =>
    have hdim := (Sigma.mk.inj huw).1
    exact absurd hdim (by decide)
  | 1, _, 0, (), huw =>
    have hdim := (Sigma.mk.inj huw).1
    exact absurd hdim (by decide)

lemma GMap_eq (c : Circ) :
    ∀ τ : (Σ k, GCell k), HEq (GMap c τ.1 τ.2) (TMap c (GtoT τ).1 (GtoT τ).2)
  | ⟨0, ()⟩ => HEq.refl _
  | ⟨1, _⟩ => HEq.refl _
  | ⟨_ + 2, absent⟩ => absent.elim

/-- `Γ` as a CW complex, with one vertex and two loops. -/
instance cwG : CWComplex G :=
  CWComplex.mkFinite
    G GCell (GMap half)
    (Filter.eventually_atTop.2 ⟨2, fun m hm ↦ by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [add_comm]
      exact inferInstanceAs (IsEmpty Empty)⟩)
    (fun
      | 0 =>
        inferInstanceAs (Finite Unit)
      | 1 =>
        inferInstanceAs (Finite Bool)
      | _ + 2 =>
        inferInstanceAs (Finite Empty))
    (fun
      | 0, _ => rfl
      | 1, true => rfl
      | 1, false => rfl
      | _ + 2, absent => absent.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, true => (continuous_cH half).continuousOn
      | 1, false => (continuous_cV half).continuousOn
      | _ + 2, absent => absent.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, true => continuousOn_cH_symm half
      | 1, false => continuousOn_cV_symm half
      | _ + 2, absent => absent.elim)
    (by
      intro σ _ τ _ hστ
      have hdisj := pairwiseDisjoint_T half univ (mem_univ (GtoT σ)) (mem_univ (GtoT τ))
        (GtoT_injective.ne hστ)
      match σ, τ, hdisj with
      | ⟨0, ()⟩, ⟨0, ()⟩, hd => exact hd
      | ⟨0, ()⟩, ⟨1, _⟩, hd => exact hd
      | ⟨1, _⟩, ⟨0, ()⟩, hd => exact hd
      | ⟨1, _⟩, ⟨1, _⟩, hd => exact hd
      | ⟨_ + 2, absent⟩, _, _ => exact absent.elim
      | _, ⟨_ + 2, absent⟩, _ => exact absent.elim)
    (fun
      | 0, _ => by
        rw [sphere_zero_eq]
        exact mapsTo_empty _ _
      | 1, true => fun v hv ↦ by
        have hend := (cH_sphere half).subset (mem_image_of_mem _ hv)
        have hvertex := (c0_closedBall half).symm.subset hend
        exact mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), hvertex⟩⟩
      | 1, false => fun v hv ↦ by
        have hend := (cV_sphere half).subset (mem_image_of_mem _ hv)
        have hvertex := (c0_closedBall half).symm.subset hend
        exact mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), hvertex⟩⟩
      | _ + 2, absent => absent.elim)
    (by
      refine subset_antisymm (iUnion₂_subset fun k u ↦ ?_)
        (union_subset (fun q hq ↦ ?_) (fun q hq ↦ ?_))
      · match k, u with
        | 0, () =>
          refine (c0_closedBall half).subset.trans ?_
          refine singleton_subset_iff.2 ?_
          exact Or.inl rfl
        | 1, true => exact fun q hq ↦ Or.inl ((cH_closedBall half).subset hq)
        | 1, false => exact fun q hq ↦ Or.inr ((cV_closedBall half).subset hq)
        | _ + 2, absent => exact absent.elim
      · have hline : q ∈ cH half '' closedBall 0 1 := (cH_closedBall half).symm.subset hq
        exact mem_iUnion₂.2 ⟨1, true, hline⟩
      · have hline : q ∈ cV half '' closedBall 0 1 := (cV_closedBall half).symm.subset hq
        exact mem_iUnion₂.2 ⟨1, false, hline⟩)

/-- The representative of `u ∈ ℝ/ℤ` lying in the half-open interval `[t, t + 1)`. -/
def L (t : ℝ) (u : Circ) : ℝ :=
  (AddCircle.equivIco 1 t u : ℝ)

lemma L_mem (t : ℝ) (u : Circ) : L t u ∈ Ico t (t + 1) :=
  (AddCircle.equivIco 1 t u).property

lemma coe_L (t : ℝ) (u : Circ) : ((L t u : ℝ) : Circ) = u := by
  exact AddCircle.coe_equivIco

lemma L_coe {a r : ℝ} (hmem : r ∈ Ico a (a + 1)) : L a r = r := by
  exact AddCircle.equivIco_coe_of_mem hmem

lemma L_coe_eq (t s : ℝ) :
    L t s = toIcoMod one_pos t s := by
  simp [QuotientAddGroup.equivIcoMod_coe, AddCircle.equivIco, L]

lemma L_ne {a : ℝ} {x : Circ} (hcut : x ≠ a) : L a x ≠ a := by
  intro hval
  apply hcut
  rw [← coe_L a x, hval]

lemma continuousAt_L {a : ℝ} {x : Circ} (hcut : x ≠ a) : ContinuousAt (L a) x := by
  have hequiv := AddCircle.continuousAt_equivIco 1 a hcut
  exact continuous_subtype_val.continuousAt.comp hequiv

/-- The point of the Euclidean plane with coordinates `x` and `y`. -/
def vec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
lemma vec_zero (x y : ℝ) :
    vec x y 0 = x := rfl

@[simp]
lemma vec_one (x y : ℝ) :
    vec x y 1 = y := rfl

lemma vec_eta (p : EuclideanSpace ℝ (Fin 2)) :
    vec (p 0) (p 1) = p := by
  ext k
  fin_cases k
  · rfl
  · rfl

lemma vec_add (x y x' y' : ℝ) :
    vec x y + vec x' y' = vec (x + x') (y + y') := by
  ext k
  fin_cases k
  · rfl
  · rfl

lemma continuous_vec : Continuous fun q : ℝ × ℝ ↦ vec q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · exact continuous_fst
  · exact continuous_snd

lemma coe_ne_of_mem {a r : ℝ}
    (hmem : r ∈ Ioo a (a + 1)) : (r : Circ) ≠ a := by
  intro hcoe
  have ha : a ∈ Ico a (a + 1) := left_mem_Ico.2 (by linarith)
  exact hmem.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self hmem) ha).1 hcoe)

/-- A chart of the torus onto the square `(1, 2)²`, which lies in the interior of the half-plane.
Its inverse sends `(s, t)` to the class of `(s - 1 + c, t - 1 + d)` modulo `ℤ²`. -/
def tchart (c d : ℝ) :
    OpenPartialHomeomorph Tor (EuclideanHalfSpace 2) where
  toFun p := ⟨vec (L c p.1 + 1 - c) (L d p.2 + 1 - d), by
    have hlow := (mem_Ico.1 (L_mem c p.1)).1
    simp only [vec_zero]
    linarith⟩
  invFun y := (((y.1 0 - 1 + c : ℝ) : Circ), ((y.1 1 - 1 + d : ℝ) : Circ))
  source := {p | p.1 ≠ c ∧ p.2 ≠ d}
  target := {y | y.1 0 ∈ Ioo 1 2 ∧ y.1 1 ∈ Ioo 1 2}
  map_source' p hp := by
    have lo1 : c < L c p.1 := lt_of_le_of_ne (mem_Ico.1 (L_mem c p.1)).1 (L_ne hp.1).symm
    have hi1 : L c p.1 < c + 1 := (mem_Ico.1 (L_mem c p.1)).2
    have lo2 : d < L d p.2 := lt_of_le_of_ne (mem_Ico.1 (L_mem d p.2)).1 (L_ne hp.2).symm
    have hi2 : L d p.2 < d + 1 := (mem_Ico.1 (L_mem d p.2)).2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [vec_zero, vec_one] <;> linarith
  map_target' y hy := ⟨coe_ne_of_mem ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩,
    coe_ne_of_mem ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
  left_inv' p _ := by
    show ((((L c p.1 + 1 - c - 1 + c : ℝ)) : Circ), (((L d p.2 + 1 - d - 1 + d : ℝ)) : Circ)) = p
    have e1 : L c p.1 + 1 - c - 1 + c = L c p.1 := by ring
    have e2 : L d p.2 + 1 - d - 1 + d = L d p.2 := by ring
    rw [e1, e2, coe_L, coe_L]
  right_inv' y hy := by
    have m1 : y.1 0 - 1 + c ∈ Ico c (c + 1) := ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
    have m2 : y.1 1 - 1 + d ∈ Ico d (d + 1) := ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
    apply Subtype.ext
    show vec (L c ((y.1 0 - 1 + c : ℝ) : Circ) + 1 - c) (L d ((y.1 1 - 1 + d : ℝ) : Circ) + 1 - d)
      = y.1
    rw [L_coe m1, L_coe m2]
    conv_rhs => rw [← vec_eta y.1]
    congr 1 <;> ring
  open_source := by
    have hfst : IsOpen {p : Tor | p.1 ≠ (c : Circ)} :=
      isOpen_ne_fun continuous_fst continuous_const
    have hsnd : IsOpen {p : Tor | p.2 ≠ (d : Circ)} :=
      isOpen_ne_fun continuous_snd continuous_const
    exact hfst.inter hsnd
  open_target := by
    have hcoord (i : Fin 2) : Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact (isOpen_Ioo.preimage (hcoord 0)).inter (isOpen_Ioo.preimage (hcoord 1))
  continuousOn_toFun := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have k1 : ContinuousAt (fun r : Tor ↦ L c r.1 + 1 - c) p :=
      (((continuousAt_L hp.1).comp continuous_fst.continuousAt).add continuousAt_const).sub
        continuousAt_const
    have k2 : ContinuousAt (fun r : Tor ↦ L d r.2 + 1 - d) p :=
      (((continuousAt_L hp.2).comp continuous_snd.continuousAt).add continuousAt_const).sub
        continuousAt_const
    exact ContinuousAt.codRestrict (t := {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 0}) _
      (continuous_vec.continuousAt.comp (k1.prodMk k2))
  continuousOn_invFun := by
    have hcoord (i : Fin 2) : Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    have hreal (i : Fin 2) (e : ℝ) :
        Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 i - 1 + e :=
      ((hcoord i).sub continuous_const).add continuous_const
    have hclass (i : Fin 2) (e : ℝ) :
        Continuous fun y : EuclideanHalfSpace 2 ↦ ((y.1 i - 1 + e : ℝ) : Circ) :=
      (AddCircle.continuous_mk' 1).comp (hreal i e)
    exact ((hclass 0 c).prodMk (hclass 1 d)).continuousOn

/-- The parameter at which the preferred chart around `u ∈ ℝ/ℤ` is cut: a lift of the point
antipodal to `u`. -/
def base (u : Circ) : ℝ :=
  L 0 u + 1 / 2

lemma ne_base (u : Circ) :
    u ≠ ((base u : ℝ) : Circ) := by
  intro hu
  have hshift : ((L 0 u : ℝ) : Circ) + ((1 / 2 : ℝ) : Circ) = ((L 0 u : ℝ) : Circ) :=
    calc
      ((L 0 u : ℝ) : Circ) + ((1 / 2 : ℝ) : Circ) = ((base u : ℝ) : Circ) := by
        rw [← AddCircle.coe_add, ← base]
      _ = u := hu.symm
      _ = ((L 0 u : ℝ) : Circ) := (coe_L 0 u).symm
  have hzero : ((1 / 2 : ℝ) : Circ) = 0 := add_left_cancel (hshift.trans (add_zero _).symm)
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by norm_num, by norm_num⟩] at hzero
  norm_num at hzero

instance torusCharted :
    ChartedSpace (EuclideanHalfSpace 2) Tor where
  atlas := range fun e : ℝ × ℝ ↦ tchart e.1 e.2
  chartAt p := tchart (base p.1) (base p.2)
  mem_chart_source p := ⟨ne_base p.1, ne_base p.2⟩
  chart_mem_atlas p := ⟨(base p.1, base p.2), rfl⟩

/-- The change of coordinates from the chart at `(c, d)` to the chart at `(c', d')`, as a map of
the Euclidean plane. -/
def trans (c d c' d' : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (tchart c' d' ((tchart c d).symm ((𝓡∂ 2).symm y))).1

lemma symm_val {w : EuclideanSpace ℝ (Fin 2)} (hnonneg : 0 ≤ w 0) :
    ((𝓡∂ 2).symm w).1 = w := by
  refine (𝓡∂ 2).right_inv ?_
  rw [range_modelWithCornersEuclideanHalfSpace, mem_setOf_eq]
  exact hnonneg

lemma L_coe_eq' (t s : ℝ) : L t s = s - toIcoDiv one_pos t s :=
  (L_coe_eq t s).trans (by rw [← self_sub_toIcoDiv_zsmul, zsmul_one])

/-- Near each point of its domain, a change of charts on the torus is a translation. -/
lemma trans_eventuallyEq (c d c' d' : ℝ) {v : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < v 0)
    (hfst : ((v 0 - 1 + c : ℝ) : Circ) ≠ c')
    (hsnd : ((v 1 - 1 + d : ℝ) : Circ) ≠ d') :
    ∃ e, trans c d c' d' =ᶠ[𝓝 v] fun y ↦ y + e := by
  have hcoord (i : Fin 2) : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y i :=
    PiLp.continuous_apply 2 _ i
  have hnear : ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 v, 0 < y 0 :=
    (hcoord 0).continuousAt.eventually (lt_mem_nhds hpos)
  have hlim (i : Fin 2) (t : ℝ) :
      Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i - 1 + t) (𝓝 v) (𝓝 (v i - 1 + t)) :=
    (((hcoord i).sub continuous_const).add continuous_const).tendsto v
  have div0 := (eventuallyEq_toIcoDiv_nhds one_pos c'
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 hfst)).comp_tendsto (hlim 0 c)
  have div1 := (eventuallyEq_toIcoDiv_nhds one_pos d'
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 hsnd)).comp_tendsto (hlim 1 d)
  refine ⟨vec (c - c' - toIcoDiv one_pos c' (v 0 - 1 + c))
    (d - d' - toIcoDiv one_pos d' (v 1 - 1 + d)), ?_⟩
  filter_upwards [div0, div1, hnear] with y hy0 hy1 hy
  simp only [Function.comp_apply] at hy0 hy1
  have hval := symm_val hy.le
  show vec (L c' (((((𝓡∂ 2).symm y).1 0 - 1 + c : ℝ)) : Circ) + 1 - c')
    (L d' (((((𝓡∂ 2).symm y).1 1 - 1 + d : ℝ)) : Circ) + 1 - d') = _
  rw [hval, L_coe_eq', L_coe_eq', hy0, hy1]
  conv_rhs => rw [← vec_eta y]
  rw [vec_add]
  congr 1 <;> ring

lemma range_mem_nhds {z : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < z 0) :
    range (𝓡∂ 2) ∈ 𝓝 z := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have hsub : {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} ⊆ range (𝓡∂ 2) := by
    intro y hy
    rw [range_modelWithCornersEuclideanHalfSpace, mem_setOf_eq]
    exact le_of_lt hy
  exact mem_of_superset (hopen.mem_nhds hpos) hsub

instance torusManifold :
    IsManifold (𝓡∂ 2) ∞ Tor := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨c, d⟩, rfl⟩ ⟨⟨c', d'⟩, rfl⟩ y ⟨hy, hyr⟩
  rw [OpenPartialHomeomorph.trans_source] at hy
  obtain ⟨hin, hout⟩ := hy
  have hval := (𝓡∂ 2).right_inv hyr
  simp only [modelWithCornersEuclideanHalfSpace_toFun] at hval
  have hone : 1 < y 0 := by
    rw [← hval]
    exact hin.1.1
  obtain ⟨e, he⟩ := trans_eventuallyEq c d c' d' (v := y) (by linarith)
    (by have := hout.1; rwa [← hval]) (by have := hout.2; rwa [← hval])
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq he).contDiffWithinAt

/-- The torus oriented by declaring all charts positive; this is coherent because the changes of
charts are locally translations. -/
def torusOrientation :
    HQFT.ManifoldOrientation (𝓡∂ 2) Tor where
  sign _ := 1
  eventually_coherent p := by
    refine Eventually.of_forall fun q ↦ ?_
    have hback (t : ℝ) (u : Circ) : ((L t u + 1 - t - 1 + t : ℝ) : Circ) = u := by
      rw [show L t u + 1 - t - 1 + t = L t u by ring, coe_L]
    have hne (u w : Circ) :
        ((L (base u) w + 1 - base u - 1 + base u : ℝ) : Circ) ≠ ((base w : ℝ) : Circ) := by
      rw [hback (base u) w]
      exact ne_base w
    have hpos : 0 < (extChartAt (𝓡∂ 2) p q) 0 := by
      show 0 < L (base p.1) q.1 + 1 - base p.1
      linarith [(mem_Ico.1 (L_mem (base p.1) q.1)).1]
    obtain ⟨e, he⟩ := trans_eventuallyEq (base p.1) (base p.2) (base q.1) (base q.2) hpos
      (by exact hne p.1 q.1) (by exact hne p.2 q.2)
    have hderiv : tangentCoordChange (𝓡∂ 2) p q q = ContinuousLinearMap.id ℝ _ := by
      rw [tangentCoordChange_def, fderivWithin_of_mem_nhds (range_mem_nhds hpos)]
      change fderiv ℝ (trans (base p.1) (base p.2) (base q.1) (base q.2)) _ = _
      rw [he.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    rw [hderiv, ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num

/-- The empty type, charted on `ℝ¹`. -/
instance emptyCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) Empty :=
  ChartedSpace.empty _ _

instance emptyManifoldSmooth :
    IsManifold (𝓡 1) ∞ Empty :=
  isManifold_of_contDiffOn _ _ _ fun _ _ hmem ↦ (hmem : _ ∈ (∅ : Set _)).elim

/-- The empty set as a pointed closed `1`-manifold; it serves as the boundary of a surface
without boundary. -/
def emptyManifold :
    HQFT.PointedClosedManifold.{0} 1 where
  M := Empty
  orientation := { sign := fun z ↦ z.elim, eventually_coherent := fun z ↦ z.elim }
  basepoints := ∅
  existsUnique_basepoint z := z.elim

lemma isClosedEmbedding_empty : IsClosedEmbedding (fun z : Empty ↦ (z.elim : Tor)) := by
  refine .of_continuous_injective_isClosedMap continuous_of_discreteTopology
    (fun z ↦ z.elim) fun A _ ↦ ?_
  have hA : A = ∅ := Set.eq_empty_of_isEmpty A
  rw [hA, image_empty]
  exact isClosed_empty

lemma boundary_torus :
    (𝓡∂ 2).boundary Tor = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 ?_ hp
  rw [ModelWithCorners.IsInteriorPoint]
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  have hL := (mem_Ico.1 (L_mem (base p.1) p.1)).1
  show 0 < L (base p.1) p.1 + 1 - base p.1
  linarith

/-- The closed oriented surface `ℝ²/ℤ²`, regarded as a cobordism whose two ends are empty. -/
def torus :
    HQFT.Cobordism.{0} 1 where
  W := Tor
  chartedSpace := torusCharted
  isManifold := torusManifold
  orientation := torusOrientation
  base₀ := emptyManifold
  base₁ := emptyManifold
  incl₀ m := (m : Empty).elim
  incl₁ m := (m : Empty).elim
  isClosedEmbedding₀ :=
    isClosedEmbedding_empty
  isClosedEmbedding₁ :=
    isClosedEmbedding_empty
  contMDiff₀ m := (m : Empty).elim
  contMDiff₁ m := (m : Empty).elim
  disjoint_range := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨m, -⟩
    exact (m : Empty).elim
  range_union := by
    rw [Set.range_eq_empty_iff.2
      (inferInstanceAs (IsEmpty Empty)), union_empty]
    exact Eq.symm boundary_torus
  orientation₀ x := (x : Empty).elim
  orientation₁ x := (x : Empty).elim

lemma torus_boundary :
    torus.boundary = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro p (⟨m, -⟩ | ⟨m, -⟩)
  all_goals exact (m : Empty).elim

lemma torus_boundaryBasepoints :
    torus.boundaryBasepoints = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro p (⟨m, -, -⟩ | ⟨m, -, -⟩)
  all_goals exact (m : Empty).elim

lemma half_ne_zero : half ≠ 0 :=
  coe_ne_zero (by refine ⟨?_, ?_⟩ <;> norm_num)

/-- What remains of the torus off `Γ` is the image of the open square `(1/2, 3/2)²`. -/
lemma compl_G :
    Gᶜ = c2 half '' ball 0 1 := by
  rw [c2_ball]
  ext q
  simp only [mem_compl_iff, G, mem_union, not_or, mem_ofPred_eq]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h', h⟩

lemma isPreconnected_compl_G :
    IsPreconnected Gᶜ := by
  have hball := (convex_ball (0 : Fin 2 → ℝ) 1).isPreconnected
  rw [compl_G]
  exact hball.image _ (continuous_c2 half).continuousOn

lemma connectedComponentIn_G {q : Tor} (hq : q ∉ G) :
    connectedComponentIn Gᶜ q = Gᶜ :=
  IsPreconnected.connectedComponentIn isPreconnected_compl_G hq

lemma zero_notMem_G :
    ((0 : Circ), (0 : Circ)) ∉ G := by
  rintro (h | h)
  · exact half_ne_zero (Eq.symm h)
  · exact half_ne_zero (Eq.symm h)

/-- If a partial equivalence and its inverse are continuous on their domains, it restricts to a
homeomorphism between source and target. -/
def homeomorphOf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : PartialEquiv X Y) (hto : ContinuousOn f f.source)
    (hinv : ContinuousOn f.symm f.target) :
    f.source ≃ₜ f.target where
  toFun p := ⟨f p, f.map_source p.2⟩
  invFun q := ⟨f.symm q, f.map_target q.2⟩
  left_inv p := Subtype.ext (f.left_inv p.2)
  right_inv q := Subtype.ext (f.right_inv q.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hto).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hinv).subtype_mk _

/-- A homeomorphism from the open unit square (the sup-norm ball of `ℝ²`) to the open round
disc. -/
def ballHomeomorph :
    ball (0 : Fin 2 → ℝ) 1 ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (Homeomorph.unitBall (E := Fin 2 → ℝ)).symm.trans <|
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.symm.trans <|
      Homeomorph.unitBall (E := EuclideanSpace ℝ (Fin 2))

/-- Cutting the torus along `Γ` leaves an open disc. -/
def complHomeomorph :
    (Gᶜ : Set Tor) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (Homeomorph.setCongr
    (show Gᶜ = (c2 half).target by
      refine compl_G.trans ?_
      exact (c2 half).image_source_eq_target)).trans <|
    (homeomorphOf (c2 half)
      (continuous_c2 half).continuousOn (continuousOn_c2_symm half)).symm.trans
        ballHomeomorph

instance isGraph_G :
    IsGraph G where
  isEmpty_cell n hn := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn
    subst hj
    rw [add_comm]
    exact inferInstanceAs (IsEmpty Empty)

instance finite_G :
    RelCWComplex.Finite G where
  eventually_isEmpty_cell := by
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    exact isGraph_G.isEmpty_cell m hm
  finite_cell
    | 0 => (inferInstance : Finite Unit)
    | 1 => (inferInstance : Finite Bool)
    | _ + 2 => (inferInstance : Finite Empty)

lemma G_vertex (o : cell G 0) :
    map 0 o ![] = ((half, half) : Tor) :=
  rfl

/-- `Γ = {x = 1/2} ∪ {y = 1/2}` as a skeleton of the torus. It has a single vertex, of valency
four, and two edges, both loops; its complement is a single open disc. -/
def skel : torus.Skeleton where
  carrier := G
  cwComplex := cwG
  isGraph := isGraph_G
  finite := finite_G
  valency_ne_zero v := by
    refine (ENat.card_ne_zero_iff_nonempty _).2
      ⟨⟨((true : cell G 1), true), ?_⟩⟩
    change ((arc half ((-1 : Fin 1 → ℝ) 0), half) : Tor) = (half, half)
    rw [Pi.neg_apply, Pi.one_apply]
    rw [arc_neg_one]
  component p hp := by
    refine Or.inl ⟨?_, ⟨?_⟩⟩
    · rw [torus_boundary]
      exact disjoint_empty _
    · exact (Homeomorph.setCongr (connectedComponentIn_G hp)).trans complHomeomorph
  boundary_vertex p _ hp := by
    rw [torus_boundary] at hp
    exact absurd hp (notMem_empty p)
  disjoint_basepoints := by
    rw [torus_boundaryBasepoints]
    exact disjoint_empty _

/-- The rescaled arctangent `arctan x / (2π)`, which maps `ℝ` diffeomorphically onto
`(-1/4, 1/4)`. -/
def shrink (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.arctan x

lemma shrink_zero : shrink 0 = 0 := by
  rw [shrink, Real.arctan_zero, mul_zero]

lemma abs_shrink_lt (x : ℝ) :
    |shrink x| < 1 / 4 := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo := Real.neg_pi_div_two_lt_arctan x
  have hhi := Real.arctan_lt_pi_div_two x
  rw [shrink, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_lt_iff₀ hpos, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma shrink_injective : Function.Injective shrink := by
  intro s t hst
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact Real.arctan_strictMono.injective (mul_left_cancel₀ hc hst)

lemma continuous_shrink : Continuous shrink := by
  show Continuous fun t : ℝ => (2 * Real.pi)⁻¹ * Real.arctan t
  exact continuous_const.mul Real.continuous_arctan

/-- The value at `x` of the derivative of `s ↦ 1/2 + shrink s`. -/
def dshift (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (1 / (1 + x ^ 2))

lemma dshift_pos (x : ℝ) :
    0 < dshift x := by
  rw [dshift]
  exact mul_pos (inv_pos.2 (by positivity)) (by positivity)

lemma hasStrictDerivAt_shift (x : ℝ) :
    HasStrictDerivAt (fun r => 1 / 2 + shrink r) (dshift x) x := by
  have h := (Real.hasStrictDerivAt_arctan x).const_mul (2 * Real.pi)⁻¹
  exact h.const_add _

lemma isOpenMap_shift : IsOpenMap fun s : ℝ => 1 / 2 + shrink s := by
  refine isOpenMap_of_hasStrictDerivAt hasStrictDerivAt_shift ?_
  intro t
  exact (dshift_pos t).ne'

lemma shift_mem (x : ℝ) :
    1 / 2 + shrink x ∈ Ico (0 : ℝ) (0 + 1) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.1 (abs_shrink_lt x)
  exact ⟨by linarith, by linarith⟩

/-- The plane as a product of two lines, `ℝ² ≅ ℝ × ℝ`. -/
def coordsL :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans <|
    ContinuousLinearEquiv.finTwoArrow ℝ ℝ

lemma coordsL_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coordsL x = (x 0, x 1) :=
  rfl

lemma coordsL_symm_apply (a b : ℝ) :
    coordsL.symm (a, b) = vec a b :=
  rfl

/-- The chart at the vertex before projecting to the torus: each coordinate `xᵢ` is sent to
`1/2 + shrink xᵢ`. -/
def vlift (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (1 / 2 + shrink (x 0), 1 / 2 + shrink (x 1))

lemma continuous_vlift : Continuous vlift := by
  have h : ∀ i : Fin 2,
      Continuous fun w : EuclideanSpace ℝ (Fin 2) => 1 / 2 + shrink (w i) := fun i =>
    continuous_const.add
      (continuous_shrink.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i))
  exact (h 0).prodMk (h 1)

/-- A chart of the torus around the vertex `(1/2, 1/2)` of `Γ`. It compresses `ℝ²` to the open
square of side `1/2` with that centre and then passes to the quotient `ℝ²/ℤ²`. -/
def vmap (x : EuclideanSpace ℝ (Fin 2)) : Tor :=
  (((vlift x).1 : Circ), ((vlift x).2 : Circ))

lemma continuous_vmap : Continuous vmap := by
  have hfst := continuous_fst.comp continuous_vlift
  have hsnd := continuous_snd.comp continuous_vlift
  exact ((AddCircle.continuous_mk' 1).comp hfst).prodMk ((AddCircle.continuous_mk' 1).comp hsnd)

lemma vmap_injective : Function.Injective vmap := by
  intro w w' h
  have key : ∀ s t : ℝ, ((1 / 2 + shrink s : ℝ) : Circ) = ((1 / 2 + shrink t : ℝ) : Circ) →
      s = t := fun s t hst =>
    shrink_injective (add_left_cancel
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (shift_mem s) (shift_mem t)).1 hst))
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  have e0 : w 0 = w' 0 := key (w 0) (w' 0) h0
  have e1 : w 1 = w' 1 := key (w 1) (w' 1) h1
  calc w = vec (w 0) (w 1) := (vec_eta w).symm
    _ = vec (w' 0) (w' 1) := by rw [e0, e1]
    _ = w' := vec_eta w'

lemma isOpenMap_vmap :
    IsOpenMap vmap := by
  have hfac : vmap = Prod.map ((↑) : ℝ → Circ) ((↑) : ℝ → Circ) ∘
      Prod.map (fun r : ℝ => 1 / 2 + shrink r) (fun r : ℝ => 1 / 2 + shrink r) ∘ coordsL :=
    rfl
  have hq : IsOpenMap ((↑) : ℝ → Circ) := QuotientAddGroup.isOpenMap_coe
  have hs := isOpenMap_shift.prodMap isOpenMap_shift
  rw [hfac]
  exact (hq.prodMap hq).comp (hs.comp coordsL.toHomeomorph.isOpenMap)

/-- `vmap` bundled as a continuous map to the underlying surface of the cobordism `torus`. -/
def vchart :
    C(EuclideanSpace ℝ (Fin (1 + 1)), torus.W) :=
  ⟨vmap, continuous_vmap⟩

lemma vchart_zero :
    vchart 0 = ((half, half) : Tor) := by
  change vmap 0 = _
  simp [half, vmap, vlift, shrink_zero]

/-- The diagonal matrix with entries `dshift x₀` and `dshift x₁`, as a linear map: this is the
derivative of the chart at `x` in coordinates. -/
def vderiv (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  (coordsL.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp <|
    (dshift (x 0) • EuclideanSpace.proj (0 : Fin 2)).prod
      (dshift (x 1) • EuclideanSpace.proj (1 : Fin 2))

lemma det_vderiv (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (vderiv x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      dshift (x 0) * dshift (x 1) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  rw [Matrix.det_fin_two]
  simp [vec, vderiv, coordsL_symm_apply, LinearMap.toMatrix_apply]

lemma hasFDerivAt_vlift (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y => coordsL.symm (vlift y)) (vderiv x) x := by
  have h (i : Fin 2) := ((hasStrictDerivAt_shift (x i)).hasDerivAt).comp_hasFDerivAt x
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  exact (coordsL.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp x
    ((h 0).prodMk (h 1))

/-- Near `x`, the map `vmap` expressed in the preferred chart at `vmap x` differs from `vlift` by
a constant translation. -/
lemma written_eventuallyEq (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ e, (fun y => (extChartAt (𝓡∂ 2) (vmap x) (vmap y) : EuclideanSpace ℝ (Fin 2))) =ᶠ[𝓝 x]
      fun y => coordsL.symm (vlift y) + e := by
  set a := base (vmap x).1
  set b := base (vmap x).2
  have lim₁ : Tendsto (fun w => (vlift w).1) (𝓝 x) (𝓝 (vlift x).1) :=
    (continuous_fst.comp continuous_vlift).tendsto x
  have lim₂ : Tendsto (fun w => (vlift w).2) (𝓝 x) (𝓝 (vlift x).2) :=
    (continuous_snd.comp continuous_vlift).tendsto x
  have const₁ := (eventuallyEq_toIcoDiv_nhds one_pos a
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 (ne_base (vmap x).1))).comp_tendsto lim₁
  have const₂ := (eventuallyEq_toIcoDiv_nhds one_pos b
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 (ne_base (vmap x).2))).comp_tendsto lim₂
  refine ⟨vec (1 - a - toIcoDiv one_pos a (vlift x).1) (1 - b - toIcoDiv one_pos b (vlift x).2),
    ?_⟩
  filter_upwards [const₁, const₂] with u hu₁ hu₂
  simp only [Function.comp_apply] at hu₁ hu₂
  show vec (L a (((vlift u).1 : ℝ) : Circ) + 1 - a) (L b (((vlift u).2 : ℝ) : Circ) + 1 - b) = _
  rw [L_coe_eq', L_coe_eq', hu₁, hu₂, coordsL_symm_apply, vec_add]
  congr 1 <;> ring

lemma hasMFDerivAt_vchart (x : EuclideanSpace ℝ (Fin (1 + 1))) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (𝓡∂ (1 + 1)) vchart x (vderiv x) := by
  obtain ⟨e, he⟩ := written_eventuallyEq x
  have hcont : ContinuousAt vchart x := vchart.continuous.continuousAt
  refine ⟨hcont, ?_⟩
  simp only [mfld_simps]
  refine hasFDerivWithinAt_univ.2 ?_
  exact ((hasFDerivAt_vlift x).add_const e).congr_of_eventuallyEq he

/-- The chart at the vertex preserves orientation: all charts of the torus carry the sign `+1`,
and the derivative has positive determinant. -/
theorem isOrientedChart_vchart : IsOrientedChart (𝓡∂ (1 + 1))
    torus.orientation 1 vchart := by
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_vmap vmap_injective isOpenMap_vmap, ?_⟩
  intro x
  rw [(hasMFDerivAt_vchart x).mfderiv]
  change 0 < (((1 * 1 : ℤˣ) : ℤ) : ℝ) * LinearMap.det
    (vderiv x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
  rw [det_vderiv]
  simp only [one_mul, mul_one, Units.val_one, Int.cast_one]
  exact mul_pos (dshift_pos _) (dshift_pos _)

/-- The nontrivial element of `ℤ/2`, written multiplicatively. -/
def gen :
    Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd 1

/-- Which of the two loops of `Γ` an edge is: `true` stands for the horizontal one, `y = 1/2`, and
`false` for the vertical one, `x = 1/2`. -/
def edgeBool (a : cell skel.carrier 1) : Bool :=
  a

/-- The `ℤ/2`-holonomy along an oriented edge: trivial on the horizontal loop and the generator on
the vertical loop. The direction of travel is irrelevant, since elements of `ℤ/2` are their own
inverses. -/
def z2Hol (a : OrientedEdge skel.carrier) : Multiplicative (ZMod 2) :=
  cond (edgeBool a.1) 1 gen

lemma z2_inv (z : Multiplicative (ZMod 2)) : z⁻¹ = z := by
  have h : ∀ y : Multiplicative (ZMod 2), y⁻¹ = y := by decide
  exact h z

lemma z2_mul_self (z : Multiplicative (ZMod 2)) : z * z = 1 := by
  have h : ∀ y : Multiplicative (ZMod 2), y * y = 1 := by decide
  exact h z

lemma gen_ne_one :
    gen ≠ 1 := by
  decide

/-- As `Γ` has only one vertex, that vertex is the endpoint of each oriented edge. -/
lemma tgt_eq (a : OrientedEdge skel.carrier) (o : cell skel.carrier 0) :
    (a.tgt : torus.W) = map 0 o ![] := by
  obtain ⟨v, hv⟩ := mem_iUnion.1 a.tgt.2
  rw [RelCWComplex.closedCell_zero_eq_singleton] at hv
  have hpt := mem_singleton_iff.1 hv
  exact hpt

lemma prod_z2Hol {l : List (OrientedEdge skel.carrier)} (hl : l.Nodup)
    (hfull : ∀ a, a ∈ l) :
    (l.map z2Hol).prod = 1 := by
  classical
  letI : Fintype (cell skel.carrier 1) :=
    inferInstanceAs (Fintype Bool)
  have huniv : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun a => List.mem_toFinset.2 (hfull a)
  rw [← List.prod_toFinset _ hl, huniv, Fintype.prod_prod_type]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [Fintype.prod_bool]
  exact z2_mul_self _

/-- The flat torus with its skeleton `Γ` (one vertex, two loops) carries the `ℤ/2`-system
`(1, generator)` of Turaev, HQFTs in dimension 2 and group algebras, §8.3: the value is `1` along
`y = 1/2` and the generator of `ℤ/2` along `x = 1/2`. For the vertex condition we use the clockwise
vertex word supplied by the orientation preserving chart `vchart` centred at `(1/2, 1/2)`; all four
oriented edges occur in it, so each loop contributes twice and the product is trivial. -/
def z2System :
    skel.PiSystem (Multiplicative (ZMod 2)) where
  toFun := z2Hol
  map_rev ε := Eq.symm (z2_inv (z2Hol ε))
  prod_boundary Δ := False.elim ((isGraph_G.isEmpty_cell 2 le_rfl).false Δ)
  prod_vertex v _ := by
    obtain ⟨word, hword⟩ := HQFT.Cobordism.Skeleton.exists_isVertexWord v ⟨vchart,
      isOrientedChart_vchart, vchart_zero⟩
    refine ⟨word, hword, prod_z2Hol hword.1 ?_⟩
    intro ε
    exact (hword.2.1 ε).2 (tgt_eq ε v)

/-- Some oriented edge, namely the vertical loop, has nontrivial holonomy. -/
theorem z2System_ne_one : ∃ ε, z2System.toFun ε ≠ 1 := by
  refine ⟨((false : Bool), true), ?_⟩
  exact gen_ne_one

instance cwTorus :
    CWComplex (univ : Set torus.W) :=
  cwT

/-- The exchange of the two edges, as a permutation of `Bool`. -/
def notEquiv : Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

lemma half_mem_open2 :
    ((half, half) : Tor) ∈ c2 0 '' ball 0 1 := by
  rw [c2_ball]
  refine ⟨?_, ?_⟩ <;> exact half_ne_zero

lemma zero_mem_component {p : torus.W} (hp : p ∉ skel.carrier) :
    ((0 : Circ), (0 : Circ)) ∈
      connectedComponentIn (skel.carrierᶜ : Set torus.W) p := by
  change ((0 : Circ), (0 : Circ)) ∈ connectedComponentIn (Gᶜ : Set Tor) p
  rw [connectedComponentIn_G hp]
  exact zero_notMem_G

lemma not_isFoot (v : cell skel.carrier 0) : ¬ skel.IsFoot v := by
  intro hfoot
  have hbd := hfoot.1
  rw [torus_boundary] at hbd
  exact hbd

/-- The CW decomposition `T` is dual to `Γ`: its vertex `(0, 0)` lies in the disc `W \ Γ`, each of
its edges meets `Γ` in a single point, on one loop only, and its face contains the vertex of
`Γ`. -/
theorem isDualDecomposition_skel :
    HQFT.Cobordism.Skeleton.IsDualDecomposition skel where
  vertex_not_mem _ := zero_notMem_G
  existsUnique_vertex _ hp := by
    refine ⟨(), zero_mem_component hp, ?_⟩
    exact fun _ _ ↦ rfl
  vertex_mem_boundary _ x hx := by
    rw [torus_boundary] at hx
    exact hx.elim
  vertex_eq_basepoint _ b hb := by
    rw [torus_boundaryBasepoints] at hb
    exact hb.elim
  dualEdge := by
    refine ⟨notEquiv, fun e ↦ ?_⟩
    match e with
    | false =>
      refine ⟨((0 : Circ), half), ?_, fun ⟨v, hv, _⟩ ↦ absurd hv (not_isFoot v), fun _ ↦ ?_⟩
      · change cV 0 '' closedBall 0 1 ∩ G = _
        rw [cV_closedBall]
        ext ⟨s, t⟩
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, G]
        refine ⟨?_, fun h ↦ ?_⟩
        · rintro ⟨rfl, h | h⟩
          · subst h
            rfl
          · exact absurd h.symm half_ne_zero
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inl rfl⟩
      · change (((0 : Circ), half) : Tor) ∈ cH half '' ball 0 1
        rw [cH_ball]
        exact ⟨fun h ↦ half_ne_zero h.symm, rfl⟩
    | true =>
      refine ⟨(half, (0 : Circ)), ?_, fun ⟨v, hv, _⟩ ↦ absurd hv (not_isFoot v), fun _ ↦ ?_⟩
      · change cH 0 '' closedBall 0 1 ∩ G = _
        rw [cH_closedBall]
        ext ⟨s, t⟩
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, G]
        refine ⟨?_, fun h ↦ ?_⟩
        · rintro ⟨rfl, h | h⟩
          · exact absurd h.symm half_ne_zero
          · subst h
            rfl
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr rfl⟩
      · change ((half, (0 : Circ)) : Tor) ∈ cV half '' ball 0 1
        rw [cV_ball]
        exact ⟨rfl, fun h ↦ half_ne_zero h.symm⟩
  existsUnique_face _ := by
    refine ⟨(), ?_, fun _ _ ↦ rfl⟩
    exact ⟨not_isFoot _, half_mem_open2⟩
  exists_face _ _ := by
    refine ⟨(), ?_⟩
    exact half_mem_open2

def torusX :
    XSurface.{0} Tor ((0 : Circ), (0 : Circ)) where
  toCobordism := torus
  charMap := ContinuousMap.id Tor
  charMap_basepoint₀ i := (show Empty from i).elim
  charMap_basepoint₁ i := (show Empty from i).elim

instance cwTorusX :
    CWComplex (univ : Set torusX.W) :=
  cwT

lemma arc_val (c s y : ℝ) (hy : (s + 1) / 2 + c = y) :
    arc (c : Circ) s = (y : Circ) := by
  subst hy
  rw [arc_apply, ← AddCircle.coe_add]

lemma coe_shift (x : ℝ) : (x : Circ) = ((x + 1 : ℝ) : Circ) :=
  Eq.symm (AddCircle.coe_add_period 1 x)

lemma base_zero :
    base 0 = 1 / 2 := by
  rw [base, ← AddCircle.coe_zero, L_coe ⟨le_rfl, by norm_num⟩]
  norm_num

lemma base_half :
    base half = 1 := by
  rw [base, half, L_coe ⟨by norm_num, by norm_num⟩]
  norm_num

lemma coe_one' :
    ((1 : ℝ) : Circ) = 0 :=
  AddCircle.coe_period 1

lemma arc_val0 (s y : ℝ) (hy : (s + 1) / 2 = y) :
    arc 0 s = (y : Circ) := by
  subst hy
  rw [arc_apply, add_zero]

/-- The point `(1/2, 0)`, where the edge `y = 0` meets the loop `x = 1/2`. -/
def pV :
    torus.W :=
  (half, (0 : Circ))

/-- The point `(0, 1/2)`, where the edge `x = 0` meets the loop `y = 1/2`. -/
def pH :
    torus.W :=
  ((0 : Circ), half)

lemma deriv_affine (c : ℝ → EuclideanSpace ℝ (Fin (1 + 1))) (a b a' b' : ℝ)
    (hc : ∀ s ∈ Ioo (1 / 4 : ℝ) (3 / 4), c s = vec (a * s + b) (a' * s + b')) :
    HasDerivWithinAt c (vec a a') (Icc 0 1) (1 / 2) := by
  have hnear : Ioo (1 / 4 : ℝ) (3 / 4) ∈ 𝓝 (1 / 2 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have haff : HasDerivAt (fun s : ℝ ↦
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vec a a')) s + vec b b')
      (vec a a') (1 / 2) := by
    have hlin := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vec a a')).hasFDerivAt
      (x := (1 / 2 : ℝ))
    have htrans := hlin.hasDerivAt.add_const (vec b b')
    simpa using htrans
  refine (haff.congr_of_eventuallyEq ?_).hasDerivWithinAt
  filter_upwards [hnear] with s hs
  rw [hc s hs]
  ext i
  fin_cases i
  all_goals simp [vec] <;> ring

/-- The preferred chart at `(0, 1/2)`, computed on nearby points. -/
lemma chartH {s t : ℝ} (hs : s ∈ Ico (1 / 2 : ℝ) (1 / 2 + 1))
    (ht : t ∈ Ico (1 : ℝ) (1 + 1)) :
    extChartAt (𝓡∂ (1 + 1)) pH (show torus.W from ((s : Circ), (t : Circ))) =
      vec (s + 1 / 2) t := by
  change vec (L (base 0) s + 1 - base 0) (L (base half) t + 1 - base half) = _
  rw [base_zero, L_coe hs, base_half, L_coe ht]
  congr 1 <;> ring

/-- The preferred chart at `(1/2, 0)`, computed on nearby points. -/
lemma chartV {s t : ℝ} (hs : s ∈ Ico (1 : ℝ) (1 + 1))
    (ht : t ∈ Ico (1 / 2 : ℝ) (1 / 2 + 1)) :
    extChartAt (𝓡∂ (1 + 1)) pV (show torus.W from ((s : Circ), (t : Circ))) =
      vec s (t + 1 / 2) := by
  change vec (L (base half) s + 1 - base half) (L (base 0) t + 1 - base 0) = _
  rw [base_half, L_coe hs, base_zero, L_coe ht]
  congr 1 <;> ring

/-- The bijection `e ↦ e*` on oriented edges: `y = 1/2` goes to `x = 0` with its direction kept,
and `x = 1/2` goes to `y = 0` with its direction reversed. -/
def dualEquiv :
    OrientedEdge skel.carrier ≃ OrientedEdge (univ : Set torus.W) where
  toFun η := ((!(η.1 : Bool) : TCell 1), cond (η.1 : Bool) η.2 (!η.2))
  invFun η := ((!(η.1 : Bool) : GCell 1), cond (η.1 : Bool) (!η.2) η.2)
  left_inv η := by
    obtain ⟨e, s⟩ := η
    change Bool at e
    cases s <;> cases e <;> rfl
  right_inv η := by
    obtain ⟨e, s⟩ := η
    change Bool at e
    cases s <;> cases e <;> rfl

lemma interV :
    closedCell 1 (show cell (univ : Set torus.W) 1 from (false : TCell 1)) ∩
      skel.carrier = {pH} := by
  change cV 0 '' closedBall 0 1 ∩ G = _
  rw [cV_closedBall]
  ext ⟨s, t⟩
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, G]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨rfl, h | h⟩
    · subst h
      rfl
    · exact absurd h.symm half_ne_zero
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inl rfl⟩

lemma interH :
    closedCell 1 (show cell (univ : Set torus.W) 1 from (true : TCell 1)) ∩
      skel.carrier = {pV} := by
  change cH 0 '' closedBall 0 1 ∩ G = _
  rw [cH_closedBall]
  ext ⟨s, t⟩
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, G]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨rfl, h | h⟩
    · exact absurd h.symm half_ne_zero
    · subst h
      rfl
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inr rfl⟩

/-- The midpoint of the unit interval. -/
def mid : unitInterval :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩

lemma mem_I {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := ht
  exact ⟨by linarith, by linarith⟩

lemma isOrientedDual_skel :
    skel.IsOrientedDual dualEquiv := by
  -- where the four arcs are at time `1/2`, in either direction of travel
  have fwd₀ : arc 0 (2 * (1 / 2 : ℝ) - 1) = half := by
    rw [half, arc_val0 _ (1 / 2) (by norm_num)]
  have bwd₀ : arc 0 (2 * (1 - 1 / 2 : ℝ) - 1) = half := by
    rw [half, arc_val0 _ (1 / 2) (by norm_num)]
  have fwd₁ : arc half (2 * (1 / 2 : ℝ) - 1) = 0 := by
    rw [half, arc_val _ _ 1 (by norm_num), coe_one']
  have bwd₁ : arc half (2 * (1 - 1 / 2 : ℝ) - 1) = 0 := by
    rw [half, arc_val _ _ 1 (by norm_num), coe_one']
  rintro ⟨e, b⟩
  change Bool at e
  refine ⟨?_, ?_⟩
  · cases b <;> cases e <;> rfl
  cases e with
  | false =>
    -- the loop `x = 1/2`, crossed by the edge `y = 0` at `pV`
    refine ⟨pV, ?_, fun _ ↦ ?_,
      fun ⟨v, hv, _⟩ ↦ absurd hv (not_isFoot v), mid, mid, ?_⟩
    · cases b <;> exact interH
    · change ((half, (0 : Circ)) : Tor) ∈ cV half '' ball 0 1
      rw [cV_ball]
      exact ⟨rfl, fun h ↦ half_ne_zero h.symm⟩
    cases b with
    | false =>
      refine ⟨vec 0 (-1), vec 1 0, ?_, ?_, ?_, ?_, ?_⟩
      · change ((arc 0 (2 * (1 / 2 : ℝ) - 1), (0 : Circ)) : Tor) = _
        rw [fwd₀] <;> rfl
      · change ((half, arc half (2 * (1 - 1 / 2 : ℝ) - 1)) : Tor) = _
        rw [bwd₁] <;> rfl
      · refine deriv_affine _ 0 (3 / 2) (-1) 2 fun s hs ↦ ?_
        rw [Function.comp_apply, Path.extend_apply _ (mem_I hs)]
        change extChartAt (𝓡∂ (1 + 1)) pV
          (show torus.W from (half, arc half (2 * (1 - s) - 1))) = _
        rw [half, arc_val _ _ (3 / 2 - s) (by ring), coe_shift (1 / 2),
          chartV ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
        congr 1 <;> ring
      · refine deriv_affine _ 1 1 0 (3 / 2) fun s hs ↦ ?_
        rw [Function.comp_apply, Path.extend_apply _ (mem_I hs)]
        change extChartAt (𝓡∂ (1 + 1)) pV (show torus.W from (arc 0 (2 * s - 1), (0 : Circ))) = _
        rw [arc_val0 _ s (by ring), coe_shift s, ← coe_one',
          chartV ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by norm_num, by norm_num⟩]
        congr 1 <;> ring
      · simp [vec, torus, torusOrientation]
    | true =>
      refine ⟨vec 0 1, vec (-1) 0, ?_, ?_, ?_, ?_, ?_⟩
      · change ((arc 0 (2 * (1 - 1 / 2 : ℝ) - 1), (0 : Circ)) : Tor) = _
        rw [bwd₀] <;> rfl
      · change ((half, arc half (2 * (1 / 2 : ℝ) - 1)) : Tor) = _
        rw [fwd₁] <;> rfl
      · refine deriv_affine _ 0 (3 / 2) 1 1 fun s hs ↦ ?_
        rw [Function.comp_apply, Path.extend_apply _ (mem_I hs)]
        change extChartAt (𝓡∂ (1 + 1)) pV (show torus.W from (half, arc half (2 * s - 1))) = _
        rw [half, arc_val _ _ (s + 1 / 2) (by ring), coe_shift (1 / 2),
          chartV ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
        congr 1 <;> ring
      · refine deriv_affine _ (-1) 2 0 (3 / 2) fun s hs ↦ ?_
        rw [Function.comp_apply, Path.extend_apply _ (mem_I hs)]
        change extChartAt (𝓡∂ (1 + 1)) pV
          (show torus.W from (arc 0 (2 * (1 - s) - 1), (0 : Circ))) = _
        rw [arc_val0 _ (1 - s) (by ring), coe_shift (1 - s), ← coe_one',
          chartV ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by norm_num, by norm_num⟩]
        congr 1 <;> ring
      · simp [vec, torus, torusOrientation]
  | true =>
    -- the loop `y = 1/2`, crossed by the edge `x = 0` at `pH`
    refine ⟨pH, ?_, fun _ ↦ ?_,
      fun ⟨v, hv, _⟩ ↦ absurd hv (not_isFoot v), mid, mid, ?_⟩
    · cases b <;> exact interV
    · change (((0 : Circ), half) : Tor) ∈ cH half '' ball 0 1
      rw [cH_ball]
      exact ⟨fun h ↦ half_ne_zero h.symm, rfl⟩
    cases b with
    | false =>
      refine ⟨vec (-1) 0, vec 0 (-1), ?_, ?_, ?_, ?_, ?_⟩
      · change (((0 : Circ), arc 0 (2 * (1 - 1 / 2 : ℝ) - 1)) : Tor) = _
        rw [bwd₀] <;> rfl
      · change ((arc half (2 * (1 - 1 / 2 : ℝ) - 1), half) : Tor) = _
        rw [bwd₁] <;> rfl
      · refine deriv_affine _ (-1) 2 0 (3 / 2) fun s hs ↦ ?_
        rw [Function.comp_apply, Path.extend_apply _ (mem_I hs)]
        change extChartAt (𝓡∂ (1 + 1)) pH
          (show torus.W from (arc half (2 * (1 - s) - 1), half)) = _
        rw [half, arc_val _ _ (3 / 2 - s) (by ring), coe_shift (1 / 2),
          chartH ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by norm_num, by norm_num⟩]
        congr 1 <;> ring
      · refine deriv_affine _ 0 (3 / 2) (-1) 2 fun s hs ↦ ?_
        rw [Function.comp_apply, Path.extend_apply _ (mem_I hs)]
        change extChartAt (𝓡∂ (1 + 1)) pH
          (show torus.W from ((0 : Circ), arc 0 (2 * (1 - s) - 1))) = _
        rw [arc_val0 _ (1 - s) (by ring), coe_shift (1 - s), ← coe_one',
          chartH ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
        congr 1 <;> ring
      · simp [vec, torus, torusOrientation]
    | true =>
      refine ⟨vec 1 0, vec 0 1, ?_, ?_, ?_, ?_, ?_⟩
      · change (((0 : Circ), arc 0 (2 * (1 / 2 : ℝ) - 1)) : Tor) = _
        rw [fwd₀] <;> rfl
      · change ((arc half (2 * (1 / 2 : ℝ) - 1), half) : Tor) = _
        rw [fwd₁] <;> rfl
      · refine deriv_affine _ 1 1 0 (3 / 2) fun s hs ↦ ?_
        rw [Function.comp_apply, Path.extend_apply _ (mem_I hs)]
        change extChartAt (𝓡∂ (1 + 1)) pH (show torus.W from (arc half (2 * s - 1), half)) = _
        rw [half, arc_val _ _ (s + 1 / 2) (by ring), coe_shift (1 / 2),
          chartH ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by norm_num, by norm_num⟩]
        congr 1 <;> ring
      · refine deriv_affine _ 0 (3 / 2) 1 1 fun s hs ↦ ?_
        rw [Function.comp_apply, Path.extend_apply _ (mem_I hs)]
        change extChartAt (𝓡∂ (1 + 1)) pH (show torus.W from ((0 : Circ), arc 0 (2 * s - 1))) = _
        rw [arc_val0 _ s (by ring), coe_shift s, ← coe_one',
          chartH ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
        congr 1 <;> ring
      · simp [vec, torus, torusOrientation]

/-- The point `(0, 0)`, which is the only vertex of the grid `T` and the base point of the
torus. -/
abbrev x0 :
    Tor :=
  ((0 : Circ), (0 : Circ))

/-- Two loops at the neutral element of the torus, added pointwise in the group. -/
def addLoop (γ δ : Path x0 x0) :
    Path x0 x0 where
  toFun s := γ s + δ s
  continuous_toFun := γ.continuous.add δ.continuous
  source' := by simp
  target' := by simp

/-- Pointwise addition carries a pair of loop homotopies to a homotopy between the sums. -/
def addHomotopy {γ₀ γ₁ δ₀ δ₁ : Path x0 x0}
    (Φ : γ₀.Homotopy γ₁) (Ψ : δ₀.Homotopy δ₁) :
    Path.Homotopy (addLoop γ₀ δ₀) (addLoop γ₁ δ₁) where
  toFun w := Φ w + Ψ w
  continuous_toFun := Φ.continuous.add Ψ.continuous
  map_zero_left t := by
    have hΦ : Φ (0, t) = γ₀ t := ContinuousMap.HomotopyWith.apply_zero Φ t
    have hΨ : Ψ (0, t) = δ₀ t := ContinuousMap.HomotopyWith.apply_zero Ψ t
    show Φ (0, t) + Ψ (0, t) = γ₀ t + δ₀ t
    rw [hΦ, hΨ]
  map_one_left t := by
    have hΦ : Φ (1, t) = γ₁ t := ContinuousMap.HomotopyWith.apply_one Φ t
    have hΨ : Ψ (1, t) = δ₁ t := ContinuousMap.HomotopyWith.apply_one Ψ t
    show Φ (1, t) + Ψ (1, t) = γ₁ t + δ₁ t
    rw [hΦ, hΨ]
  prop' u t ht := by
    have hΦ : Φ (u, t) = γ₀ t := Φ.eq_fst u ht
    have hΨ : Ψ (u, t) = δ₀ t := Ψ.eq_fst u ht
    show Φ (u, t) + Ψ (u, t) = γ₀ t + δ₀ t
    rw [hΦ, hΨ]

lemma trans_eq_addLoop (p q : Path x0 x0) :
    p.trans q =
      addLoop (p.trans (Path.refl x0)) ((Path.refl x0).trans q) := by
  apply Path.ext
  funext t
  change (p.trans q) t = (p.trans (Path.refl x0)) t + ((Path.refl x0).trans q) t
  iterate 3 rw [Path.trans_apply]
  split_ifs <;> simp

lemma trans_eq_addLoop' (p q : Path x0 x0) :
    q.trans p =
      addLoop ((Path.refl x0).trans p) (q.trans (Path.refl x0)) := by
  apply Path.ext
  funext t
  change (q.trans p) t = ((Path.refl x0).trans p) t + (q.trans (Path.refl x0)) t
  iterate 3 rw [Path.trans_apply]
  split_ifs <;> simp

/-- Two loops at `0` in the torus group commute up to homotopy: either concatenation deforms to
their pointwise sum. -/
theorem loop_comm (p q : Path x0 x0) :
    Path.Homotopic (p.trans q) (q.trans p) := by
  have first : (addLoop (p.trans (Path.refl x0)) ((Path.refl x0).trans q)).Homotopic
      (addLoop p q) :=
    ⟨addHomotopy (Path.Homotopy.transRefl p) (Path.Homotopy.reflTrans q)⟩
  have second : (addLoop ((Path.refl x0).trans p) (q.trans (Path.refl x0))).Homotopic
      (addLoop p q) :=
    ⟨addHomotopy (Path.Homotopy.reflTrans p) (Path.Homotopy.transRefl q)⟩
  rw [trans_eq_addLoop p q, trans_eq_addLoop' p q]
  exact first.trans second.symm

/-- The fundamental group `π₁(T², 0)` is abelian. -/
theorem fg_comm (g h : FundamentalGroup Tor x0) :
    g * h = h * g := by
  iterate 2 rw [FundamentalGroup.mul_def]
  change Path.Homotopic.Quotient x0 x0 at g h
  induction g with
  | mk p =>
    induction h with
    | mk q => exact Path.Homotopic.Quotient.eq.2 (loop_comm q p)

/-- When the group is commutative, the values of a π-system on `Γ` multiply to `1` along any word
in which each oriented edge occurs exactly once; this is the vertex condition. -/
lemma prod_eq_one_of_comm {A : Type*} [Group A]
    (comm : ∀ x y : A, x * y = y * x) (φ : OrientedEdge skel.carrier → A)
    (φ_rev : ∀ η : OrientedEdge skel.carrier, φ η.rev = (φ η)⁻¹)
    {l : List (OrientedEdge skel.carrier)}
    (nodup : l.Nodup) (mem_all : ∀ η, η ∈ l) :
    (l.map φ).prod = 1 := by
  classical
  let commGroup : CommGroup A := { ‹Group A› with mul_comm := comm }
  letI edgeFintype : Fintype (cell skel.carrier 1) :=
    inferInstanceAs (Fintype Bool)
  have hfull : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun η => List.mem_toFinset.2 (mem_all η)
  rw [← List.prod_toFinset _ nodup, hfull, Fintype.prod_prod_type]
  -- the two directions of each edge cancel
  refine Finset.prod_eq_one fun e _ => ?_
  have hflip : φ (e, false) = φ (OrientedEdge.rev (e, true)) := rfl
  rw [Fintype.prod_bool, hflip, φ_rev, mul_inv_cancel]

/-- The only vertex of `T` is the base point `(0, 0)`. -/
lemma charMap_vertex (p : vertices (univ : Set torusX.W)) :
    torusX.charMap p = x0 := by
  rcases mem_iUnion.1 p.2 with ⟨e, he⟩
  rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff] at he
  exact he

/-- Holonomy of the identity characteristic map along dual edges: `g_η ∈ π₁(T², 0)ᵐᵒᵖ` is
represented by the edge of `T` that crosses `η` from right to left. -/
def torusHol (η : OrientedEdge skel.carrier) :
    (FundamentalGroup Tor x0)ᵐᵒᵖ :=
  MulOpposite.op <| FundamentalGroup.fromPath <| Path.Homotopic.Quotient.mk <|
    ((dualEquiv η).path.map torusX.charMap.continuous).cast
      (charMap_vertex _).symm (charMap_vertex _).symm

lemma torusHol_rev (η : OrientedEdge skel.carrier) :
    torusHol η.rev = (torusHol η)⁻¹ := by
  obtain ⟨e, b⟩ := η
  change Bool at e
  cases e <;> cases b
  · rfl
  · refine (inv_inv (torusHol (OrientedEdge.rev _))).symm
  · refine (inv_inv (torusHol (OrientedEdge.rev _))).symm
  · rfl

/-- The unique vertex of the skeleton `Γ`. -/
def vtx :
    cell skel.carrier 0 :=
  (() : GCell 0)

/-- A word of the vertex of `Γ`, its edges being listed clockwise as seen in the oriented chart
`vchart`. -/
def vword :
    List (OrientedEdge skel.carrier) :=
  Classical.choose <|
    HQFT.Cobordism.Skeleton.exists_isVertexWord vtx ⟨vchart,
      isOrientedChart_vchart, vchart_zero⟩

lemma vword_spec :
    skel.IsVertexWord vtx vword :=
  Classical.choose_spec <|
    HQFT.Cobordism.Skeleton.exists_isVertexWord vtx ⟨vchart,
      isOrientedChart_vchart, vchart_zero⟩

lemma mem_vword (η : OrientedEdge skel.carrier) :
    η ∈ vword := by
  have hiff := vword_spec.2.1 η
  exact hiff.2 (tgt_eq η vtx)

/-- The π-system on `Γ` determined by the identity `T² → T²`, with `g_η` the class of the edge
dual to `η`. -/
def torusSystem :
    skel.PiSystem (FundamentalGroup Tor x0)ᵐᵒᵖ where
  toFun := torusHol
  map_rev := torusHol_rev
  prod_boundary face := ((isGraph_G.isEmpty_cell 2 le_rfl).false face).elim
  prod_vertex _ _ := ⟨vword, vword_spec, prod_eq_one_of_comm
    (fun a b => MulOpposite.unop_injective (fg_comm _ _).symm) torusHol torusHol_rev
    vword_spec.1 mem_vword⟩

/-- An oriented edge recorded as a pair `(edge, side)`. The loop `y = 1/2` is edge `0`, and the
direction `true` is side `0`. -/
def slot (η : OrientedEdge skel.carrier) :
    Fin 2 × Fin 2 :=
  (if edgeBool η.1 then 0 else 1,
    if η.2 then 0 else 1)

/-- The oriented edge that a slot records. -/
def slotEdge (k : Fin 2 × Fin 2) :
    OrientedEdge skel.carrier :=
  ((decide (k.1 = 0) : GCell 1),
    decide (k.2 = 0))

lemma slotEdge_slot (η : OrientedEdge skel.carrier) :
    slotEdge (slot η) = η := by
  obtain ⟨e, b⟩ := η
  change Bool at e
  cases e <;> cases b <;> rfl

lemma slot_slotEdge (k : Fin 2 × Fin 2) :
    slot (slotEdge k) = k := by
  obtain ⟨i, j⟩ := k
  fin_cases i <;> fin_cases j <;> rfl

/-- The oriented edge attached to each slot of the presentation, which has no legs. -/
def presEdge :
    Fin 0 ⊕ (Fin 2 × Fin 2) ⊕ Fin 0 → OrientedEdge skel.carrier
  | .inl a => a.elim0
  | .inr (.inl k) => slotEdge k
  | .inr (.inr a) => a.elim0

/-- The flags at the single vertex: position `j` of the vertex word goes to the slot of the letter
found there. -/
def vflag :
    (Σ _ : Unit, Fin vword.length) ≃
      Fin 0 ⊕ (Fin 2 × Fin 2) ⊕ Fin 0 :=
  Equiv.ofBijective (fun flag => .inr (.inl (slot (vword.get flag.2)))) <| by
    refine ⟨fun ⟨(), i⟩ ⟨(), j⟩ himage => ?_, fun target => ?_⟩
    · have hslots : slot (vword.get i) = slot (vword.get j) :=
        Sum.inl_injective (Sum.inr_injective himage)
      have hletters : vword.get i = vword.get j :=
        (slotEdge_slot (vword.get i)).symm.trans
          ((congrArg slotEdge hslots).trans (slotEdge_slot (vword.get j)))
      rw [vword_spec.1.get_inj_iff.1 hletters]
    · rcases target with a | k | a
      · exact a.elim0
      · rcases List.mem_iff_get.1 (mem_vword (slotEdge k)) with ⟨j, hj⟩
        exact ⟨⟨(), j⟩, by simp only [hj, slot_slotEdge]⟩
      · exact a.elim0

/-- Flag data for `Γ`: the vertex is the only cell, and the letters of its word are the sides. -/
def vData : FlagData 0 2 0 where
  Cell := Unit
  sides _ := vword.length
  flag := vflag

lemma torusX_boundary :
    torusX.boundary = ∅ :=
  torus_boundary

instance isEmpty_xBase₀ :
    IsEmpty torusX.xBase₀.M :=
  inferInstanceAs (IsEmpty Empty)

instance isEmpty_xBase₁ :
    IsEmpty torusX.xBase₁.M :=
  inferInstanceAs (IsEmpty Empty)

/-- A skeleton presentation of the closed torus (Turaev, HQFTs in dimension 2 and group
algebras, §8.5 Step 2 with §8.4). The target is `X = T²` and the characteristic map is the
identity; both bases and their splittings are empty (`k₀ = k₁ = 0`). The skeleton is `Γ`, with one
vertex and two edges (`m = 2`), and carries the π-system of the identity, whose characteristic map
relative to the grid `T = T_Γ` is again the identity. The vertex word is that of `Γ`, read
clockwise in the oriented chart `vchart`. -/
def torusPresentation :
    torusX.SkeletonPresentation
      (HQFT.SkeletonSanity.emptySplitting _) (HQFT.SkeletonSanity.emptySplitting _)
      0 2 0 where
  toFlagData := vData
  skeleton := skel
  system := torusSystem
  extends_splitting :=
    (HQFT.Cobordism.Skeleton.PiSystem.extends_iff_of_isEmpty
      inferInstance inferInstance).2 not_isFoot
  isCharacteristic :=
    ⟨cwT, torusX.charMap, ⟨isDualDecomposition_skel, dualEquiv, charMap_vertex,
      isOrientedDual_skel, fun _ => rfl⟩, ContinuousMap.HomotopicRel.refl _⟩
  point₀ := Equiv.equivOfIsEmpty _ _
  point₁ := Equiv.equivOfIsEmpty _ _
  edge := presEdge
  vertex :=
    ⟨fun _ => ⟨vtx, by rw [torusX_boundary]; exact fun hmem => hmem⟩,
      fun _ => (), fun _ => rfl, fun _ => rfl⟩
  isVertexWord c := by
    have hword : (fun j => presEdge (vflag ⟨c, j⟩)) = vword.get :=
      funext fun j => slotEdge_slot _
    show skel.IsVertexWord vtx (List.ofFn fun j => presEdge (vflag ⟨c, j⟩))
    rw [hword, List.ofFn_get]
    exact vword_spec
  rev_edge i := by
    fin_cases i <;> rfl
  src_incoming a := a.elim0
  src_outgoing a := a.elim0

end Torus

end HQFT.Skeleton

end QT.Witnesses.AlgebraicTopology

end

