import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Winding
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.Topology.PlaneWinding
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere

/-!
# The sphere with two opposite points of one colour

Every meridian of a pole of the sphere winds once about the axis, in the sense given by the
outward normal. So the sphere with the north pole positive and the south pole negative, both
coloured by one typical module of any weight, is a decorated surface; its class has minus the
degree of the colour on the meridians of the north pole.

## Main definitions

* `Canon.DecoratedSurface.polePair r α`: this decorated sphere.

## Main results

* `Canon.IsPointMeridian.hasLogShift_axis`: meridians of a pole wind once about the axis;
* `Canon.DecoratedSurface.polePair_omega_northPole`.
-/

noncomputable section

open Set Metric Module Filter
open scoped Manifold ContDiff Real Topology ComplexConjugate

namespace Canon

/-- The coordinate along `b 1` plus `i` times that along `b 2`: zero on the axis of `b 0`. -/
def axisCoordinate (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (X : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (b.repr X 1 : ℂ) + (b.repr X 2 : ℂ) * Complex.I

lemma continuous_axisCoordinate (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    Continuous (axisCoordinate b) := by
  unfold axisCoordinate; fun_prop

/-- A meridian of the pole `b 0` of a positive frame winds once about its axis, when the points
that it avoids include both poles. -/
theorem IsPointMeridian.hasLogShift_axis
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : 0 < (Matrix.of fun i => (b i).ofLp).det) {P : Set (UnitSphere 2)} {p : UnitSphere 2}
    {γ : C(Circle, ↥Pᶜ)} (hγ : IsPointMeridian SphereCurves.sphere₂ P p γ)
    (hp : (p : EuclideanSpace ℝ (Fin 3)) = b 0)
    (hz : ∀ X : UnitSphere 2, axisCoordinate b X = 0 → X ∈ P) :
    HasLogShift (fun t => axisCoordinate b
      (Subtype.val (γ (Circle.exp (2 * π * t))).1)) 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ, -, hor, hP, h0, hw⟩ := hγ
  have hφc : Continuous φ :=
    continuous_iff_continuousAt.2 fun x ↦ ((hφ x).mdifferentiableAt (by simp)).continuousAt
  have hφd : MDifferentiableAt (𝓡 2) (𝓡 2) φ 0 := (hφ 0).mdifferentiableAt (by simp)
  set Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun u => Subtype.val (φ u) with hΨ
  have hΨd : DifferentiableAt ℝ Ψ 0 :=
    mdifferentiableAt_iff_differentiableAt.1
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)).comp 0 hφd)
  have hrepr0 : b.repr (Ψ 0) 0 = 1 := by
    rw [hΨ]; simp only; rw [h0, hp, OrthonormalBasis.repr_self]; simp
  have hsrc : φ 0 ∈ (gnomonicChart b).source :=
    show 0 < b.repr (Ψ 0) 0 by rw [hrepr0]; exact one_pos
  -- the map read in the gnomonic chart at the pole
  set ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u => gnomonicChart b (φ u) with hψ
  have hc : MDifferentiableAt (𝓡 2) (𝓡 2) (gnomonicChart b) (φ 0) :=
    ((contMDiffOn_gnomonicChart b).contMDiffAt
      ((gnomonicChart b).open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hψd : DifferentiableAt ℝ ψ 0 :=
    mdifferentiableAt_iff_differentiableAt.1 (hc.comp 0 hφd)
  set A := fderiv ℝ ψ 0 with hA
  have hdet : 0 < LinearMap.det A.toLinearMap := by
    refine (preservesOrientation_self_iff_det_pos A.toLinearMap (euclideanOrientation 2)).1 ?_
    have e : A = (differential (𝓡 2) (𝓡 2) (gnomonicChart b) (φ 0)).comp
        (differential (𝓡 2) (𝓡 2) φ 0) := by
      rw [hA, ← mfderiv_eq_fderiv]
      exact mfderiv_comp 0 hc hφd
    rw [e]
    exact (hor 0).comp (preservesOrientation_differential_gnomonicChart b hb hsrc)
  have hcoord : ∀ u, φ u ∈ (gnomonicChart b).source → axisCoordinate b (Ψ u) =
      (b.repr (Ψ u) 0 : ℂ) * ((ψ u 0 : ℂ) + (ψ u 1 : ℂ) * Complex.I) := fun u hu => by
    have hu' : b.repr (Ψ u) 0 ≠ 0 := ne_of_gt hu
    rw [hψ, axisCoordinate]
    simp only [gnomonicChart_apply, hΨ] at hu' ⊢
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hu']
  have hψ0 : ψ 0 = 0 := by
    ext i
    rw [hψ]
    simp only [gnomonicChart_apply, h0, hp, OrthonormalBasis.repr_self]
    simp [Fin.succ_ne_zero]
  -- the function on space, constant along the vertical
  let flat : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])
  have hflat : ∀ x, flat x = !₂[x 0, x 1] := fun x => by
    ext i; fin_cases i <;> simp [flat]
  let toC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight 1 + (EuclideanSpace.proj (𝕜 :=
      ℝ) 1).smulRight Complex.I
  have htoC : ∀ u, toC u = (u 0 : ℂ) + (u 1 : ℂ) * Complex.I := fun u => by
    simp [toC, Complex.real_smul]
  let f : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => axisCoordinate b (Ψ (flat x))
  have hfc : Continuous f := (continuous_axisCoordinate b).comp
    ((continuous_subtype_val.comp hφc).comp flat.continuous)
  have hf0 : f 0 = 0 := by
    simp only [f, map_zero]
    rw [hcoord 0 hsrc, hψ0]
    simp
  have hfz : ∀ x, f x = 0 → x 0 = 0 ∧ x 1 = 0 := fun x hx => by
    have h := (hP (flat x)).1 (hz _ hx)
    rw [hflat] at h
    exact ⟨by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h,
      by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h⟩
  have hfd : HasFDerivAt f ((toC.comp A).comp flat) 0 := by
    have h1 : HasFDerivAt (fun u => ((b.repr (Ψ u) 0 : ℝ) : ℂ) * toC (ψ u)) (toC.comp A) 0 := by
      have hs : DifferentiableAt ℝ (fun u => ((b.repr (Ψ u) 0 : ℝ) : ℂ)) 0 := by fun_prop
      have h := hs.hasFDerivAt.mul (toC.hasFDerivAt.comp 0 hψd.hasFDerivAt)
      refine h.congr_fderiv ?_
      ext v
      simp [hψ0, hrepr0, hA]
    have h2 : HasFDerivAt (fun u => axisCoordinate b (Ψ u)) (toC.comp A) 0 := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hφc.continuousAt.preimage_mem_nhds
        ((gnomonicChart b).open_source.mem_nhds hsrc)] with u hu
      rw [hcoord u hu, htoC]
    exact HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3)) (by rw [map_zero]; exact h2)
      flat.hasFDerivAt
  have hL : 0 < ((starRingEnd ℂ) (((toC.comp A).comp flat) !₂[1, 0, 0]) *
      ((toC.comp A).comp flat) !₂[0, 1, 0]).im := by
    simp only [ContinuousLinearMap.comp_apply, hflat, htoC]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two] at hdet
    have e0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0] := by
      ext i; fin_cases i <;> simp
    have e1 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = !₂[0, 1] := by
      ext i; fin_cases i <;> simp
    simp [LinearMap.toMatrix_apply, e0, e1] at hdet
    simp
    linarith
  refine (congrArg (HasLogShift · 1) (funext fun t => ?_)).mp
    (hasLogShift_horizontalCircle hfc hfd hf0 hfz hL)
  simp only [f, hflat, horizontalCircle, hΨ]
  rw [hw, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp

namespace DecoratedSurface

open SphereCurves (sphere₂)

/-- The frame of space at the north pole that lists the horizontal axes in order. -/
def northFrame : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finRotate 3)

/-- The two poles. -/
def pole (i : Fin 2) : UnitSphere 2 :=
  ⟨![1, -1] i • northFrame 0, by fin_cases i <;> simp⟩

lemma coe_pole (i : Fin 2) : (pole i : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, ![1, -1] i] := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [pole, northFrame, show (-1 : Fin 3) = 2 from rfl]

lemma pole_injective : Function.Injective pole := fun i j h => by
  have h' := congrArg (fun X : UnitSphere 2 => (X : EuclideanSpace ℝ (Fin 3)) 2) h
  simp only [coe_pole] at h'
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h'; show ¬ ((_ : ℝ) = _); norm_num
    [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])

/-- A point on the equator. -/
def equatorPoint : UnitSphere 2 :=
  ⟨!₂[1, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

lemma pole_ne_equatorPoint (i : Fin 2) : pole i ≠ equatorPoint := fun h => by
  have h' := congrArg (fun X : UnitSphere 2 => (X : EuclideanSpace ℝ (Fin 3)) 0) h
  simp [coe_pole, equatorPoint] at h'

/-- The horizontal coordinate off the poles. -/
def poleUnit : C(↥(range pole)ᶜ, {z : ℂ // z ≠ 0}) :=
  ⟨fun X => ⟨axisCoordinate northFrame X.1, fun h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [axisCoordinate, northFrame] at h1 h2
    have hs := SphereCurves.sum_sq X.1
    rw [h1, h2] at hs
    have hfac : ((X.1 : EuclideanSpace ℝ (Fin 3)) 2 - 1) *
        ((X.1 : EuclideanSpace ℝ (Fin 3)) 2 + 1) = 0 := by linear_combination hs
    refine (mul_eq_zero.1 hfac).elim (fun e => X.2 ⟨0, Subtype.ext ?_⟩)
      fun e => X.2 ⟨1, Subtype.ext ?_⟩ <;>
      (rw [coe_pole]; ext j; fin_cases j <;> simp [h1, h2]; linarith)⟩,
    ((continuous_axisCoordinate _).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

variable (r : ℕ) [r.AtLeastTwo] (α : ℂ)

/-- A logarithm to minus the degree of the colour for each turn, modulo two. -/
def poleTurn : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  (QuotientAddGroup.mk' _).comp
    (AddMonoidHom.mulLeft (-(α + r - 1) / (2 * π * Complex.I)))

omit [r.AtLeastTwo] in
lemma poleTurn_mul (n : ℤ) :
    poleTurn r α (n * (2 * π * Complex.I)) =
      -(n • (QuotientAddGroup.mk (α + r - 1) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_neg]
  refine congrArg QuotientAddGroup.mk ?_
  show -(α + r - 1) / (2 * π * Complex.I) * (n * (2 * π * Complex.I)) = _
  have : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [zsmul_eq_mul]
  field_simp

lemma subsingleton_equatorPoint :
    (Subtype.val ⁻¹' range (fun _ : Fin 1 => equatorPoint) :
      Set ↥(range pole)ᶜ).Subsingleton := by
  rintro x ⟨i, hi⟩ y ⟨j, hj⟩
  exact Subtype.ext (hi.symm.trans hj)

/-- The class of the sphere with two poles. -/
def polePairOmega : RelativeCohomologyOne ↥(range pole)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' range fun _ : Fin 1 => equatorPoint) :=
  CircleWinding.logClass poleUnit subsingleton_equatorPoint (poleTurn r α)

omit [r.AtLeastTwo] in
/-- The class has minus the degree on every meridian of the north pole and the degree on every
meridian of the south pole. -/
lemma polePairOmega_meridian (i : Fin 2) (γ : C(Circle, ↥(range pole)ᶜ))
    (hγ : IsPointMeridian sphere₂ (range pole) (pole i) γ) :
    RelativeCohomologyOne.toHomologyHom (polePairOmega r α) (loopHomologyClass γ) =
      (![-1, 1] i : ℤ) • (QuotientAddGroup.mk (α + r - 1) :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rw [polePairOmega, CircleWinding.toHomologyHom_logClass]
  set g := poleUnit.comp γ with hg
  have hval : ∀ t : ℝ, (g (Circle.exp (2 * π * t)) : ℂ) =
      axisCoordinate northFrame (Subtype.val (γ (Circle.exp (2 * π * t))).1) := fun t => rfl
  fin_cases i
  · have hb : 0 < (Matrix.of fun i => (northFrame i).ofLp).det := by
      simp [northFrame, Matrix.det_fin_three, show (-1 : Fin 3) = 2 from rfl]
    have h := hγ.hasLogShift_axis northFrame hb (by simp [pole]) fun X hX => by
      by_contra hX'
      exact (poleUnit ⟨X, hX'⟩).2 hX
    rw [CircleWinding.increment_eq_of_hasLogShift g (k := 1) (by simpa only [hval] using h),
      poleTurn_mul]
    simp
  · let b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      OrthonormalBasis.mk
        (v := ![(pole 1 : EuclideanSpace ℝ (Fin 3)), northFrame 2, northFrame 1]) (by
          rw [orthonormal_iff_ite]
          intro a c
          fin_cases a <;> fin_cases c <;>
            simp [coe_pole, northFrame, PiLp.inner_apply, Fin.sum_univ_three,
              EuclideanSpace.norm_eq])
        (le_of_eq (Eq.symm (Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card]
          · simp
          · refine Fintype.linearIndependent_iff.2 fun c hc => ?_
            have e : ∀ j : Fin 3, (∑ a, c a • ![(pole 1 : EuclideanSpace ℝ (Fin 3)), northFrame 2,
                northFrame 1] a) j = 0 := fun j => by rw [hc]; rfl
            have e0 := e 0
            have e1 := e 1
            have e2 := e 2
            simp [Fin.sum_univ_three, coe_pole, northFrame] at e0 e1 e2
            intro a
            fin_cases a <;> simp <;> linarith))))
    have hbv : ∀ a, b a = ![(pole 1 : EuclideanSpace ℝ (Fin 3)), northFrame 2, northFrame 1] a :=
      fun a => by simp [b]
    have hb : 0 < (Matrix.of fun i => (b i).ofLp).det := by
      simp [hbv, coe_pole, northFrame, Matrix.det_fin_three]
    have hrel : ∀ X, axisCoordinate northFrame X = Complex.I * conj (axisCoordinate b X) := by
      intro X
      simp [axisCoordinate, OrthonormalBasis.repr_apply_apply, hbv, northFrame,
        PiLp.inner_apply]
      linear_combination (X 0 : ℂ) * Complex.I_sq
    have h := hγ.hasLogShift_axis b hb (by simp [hbv]) fun X hX => by
      by_contra hX'
      exact (poleUnit ⟨X, hX'⟩).2 (show axisCoordinate northFrame X = 0 by
        rw [hrel, hX, map_zero, mul_zero])
    obtain ⟨θ, hθ, he, hp⟩ := h
    have h' : HasLogShift (fun t : ℝ => (g (Circle.exp (2 * π * t)) : ℂ)) (-1) := by
      refine ⟨fun t => conj (θ t) + π / 2 * Complex.I, by fun_prop, fun t => ?_, fun t => ?_⟩
      · show Complex.exp _ = (g _ : ℂ)
        have he' : Complex.exp (θ t) =
            axisCoordinate b (Subtype.val (γ (Circle.exp (2 * π * t))).1) := he t
        beta_reduce
        rw [hval, hrel, ← he', ← Complex.exp_conj, Complex.exp_add,
          Complex.exp_pi_div_two_mul_I, mul_comm]
      · simp only [hp, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast,
          map_ofNat]
        push_cast
        ring
    rw [CircleWinding.increment_eq_of_hasLogShift g h', poleTurn_mul]
    simp

/-- The sphere with the north pole positive and the south pole negative, both coloured by the
typical module `V_α`, and a base point on the equator. -/
def polePair : DecoratedSurface r where
  surface := sphere₂
  lagrangian := (gradingSphere r 0).lagrangian
  isLagrangian := (gradingSphere r 0).isLagrangian
  numComponents := 1
  basePoint := fun _ => equatorPoint
  bijective_component := by
    have : ConnectedSpace (UnitSphere 2) := SpherePlane.connectedSpace
    exact ⟨fun i j _ => Subsingleton.elim i j, fun c => ⟨0,
      Subsingleton.elim (α := ConnectedComponents (UnitSphere 2)) _ c⟩⟩
  numPoints := 2
  point i := ⟨pole i, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))⟩
  vector_ne_zero i h := by
    have h' : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 := h
    simp at h'
  injective_point := pole_injective
  point_ne_basePoint i _ := pole_ne_equatorPoint i
  sign := ![true, false]
  colour _ := UnrolledWeightModule.highestWeightModule r α
  omega := polePairOmega r α
  omega_meridian i γ hγ := by
    rw [polePairOmega_meridian r α i γ hγ]
    refine UnrolledWeightModule.weightDegree_highestWeightModule ?_
    fin_cases i <;> simp [UnrolledQuantumGroup.hwWeight]

/-- On every meridian of the positive pole the class is minus the degree of the colour. -/
theorem polePair_omega_northPole (γ : C(Circle, (polePair r α).Punctured))
    (hγ : IsPointMeridian sphere₂ (polePair r α).points (pole 0) γ) :
    RelativeCohomologyOne.toHomologyHom (polePair r α).omega (loopHomologyClass γ) =
      -(QuotientAddGroup.mk (α + r - 1) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  (polePairOmega_meridian r α 0 γ hγ).trans (neg_one_zsmul _)

end DecoratedSurface

end Canon

end
