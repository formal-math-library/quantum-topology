import Canon.Other.Proofs.Lemmas.Manifold.Plane.Direction
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.Product
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Existence
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Lemmas.Topology.CircleParityLift
import Canon.Other.Proofs.Lemmas.Topology.TangentTurning
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.SpinStructure

/-!
# The spin structure and the trace at `A = 1` of the plane

A simple closed curve of the plane turns an odd number of times. So its velocities have sign `-1`
in the spin structure of the plane, and its vertically framed lift has framing sign `1` in space.
The framing sign times `(-2) ^ n`, `n` the number of components, is an algebra map from the skein
algebra of the plane at `A = 1`.
-/

noncomputable section

open scoped Manifold ContDiff Real MatrixGroups
open Canon.Skein.FrameParity

namespace Canon.Skein.PlaneSpin

open Torus (planeManifoldOrientation)

/-- The thickened plane in space. -/
def spaceMap (p : (ℝ × ℝ) × openUnitInterval) : E3 := !₂[p.1.1, p.1.2, (p.2 : ℝ)]

/-- The same map on the whole of `(ℝ × ℝ) × ℝ`. -/
def coordMap (p : (ℝ × ℝ) × ℝ) : E3 := !₂[p.1.1, p.1.2, p.2]

lemma contDiff_coordMap : ContDiff ℝ ∞ coordMap := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [coordMap] <;> fun_prop

lemma contMDiff_coordMap : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ coordMap :=
  contDiff_coordMap.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

lemma fderiv_coordMap (p w : (ℝ × ℝ) × ℝ) : fderiv ℝ coordMap p w = coordMap w := by
  let e : (ℝ × ℝ) × ℝ →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := coordMap
      map_add' := fun a b => by ext k; fin_cases k <;> simp [coordMap]
      map_smul' := fun c a => by ext k; fin_cases k <;> simp [coordMap] }
  rw [show coordMap = ⇑e from rfl, e.fderiv]

lemma spaceMap_eq : spaceMap = coordMap ∘ Prod.map id Subtype.val := rfl

lemma contMDiff_spaceMap : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ spaceMap :=
  contMDiff_coordMap.comp (contMDiff_id.prodMap contMDiff_subtype_val)

lemma spaceMap_injective : Function.Injective spaceMap := fun p q h => by
  refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
  · simpa [spaceMap] using congrArg (fun v : E3 => v 0) h
  · simpa [spaceMap] using congrArg (fun v : E3 => v 1) h
  · simpa [spaceMap] using congrArg (fun v : E3 => v 2) h

theorem isOrientationPreserving_spaceMap :
    IsOrientationPreserving (thickeningOrientation planeManifoldOrientation)
      (standardOrientation 3) spaceMap := by
  rintro ⟨v, h⟩
  rw [spaceMap_eq]
  refine PreservesOrientationAt.comp
    (o' := planeManifoldOrientation.prod ManifoldOrientation.real) ?_ ?_
    (contMDiff_coordMap.mdifferentiableAt (by simp))
    ((contMDiff_id.prodMap contMDiff_subtype_val).mdifferentiableAt (n := ∞) (by simp))
  · show PreservesOrientation
      (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) coordMap (v, (h : ℝ))).toLinearMap
      (prodOrientation Torus.planeOrientation realOrientation) (euclideanOrientation 3)
    have hd : differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) coordMap (v, (h : ℝ)) =
        fderiv ℝ coordMap (v, (h : ℝ)) := by
      rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact mfderiv_eq_fderiv
    rw [hd]
    refine Torus.preservesOrientation_of_det _ ?_
    simp [fderiv_coordMap, coordMap, Matrix.det_fin_three]
  · exact (isOrientationPreserving_id planeManifoldOrientation).prodMap
      (ManifoldOrientation.isOrientationPreserving_restrict ManifoldOrientation.real
        openUnitInterval) mdifferentiable_id
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) (v, h)

lemma mfderiv_spaceMap_vertical (v : ℝ × ℝ) (h : openUnitInterval) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) spaceMap (v, h) ((0 : ℝ × ℝ), (1 : ℝ)) =
      !₂[0, 0, 1] := by
  have hval : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) h :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id v := mdifferentiableAt_id
  rw [spaceMap_eq]
  refine (mfderiv_comp_apply (g := coordMap) (f := Prod.map id Subtype.val) (v, h)
    (contMDiff_coordMap.mdifferentiableAt (by simp)) (hid.prodMap hval)
    ((0 : ℝ × ℝ), (1 : ℝ))).trans ?_
  have e : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (Prod.map id (Subtype.val : openUnitInterval → ℝ)) (v, h) ((0 : ℝ × ℝ), (1 : ℝ)) =
      ((0 : ℝ × ℝ), (1 : ℝ)) := by
    rw [mfderiv_prodMap hid hval, mfderiv_id, Torus.differential_height]
    rfl
  rw [e, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  exact fderiv_coordMap (v, (h : ℝ)) ((0 : ℝ × ℝ), (1 : ℝ))

/-! ### Simple closed curves of the plane -/

variable (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))

/-- A simple closed curve of the plane as a periodic complex function. -/
def complexCurve (t : ℝ) : ℂ := ⟨(γ t).1, (γ t).2⟩

/-- Its velocity. -/
def complexVelocity (t : ℝ) : ℂ := ⟨(deriv γ.toFun t).1, (deriv γ.toFun t).2⟩

lemma hasDerivAt_curve (t : ℝ) : HasDerivAt γ.toFun (deriv γ.toFun t) t :=
  ((γ.contMDiff_toFun.contDiff).differentiable (by simp) t).hasDerivAt

lemma velocity_eq_deriv (t : ℝ) : γ.velocity t = deriv γ.toFun t := by
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ.toFun t (1 : ℝ) = _
  exact (congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => L 1) mfderiv_eq_fderiv).trans
    fderiv_apply_one_eq_deriv

lemma complexVelocity_ne_zero (t : ℝ) : complexVelocity γ t ≠ 0 := fun h => by
  refine γ.immersion t ((velocity_eq_deriv γ t).trans ?_)
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

lemma continuous_complexVelocity : Continuous (complexVelocity γ) := by
  have h : Continuous (deriv γ.toFun) :=
    (γ.contMDiff_toFun.contDiff).continuous_deriv (by simp)
  show Continuous fun t => (⟨(deriv γ.toFun t).1, (deriv γ.toFun t).2⟩ : ℂ)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The velocity of a simple closed curve of the plane turns an odd number of times. -/
theorem exists_odd_turns : ∃ m : ℤ, HasLogShift (complexVelocity γ) (2 * m + 1) := by
  have hd : ∀ t, HasDerivAt (complexCurve γ) (complexVelocity γ t) t := fun t => by
    have h := hasDerivAt_curve γ t
    show HasDerivAt (fun u => (⟨(γ.toFun u).1, (γ.toFun u).2⟩ : ℂ))
      (⟨(deriv γ.toFun t).1, (deriv γ.toFun t).2⟩ : ℂ) t
    simp only [Complex.mk_eq_add_mul_I]
    exact (hasFDerivAt_fst.comp_hasDerivAt t h).ofReal_comp.add
      ((hasFDerivAt_snd.comp_hasDerivAt t h).ofReal_comp.mul_const Complex.I)
  refine exists_odd_hasLogShift_deriv hd (continuous_complexVelocity γ) (fun t => ?_)
    (complexVelocity_ne_zero γ) fun s t h => γ.injective_mod s t
      (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  simp only [complexCurve]
  rw [show γ (t + 1) = γ t from γ.periodic t]

/-! ### The spin structure of the plane -/

/-- The direction of a tangent vector of the plane. -/
def direction : C(NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), Circle) :=
  ⟨fun v => PlaneDirection.normalise ⟨(v.1.2 : ℝ × ℝ).1, (v.1.2 : ℝ × ℝ).2⟩ fun h =>
      v.2 (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)), by
    have h : Continuous fun v : NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) => (v.1.2 : ℝ × ℝ) :=
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).continuous).comp
        continuous_subtype_val
    have hz : Continuous fun v : NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) =>
        (⟨(v.1.2 : ℝ × ℝ).1, (v.1.2 : ℝ × ℝ).2⟩ : ℂ) := by
      simp only [Complex.mk_eq_add_mul_I]
      exact (Complex.continuous_ofReal.comp (continuous_fst.comp h)).add
        ((Complex.continuous_ofReal.comp (continuous_snd.comp h)).mul continuous_const)
    refine Continuous.subtype_mk (hz.div (Complex.continuous_ofReal.comp hz.norm) fun v => ?_) _
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h' =>
      v.2 (Prod.ext (congrArg Complex.re h') (congrArg Complex.im h')))⟩

theorem direction_neg {v w : NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    (h : (⟨(w.1.2 : ℝ × ℝ).1, (w.1.2 : ℝ × ℝ).2⟩ : ℂ) =
      -⟨(v.1.2 : ℝ × ℝ).1, (v.1.2 : ℝ × ℝ).2⟩) : direction w = -direction v :=
  PlaneDirection.normalise_neg
    (hz := fun e => v.2 (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)))
    (hw := fun e => w.2 (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e))) h

/-- The vector `(1, 0)` at the origin. -/
def base : NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  ⟨⟨0, ((1, 0) : ℝ × ℝ)⟩, fun h => one_ne_zero (congrArg Prod.fst h)⟩

/-- The spin structure of the plane. -/
def spin : SpinStructure base where
  finrank_le_two := by simp
  isSmoothlyOrientable := ⟨planeManifoldOrientation⟩
  pathConnected := inferInstance
  sign := (Circle.parity (direction base)).comp (FundamentalGroup.map direction base)
  sign_fibre w hw g hg := PlaneDirection.parity_map_eq direction hg fun t =>
    direction_neg (by
      have key : ∀ (a b : ℝ) (p : ℝ × ℝ) (q : ℝ × ℝ),
          (⟨((-a) • p + (-b) • q).1, ((-a) • p + (-b) • q).2⟩ : ℂ) =
            -⟨(a • p + b • q).1, (a • p + b • q).2⟩ := fun a b p q => by
        apply Complex.ext <;> simp <;> ring
      have h := key (Real.cos (2 * π * t)) (Real.sin (2 * π * t)) ((1 : ℝ), (0 : ℝ)) w
      rw [← (PlaneDirection.cos_sin_add_half t).1, ← (PlaneDirection.cos_sin_add_half t).2] at h
      exact h)

/-- The velocities of a simple closed curve of the plane have odd parity at every base vector. -/
theorem parity_velocityLift {v : NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    {g : FundamentalGroup (NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) v}
    (hg : LoopRepresents γ.velocityLift g) :
    Circle.parity (direction v) (FundamentalGroup.map direction v g) = -1 := by
  obtain ⟨m, θ, hθ, eθ, pθ⟩ := exists_odd_turns γ
  obtain ⟨ℓ, p, hℓ, rfl⟩ := hg
  show Circle.parity _ (FundamentalGroup.map direction v
    (FundamentalGroup.fromPath (.mk ((p.trans ℓ).trans p.symm)))) = -1
  have hmap : FundamentalGroup.map direction v
      (FundamentalGroup.fromPath (.mk ((p.trans ℓ).trans p.symm))) =
      FundamentalGroup.fromPath (.mk (((p.map direction.continuous).trans
        (ℓ.map direction.continuous)).trans (p.map direction.continuous).symm)) := by
    rw [Path.map_symm, ← Path.map_trans, ← Path.map_trans]; rfl
  rw [hmap]
  refine Circle.parity_conj_of_odd_turns _ _ ⟨fun t => (θ t).im, Complex.continuous_im.comp hθ⟩
    (fun t => ?_) (m := m) ?_
  · refine Circle.ext ?_
    show (Circle.exp (θ t).im : ℂ) = direction (ℓ t)
    rw [hℓ]
    show _ = (⟨(γ.velocity t : ℝ × ℝ).1, (γ.velocity t : ℝ × ℝ).2⟩ : ℂ) /
      ‖(⟨(γ.velocity t : ℝ × ℝ).1, (γ.velocity t : ℝ × ℝ).2⟩ : ℂ)‖
    rw [velocity_eq_deriv]
    show _ = complexVelocity γ t / ‖complexVelocity γ t‖
    rw [← eθ, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub, Circle.coe_exp]
    congr 1
    apply Complex.ext <;> simp
  · have h := congrArg Complex.im (pθ 0)
    simp only [zero_add] at h
    show (θ 1).im = (θ 0).im + _
    rw [h]
    simp

/-- Every simple closed curve of the plane has sign `-1` at its velocities. -/
theorem sign_velocityLift {g : FundamentalGroup (NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) base}
    (hg : LoopRepresents γ.velocityLift g) : spin.sign g = -1 :=
  parity_velocityLift γ hg

/-- Through every nonzero tangent vector runs a simple closed curve whose velocities are
homotopic to one turn in the fibre. -/
theorem exists_curve_turn (v : NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    ∃ (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      (g : FundamentalGroup (NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) v),
      LoopRepresents γ.velocityLift g ∧ ∀ σ : SpinStructure v, σ.sign g = -1 := by
  obtain ⟨⟨c, ab⟩, hv⟩ := v
  obtain ⟨a, b⟩ := ab
  have hab : a ^ 2 + b ^ 2 ≠ 0 := fun h => hv <| Prod.ext
    (by show a = 0; nlinarith [sq_nonneg a, sq_nonneg b])
    (by show b = 0; nlinarith [sq_nonneg a, sq_nonneg b])
  let vel : ℝ → ℝ × ℝ := fun t =>
    Real.cos (2 * π * t) • (a, b) + Real.sin (2 * π * t) • (-b, a)
  let pos : ℝ → ℝ × ℝ := fun t => c + (2 * π)⁻¹ •
    (Real.sin (2 * π * t) • (a, b) + (1 - Real.cos (2 * π * t)) • (-b, a))
  have hd : ∀ t, HasDerivAt pos (vel t) t := fun t => by
    have h : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    refine (((h.sin.smul_const (a, b)).add ((h.cos.const_sub 1).smul_const (-b, a))).const_smul
      (2 * π)⁻¹).const_add c |>.congr_deriv ?_
    ext <;> simp [vel] <;> field_simp
  have hvel : ∀ t, vel t ≠ 0 := fun t h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [vel] at h1 h2
    refine hab ?_
    linear_combination (a * Real.cos (2 * π * t) - b * Real.sin (2 * π * t)) * h1 +
      (b * Real.cos (2 * π * t) + a * Real.sin (2 * π * t)) * h2 -
      (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq (2 * π * t)
  have hvelocity : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) pos t (1 : ℝ) = vel t := fun t =>
    ((congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => L 1) mfderiv_eq_fderiv).trans
      fderiv_apply_one_eq_deriv).trans (hd t).deriv
  let γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
    { toFun := pos
      contMDiff_toFun := ContDiff.contMDiff (by fun_prop)
      periodic := fun t => by simp [pos, mul_add]
      injective_mod := fun s t h => by
        have h' :=
          smul_right_injective (ℝ × ℝ) (inv_ne_zero Real.two_pi_pos.ne') (add_left_cancel h)
        have h1 := congrArg Prod.fst h'
        have h2 := congrArg Prod.snd h'
        simp at h1 h2
        have hs : Real.sin (2 * π * s) = Real.sin (2 * π * t) :=
          mul_left_cancel₀ hab (by linear_combination a * h1 + b * h2)
        have hc : Real.cos (2 * π * s) = Real.cos (2 * π * t) :=
          mul_left_cancel₀ hab (by linear_combination b * h1 - a * h2)
        obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub (ψ := 2 * π * s)
          (θ := 2 * π * t)).1 (Real.Angle.cos_sin_inj hc.symm hs.symm)
        exact ⟨k, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)⟩
      immersion := fun t h => hvel t ((hvelocity t).symm.trans h) }
  let v : NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := ⟨⟨c, (a, b)⟩, hv⟩
  let w : ℝ × ℝ := (-b, a)
  have hw : LinearIndependent ℝ ![((a, b) : ℝ × ℝ), w] := by
    refine LinearIndependent.pair_iff.2 fun x y h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [w] at h1 h2
    exact ⟨mul_left_cancel₀ hab (by linear_combination a * h1 + b * h2),
      mul_left_cancel₀ hab (by linear_combination a * h2 - b * h1)⟩
  let F : C(ℝ × ℝ, NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    ⟨fun p => ⟨⟨c + p.1 • (pos p.2 - c), vel p.2⟩, hvel p.2⟩, Continuous.subtype_mk
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
        ((by fun_prop : Continuous fun p : ℝ × ℝ => c + p.1 • (pos p.2 - c)).prodMk
          (by fun_prop : Continuous fun p : ℝ × ℝ => vel p.2))) _⟩
  have hF1 : ∀ t, F (1, t) = γ.velocityLift t := fun t => by
    refine Subtype.ext ?_
    show (⟨c + (1 : ℝ) • (pos t - c), vel t⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      ⟨pos t, γ.velocity t⟩
    rw [one_smul, add_sub_cancel]
    exact congrArg (Bundle.TotalSpace.mk (pos t)) (hvelocity t).symm
  have hF0 : ∀ t, F (0, t) = v.fibreLoop w hw t := fun t => Subtype.ext <| by
    show (⟨c + (0 : ℝ) • (pos t - c), vel t⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      ⟨c, vel t⟩
    rw [zero_smul, add_zero]
  have hend : ∀ r t : ℝ, (t = 0 ∨ t = 1) → F (r, t) = v := fun r t ht => Subtype.ext <| by
    show (⟨c + r • (pos t - c), vel t⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = ⟨c, (a, b)⟩
    have hp : pos t = c := by rcases ht with rfl | rfl <;> ext <;> simp [pos]
    have hv' : vel t = (a, b) := by rcases ht with rfl | rfl <;> ext <;> simp [vel]
    rw [hp, hv', sub_self, smul_zero, add_zero]
  let loop : ℝ → Path v v := fun r =>
    { toFun := fun t => F (r, (t : ℝ))
      source' := hend r _ (.inl rfl)
      target' := hend r _ (.inr rfl) }
  have hhom : (loop 0).Homotopic (loop 1) := ⟨
    { toFun := fun x => F ((x.1 : ℝ), (x.2 : ℝ))
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := fun r t ht => by
        rcases ht with rfl | ht
        · exact (hend _ _ (.inl rfl)).trans (loop 0).source.symm
        · obtain rfl : t = 1 := ht
          exact (hend _ _ (.inr rfl)).trans (loop 0).target.symm }⟩
  have hrep : ∀ (r : ℝ) (δ : ℝ → NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), (∀ t, F (r, t) = δ t) →
      LoopRepresents δ (FundamentalGroup.fromPath (.mk (loop r))) := fun r δ hδ => by
    have h0 : δ 0 = v := (hδ 0).symm.trans (hend r 0 (.inl rfl))
    refine ⟨(loop r).cast h0 h0, (Path.refl v).cast rfl h0, fun t => hδ t, ?_⟩
    refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
    have h1 : ((((Path.refl v).cast rfl h0).trans ((loop r).cast h0 h0)).trans
        ((Path.refl v).cast rfl h0).symm) =
        ((Path.refl v).trans (loop r)).trans (Path.refl v).symm := by
      refine Path.ext (funext fun t => ?_)
      simp only [Path.trans_apply, Path.symm_apply]
      split_ifs <;> rfl
    rw [h1, Path.refl_symm]
    exact ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _)).symm
  refine ⟨γ, FundamentalGroup.fromPath (.mk (loop 1)), hrep 1 _ hF1, fun σ => ?_⟩
  rw [← Path.Homotopic.Quotient.eq.2 hhom]
  exact σ.sign_fibre w hw _ (hrep 0 _ hF0)

/-! ### The framing sign of a simple closed curve in space -/

/-- The image in space of the flat lift of a curve. -/
def spaceImage : FramedLink (𝓡 3) E3 :=
  γ.flatLift.map contMDiff_spaceMap spaceMap_injective
    isOrientationPreserving_spaceMap.injective_mfderiv

lemma curve_spaceImage (i : Fin (spaceImage γ).numComponents) (t : ℝ) :
    (spaceImage γ).curve i t = !₂[(γ t).1, (γ t).2, 1 / 2] := by
  show spaceMap (γ t, middleHeight) = _
  simp [spaceMap, middleHeight]

lemma normalNull_spaceImage (i : Fin (spaceImage γ).numComponents) (t : ℝ) :
    normalNull (framing (spaceImage γ) i t) (tangent (spaceImage γ) i t) =
      (starRingEnd ℂ) (complexVelocity γ t) • ![1, Complex.I, 0] := by
  have hν : framing (spaceImage γ) i t = !₂[0, 0, 1] := mfderiv_spaceMap_vertical _ _
  have hT : tangent (spaceImage γ) i t =
      !₂[(deriv γ.toFun t).1, (deriv γ.toFun t).2, 0] := by
    have hd : HasDerivAt (fun u : ℝ => ((γ.toFun u, 1 / 2) : (ℝ × ℝ) × ℝ))
        (deriv γ.toFun t, 0) t := (hasDerivAt_curve γ t).prodMk (hasDerivAt_const t _)
    have h := (contDiff_coordMap.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd
    rw [tangent, show (spaceImage γ).curve i = _ from funext (curve_spaceImage γ i)]
    refine h.deriv.trans ?_
    rw [fderiv_coordMap]
    rfl
  have hn : ‖(!₂[0, 0, 1] : E3)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  funext k
  rw [normalNull_eq, hν, hT, hn]
  fin_cases k <;> apply Complex.ext <;> simp [crossMatrix, complexVelocity]

lemma nullVector_mk_zero (w : ℂ) : nullVector (w, 0) = w ^ 2 • ![1, Complex.I, 0] := by
  funext l
  fin_cases l <;> simp [nullVector]
  ring

/-- The framing sign in space of a simple closed curve of the plane is `1`. -/
theorem frameSign_spaceImage : frameSign (spaceImage γ) = 1 := by
  obtain ⟨m, θ, hθ, eθ, pθ⟩ := exists_odd_turns γ
  set root : ℝ → ℂ := fun t => Complex.exp ((-(θ t).im / 2 : ℝ) * Complex.I) with hroot
  have hr1 : ∀ t, Complex.normSq (root t) + Complex.normSq 0 = 1 := fun t => by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  let S : C(ℝ, Spinor) := ⟨fun t => ⟨(root t, 0), hr1 t⟩, by
    refine continuous_induced_rng.2 ?_
    show Continuous fun t => ((root t, 0) : ℂ × ℂ)
    simp only [hroot]
    fun_prop⟩
  let u : rootsOfUnity 4 ℂ := ⟨-1, (_root_.mem_rootsOfUnity 4 _).2 (Units.ext (by norm_num))⟩
  have hu : ((u : ℂˣ) : ℂ) = -1 := by simp [u]
  have hend : S 1 = u • S 0 := by
    refine Subtype.ext ?_
    rw [Spinor.smul_val]
    show (root 1, (0 : ℂ)) = ((u : ℂˣ) : ℂ) • (root 0, (0 : ℂ))
    have h := congrArg Complex.im (pθ 0)
    simp only [zero_add] at h
    have h1 : root 1 = -root 0 := by
      simp only [hroot]
      rw [neg_eq_neg_one_mul (Complex.exp _), ← Complex.exp_pi_mul_I, ← Complex.exp_add,
        Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-m - 1, ?_⟩
      rw [h]
      push_cast
      simp
      ring
    simp [h1, hu]
  have hgain : ∀ i, gain (curveMap (liftLink (spaceImage γ)) i) 0 1 = -1 := fun i => by
    have hlift : ∀ t, FrameParity.frameMap (S t) =
        retract (curveMap (liftLink (spaceImage γ)) i t) := fun t => by
      refine Subtype.ext ?_
      rw [show curveMap (liftLink (spaceImage γ)) i t =
        framedLine _ (independent_framing (spaceImage γ) i t) from curve_liftLink _ i t,
        retract_framedLine]
      show (Spinor.frame (S t)) = _
      rw [Spinor.frame, frameArray,
        show normalNull (framing (spaceImage γ) i t) (tangent (spaceImage γ) i t) = _ from
          normalNull_spaceImage γ i t, vecSq_smul]
      set z := (starRingEnd ℂ) (complexVelocity γ t)
      have hz : z ≠ 0 := (map_ne_zero _).2 (complexVelocity_ne_zero γ t)
      have hr : (‖z‖ : ℂ) * root t ^ 2 = z := by
        rw [Complex.norm_conj, ← eθ t, Complex.norm_exp, Complex.ofReal_exp, hroot,
          ← Complex.exp_nat_mul, ← Complex.exp_add,
          show z = _ from congrArg (starRingEnd ℂ) (eθ t).symm, ← Complex.exp_conj]
        congr 1
        apply Complex.ext <;> simp
        ring
      have hv : vecSq ![1, Complex.I, 0] = 2 := by simp [vecSq]; norm_num
      rw [hv, Complex.normSq_eq_norm_sq]
      funext j k
      have hnull : nullVector (S t).1 = root t ^ 2 • ![1, Complex.I, 0] := nullVector_mk_zero _
      rw [hnull]
      simp only [quad, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      have : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
      set r := ‖z‖
      rw [← hr]
      push_cast
      field_simp
    have hends : curveMap (liftLink (spaceImage γ)) i 0 =
        curveMap (liftLink (spaceImage γ)) i 1 := by
      simpa [curveMap] using ((liftLink (spaceImage γ)).periodic_curve i 0).symm
    rw [gain_eq_inv_of_lift _ S hlift hends hend, Subgroup.coe_inv, Units.val_inv_eq_inv_val, hu]
    norm_num
  have htr : linkTrace frameRep (liftLink (spaceImage γ)) =
      ∏ _i : Fin 1, -((-1 : ℂ) + (-1)⁻¹) :=
    Finset.prod_congr rfl fun i _ => by rw [loopTrace, slTrace_transport, hgain]
  rw [frameSign, htr]
  norm_num

/-! ### The trace at `A = 1` -/

/-- On the skein module of space at `A = 1`, the framing sign times `(-2) ^ n`. -/
def spaceForm : SkeinModule (standardOrientation 3) ℂ (1 : ℂˣ) →ₗ[ℂ] ℂ :=
  SkeinModule.lift (fun L => ((frameSign L : ℤ) : ℂ) * linkTrace
      (1 : FundamentalGroup E3 0 →* SL(2, ℂ)) L)
    (fun L L' h => by
      rw [frameSign_of_isIsotopic (.rel _ _ h), linkTrace_of_isotopyStep _ h])
    (fun L LA LB h => by
      obtain ⟨e₁, e₂⟩ := frameSign_kauffmanTriple h
      rw [e₁, e₂]
      push_cast
      simp only [smul_eq_mul, inv_one, one_mul]
      linear_combination -((frameSign LA : ℤ) : ℂ) *
        linkTrace_kauffmanTriple (1 : FundamentalGroup E3 0 →* SL(2, ℂ)) h)
    fun L L' h => by
      rw [frameSign_trivialCircle h, linkTrace_trivialCircle _ h]
      simp only [smul_eq_mul, Units.val_one, inv_one, one_pow]
      ring

/-- An algebra map from the skein algebra of the plane at `A = 1` that takes every simple closed
curve to `-2`. -/
theorem exists_algHom : ∃ φ : SkeinAlgebra planeManifoldOrientation ℂ (1 : ℂˣ) →ₐ[ℂ] ℂ,
    ∀ γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      φ (SkeinAlgebra.mk planeManifoldOrientation ℂ 1 γ.flatLift) = -2 := by
  let f : SkeinAlgebra planeManifoldOrientation ℂ (1 : ℂˣ) →ₗ[ℂ] ℂ :=
    spaceForm.comp (SkeinModule.map ℂ 1 contMDiff_spaceMap spaceMap_injective
      isOrientationPreserving_spaceMap)
  have hmk : ∀ L, f (SkeinAlgebra.mk planeManifoldOrientation ℂ 1 L) =
      ((frameSign (L.map contMDiff_spaceMap spaceMap_injective
        isOrientationPreserving_spaceMap.injective_mfderiv) : ℤ) : ℂ) *
          (-2) ^ L.numComponents := fun L => by
    refine (congrArg spaceForm (SkeinModule.map_mk ..)).trans ((SkeinModule.lift_mk ..).trans ?_)
    rw [linkTrace_one]
    rfl
  refine ⟨AlgHom.ofLinearMap f ?_ fun x y => ?_, fun γ => ?_⟩
  · refine (hmk (FramedLink.emptyLink _ _)).trans ?_
    have h0 : linkTrace frameRep (liftLink ((FramedLink.emptyLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
        ((ℝ × ℝ) × openUnitInterval)).map contMDiff_spaceMap spaceMap_injective
          isOrientationPreserving_spaceMap.injective_mfderiv)) = 1 :=
      Finset.prod_eq_one fun i _ => i.elim0
    rw [frameSign, h0]
    simp [FramedLink.emptyLink]
  · induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [add_mul, ha, hb]
    | hmk r L =>
    induction y using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hmk s K =>
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, SkeinAlgebra.mk_mul_mk, hmk,
        frameSign_map_stack, Int.cast_mul, smul_eq_mul]
      rw [show (L.stack K).numComponents = L.numComponents + K.numComponents from rfl, pow_add]
      ring
  · refine (hmk γ.flatLift).trans ?_
    rw [show γ.flatLift.map contMDiff_spaceMap spaceMap_injective
      isOrientationPreserving_spaceMap.injective_mfderiv = spaceImage γ from rfl,
      frameSign_spaceImage]
    simp [SimpleClosedCurve.flatLift]

end Canon.Skein.PlaneSpin

end
