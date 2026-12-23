/-
A closure of the ball on the product of the sphere and the circle over Euclidean space.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.SphereCircleVolume
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Sutured.Models.FlatTorusClosure
import Canon.Sutured.Closure.Sanity

/-!
# A closure on `S² × S¹`

The closure of the ball of genus zero is carried to `S² × S¹` charted over Euclidean space, with
its frame orientation; the surface becomes dual to the projection to the circle.

## Main result

* `Sutured.Test.exists_sphereModelClosure`.
-/

open scoped Manifold ContDiff
open Set Metric Module Manifold

noncomputable section

namespace Sutured.Test

open HeegaardFloer HeegaardFloer.SphereCircleModel FloerAnalysis.SpinAdmissible

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ
  HeegaardFloer.SphereCircleModel.fact_finrank HeegaardFloer.SphereCircleModel.chartedSpace
  HeegaardFloer.SphereCircleModel.isManifold

/-- `S¹ × S²` over the half-space as `S² × S¹` over space, with a half turn of the circle. -/
def toSphereModel : CircleTimes (OverHalfSpace 2 UnitSphere2) ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯
    SphereCircleModel.Space where
  toFun y := ((OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).symm (circleTimesCoord y).2,
    Circle.exp Real.pi * (circleTimesCoord y).1)
  invFun p := circleTimesMk ((Circle.exp Real.pi)⁻¹ * p.2,
    OverHalfSpace.diffeomorph 2 UnitSphere2 ∞ p.1)
  left_inv y := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_ofProd.comp
    (((OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).symm.contMDiff.comp
      (contMDiff_snd.comp contMDiff_circleTimesCoord)).prodMk
      (contMDiff_const.mul (contMDiff_fst.comp contMDiff_circleTimesCoord)))
  contMDiff_invFun := contMDiff_circleTimesMk.comp
    ((contMDiff_const.mul (contMDiff_snd.comp contMDiff_toProd)).prodMk
      ((OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).contMDiff.comp
        (contMDiff_fst.comp contMDiff_toProd)))

/-- The change of sign of the last coordinate of space. -/
def flipLast : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1, -v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r v => by ext i; fin_cases i <;> simp }

theorem flipLast_apply (v : EuclideanSpace ℝ (Fin 3)) : flipLast v = !₂[v 0, v 1, -v 2] := rfl

theorem flipLast_flipLast (v : EuclideanSpace ℝ (Fin 3)) : flipLast (flipLast v) = v := by
  ext i
  fin_cases i <;> simp [flipLast_apply]

theorem norm_flipLast (v : EuclideanSpace ℝ (Fin 3)) : ‖flipLast v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, flipLast_apply]

/-- The reflection of the sphere factor. -/
def flipSphere : SphereCircleModel.Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereCircleModel.Space :=
  let f : SphereCircleModel.Space → SphereCircleModel.Space := fun p =>
    (⟨flipLast p.1, mem_sphere_zero_iff_norm.2
      ((norm_flipLast _).trans (mem_sphere_zero_iff_norm.1 p.1.2))⟩, p.2)
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := contMDiff_ofProd.comp
    ((ContMDiff.codRestrict_sphere (flipLast.contMDiff.comp contMDiff_coe_fst) _).prodMk
      (contMDiff_snd.comp contMDiff_toProd))
  have hi : ∀ p, f (f p) = p := fun _ => Prod.ext (Subtype.ext (flipLast_flipLast _)) rfl
  { toFun := f, invFun := f, left_inv := hi, right_inv := hi
    contMDiff_toFun := hf, contMDiff_invFun := hf }

/-- The reflection commutes with the covering by punctured space. -/
theorem flipSphere_shellMap {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    flipSphere (shellMap y) = shellMap (flipLast y) := by
  have hy' : flipLast y ≠ 0 := fun h => hy (by
    rw [← flipLast_flipLast y, h, map_zero])
  simp only [shellMap, dif_neg hy, dif_neg hy', norm_flipLast]
  exact Prod.ext (Subtype.ext (map_smul flipLast _ _)) rfl

/-- `S² × S¹` is connected. -/
theorem preconnectedSpace_sphereCircle : PreconnectedSpace SphereCircleModel.Space := by
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  infer_instance

/-- The reflection reverses the orientation of the frame. -/
theorem preserves_neg_flipSphere : orientation.Preserves (-orientation) flipSphere := by
  have := preconnectedSpace_sphereCircle
  have hb : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) flipSphere x) := fun x =>
    (flipSphere.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  set t : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with ht
  have ht0 : t ≠ 0 := by simp [ht]
  have hfix : flipLast t = t := by
    ext i
    fin_cases i <;> simp [flipLast_apply, ht]
  have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) shellMap t :=
    (contMDiffAt_shellMap ht0).mdifferentiableAt (by simp)
  have hev : (flipSphere ∘ shellMap) =ᶠ[nhds t] (shellMap ∘ flipLast) :=
    (eventually_ne_nhds ht0).mono fun y hy => flipSphere_shellMap hy
  have hp : flipSphere (shellMap t) = shellMap t := by rw [flipSphere_shellMap ht0, hfix]
  have key : ∀ w, mfderiv (𝓡 3) (𝓡 3) flipSphere (shellMap t)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) shellMap t w) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) shellMap t (flipLast w) := fun w => by
    have h1 := mfderiv_comp_apply (g := flipSphere) (f := shellMap) t
      (flipSphere.contMDiff.mdifferentiableAt (by simp)) hs w
    have h2 := mfderiv_comp_apply (g := shellMap) (f := flipLast) t (by rw [hfix]; exact hs)
      (flipLast.differentiableAt.mdifferentiableAt) w
    rw [hev.mfderiv_eq] at h1
    rw [← h1]
    refine h2.trans ?_
    rw [mfderiv_eq_fderiv, flipLast.fderiv]
    exact congrArg (fun y => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) shellMap y (flipLast w))
      hfix
  let b := isLocalFrameOn_frame.toBasisAt (mem_univ (shellMap t))
  let b' := isLocalFrameOn_frame.toBasisAt (mem_univ (flipSphere (shellMap t)))
  let c : Fin 3 → ℝ := ![1, 1, -1]
  have himg : (fun i => mfderiv (𝓡 3) (𝓡 3) flipSphere (shellMap t) (b i)) =
      fun i => c i • b' i := by
    funext i
    simp only [b, b', IsLocalFrameOn.toBasisAt_coe]
    have hf := (mfderiv_shellMap ht0).2 i
    have hl : flipLast ((‖t‖ / 2) • EuclideanSpace.single i (1 : ℝ)) =
        c i • ((‖t‖ / 2) • EuclideanSpace.single i (1 : ℝ)) := by
      ext j
      fin_cases i <;> fin_cases j <;> simp [flipLast_apply, c]
    rw [hf]
    refine (key _).trans ((congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) shellMap t)
      hl).trans ?_)
    refine (map_smul _ _ _).trans ?_
    rw [hp]
    exact congrArg (fun v => c i • v) hf.symm
  refine fun x => Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun x _ => flipSphere.contMDiff.contMDiffAt.of_le (by simp)) (fun x _ => hb x)
    (mem_univ (shellMap t)) ?_ (mem_univ x)
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin b b' rfl rfl ?_
  rw [himg]
  have : (b'.det fun i => c i • b' i) = (∏ i, c i) * b'.det b' := b'.det.map_smul_univ c b'
  rw [this, Basis.det_self]
  simp [c, Fin.prod_univ_three]

/-- The ball has a closure of genus zero on `S² × S¹` whose surface is dual to the circle. -/
theorem exists_sphereModelClosure :
    ∃ C : ballSutured.Closure orientation,
      C.dual = HeegaardFloer.SphereCircleModel.circlePow 1 ∧ C.genus = 0 := by
  let oY := exists_sphereOrientation_ball.choose
  have hd : ∀ y, circlePow 1 (toSphereModel y) = ballDual y := fun y => by
    show (((Circle.exp Real.pi * (circleTimesCoord y).1) ^ (1 : ℤ) : Circle) : ℂ) = _
    simp [ballDual, Circle.coe_exp, Complex.exp_pi_mul_I]
  suffices h : ∃ Φ : CircleTimes (OverHalfSpace 2 UnitSphere2) ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯
      SphereCircleModel.Space,
      oY.Preserves orientation Φ ∧ ∀ y, circlePow 1 (Φ y) = ballDual y by
    obtain ⟨Φ, hΦ, hd⟩ := h
    refine ⟨sphereClosure.transport Φ hΦ, funext fun p => ?_, ?_⟩
    · show ballDual (Φ.symm p) = _
      rw [← hd, Φ.apply_symm_apply]
    · exact (SuturedManifold.Closure.genus_transport _ Φ hΦ).trans genus_sphereClosure
  have hb : ∀ x, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) toSphereModel x) := fun x =>
    (toSphereModel.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have hf : ContMDiff (𝓡∂ 3) (𝓡 3) 1 toSphereModel := toSphereModel.contMDiff.of_le (by simp)
  have := preconnectedSpace_sphereCircle
  have : PreconnectedSpace (CircleTimes (OverHalfSpace 2 UnitSphere2)) :=
    (toSphereModel.symm.surjective.denseRange).preconnectedSpace toSphereModel.symm.continuous
  rcases Manifold.Orientation.eq_or_eq_neg oY (orientation.comap toSphereModel hf hb) with h | h
  · exact ⟨toSphereModel, h ▸ Manifold.Orientation.preserves_comap _ _ hf hb, hd⟩
  · refine ⟨toSphereModel.trans flipSphere, ?_, fun y => (hd y)⟩
    have h1 : oY.Preserves (-orientation) toSphereModel := by
      rw [h]
      exact Manifold.Orientation.preserves_neg_neg_iff.2
        (Manifold.Orientation.preserves_comap _ _ hf hb)
    have h3 : (-orientation).Preserves orientation flipSphere := by
      have := Manifold.Orientation.preserves_neg_neg_iff.2 preserves_neg_flipSphere
      rwa [show -(-orientation) = orientation from Manifold.Orientation.neg_neg _] at this
    exact h1.diffeomorph_trans h3

end Sutured.Test
