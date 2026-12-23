import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.ShearOrientation
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Meridians of vertical segments

In the cylinder over an oriented surface a meridian of a vertical segment through a point goes
under the projection to a loop homologous, off the points, to the anticlockwise meridian of the
point if the segment runs upwards, and to its reverse if it runs downwards.

## Main results

* `Canon.IsMeridianLoop.exists_isPointMeridian`.
-/

noncomputable section

open Set Function Metric Module Filter
open scoped Manifold ContDiff Topology unitInterval

namespace Canon

/-- The height of a vertical segment at a time, running downwards for `true` and upwards for
`false`. -/
def segmentHeight (down : Bool) (t : ℝ) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one (if down then 1 - t else t)

lemma coe_segmentHeight (down : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (segmentHeight down t : ℝ) = if down then 1 - t else t := by
  cases down
  · simp [segmentHeight, projIcc_of_mem _ ht]
  · rw [segmentHeight, projIcc_of_mem _ (by simp; constructor <;> linarith [ht.1, ht.2])]

namespace SegmentMeridian

/-- The reflection of the plane in the first axis. -/
def mirror : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ !₂[x 0, -x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      invFun := fun x ↦ !₂[x 0, -x 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }

lemma mirror_apply_o (x : EuclideanSpace ℝ (Fin 2)) : mirror x = !₂[x 0, -x 1] := rfl

lemma preservesOrientation_mirror :
    PreservesOrientation (mirror : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap
      (euclideanOrientation 2) (-euclideanOrientation 2) := by
  refine (preservesOrientation_or_neg mirror.bijective _ _).resolve_left fun h ↦ ?_
  rw [preservesOrientation_self_iff_det_pos,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two] at h
  simp [LinearMap.toMatrix_apply, mirror_apply_o] at h
  linarith

/-- Space as the plane times the line, the line last. -/
def planeLine : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ !₂[p.1 0, p.1 1, p.2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp }

lemma planeLine_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planeLine (x, t) = !₂[x 0, x 1, t] := rfl

/-- A map of the plane into a surface with bijective differential at the origin preserves or
reverses orientation there, by the sign of the height along a segment through the image of the
origin: for a product map with that first factor that preserves orientations, the first factor
preserves them exactly if the speed along the line is positive. -/
lemma preservesOrientation_fst {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {o' : Orientation ℝ E (Fin (finrank ℝ E))}
    (A : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E × ℝ)
    (hA : PreservesOrientation A (prodOrientation o realOrientation)
      (prodOrientation o' realOrientation)) {c : ℝ} (hc : A (0, 1) = (0, c)) :
    Bijective (LinearMap.fst ℝ E ℝ ∘ₗ A ∘ₗ LinearMap.inl ℝ _ ℝ) ∧
      (0 < c → PreservesOrientation (LinearMap.fst ℝ E ℝ ∘ₗ A ∘ₗ LinearMap.inl ℝ _ ℝ) o o') ∧
      (c < 0 → PreservesOrientation (LinearMap.fst ℝ E ℝ ∘ₗ A ∘ₗ LinearMap.inl ℝ _ ℝ) o (-o')) ∧
      c ≠ 0 := by
  set B := LinearMap.fst ℝ E ℝ ∘ₗ A ∘ₗ LinearMap.inl ℝ _ ℝ
  set a := LinearMap.snd ℝ E ℝ ∘ₗ A ∘ₗ LinearMap.inl ℝ _ ℝ
  have hsplit : A = (B ∘ₗ LinearMap.fst ℝ _ ℝ).prod
      (a ∘ₗ LinearMap.fst ℝ _ ℝ + c • LinearMap.snd ℝ _ ℝ) := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = (v.1, (0 : ℝ)) + v.2 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, hc]
    refine Prod.ext ?_ ?_
    · simp [B]
    · simp [a]; ring
  have hbij := hA.bijective
  have hc0 : c ≠ 0 := fun h ↦ by
    have := hbij.1 (a₁ := (0, 1)) (a₂ := 0) (by rw [hc, h, map_zero]; rfl)
    exact one_ne_zero (congrArg Prod.snd this)
  have hB : Bijective B := by
    have hinj : Injective B := (injective_iff_map_eq_zero B).2 fun x hx ↦ by
      have : A (x, -(a x) / c) = 0 := by
        rw [hsplit]
        refine Prod.ext (by simpa using hx) ?_
        simp; field_simp; ring
      exact congrArg Prod.fst (hbij.1 (this.trans (map_zero A).symm))
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ E := by
      have := LinearEquiv.finrank_eq (LinearEquiv.ofBijective A hbij)
      simp only [finrank_prod, finrank_self] at this
      omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
  refine ⟨hB, fun hpos ↦ ?_, fun hneg ↦ ?_, hc0⟩
  · exact preservesOrientation_of_triangular hB a hpos (hsplit ▸ hA)
  · have hflip : PreservesOrientation ((-1 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) realOrientation
        (-realOrientation) := by
      refine (preservesOrientation_or_neg ⟨fun x y h ↦ by simpa using h,
        fun y ↦ ⟨-y, by simp⟩⟩ _ _).resolve_left fun h ↦ ?_
      rw [preservesOrientation_self_iff_det_pos] at h
      norm_num at h
    have h := hA.comp ((preservesOrientation_id o').prodMap hflip)
    rw [prodOrientation_neg_right, ← prodOrientation_neg_left] at h
    refine preservesOrientation_of_triangular hB (-a) (c := -c) (by linarith) ?_
    convert h using 1
    rw [hsplit]
    refine LinearMap.ext fun v ↦ Prod.ext (by simp) (by simp; ring)

/-- A disc squeezed into the ball of radius `δ`. -/
def squeeze (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  δ • OpenPartialHomeomorph.univUnitBall x

variable {δ : ℝ}

lemma squeeze_apply (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    squeeze δ x = (δ * (√(1 + ‖x‖ ^ 2))⁻¹) • x := by
  rw [squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]

lemma squeeze_mem_ball (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) : squeeze δ x ∈ ball 0 δ := by
  have h : ‖OpenPartialHomeomorph.univUnitBall x‖ < 1 :=
    mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x))
  rw [mem_ball_zero_iff, squeeze, norm_smul, Real.norm_of_nonneg hδ.le]
  exact (mul_lt_mul_of_pos_left h hδ).trans_eq (mul_one δ)

lemma injective_squeeze (hδ : δ ≠ 0) : Injective (squeeze δ) := fun _ _ h ↦
  OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
    (smul_right_injective _ hδ h)

lemma squeeze_eq_zero_iff (hδ : δ ≠ 0) {x : EuclideanSpace ℝ (Fin 2)} :
    squeeze δ x = 0 ↔ x = 0 := by
  conv_rhs => rw [← (injective_squeeze hδ).eq_iff, show squeeze δ 0 = 0 by simp [squeeze_apply]]

lemma isLocalDiffeomorph_squeeze (hδ : δ ≠ 0) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (squeeze δ) := fun w ↦ by
  have hball : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
      (OpenPartialHomeomorph.univUnitBall : EuclideanSpace ℝ (Fin 2) → _) w :=
    ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
       open_source := isOpen_univ
       open_target := isOpen_ball
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn },
      mem_univ _, fun _ _ ↦ rfl⟩
  exact hball.comp _ _
    ((LinearEquiv.smulOfUnit (Units.mk0 δ hδ) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] _)
      |>.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)

lemma isOrientationPreserving_squeeze (hδ : 0 < δ) :
    IsOrientationPreserving (standardOrientation 2) (standardOrientation 2) (squeeze δ) := by
  have hl := isLocalDiffeomorph_squeeze hδ.ne'
  have hg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ δ * (√(1 + ‖x‖ ^ 2))⁻¹)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have h1 := ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).norm_sq.const_add 1).sqrt (by simp)
    have h2 := ((hasDerivAt_inv (x := √(1 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2))
      (by simp)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) h1).const_mul δ
    refine h2.congr_fderiv ?_
    ext v; simp
  have hd : HasFDerivAt (squeeze δ)
      (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    rw [show squeeze δ = fun x ↦ (δ * (√(1 + ‖x‖ ^ 2))⁻¹) • x from funext (squeeze_apply δ)]
    refine (hg.smul (hasFDerivAt_id 0)).congr_fderiv ?_
    ext v; simp
  have h0 :
      PreservesOrientationAt (standardOrientation 2) (standardOrientation 2) (squeeze δ) 0 := by
    show PreservesOrientation _ (euclideanOrientation 2) (euclideanOrientation 2)
    rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv, hd.fderiv]
    show 0 < LinearMap.det (δ • LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  exact fun v ↦ h0.of_isPreconnected isPreconnected_univ
    (fun y _ ↦ (hl y).contMDiffAt.of_le (by simp))
    (fun y _ ↦ bijective_differential (hl y) (by simp)) (mem_univ 0) (mem_univ v)

/-- The unit vector of a point of the circle. -/
def circleVector (w : Circle) : EuclideanSpace ℝ (Fin 2) := !₂[(w : ℂ).re, (w : ℂ).im]

lemma continuous_circleVector : Continuous circleVector := by unfold circleVector; fun_prop

lemma norm_circleVector (w : Circle) : ‖circleVector w‖ = 1 := by
  have h := Circle.normSq_coe w
  rw [Complex.normSq_apply] at h
  simp [circleVector, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  nlinarith

lemma circleVector_ne_zero (w : Circle) : circleVector w ≠ 0 := fun h ↦ by
  simpa [h] using norm_circleVector w

lemma mirror_circleVector (w : Circle) : mirror (circleVector w) = circleVector w⁻¹ := by
  rw [mirror_apply_o, circleVector, circleVector, Circle.coe_inv_eq_conj]
  simp

end SegmentMeridian

open SegmentMeridian

/-- A meridian of a vertical segment through `p` projects to a loop off the points with the class
of the anticlockwise meridian of `p` if the segment runs upwards, and the opposite class if it
runs downwards. -/
theorem IsMeridianLoop.exists_isPointMeridian {X : ClosedOrientedManifold 2} {P : Set X.carrier}
    {p : X.carrier} {down : Bool} {K : Set (X.carrier × Icc (0 : ℝ) 1)}
    (hK : ∀ x, x ∈ K ↔ x.1 ∈ P) {a : ℝ → X.carrier × Icc (0 : ℝ) 1}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a t = (p, segmentHeight down t)) {γ : C(Circle, ↥Kᶜ)}
    (h : IsMeridianLoop X.cylinderOrientation K a (Icc 0 1) γ)
    (q : C(↥Kᶜ, ↥Pᶜ)) (hq : ∀ x, (q x : X.carrier) = x.1.1) :
    ∃ γ' : C(Circle, ↥Pᶜ), IsPointMeridian X P p γ' ∧
      loopHomologyClass (q.comp γ) = (if down then (-1 : ℤ) else 1) • loopHomologyClass γ' := by
  obtain ⟨φ, hloc, hinj, hor, hφK, ⟨s, hs, -, hsa⟩, hγ⟩ := h
  have hφ : ContMDiff (𝓡 3) (collarModel 2) ∞ φ := fun x ↦ (hloc x).contMDiffAt
  set g : EuclideanSpace ℝ (Fin 2) → X.carrier := fun w ↦ (φ (planeLine (w, 0))).1 with hgdef
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    planeLine.comp (ContinuousLinearMap.inl ℝ _ ℝ)
  have hgs : ContMDiff (𝓡 2) (𝓡 2) ∞ g :=
    contMDiff_fst.comp (hφ.comp J.contMDiff)
  have hg0iff : ∀ w, g w ∈ P ↔ w = 0 := fun w ↦ by
    rw [← hK, hφK, planeLine_apply]
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    ext i
    fin_cases i
    exacts [h0, h1]
  have hline : ∀ z : ℝ, φ (planeLine (0, z)) = (p, segmentHeight down (s z)) := fun z ↦ by
    rw [← ha _ (hsa z).1, ← (hsa z).2, planeLine_apply]
    simp
  have hp : g 0 = p := congrArg Prod.fst (hline 0)
  have hz0 : planeLine ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) = 0 := map_zero planeLine
  -- the differential at the origin, read in the plane times the line
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    differential (𝓡 3) (collarModel 2) φ 0 with hD
  set v : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (φ 0).2 with hv
  let A : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    ((LinearMap.id.prodMap v.toLinearMap) ∘ₗ D.toLinearMap) ∘ₗ planeLine.toLinearMap
  have hA : PreservesOrientation A (prodOrientation (euclideanOrientation 2) realOrientation)
      (prodOrientation (X.orientation.orient (φ 0).1) realOrientation) := by
    have h1 := Skein.preservesOrientation_plane_line one_pos planeLine.toLinearMap fun x t ↦ by
      simp [planeLine_apply]
    have h2 : PreservesOrientation D.toLinearMap (euclideanOrientation 3)
        (prodOrientation (X.orientation.orient (φ 0).1)
          ((ManifoldOrientation.Icc 0 1).orient (φ 0).2)) := hor 0
    have h3 := (preservesOrientation_id (X.orientation.orient (φ 0).1)).prodMap
      (isOrientationPreserving_intervalVal (φ 0).2)
    exact (h1.comp h2).comp h3
  have hDφ : HasMFDerivAt (𝓡 3) (collarModel 2) φ 0 D :=
    ((hφ 0).mdifferentiableAt (by simp)).hasMFDerivAt
  -- along the line only the height moves, monotonically
  have hlineD : HasFDerivAt (fun z : ℝ ↦ planeLine (0, z))
      (planeLine.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) 0 :=
    (planeLine.comp (ContinuousLinearMap.inr ℝ _ ℝ)).hasFDerivAt
  have hpath : HasMFDerivAt 𝓘(ℝ) (collarModel 2) (φ ∘ fun z : ℝ ↦ planeLine (0, z)) 0
      (D.comp (planeLine.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) :=
    HasMFDerivAt.comp 0 (by rw [hz0]; exact hDφ) hlineD.hasMFDerivAt
  have hfst : (D (planeLine (0, 1))).1 = 0 := by
    have h1 := (hasMFDerivAt_fst ((φ ∘ fun z : ℝ ↦ planeLine (0, z)) 0)).comp 0 hpath
    have h2 : (Prod.fst ∘ φ ∘ fun z : ℝ ↦ planeLine (0, z)) = fun _ ↦ p :=
      funext fun z ↦ congrArg Prod.fst (hline z)
    rw [h2] at h1
    exact DFunLike.congr_fun (h1.mfderiv.symm.trans mfderiv_const) (1 : ℝ)
  set c := v (D (planeLine (0, 1))).2 with hc
  have hval : HasDerivAt (fun z : ℝ ↦ ((φ (planeLine (0, z))).2 : ℝ)) c 0 := by
    have hv' : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (φ 0).2 v :=
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero).hasMFDerivAt
    have h1 := (hasMFDerivAt_snd ((φ ∘ fun z : ℝ ↦ planeLine (0, z)) 0)).comp 0 hpath
    rw [← hz0] at hv'
    have h2 := HasMFDerivAt.comp 0 hv' h1
    have h3 : HasFDerivAt (fun z : ℝ ↦ ((φ (planeLine (0, z))).2 : ℝ))
        (v.comp ((ContinuousLinearMap.snd ℝ _ _).comp (D.comp (planeLine.comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))))) 0 := h2.hasFDerivAt
    exact h3.hasDerivAt
  have hA1 : A (0, 1) = (0, c) := Prod.ext hfst rfl
  obtain ⟨hB, hpos, hneg, hc0⟩ := preservesOrientation_fst A hA hA1
  have hsign : if down then c < 0 else 0 < c := by
    have hval' : ∀ z, ((φ (planeLine (0, z))).2 : ℝ) = if down then 1 - s z else s z := fun z ↦ by
      rw [hline, coe_segmentHeight down (hsa z).1]
    cases down
    · refine lt_of_le_of_ne ?_ hc0.symm
      rw [← hval.deriv]
      exact Monotone.deriv_nonneg fun x y hxy ↦ by simpa [hval'] using hs.monotone hxy
    · refine lt_of_le_of_ne ?_ hc0
      rw [← hval.deriv]
      exact Antitone.deriv_nonpos fun x y hxy ↦ by
        simp only [hval', if_true]
        linarith [hs.monotone hxy]
  have hgd : differential (𝓡 2) (𝓡 2) g 0 =
      (ContinuousLinearMap.fst ℝ _ _).comp (D.comp J) := by
    have h0 : J (0 : EuclideanSpace ℝ (Fin 2)) = 0 := map_zero J
    have h2 : HasMFDerivAt (𝓡 2) (collarModel 2) (φ ∘ J) 0 (D.comp J) :=
      HasMFDerivAt.comp 0 (by rw [h0]; exact hDφ) J.hasFDerivAt.hasMFDerivAt
    exact ((hasMFDerivAt_fst ((φ ∘ J) 0)).comp 0 h2).mfderiv
  have hgd' : (differential (𝓡 2) (𝓡 2) g 0).toLinearMap =
      LinearMap.fst ℝ _ ℝ ∘ₗ A ∘ₗ LinearMap.inl ℝ _ ℝ := by
    rw [hgd]; rfl
  have hφ0 : (φ 0).1 = g 0 := by simp [hgdef, hz0]
  -- turn the plane so that the orientation is right
  let R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    if down then mirror else ContinuousLinearEquiv.refl ℝ _
  set g' := g ∘ R with hg'
  have hg's : ContMDiff (𝓡 2) (𝓡 2) ∞ g' :=
    hgs.comp (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).contMDiff
  have hg'0 : PreservesOrientationAt (standardOrientation 2) X.orientation g' 0 := by
    have hR0 : R 0 = 0 := map_zero R
    have hgm : MDifferentiableAt (𝓡 2) (𝓡 2) g (R 0) := (hgs _).mdifferentiableAt (by simp)
    have hRm : MDifferentiableAt (𝓡 2) (𝓡 2) R 0 := R.differentiableAt.mdifferentiableAt
    have hRd : (differential (𝓡 2) (𝓡 2) R 0).toLinearMap =
        (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap := by
      rw [differential, mfderiv_eq_fderiv, R.fderiv]
    cases down
    · refine PreservesOrientationAt.comp (o' := standardOrientation 2) ?_ ?_ hgm hRm
      · show PreservesOrientation _ (euclideanOrientation 2) _
        rw [hR0, hgd', ← hφ0]
        exact hpos (by simpa using hsign)
      · show PreservesOrientation _ (euclideanOrientation 2) (euclideanOrientation 2)
        rw [hRd]
        exact preservesOrientation_id _
    · refine PreservesOrientationAt.comp (o' := -standardOrientation 2) ?_ ?_ hgm hRm
      · refine preservesOrientationAt_neg_left_iff.2 ?_
        show PreservesOrientation _ (euclideanOrientation 2) _
        rw [hR0, hgd', ManifoldOrientation.neg_orient, ← hφ0]
        exact hneg (by simpa using hsign)
      · show PreservesOrientation _ (euclideanOrientation 2) (-euclideanOrientation 2)
        rw [hRd]
        exact preservesOrientation_mirror
  obtain ⟨Φ, hΦ0, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint univ_mem hg's.contMDiffOn hg'0.bijective
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φ.open_source.mem_nhds hΦ0)
    (hg'0.eventually ((hg's 0).of_le (by simp))))
  set ψ := g' ∘ squeeze δ with hψ
  have hmem := fun x ↦ hball (squeeze_mem_ball hδ x)
  have hψloc : ∀ x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ψ x := fun x ↦
    (isLocalDiffeomorph_squeeze hδ.ne' x).comp (K := 𝓡 2) (P := X.carrier)
      ⟨Φ, (hmem x).1, hΦ⟩
  have hψinj : Injective ψ := fun x y e ↦ injective_squeeze hδ.ne'
    (Φ.injOn (hmem x).1 (hmem y).1
      ((hΦ (hmem x).1).symm.trans (e.trans (hΦ (hmem y).1))))
  have hψor : IsOrientationPreserving (standardOrientation 2) X.orientation ψ := fun x ↦
    PreservesOrientationAt.comp (hmem x).2 (isOrientationPreserving_squeeze hδ x)
      ((hg's _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_squeeze hδ.ne' x).mdifferentiableAt (by simp))
  have hψP : ∀ x, ψ x ∈ P ↔ x = 0 := fun x ↦ by
    simp [hψ, hg', hg0iff, squeeze_eq_zero_iff hδ.ne']
  have hψ0 : ψ 0 = p := by
    simp [hψ, hg', (squeeze_eq_zero_iff hδ.ne').2 rfl, hp]
  let γ' : C(Circle, ↥Pᶜ) :=
    ⟨fun w ↦ ⟨ψ (circleVector w), fun hw ↦ circleVector_ne_zero w ((hψP _).1 hw)⟩,
      (((hg's.continuous.comp (isLocalDiffeomorph_squeeze hδ.ne').contMDiff.continuous).comp
        continuous_circleVector)).subtype_mk _⟩
  refine ⟨γ', ⟨ψ, hψloc, hψinj, hψor, hψP, hψ0, fun w ↦ rfl⟩, ?_⟩
  -- the projected meridian is a scaled copy
  let turn : C(Circle, Circle) := ⟨fun w ↦ if down then w⁻¹ else w,
    by cases down <;> simp <;> fun_prop⟩
  have hR : ∀ w, R (circleVector w) = circleVector (turn w) := fun w ↦ by
    cases down
    · rfl
    · exact mirror_circleVector w
  set r : ℝ := δ * (√(1 + 1 ^ 2))⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hne : ∀ (t : I) (w : Circle), ((1 - (t : ℝ)) + t * r) • circleVector w ≠ 0 := fun t w ↦ by
    refine smul_ne_zero (ne_of_gt ?_) (circleVector_ne_zero w)
    rcases t.2.1.eq_or_lt with e | e
    · simp [← e]
    · nlinarith [t.2.2, mul_pos e hr0]
  have H : ((q.comp γ).comp turn).Homotopic γ' := ⟨{
    toFun := fun z ↦ ⟨g (((1 - (z.1 : ℝ)) + z.1 * r) • circleVector (turn z.2)), fun hz ↦
      hne z.1 (turn z.2) ((hg0iff _).1 hz)⟩
    continuous_toFun := (hgs.continuous.comp (by
      have := continuous_circleVector
      fun_prop)).subtype_mk _
    map_zero_left := fun w ↦ Subtype.ext (by
      show g (_ • _) = (q (γ (turn w)) : X.carrier)
      rw [hq, hγ]
      simp [hgdef, planeLine_apply, circleVector])
    map_one_left := fun w ↦ Subtype.ext (by
      show g (_ • _) = g (R (squeeze δ (circleVector w)))
      rw [squeeze_apply, norm_circleVector, map_smul, hR]
      simp [hr]) }⟩
  have hcl : loopHomologyClass ((q.comp γ).comp turn) = loopHomologyClass γ' := by
    rw [loopHomologyClass_eq_map, loopHomologyClass_eq_map γ',
      Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic H]
  cases down
  · have : turn = ContinuousMap.id Circle := ContinuousMap.ext fun w ↦ by simp [turn]
    rw [this, ContinuousMap.comp_id] at hcl
    simp [hcl]
  · have : turn = ⟨fun w ↦ w⁻¹, continuous_inv⟩ := ContinuousMap.ext fun w ↦ by simp [turn]
    rw [this, loopHomologyClass_inv] at hcl
    simp [← hcl]

end Canon

end
