import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Winding
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Model
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SegmentMeridian
import Canon.Other.Proofs.Lemmas.Topology.ArchWinding

/-!
# The winding round the arches on meridians

Near an arch the winding function is the height above the arch and the first coordinate of the
plane. In the coordinates of the plane a meridian of the arch has positive determinant and runs
up the arch, so the function winds once round it. On the bottom it winds once round an
anticlockwise meridian of the first end and once backwards round one of the second end.

## Main results

* `Canon.DecoratedSurface.IsFingerPlanes.increment_winding_meridian`;
* `Canon.DecoratedSurface.IsFingerPlanes.increment_winding_pointMeridian`.
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Arch

/-- The height above the arch and the first coordinate, on all of the line. -/
private def acrossReal (p : E2 × ℝ) : ℂ :=
  ((p.2 - height (p.1 1) : ℝ) : ℂ) + ((p.1 0 : ℝ) : ℂ) * Complex.I

/-- The differential of `acrossReal` where the second coordinate is `b`. -/
private def acrossLinear (b : ℝ) : E2 × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ E2 ℝ +
      b • (EuclideanSpace.proj (𝕜 := ℝ) 1).comp (ContinuousLinearMap.fst ℝ E2 ℝ)).smulRight
      (1 : ℂ) +
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (ContinuousLinearMap.fst ℝ E2 ℝ)).smulRight Complex.I

private lemma acrossLinear_apply (b : ℝ) (v : E2 × ℝ) :
    acrossLinear b v = ((v.2 + b * v.1 1 : ℝ) : ℂ) + ((v.1 0 : ℝ) : ℂ) * Complex.I := by
  simp [acrossLinear, Complex.real_smul]

private lemma hasFDerivAt_acrossReal (p : E2 × ℝ) :
    HasFDerivAt acrossReal (acrossLinear (p.1 1)) p := by
  have h0 : HasFDerivAt (fun q : E2 × ℝ ↦ q.1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : E2 × ℝ ↦ q.1 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt
  have hh : HasDerivAt height (-p.1 1) (p.1 1) := by
    unfold height
    exact (((hasDerivAt_id' (p.1 1)).pow 2).const_sub 1).div_const 2 |>.congr_deriv (by ring)
  have hre := (hasFDerivAt_snd (p := p)).sub (hh.comp_hasFDerivAt p h1)
  refine ((Complex.ofRealCLM.hasFDerivAt.comp p hre).add
    ((Complex.ofRealCLM.hasFDerivAt.comp p h0).mul_const Complex.I)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [acrossLinear_apply]
  simp
  ring

end Arch

/-- A function on the plane with one zero and positive differential there winds once round it. -/
theorem CircleWinding.increment_eq_of_plane {f : E2 → ℂ} (hc : Continuous f)
    (hz : ∀ x, f x = 0 ↔ x = 0) {L : E2 →L[ℝ] ℂ} (hd : HasFDerivAt f L 0)
    (hL : 0 < (conj (L (EuclideanSpace.single 0 1)) * L (EuclideanSpace.single 1 1)).im)
    (g : C(Circle, {z : ℂ // z ≠ 0}))
    (hg : ∀ w : Circle, (g w : ℂ) = f !₂[(w : ℂ).re, (w : ℂ).im]) :
    CircleWinding.increment g = 2 * π * Complex.I := by
  let flat : E3 →L[ℝ] E2 :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])
  have hflat : ∀ x, flat x = !₂[x 0, x 1] := fun x ↦ by
    ext i; fin_cases i <;> simp [flat]
  have hd3 : HasFDerivAt (fun x ↦ f (flat x)) (L.comp flat) (0 : E3) :=
    HasFDerivAt.comp (0 : E3) (by rw [map_zero]; exact hd) flat.hasFDerivAt
  have key := hasLogShift_horizontalCircle (hc.comp flat.continuous) hd3
    (by show f (flat 0) = 0; rw [map_zero, hz]) (fun x hx ↦ by
      have h := (hz _).1 hx
      rw [hflat] at h
      exact ⟨by simpa using congrArg (fun v : E2 ↦ v 0) h,
        by simpa using congrArg (fun v : E2 ↦ v 1) h⟩) (by
      have e0 : flat (!₂[1, 0, 0] : E3) = EuclideanSpace.single 0 1 := by
        rw [hflat]; ext i; fin_cases i <;> simp
      have e1 : flat (!₂[0, 1, 0] : E3) = EuclideanSpace.single 1 1 := by
        rw [hflat]; ext i; fin_cases i <;> simp
      simpa [e0, e1] using hL)
  simpa using CircleWinding.increment_eq_of_hasLogShift g (k := 1) (by
    convert key using 2 with t
    rw [hg, Function.comp_apply, hflat, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp [horizontalCircle])

namespace DecoratedSurface

open SegmentMeridian (planeLine planeLine_apply)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {n : ℕ}
  {κ : Fin n → E2 → S.surface.carrier}

namespace IsFingerPlanes

variable (hκ : S.IsFingerPlanes κ)
include hκ

/-- The coordinates of a plane, near a point of it. -/
lemma exists_coordinates (i : Fin n) (x : E2) :
    ∃ K : E2 →L[ℝ] E2, HasMFDerivAt (𝓡 2) (𝓡 2) (invFun (κ i)) (κ i x) K ∧
      PreservesOrientation K.toLinearMap (S.surface.orientation.orient (κ i x))
        (euclideanOrientation 2) := by
  have hl := hκ.isLocalDiffeomorph i x
  have he : invFun (κ i) =ᶠ[𝓝 (κ i x)] hl.localInverse := by
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
    conv_lhs => rw [← hl.localInverse_right_inv hy]
    exact leftInverse_invFun (hκ.injective i) _
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (invFun (κ i)) (κ i x) :=
    (hl.localInverse_mdifferentiableAt (by simp)).congr_of_eventuallyEq he
  refine ⟨differential (𝓡 2) (𝓡 2) (invFun (κ i)) (κ i x), hd.hasMFDerivAt,
    (hκ.isOrientationPreserving i x).symm fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (bijective_differential hl (by simp)).2 y
  have hcomp := mfderiv_comp x hd (hl.mdifferentiableAt (by simp))
  rw [show invFun (κ i) ∘ κ i = id from
    funext (leftInverse_invFun (hκ.injective i)), mfderiv_id] at hcomp
  exact congrArg (differential (𝓡 2) (𝓡 2) (κ i) x) (DFunLike.congr_fun hcomp z).symm

/-- The winding function winds once round the meridians of an arch. -/
theorem increment_winding_meridian {K : Set S.Tube}
    (hK : ⋃ i, Arch.planted κ i '' Arch.curve ⊆ K) (i : Fin n) {a : ℝ → S.Tube}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a t = (κ i (archPlace t), archTime t)) {γ : C(Circle, ↥Kᶜ)}
    (h : IsMeridianLoop S.surface.cylinderOrientation K a (Icc 0 1) γ)
    (g : C(Circle, {z : ℂ // z ≠ 0})) (hg : ∀ w, (g w : ℂ) = Arch.winding κ (γ w : S.Tube)) :
    CircleWinding.increment g = 2 * π * Complex.I := by
  obtain ⟨φ, hloc, -, hor, hφK, ⟨s, hs, hsc, hsa⟩, hγ⟩ := h
  set t₀ := s 0
  set x₀ := archPlace t₀
  have hline : ∀ z : ℝ, φ !₂[0, 0, z] = (κ i (archPlace (s z)), archTime (s z)) := fun z ↦
    (hsa z).2.trans (ha _ (hsa z).1)
  have h00 : φ 0 = (κ i x₀, archTime t₀) := by
    rw [show (0 : E3) = !₂[0, 0, 0] by ext k; fin_cases k <;> simp]
    exact hline 0
  obtain ⟨Kx, hKd, hKo⟩ := hκ.exists_coordinates i x₀
  -- the map in the coordinates of the plane
  let F : E3 → E2 × ℝ := fun x ↦ (invFun (κ i) (φ x).1, ((φ x).2 : ℝ))
  set D : E3 →L[ℝ] E2 × E1 := differential (𝓡 3) (collarModel 2) φ 0
  set v : E1 →L[ℝ] ℝ :=
    differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (φ 0).2 with hv
  let A : E3 →L[ℝ] E2 × ℝ := (Kx.prodMap v).comp D
  have hφd : MDifferentiableAt (𝓡 3) (collarModel 2) φ 0 := (hloc 0).mdifferentiableAt (by simp)
  have hFd : HasFDerivAt F A 0 := by
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 2) (fun x ↦ invFun (κ i) (φ x).1) 0
        (Kx.comp ((ContinuousLinearMap.fst ℝ E2 E1).comp D)) :=
      HasMFDerivAt.comp 0
        (show HasMFDerivAt (𝓡 2) (𝓡 2) (invFun (κ i)) ((Prod.fst ∘ φ) 0) Kx by
          rw [Function.comp_apply, h00]; exact hKd)
        ((hasMFDerivAt_fst (φ 0)).comp 0 hφd.hasMFDerivAt)
    have hv' : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (φ 0).2 v :=
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ) (fun x ↦ ((φ x).2 : ℝ)) 0
        (v.comp ((ContinuousLinearMap.snd ℝ E2 E1).comp D)) :=
      HasMFDerivAt.comp 0 hv' ((hasMFDerivAt_snd (φ 0)).comp 0 hφd.hasMFDerivAt)
    have h3 : HasFDerivAt (fun x ↦ invFun (κ i) (φ x).1)
        (Kx.comp ((ContinuousLinearMap.fst ℝ E2 E1).comp D)) 0 :=
      h1.hasFDerivAt
    have h4 : HasFDerivAt (fun x ↦ ((φ x).2 : ℝ))
        (v.comp ((ContinuousLinearMap.snd ℝ E2 E1).comp D)) 0 := h2.hasFDerivAt
    exact (h3.prodMk h4).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hF0 : F 0 = (x₀, (archTime t₀ : ℝ)) := by
    simp only [F, h00, leftInverse_invFun (hκ.injective i) x₀]
  -- orientation
  have hA : PreservesOrientation A.toLinearMap (euclideanOrientation 3)
      (prodOrientation (euclideanOrientation 2) realOrientation) := by
    have h2 : PreservesOrientation D.toLinearMap (euclideanOrientation 3)
        (prodOrientation (S.surface.orientation.orient (φ 0).1)
          ((ManifoldOrientation.Icc 0 1).orient (φ 0).2)) := hor 0
    exact h2.comp ((by rw [h00]; exact hKo : PreservesOrientation
      Kx.toLinearMap (S.surface.orientation.orient (φ 0).1)
        (euclideanOrientation 2)).prodMap (isOrientationPreserving_intervalVal (φ 0).2))
  have hdet : 0 < LinearMap.det (planeLine.toLinearMap ∘ₗ A.toLinearMap) :=
    (preservesOrientation_self_iff_det_pos _ _).1
      (hA.comp (Skein.preservesOrientation_plane_line one_pos planeLine.toLinearMap fun x t ↦ by
        simp [planeLine_apply]))
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at hdet
  set u := A (EuclideanSpace.single 0 1)
  set w := A (EuclideanSpace.single 1 1)
  set e := A (EuclideanSpace.single 2 1)
  simp [LinearMap.toMatrix_apply,
    show ∀ q : E2 × ℝ, planeLine q = !₂[q.1 0, q.1 1, q.2] from
      fun q ↦ planeLine_apply q.1 q.2] at hdet
  -- along the axis
  set b₀ := 2 * t₀ - 1 with hb₀
  have hb : HasDerivAt (fun z : ℝ ↦ F (z • EuclideanSpace.single 2 1)) e 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 2 1 : E3))
    simp only [one_smul, id_eq] at h1
    exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (by rw [zero_smul]; exact hFd) h1
  have hFline : ∀ z : ℝ, F (z • EuclideanSpace.single 2 1) =
      (archPlace (s z), Arch.height (2 * s z - 1)) := fun z ↦ by
    rw [show z • (EuclideanSpace.single 2 1 : E3) = !₂[0, 0, z] by
      ext k; fin_cases k <;> simp]
    simp only [F, hline, leftInverse_invFun (hκ.injective i) _,
      coe_archTime_eq_height (hsa z).1]
  have hb1 : HasDerivAt (fun z ↦ 2 * s z - 1) (e.1 1) 0 := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    simp [hFline, archPlace]
  have hba : e.1 0 = 0 := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb
    refine h1.unique ?_
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ?_)
    simp [hFline, archPlace]
  have hbs : e.2 = -b₀ * e.1 1 := by
    have h1 := (ContinuousLinearMap.snd ℝ E2 ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb
    refine h1.unique ?_
    have hh : HasDerivAt Arch.height (-b₀) b₀ := by
      unfold Arch.height
      exact (((hasDerivAt_id' b₀).pow 2).const_sub 1).div_const 2 |>.congr_deriv (by ring)
    refine ((show HasDerivAt Arch.height (-b₀) (2 * s 0 - 1) from hh).comp (0 : ℝ)
      hb1).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    simp [hFline]
  have hpos : 0 ≤ e.1 1 := by
    rw [← hb1.deriv]
    exact Monotone.deriv_nonneg fun x y hxy ↦ by linarith [hs.monotone hxy]
  simp only [show A (EuclideanSpace.single 2 1) = e from rfl,
    show A (EuclideanSpace.single 1 1) = w from rfl,
    show A (EuclideanSpace.single 0 1) = u from rfl, hba, hbs] at hdet
  have hL : 0 < (conj (Arch.acrossLinear b₀ u) * Arch.acrossLinear b₀ w).im := by
    simp [Arch.acrossLinear_apply]
    nlinarith [hdet, hpos]
  -- the function near the origin
  let f : E2 → ℂ := fun x ↦ Arch.winding κ (φ !₂[x 0, x 1, 0])
  let J : E2 →L[ℝ] E3 := planeLine.comp (ContinuousLinearMap.inl ℝ E2 ℝ)
  have hJ : ∀ x, J x = !₂[x 0, x 1, 0] := fun x ↦ by simp [J, planeLine_apply]
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ (hloc x).contMDiffAt.continuousAt
  have hdis := hκ.pairwise_disjoint
  have hop := hκ.isOpenEmbedding
  have hfz : ∀ x, f x = 0 ↔ x = 0 := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨h0, h1⟩ := (hφK _).1 (hK ((Arch.winding_eq_zero_iff hop hdis).1 hx))
      ext k
      fin_cases k <;> simp at h0 h1 ⊢ <;> assumption
    · subst hx
      refine (Arch.winding_eq_zero_iff hop hdis).2 (mem_iUnion.2 ⟨i, (x₀, archTime t₀),
        ⟨by simp [x₀, archPlace], ?_⟩, ?_⟩)
      · rw [coe_archTime_eq_height (hsa 0).1]
        simp [x₀, archPlace, t₀]
      · show (κ i x₀, archTime t₀) = φ _
        simpa using (hline 0).symm
  have hnear : ∀ᶠ x in 𝓝 (0 : E3), Arch.winding κ (φ x) = Arch.acrossReal (F x) := by
    have hfst : ContinuousAt (fun x ↦ (φ x).1) 0 := (continuous_fst.comp hφc).continuousAt
    have hn : ∀ᶠ x in 𝓝 (0 : E3), ‖(F x).1‖ < 2 :=
      (continuous_norm.continuousAt.comp (continuous_fst.continuousAt.comp hFd.continuousAt)
        ).eventually_lt continuousAt_const (by
        show ‖(F 0).1‖ < 2
        rw [hF0, ← sq_lt_sq₀ (norm_nonneg _) zero_le_two, EuclideanSpace.real_norm_sq_eq]
        obtain ⟨hl, hu⟩ := (hsa 0).1
        simp [x₀, archPlace, t₀]
        nlinarith)
    filter_upwards [hn, hfst.preimage_mem_nhds ((hop i).isOpen_range.mem_nhds
      ⟨x₀, (congrArg Prod.fst h00).symm⟩)] with x hx ⟨y, hy⟩
    have hFx : (F x).1 = y := by
      show invFun (κ i) (φ x).1 = y
      rw [show (φ x).1 = κ i y from hy.symm]
      exact leftInverse_invFun (hκ.injective i) y
    rw [hFx] at hx
    have e : φ x = Arch.planted κ i (y, (φ x).2) := Prod.ext hy.symm rfl
    conv_lhs => rw [e]
    rw [Arch.winding_planted hop hdis, Arch.winder_eq_across (p := (y, (φ x).2)) hx.le, ← hFx]
    rfl
  have hfd : HasFDerivAt f (((Arch.acrossLinear b₀).comp A).comp J) 0 := by
    have h1 : HasFDerivAt (fun x ↦ Arch.winding κ (φ x)) ((Arch.acrossLinear b₀).comp A) 0 := by
      refine (HasFDerivAt.comp (g := Arch.acrossReal) (0 : E3) ?_ hFd).congr_of_eventuallyEq hnear
      rw [hF0]
      simpa [x₀, archPlace, hb₀] using Arch.hasFDerivAt_acrossReal (x₀, (archTime t₀ : ℝ))
    exact (HasFDerivAt.comp (0 : E2) (by rw [map_zero]; exact h1) J.hasFDerivAt
      ).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [f, hJ])
  refine CircleWinding.increment_eq_of_plane ?_ hfz hfd ?_ g fun c ↦ ?_
  · exact (Arch.continuous_winding hop hdis).comp (hφc.comp (by simpa [hJ] using J.continuous :))
  · have e0 : J (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
      rw [hJ]; ext k; fin_cases k <;> simp
    have e1 : J (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
      rw [hJ]; ext k; fin_cases k <;> simp
    simpa [e0, e1] using hL
  · rw [hg, hγ]
    simp [f]

/-- On the bottom the winding function winds once round an anticlockwise meridian of the first end
of an arch and once backwards round one of the second end. -/
theorem increment_winding_pointMeridian {Q : Set S.surface.carrier}
    (hQ : ∀ (i : Fin n) (b : Fin 2), κ i (archPlace ((b : ℕ) : ℝ)) ∈ Q) (i : Fin n) (b : Fin 2)
    {γ : C(Circle, ↥Qᶜ)}
    (h : IsPointMeridian S.surface Q (κ i (archPlace ((b : ℕ) : ℝ))) γ)
    (g : C(Circle, {z : ℂ // z ≠ 0}))
    (hg : ∀ w, (g w : ℂ) = Arch.winding κ ((γ w : S.surface.carrier), 0)) :
    CircleWinding.increment g =
      ((if b = 1 then -1 else 1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
  obtain ⟨φ, hloc, -, hor, hφQ, h00, hγ⟩ := h
  set x₀ := archPlace ((b : ℕ) : ℝ) with hx₀
  obtain ⟨Kx, hKd, hKo⟩ := hκ.exists_coordinates i x₀
  let F : E2 → E2 × ℝ := fun x ↦ (invFun (κ i) (φ x), 0)
  set D : E2 →L[ℝ] E2 := differential (𝓡 2) (𝓡 2) φ 0
  let B : E2 →L[ℝ] E2 := Kx.comp D
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ (hloc x).contMDiffAt.continuousAt
  have hFd : HasFDerivAt F (B.prod 0) 0 := by
    have h1 : HasMFDerivAt (𝓡 2) (𝓡 2) (fun x ↦ invFun (κ i) (φ x)) 0 B :=
      HasMFDerivAt.comp 0 (by rw [h00]; exact hKd)
        ((hloc 0).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (h1.hasFDerivAt : HasFDerivAt (fun x ↦ invFun (κ i) (φ x)) B 0).prodMk
      (hasFDerivAt_const (0 : ℝ) 0)
  have hdet : 0 < LinearMap.det B.toLinearMap := by
    refine (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 2)).1 ?_
    exact (hor 0).comp (by rw [h00]; exact hKo)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two] at hdet
  simp [LinearMap.toMatrix_apply] at hdet
  have hop := hκ.isOpenEmbedding
  have hdis := hκ.pairwise_disjoint
  have hF0 : F 0 = (x₀, 0) := by simp only [F, h00, leftInverse_invFun (hκ.injective i) x₀]
  let f : E2 → ℂ := fun x ↦ Arch.winding κ (φ x, 0)
  have hfz : ∀ x, f x = 0 ↔ x = 0 := fun x ↦ by
    refine ⟨fun hx ↦ (hφQ x).1 ?_, fun hx ↦ ?_⟩
    · obtain ⟨j, ⟨y, s⟩, ⟨h0, hs⟩, e⟩ := mem_iUnion.1 ((Arch.winding_eq_zero_iff hop hdis).1 hx)
      have he1 : κ j y = φ x := congrArg Prod.fst e
      have he2 : s = 0 := congrArg Prod.snd e
      subst he2
      have hy : (y 1 - 1) * (y 1 + 1) = 0 := by
        have : (0 : ℝ) = (1 - y 1 ^ 2) / 2 := hs
        linarith
      have hy0 : y 0 = 0 := h0
      rw [← he1]
      rcases mul_eq_zero.1 hy with hy1 | hy1
      · convert hQ j 1 using 2
        ext k; fin_cases k <;> simp [archPlace, hy0]; linarith
      · convert hQ j 0 using 2
        ext k; fin_cases k <;> simp [archPlace, hy0]; linarith
    · subst hx
      refine (Arch.winding_eq_zero_iff hop hdis).2 (mem_iUnion.2 ⟨i, (x₀, 0),
        ⟨by simp [hx₀, archPlace], ?_⟩, Prod.ext h00.symm rfl⟩)
      fin_cases b <;> norm_num [hx₀, archPlace, Arch.height]
  have hnear : ∀ᶠ x in 𝓝 (0 : E2), f x = Arch.acrossReal (F x) := by
    have hn : ∀ᶠ x in 𝓝 (0 : E2), ‖(F x).1‖ < 2 :=
      (continuous_norm.continuousAt.comp (continuous_fst.continuousAt.comp hFd.continuousAt)
        ).eventually_lt continuousAt_const (by
        show ‖(F 0).1‖ < 2
        rw [hF0, ← sq_lt_sq₀ (norm_nonneg _) zero_le_two, EuclideanSpace.real_norm_sq_eq]
        fin_cases b <;> norm_num [hx₀, archPlace])
    filter_upwards [hn, hφc.continuousAt.preimage_mem_nhds ((hop i).isOpen_range.mem_nhds
      ⟨x₀, h00.symm⟩)] with x hx ⟨y, hy⟩
    have hFx : (F x).1 = y := by
      show invFun (κ i) (φ x) = y
      rw [← hy]
      exact leftInverse_invFun (hκ.injective i) y
    rw [hFx] at hx
    show Arch.winding κ (φ x, 0) = _
    rw [← hy, show ((κ i y, 0) : S.Tube) = Arch.planted κ i (y, 0) from rfl,
      Arch.winding_planted hop hdis, Arch.winder_eq_across (p := (y, 0)) hx.le, ← hFx]
    rfl
  have hfd : HasFDerivAt f ((Arch.acrossLinear (2 * ((b : ℕ) : ℝ) - 1)).comp (B.prod 0)) 0 := by
    refine (HasFDerivAt.comp (g := Arch.acrossReal) (0 : E2) ?_ hFd).congr_of_eventuallyEq hnear
    rw [hF0]
    simpa [hx₀, archPlace] using Arch.hasFDerivAt_acrossReal (x₀, 0)
  have hfc : Continuous f :=
    (Arch.continuous_winding hop hdis).comp (hφc.prodMk continuous_const)
  have hval : ∀ w : Circle, (g w : ℂ) = f !₂[(w : ℂ).re, (w : ℂ).im] := fun w ↦ by
    rw [hg, hγ]
  fin_cases b
  · rw [CircleWinding.increment_eq_of_plane hfc hfz hfd ?_ g hval]
    · simp
    · simp [Arch.acrossLinear_apply] at hdet ⊢
      linarith
  · -- the second end: conjugate
    let g' : C(Circle, {z : ℂ // z ≠ 0}) :=
      ⟨fun w ↦ ⟨conj (g w : ℂ), (map_ne_zero _).2 (g w).2⟩, by fun_prop⟩
    have h1 := CircleWinding.increment_eq_of_plane (f := fun x ↦ conj (f x))
      (Complex.continuous_conj.comp hfc) (fun x ↦ by simp [hfz])
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (0 : E2) hfd) (by
        simp [Arch.acrossLinear_apply] at hdet ⊢
        linarith) g' fun w ↦ by simp [g', hval]
    obtain ⟨k, hk⟩ := exists_hasLogShift
      (f := fun t ↦ (g (Circle.exp (2 * π * t)) : ℂ)) (by fun_prop)
      (fun t ↦ by simp [mul_add, Circle.exp_add]) fun t ↦ (g _).2
    have h2 := CircleWinding.increment_eq_of_hasLogShift g' (k := -k) hk.conjugate
    rw [h1] at h2
    have h2π : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hk1 : ((-k : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ h2π (h2.symm.trans (one_mul _).symm)
    obtain rfl : k = -1 := by
      have : -k = 1 := by exact_mod_cast hk1
      omega
    rw [CircleWinding.increment_eq_of_hasLogShift g hk]
    simp

end IsFingerPlanes

end DecoratedSurface

end Canon

end
