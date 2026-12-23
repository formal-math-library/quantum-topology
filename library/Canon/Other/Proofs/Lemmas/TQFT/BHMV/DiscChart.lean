import Canon.Other.Proofs.Lemmas.Manifold.Disc.Thickening
import Canon.Other.Proofs.Lemmas.Skein.Heights
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks

/-!
# The boundary curve of a meridian disc is a planar curve in a chart

A closed curve of the boundary surface that bounds a meridian disc becomes, pushed into the
handlebody along the collar and framed vertically, a curve in the horizontal plane of a positive
chart of space, framed by vectors of that plane.
-/

noncomputable section

open Set Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.DiscChart

/-- The plane squeezed onto the open unit disc, as a map into the disc. -/
def squeeze (x : EuclideanSpace ℝ (Fin 2)) : openUnitDisc :=
  ⟨OpenPartialHomeomorph.univUnitBall x, by
    have h := (OpenPartialHomeomorph.univUnitBall (E := EuclideanSpace ℝ (Fin 2))).map_source
      (x := x) (by simp [OpenPartialHomeomorph.univUnitBall_source])
    rw [OpenPartialHomeomorph.univUnitBall_target] at h
    exact h⟩

/-- The squeeze of the plane onto the disc is smooth. -/
theorem contMDiff_squeeze : ContMDiff (𝓡 2) (𝓡 2) ∞ squeeze := fun x =>
  (ContMDiffWithinAt.subtypeVal_comp_iff openUnitDisc squeeze Set.univ x).1
    (OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff x)

/-- The squeeze of the plane onto the disc is a homeomorphism onto the disc. -/
theorem isEmbedding_squeeze : IsEmbedding squeeze ∧ Function.Surjective squeeze := by
  refine ⟨IsEmbedding.of_comp contMDiff_squeeze.continuous continuous_subtype_val
    (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding
      (OpenPartialHomeomorph.univUnitBall_source)).isEmbedding, fun y => ?_⟩
  refine ⟨OpenPartialHomeomorph.univUnitBall.symm y, Subtype.ext ?_⟩
  exact OpenPartialHomeomorph.univUnitBall.right_inv
    (by rw [OpenPartialHomeomorph.univUnitBall_target]; exact y.2)

/-- The squeeze of a normed space onto its unit ball has injective derivative. -/
theorem injective_fderiv_univUnitBall {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : V) :
    Function.Injective (fderiv ℝ (fun w : V => OpenPartialHomeomorph.univUnitBall w) w) := by
  have hmem : OpenPartialHomeomorph.univUnitBall w ∈ ball (0 : V) 1 := by
    have h := (OpenPartialHomeomorph.univUnitBall (E := V)).map_source (x := w)
      (by simp [OpenPartialHomeomorph.univUnitBall_source])
    rwa [OpenPartialHomeomorph.univUnitBall_target] at h
  have h1 : DifferentiableAt ℝ (fun w : V => OpenPartialHomeomorph.univUnitBall w) w :=
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable (by simp) w
  have h2 : DifferentiableAt ℝ (OpenPartialHomeomorph.univUnitBall (E := V)).symm
      (OpenPartialHomeomorph.univUnitBall w) :=
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
  have h3 := fderiv_comp w h2 h1
  rw [show (OpenPartialHomeomorph.univUnitBall (E := V)).symm ∘
      (fun w : V => OpenPartialHomeomorph.univUnitBall w) = id from funext fun a =>
        OpenPartialHomeomorph.univUnitBall.left_inv
          (by simp [OpenPartialHomeomorph.univUnitBall_source]), fderiv_id] at h3
  intro a b hab
  have ha := congrArg (fun L : V →L[ℝ] V => L a) h3
  have hb := congrArg (fun L : V →L[ℝ] V => L b) h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
  rw [ha, hb, hab]

/-- A continuous lift of a smooth map through a smooth immersion of a normed space is smooth. -/
theorem contDiff_of_comp_immersion {W V Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {f : V → Z} (hf : ContDiff ℝ ∞ f) (himm : ∀ v, Function.Injective (fderiv ℝ f v))
    {J : W → V} (hJ : Continuous J) (hfJ : ContDiff ℝ ∞ (f ∘ J)) : ContDiff ℝ ∞ J := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  obtain ⟨L, hL⟩ := (fderiv ℝ f (J p)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (himm (J p)))
  set Lc : Z →L[ℝ] V := LinearMap.toContinuousLinearMap L
  have hd : HasStrictFDerivAt (Lc ∘ f)
      ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) (J p) := by
    refine (Lc.hasStrictFDerivAt.comp (J p)
      (hf.contDiffAt.hasStrictFDerivAt (by simp))).congr_fderiv ?_
    ext v
    exact LinearMap.congr_fun hL v
  set P := hd.toOpenPartialHomeomorph (Lc ∘ f)
  have hp : J p ∈ P.source := hd.mem_toOpenPartialHomeomorph_source
  have hsymm : ContDiffAt ℝ ∞ P.symm ((Lc ∘ f) (J p)) :=
    P.contDiffAt_symm (P.map_source hp)
      (by rw [show P.symm ((Lc ∘ f) (J p)) = J p from P.left_inv hp]; exact hd.hasFDerivAt)
      (by rw [show P.symm ((Lc ∘ f) (J p)) = J p from P.left_inv hp]
          exact (Lc.contDiff.comp hf).contDiffAt)
  refine (hsymm.comp p (Lc.contDiff.comp hfJ).contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hJ.continuousAt.preimage_mem_nhds (P.open_source.mem_nhds hp)] with q hq
  exact (P.left_inv hq).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- The horizontal plane of space. -/
def horizontalPlane : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun a x => by ext i; fin_cases i <;> simp }

/-- Derivatives into an open subset of space are those of the map into space. -/
theorem mfderiv_val {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] {g : M₁ → U} (hg : ContMDiff J (𝓡 3) ∞ g) (x : M₁)
    (v : TangentSpace J x) :
    mfderiv J (𝓡 3) (fun y => (g y : EuclideanSpace ℝ (Fin 3))) x v =
      mfderiv J (𝓡 3) g x v := by
  have hc := mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (g x))
    (hg.mdifferentiable (by simp) x)
  rw [mfderiv_opens_val] at hc
  exact congrArg (fun L => L v) (hc.trans (ContinuousLinearMap.id_comp _))

omit [FiniteDimensional ℝ E] in
/-- A disc immersed in an open subset of space, read on the plane, is an immersion into space. -/
theorem injective_fderiv_disc {d : openUnitDisc → U} (hd : ContMDiff (𝓡 2) (𝓡 3) ∞ d)
    (hdimm : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) d x)) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective
      (fderiv ℝ (fun y => (d (squeeze y) : EuclideanSpace ℝ (Fin 3))) x) := by
  have hdsq : ContMDiff (𝓡 2) (𝓡 3) ∞ (d ∘ squeeze) := hd.comp contMDiff_squeeze
  have h1 : ∀ v, fderiv ℝ (fun y => (d (squeeze y) : EuclideanSpace ℝ (Fin 3))) x v =
      mfderiv (𝓡 2) (𝓡 3) (d ∘ squeeze) x v := fun v =>
    (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
      mfderiv_eq_fderiv.symm).trans (mfderiv_val hdsq x v)
  intro a b hab
  rw [h1, h1, mfderiv_comp x (hd.mdifferentiable (by simp) _)
    (contMDiff_squeeze.mdifferentiable (by simp) x)] at hab
  have h2 := hdimm _ hab
  have hs : ∀ v, mfderiv (𝓡 2) (𝓡 2) squeeze x v =
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) => OpenPartialHomeomorph.univUnitBall w) x v := by
    intro v
    have hc := mfderiv_comp x
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (squeeze x))
      (contMDiff_squeeze.mdifferentiable (by simp) x)
    rw [mfderiv_opens_val, show (Subtype.val ∘ squeeze) =
      fun w : EuclideanSpace ℝ (Fin 2) => OpenPartialHomeomorph.univUnitBall w from rfl,
      mfderiv_eq_fderiv] at hc
    exact (congrArg (fun L => L v) (hc.trans (ContinuousLinearMap.id_comp _))).symm
  exact injective_fderiv_univUnitBall x ((hs a).symm.trans (h2.trans (hs b)))

/-- A smooth map of the line into the unit interval through the middle height at unit speed. -/
theorem exists_height :
    ∃ m : ℝ → openUnitInterval, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ m ∧ m 0 = middleHeight ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ) m 0 = ContinuousLinearMap.id ℝ ℝ := by
  set u : ℝ → ℝ := fun τ => 1 / 2 + OpenPartialHomeomorph.univUnitBall (2 * τ) / 2 with hu
  let m : ℝ → openUnitInterval := fun τ =>
    ⟨u τ, by
      have h := (OpenPartialHomeomorph.univUnitBall (E := ℝ)).map_source (x := 2 * τ)
        (by simp [OpenPartialHomeomorph.univUnitBall_source])
      rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball, Real.dist_eq, sub_zero,
        abs_lt] at h
      constructor <;> simp only [hu] <;> linarith [h.1, h.2]⟩
  have hms : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ m := Skein.contMDiff_iff_val.2
    (contDiff_const.add ((OpenPartialHomeomorph.contDiff_univUnitBall.comp
      (contDiff_const.mul contDiff_id)).div_const 2)).contMDiff
  refine ⟨m, hms, Subtype.ext (by simp [m, hu, middleHeight]), ?_⟩
  have hb : HasDerivAt (fun z : ℝ => OpenPartialHomeomorph.univUnitBall z) 1 0 := by
    have hs : DifferentiableAt ℝ (fun z : ℝ => (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹) 0 :=
      ((((contDiff_norm_sq ℝ (n := 1)).differentiable (by simp) 0).const_add 1).sqrt
        (by simp)).inv (by simp)
    rw [show (fun z : ℝ => OpenPartialHomeomorph.univUnitBall z) =
      fun z => (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z from
        funext fun z => OpenPartialHomeomorph.univUnitBall_apply z]
    refine (hs.fun_smul differentiableAt_fun_id).hasFDerivAt.hasDerivAt.congr_deriv ?_
    rw [fderiv_fun_smul hs differentiableAt_fun_id]
    simp
  have hd : HasDerivAt u 1 0 := by
    have := ((HasDerivAt.comp (0 : ℝ) (by simpa using hb)
      ((hasDerivAt_id (0 : ℝ)).const_mul 2)).div_const 2).const_add (1 / 2 : ℝ)
    simpa [hu] using this
  have hc := mfderiv_comp (0 : ℝ)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (m 0))
    (hms.mdifferentiable (by simp) (0 : ℝ))
  rw [mfderiv_opens_val, show (Subtype.val ∘ m) = u from rfl, mfderiv_eq_fderiv] at hc
  refine ((ContinuousLinearMap.id_comp _).symm.trans hc.symm).trans ?_
  rw [hd.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.ext_ring (by simp)

omit [FiniteDimensional ℝ E] in
/-- A periodic smooth annulus inside an embedded plane is, in a chart of space, a map into the
horizontal plane. -/
theorem exists_planeModel {f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hs : ContDiff ℝ ∞ f₀) (himm : ∀ x, Function.Injective (fderiv ℝ f₀ x))
    (hemb : IsEmbedding f₀) (hU : ∀ x, f₀ x ∈ U) {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ G) (hGr : ∀ p, G p ∈ range f₀)
    (hper : ∀ t τ, G (t + 1, τ) = G (t, τ)) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → U) (v : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
      Skein.IsPositiveEmbedding ((standardOrientation 3).restrict U) φ ∧
      (∀ t, ContDiffAt ℝ ∞ v (t, 0)) ∧ (∀ t τ, v (t + 1, τ) = v (t, τ)) ∧
      ∀ t, (fun p => (φ (horizontalPlane (v p)) : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 (t, 0)] G := by
  choose J hJ using hGr
  have hfJ : f₀ ∘ J = G := funext hJ
  have hJc : Continuous J := hemb.continuous_iff.2 (hfJ ▸ hG.continuous)
  have hJs : ContDiff ℝ ∞ J := contDiff_of_comp_immersion hs himm hJc (hfJ ▸ hG)
  have hJper : ∀ t τ, J (t + 1, τ) = J (t, τ) := fun t τ => hemb.injective (by
    rw [hJ, hJ, hper])
  obtain ⟨r, hr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hJc.comp (Continuous.prodMk_left (0 : ℝ))).continuousOn
  set k : ℝ := max r 0 + 1 with hk
  have hk0 : 0 < k := by positivity
  have hbound : ∀ t, ‖J (t, 0)‖ < k := fun t => by
    have hp : Function.Periodic (fun u => J (u, (0 : ℝ))) 1 := fun u => hJper u 0
    obtain ⟨u, hu, he⟩ := hp.exists_mem_Ico₀ one_pos t
    rw [show J (t, (0 : ℝ)) = J (u, 0) from he]
    exact lt_of_le_of_lt ((hr u ⟨hu.1, hu.2.le⟩).trans (le_max_left r 0)) (by linarith [hk])
  set O : Set (ℝ × ℝ) := {p | ‖J p‖ < k}
  have hO : IsOpen O := isOpen_lt (continuous_norm.comp hJc) continuous_const
  set v : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p => OpenPartialHomeomorph.univUnitBall.symm (k⁻¹ • J p) with hv
  have hball : ∀ p ∈ O, k⁻¹ • J p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun p hp => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk0,
      inv_mul_lt_iff₀ hk0, mul_one]
    exact hp
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun x => f₀ (k • x) with hf
  obtain ⟨φ, hφ, hφplane⟩ := DiscThickening.exists_isPositiveEmbedding (f := f) (U := U)
    (hs.comp (contDiff_const_smul k))
    (fun a _ b _ h => smul_right_injective _ hk0.ne' (hemb.injective h))
    (fun w _ => by
      have h : HasFDerivAt f ((fderiv ℝ f₀ (k • w)).comp
          (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) w :=
        (hs.differentiable (by simp) _).hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul k)
      rw [h.fderiv]
      exact (himm _).comp fun a b h => smul_right_injective _ hk0.ne' (by simpa using h))
    fun w _ => hU _
  refine ⟨φ, v, hφ, fun t => ?_, fun t τ => by simp only [hv, hJper], fun t => ?_⟩
  · exact (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
      (isOpen_ball.mem_nhds (hball _ (hbound t)))).comp (t, (0 : ℝ))
        (hJs.const_smul k⁻¹).contDiffAt
  · refine eventuallyEq_of_mem (hO.mem_nhds (hbound t)) fun p hp => ?_
    rw [hφplane _ (by simp [horizontalPlane]), ← hJ p]
    show f₀ (k • _) = _
    rw [show (!₂[horizontalPlane (v p) 0, horizontalPlane (v p) 1] : EuclideanSpace ℝ (Fin 2)) =
      v p by ext i; fin_cases i <;> simp [horizontalPlane]]
    rw [hv, OpenPartialHomeomorph.univUnitBall.right_inv (by
      rw [OpenPartialHomeomorph.univUnitBall_target]; exact hball p hp), smul_smul,
      mul_inv_cancel₀ hk0.ne', one_smul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The partial derivatives of the annulus over a curve. -/
theorem fderiv_annulus {e : F × openUnitInterval → U}
    (he : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ e) (γ : SimpleClosedCurve I F)
    {m : ℝ → openUnitInterval} (hms : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ m) (hm0 : m 0 = middleHeight)
    (hm1 : mfderiv 𝓘(ℝ) 𝓘(ℝ) m 0 = ContinuousLinearMap.id ℝ ℝ) (t a b : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => (e (γ p.1, m p.2) : EuclideanSpace ℝ (Fin 3))) (t, 0) (a, b) =
      mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) e (γ t, middleHeight)
        ((mfderiv 𝓘(ℝ) I γ.toFun t a, b) : E × ℝ) := by
  have hGe : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => e (γ p.1, m p.2) :=
    he.comp ((γ.contMDiff_toFun.comp contDiff_fst.contMDiff).prodMk
      (hms.comp contDiff_snd.contMDiff))
  refine (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (a, b))
    mfderiv_eq_fderiv.symm).trans ((mfderiv_val hGe (t, 0) (a, b)).trans ?_)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ))
      (fun p : ℝ × ℝ => (γ p.1, m p.2)) (t, 0)
      (((mfderiv 𝓘(ℝ) I γ.toFun t).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((mfderiv 𝓘(ℝ) 𝓘(ℝ) m 0).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) :=
    ((γ.contMDiff_toFun.mdifferentiable (by simp) t).hasMFDerivAt.comp (t, (0 : ℝ))
      hasFDerivAt_fst.hasMFDerivAt).prodMk
      ((hms.mdifferentiable (by simp) (0 : ℝ)).hasMFDerivAt.comp (t, (0 : ℝ))
        hasFDerivAt_snd.hasMFDerivAt)
  have h2 := ((he.mdifferentiable (by simp) (γ t, m 0)).hasMFDerivAt.comp (t, (0 : ℝ)) h1).mfderiv
  refine (congrArg (fun L => L (a, b)) h2).trans ?_
  rw [← hm0]
  exact congrArg (fun y => mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) e (γ t, m 0) y)
    (Prod.ext rfl (congrArg (fun L : ℝ →L[ℝ] ℝ => L b) hm1))

omit [FiniteDimensional ℝ E] in
/-- A plane curve with framing whose image under an embedding of space is a vertically framed
curve of a thickened surface is a framed link of the plane. -/
theorem isFramedLinkBand_plane {e : F × openUnitInterval → U}
    (he : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ e) (heinj : Function.Injective e)
    (heimm : ∀ p, Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) e p))
    (γ : SimpleClosedCurve I F) {φ : EuclideanSpace ℝ (Fin 3) → U}
    {v : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hvs : ∀ t, ContDiffAt ℝ ∞ v (t, 0))
    (hper : ∀ t τ, v (t + 1, τ) = v (t, τ))
    (hproj : ∀ t, φ (horizontalPlane (v (t, 0))) = e (γ t, middleHeight))
    (hφd : ∀ t a b, mfderiv (𝓡 3) (𝓡 3) φ (horizontalPlane (v (t, 0)))
      (horizontalPlane (fderiv ℝ v (t, 0) (a, b))) =
      mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) e (γ t, middleHeight)
        ((mfderiv 𝓘(ℝ) I γ.toFun t a, b) : E × ℝ)) :
    IsFramedLinkBand (I := 𝓡 3) fun (_ : Fin 1) (t : ℝ) =>
      (⟨horizontalPlane (v (t, 0)), horizontalPlane (fderiv ℝ v (t, 0) (0, 1))⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := by
  have hvb : ContDiff ℝ ∞ fun t : ℝ => v (t, 0) := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := v) (f := fun u : ℝ => (u, (0 : ℝ))) t (hvs t)
      (contDiffAt_id.prodMk contDiffAt_const)
  have hvb' : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ v (t, 0) (0, 1) :=
    contDiff_iff_contDiffAt.2 fun t =>
      (ContDiffAt.comp (g := fderiv ℝ v) (f := fun u : ℝ => (u, (0 : ℝ))) t
        ((hvs t).fderiv_right (m := ∞) le_rfl)
        (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  refine ⟨fun _ => ?_, fun _ t => ?_, fun i j s t h => ⟨Subsingleton.elim _ _, ?_⟩, fun _ t => ?_⟩
  · exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
      ((horizontalPlane.contDiff.comp hvb).prodMk (horizontalPlane.contDiff.comp hvb')).contMDiff
  · have h2 : fderiv ℝ v (t + 1, 0) = fderiv ℝ v (t, 0) := by
      have := fderiv_comp_add_right (𝕜 := ℝ) (f := v) (x := (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ))
      rw [show (fun x : ℝ × ℝ => v (x + (1, 0))) = v from funext fun x => by
        rw [Prod.add_def]; simpa using hper x.1 x.2] at this
      simpa using this.symm
    exact congrArg₂ (fun (x y : EuclideanSpace ℝ (Fin 2)) =>
      (⟨horizontalPlane x, horizontalPlane y⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
      (hper t 0) (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (0, 1)) h2)
  · refine ((γ.flatLift.map he heinj heimm).isFramedLinkBand.injective
      ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ s t ?_).2
    show e (γ s, middleHeight) = e (γ t, middleHeight)
    rw [← hproj, ← hproj]
    exact congrArg φ h
  · have hd1 : HasDerivAt (fun u : ℝ => horizontalPlane (v (u, 0)))
        (horizontalPlane (fderiv ℝ v (t, 0) (1, 0))) t :=
      horizontalPlane.hasFDerivAt.comp_hasDerivAt t
        ((((hvs t).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))))
    have hvel : curveVelocity (𝓡 3) (fun u : ℝ => horizontalPlane (v (u, 0))) t =
        horizontalPlane (fderiv ℝ v (t, 0) (1, 0)) :=
      (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (1 : ℝ))
        mfderiv_eq_fderiv).trans hd1.deriv
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h4 : horizontalPlane (fderiv ℝ v (t, 0) (a, b)) = 0 := by
      have e1 : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by simp
      rw [e1, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      exact (congrArg (fun x => a • x + b • horizontalPlane (fderiv ℝ v (t, 0) (0, 1)))
        hvel.symm).trans hab
    have h5 := hφd t a b
    rw [h4] at h5
    have h6 : ((mfderiv 𝓘(ℝ) I γ.toFun t a, b) : E × ℝ) = 0 :=
      heimm _ (h5.symm.trans ((map_zero _).trans (map_zero _).symm))
    obtain ⟨ha, hb⟩ := Prod.mk_eq_zero.1 h6
    refine ⟨?_, hb⟩
    by_contra hne
    have h7 : mfderiv 𝓘(ℝ) I γ.toFun t a = a • mfderiv 𝓘(ℝ) I γ.toFun t (1 : ℝ) := by
      refine Eq.trans ?_ ((mfderiv 𝓘(ℝ) I γ.toFun t).map_smul a (1 : ℝ))
      exact congrArg _ (mul_one a).symm
    exact γ.immersion t ((smul_eq_zero.1 (h7.symm.trans ha)).resolve_left hne)

omit [FiniteDimensional ℝ E] in
/-- A vertically framed curve of a thickened surface that an embedding `e` carries into an
embedded disc is, in a positive chart of space, a framed curve of the horizontal plane. -/
theorem exists_chart {e : F × openUnitInterval → U} (he : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ e)
    (heinj : Function.Injective e)
    (heimm : ∀ p, Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) e p))
    (γ : SimpleClosedCurve I F) {d : openUnitDisc → U} (hd : ContMDiff (𝓡 2) (𝓡 3) ∞ d)
    (hdimm : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) d x)) (hdemb : IsEmbedding d)
    (hin : e '' (γ.range ×ˢ univ) ⊆ range d) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → U)
      (hφ : Skein.IsPositiveEmbedding ((standardOrientation 3).restrict U) φ)
      (L₀ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (himm : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ x)),
      L₀.numComponents = 1 ∧
      (∀ i t, (L₀.band i t).proj 2 = 0 ∧
        EuclideanSpace.proj (2 : Fin 3) (L₀.band i t).2 = (0 : ℝ)) ∧
      γ.flatLift.map he heinj heimm = L₀.map hφ.2.1 hφ.1.injective himm := by
  obtain ⟨m, hms, hm0, hm1⟩ := exists_height
  have hGe : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => e (γ p.1, m p.2) :=
    he.comp ((γ.contMDiff_toFun.comp contDiff_fst.contMDiff).prodMk
      (hms.comp contDiff_snd.contMDiff))
  have hf₀s : ContDiff ℝ ∞ fun x => (d (squeeze x) : EuclideanSpace ℝ (Fin 3)) :=
    (contMDiff_subtype_val.comp (hd.comp contMDiff_squeeze)).contDiff
  obtain ⟨φ, v, hφ, hvs, hper, hev⟩ := exists_planeModel (U := U) hf₀s
    (injective_fderiv_disc hd hdimm)
    (IsEmbedding.subtypeVal.comp (hdemb.comp isEmbedding_squeeze.1)) (fun x => (d _).2)
    (contMDiff_subtype_val.comp hGe).contDiff
    (fun p => by
      obtain ⟨y, hy⟩ := hin ⟨(γ p.1, m p.2), ⟨⟨p.1, rfl⟩, mem_univ _⟩, rfl⟩
      obtain ⟨x, rfl⟩ := isEmbedding_squeeze.2 y
      exact ⟨x, congrArg Subtype.val hy⟩)
    (fun t τ => by simp only [Function.comp_apply, γ.periodic t])
  have hproj : ∀ t, φ (horizontalPlane (v (t, 0))) = e (γ t, middleHeight) := fun t =>
    Subtype.ext ((hev t).eq_of_nhds.trans (by simp [hm0]))
  have hφd : ∀ t a b, mfderiv (𝓡 3) (𝓡 3) φ (horizontalPlane (v (t, 0)))
      (horizontalPlane (fderiv ℝ v (t, 0) (a, b))) =
      mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) e (γ t, middleHeight)
        ((mfderiv 𝓘(ℝ) I γ.toFun t a, b) : E × ℝ) := by
    intro t a b
    rw [← fderiv_annulus he γ hms hm0 hm1]
    have h1 := (((contMDiff_subtype_val.comp hφ.2.1).contDiff.differentiable
      (by simp)) (horizontalPlane (v (t, 0)))).hasFDerivAt.comp (t, (0 : ℝ))
      (horizontalPlane.hasFDerivAt.comp (t, (0 : ℝ))
        ((hvs t).differentiableAt (by simp)).hasFDerivAt)
    refine Eq.trans ?_ ((congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (a, b))
      (h1.fderiv.symm.trans (hev t).fderiv_eq)))
    exact ((congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      L (horizontalPlane (fderiv ℝ v (t, 0) (a, b))))
      mfderiv_eq_fderiv.symm).trans (mfderiv_val hφ.2.1 _ _)).symm
  refine ⟨φ, hφ, ⟨1, _, isFramedLinkBand_plane he heinj heimm γ hvs hper hproj hφd⟩,
    fun x => (hφ.bijective_mfderiv x).1, rfl, fun _ t => ⟨?_, ?_⟩, ?_⟩
  · simp [horizontalPlane]
  · simp [horizontalPlane]
  · unfold FramedLink.map SimpleClosedCurve.flatLift
    congr 1
    funext i t
    refine Bundle.TotalSpace.ext (hproj t).symm (heq_of_eq ?_)
    refine Eq.trans ?_ (hφd t 0 1).symm
    exact congrArg (fun y => mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) e (γ t, middleHeight) y)
      (Prod.ext (map_zero (mfderiv 𝓘(ℝ) I γ.toFun t)).symm rfl)

/-- The vertically framed boundary curve of a meridian disc, pushed into the handlebody, is
isotopic to a framed curve of the horizontal plane of a positive chart of space. -/
theorem exists_chart_of_isMeridianDisc
    {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}
    (hc : IsBoundaryCollar oP oU c) {γ : SimpleClosedCurve I F} {d : openUnitDisc → U}
    (hd : IsMeridianDisc hc γ d) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → U)
      (hφ : Skein.IsPositiveEmbedding ((standardOrientation 3).restrict U) φ)
      (L₀ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (himm : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ x)),
      L₀.numComponents = 1 ∧
      (∀ i t, (L₀.band i t).proj 2 = 0 ∧
        EuclideanSpace.proj (2 : Fin 3) (L₀.band i t).2 = (0 : ℝ)) ∧
      (γ.flatLift.map hc.contMDiff hc.injective hc.injective_mfderiv).IsIsotopic
        (L₀.map hφ.2.1 hφ.1.injective himm) := by
  obtain ⟨hd1, hd2, hd3, t₀, ht₀⟩ := hd
  let J : Skein.Subinterval := ⟨t₀, 1, t₀.2.1.le, t₀.2.2, le_rfl⟩
  have hv := Skein.Subinterval.contMDiff_vmap (I := I) (M := F) J
  have hinjv := Skein.Subinterval.vmap_injective (M := F) J
  have himmv := Skein.Subinterval.injective_mfderiv_vmap (I := I) (M := F) J
  have he := hc.contMDiff.comp hv
  have heinj := hc.injective.comp hinjv
  have heimm := fun p => injective_mfderiv_comp hc.contMDiff hv hc.injective_mfderiv himmv p
  obtain ⟨φ, hφ, L₀, himm, h1, h2, h3⟩ := exists_chart he heinj heimm γ hd1 hd2 hd3.isEmbedding
    (by
      rintro _ ⟨⟨x, u⟩, ⟨hx, -⟩, rfl⟩
      have hu : t₀ < J.toFun u := J.lo_lt_toFun u
      have : c (x, J.toFun u) ∈ c '' (γ.range ×ˢ Ioi t₀) :=
        ⟨(x, J.toFun u), ⟨hx, hu⟩, rfl⟩
      rw [← ht₀] at this
      exact this.1)
  refine ⟨φ, hφ, L₀, himm, h1, h2, ?_⟩
  rw [← h3]
  set g : ℝ → F × openUnitInterval → U := fun s => c ∘ (Skein.Subinterval.full.slide J s).vmap F
  have hg0 : g 0 = c := by
    show c ∘ (Skein.Subinterval.full.slide J 0).vmap F = c
    rw [Skein.Subinterval.slide_of_nonpos _ _ le_rfl, Skein.Subinterval.vmap_full]
    rfl
  have hg1 : g 1 = c ∘ J.vmap F := by
    show c ∘ (Skein.Subinterval.full.slide J 1).vmap F = _
    rw [Skein.Subinterval.slide_of_one_le _ _ le_rfl]
  refine .rel _ _ (γ.flatLift.isotopyStep_map_family (g := g)
    (hc.contMDiff.comp (Skein.Subinterval.contMDiff_slide (I := I) (M := F) _ _))
    (fun s => hc.injective.comp (Skein.Subinterval.vmap_injective (M := F) _))
    (fun s p => injective_mfderiv_comp hc.contMDiff
        (Skein.Subinterval.contMDiff_vmap (I := I) (M := F) _)
      hc.injective_mfderiv (Skein.Subinterval.injective_mfderiv_vmap (I := I) (M := F) _) p)
    hg0 hg1 hc.contMDiff he hc.injective heinj hc.injective_mfderiv heimm)

end Canon.DiscChart
