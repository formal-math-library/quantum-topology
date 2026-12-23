import Canon.Other.Proofs.Manifold.LensSpace.Manifold
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Complex

/-!
# The orientations of the open solid torus and of lens spaces

The open solid torus is oriented by its universal cover `(t, z) ↦ (exp (it), z)` and the standard
orientation of `ℝ × ℂ`. The change of torus in a lens space preserves this orientation, so the
lens space is oriented in such a way that both tori are included with their orientations.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology ContDiff

namespace Canon

namespace SolidTorus

/-- The standard frame `(1, 0), (0, 1), (0, i)` of `ℝ × ℂ`. -/
def coverBasis : Basis (Fin 3) ℝ (ℝ × ℂ) :=
  .ofEquivFun
    { toFun := fun x ↦ ![x.1, x.2.re, x.2.im]
      map_add' := fun x y ↦ by funext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by funext i; fin_cases i <;> simp
      invFun := fun v ↦ (v 0, ⟨v 1, v 2⟩)
      left_inv := fun x ↦ by simp
      right_inv := fun v ↦ by funext i; fin_cases i <;> simp }

theorem finrank_cover : finrank ℝ (ℝ × ℂ) = 3 := by simp [Complex.finrank_real_complex]

/-- The orientation of `ℝ × ℂ` for which the standard frame is positive. -/
def coverOrientation : Orientation ℝ (ℝ × ℂ) (Fin (finrank ℝ (ℝ × ℂ))) :=
  (coverBasis.reindex (finCongr finrank_cover.symm)).orientation

/-- The universal cover of the open solid torus. -/
def cover (x : ℝ × ℂ) : Circle × ℂ := (Circle.exp x.1, x.2)

theorem contMDiff_cover : ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ cover :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

theorem isOpenMap_cover : IsOpenMap cover :=
  isLocalHomeomorph_circleExp.isOpenMap.prodMap IsOpenMap.id

theorem surjective_cover : Function.Surjective cover := fun y ↦
  ⟨((y.1 : ℂ).arg, y.2), Prod.ext (Circle.exp_arg _) rfl⟩

theorem finrank_torus : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = 3 := by
  simp [Complex.finrank_real_complex]

theorem bijective_differential_cover (x : ℝ × ℂ) :
    Function.Bijective (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover x) := by
  suffices h : Function.Injective (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover x) from
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover x).toLinearMap)
      (finrank_cover.trans finrank_torus.symm)).1 h⟩
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  have hP : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun y : Circle × ℂ ↦ ((y.1 : ℂ), y.2)) :=
    (hcoe.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hd : HasFDerivAt (fun y : ℝ × ℂ ↦ (((cover y).1 : ℂ), (cover y).2))
      (((Complex.exp (x.1 * Complex.I) * Complex.I) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) x := by
    have h1 := (((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).hasFDerivAt
      (x := x)).mul_const Complex.I).cexp
    simpa [cover, Circle.coe_exp, smul_smul] using h1.prodMk hasFDerivAt_snd
  have hc := mfderiv_comp x (hP.mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp) (x := x))
  rw [Function.comp_def, hd.hasMFDerivAt.mfderiv] at hc
  intro v w hvw
  have h : ∀ u : ℝ × ℂ, (((Complex.exp (x.1 * Complex.I) * Complex.I) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) u = 0 → u = 0 := by
    intro u hu
    simpa [Prod.ext_iff, Complex.exp_ne_zero] using hu
  rw [← sub_eq_zero]
  refine h _ ?_
  rw [map_sub, sub_eq_zero]
  refine (congrArg (fun f ↦ f v) hc).trans (Eq.trans ?_ (congrArg (fun f ↦ f w) hc).symm)
  exact congrArg (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
    (fun y : Circle × ℂ ↦ ((y.1 : ℂ), y.2)) (cover x)) hvw

/-- The orientation that the cover gives to the tangent space of the image of a point. -/
def coverPush (x : ℝ × ℂ) : Orientation ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ))) :=
  pushOrientation (LinearEquiv.ofBijective
    (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover x).toLinearMap
    (bijective_differential_cover x)) coverOrientation

theorem preserves_coverPush (x : ℝ × ℂ) :
    PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover x).toLinearMap
      coverOrientation (coverPush x) :=
  preservesOrientation_push _ _

theorem coverPush_eq_of_cover_eq {x y : ℝ × ℂ} (h : cover x = cover y) :
    coverPush x = coverPush y := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1
    (show Circle.exp (x.1 - y.1) = 1 by rw [Circle.exp_sub,
      show Circle.exp x.1 = Circle.exp y.1 from h₁, div_self'])
  have hx : x = y + ((m * (2 * Real.pi) : ℝ), (0 : ℂ)) :=
    Prod.ext (by simp; linarith) (by simpa [cover] using h₂)
  have hshift : cover ∘ (fun z : ℝ × ℂ ↦ z + ((m * (2 * Real.pi) : ℝ), (0 : ℂ))) = cover :=
    funext fun z ↦ Prod.ext (by simp [cover, Circle.exp_add])
      (by simp [cover])
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
      (fun z : ℝ × ℂ ↦ z + ((m * (2 * Real.pi) : ℝ), (0 : ℂ))) y
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
    ((hasFDerivAt_id y).add_const _).hasMFDerivAt
  have hc := (contMDiff_cover.mdifferentiableAt (by simp)
    (x := y + ((m * (2 * Real.pi) : ℝ), (0 : ℂ)))).hasMFDerivAt.comp y hd
  rw [hshift] at hc
  refine (preserves_coverPush x).unique ?_
  convert preserves_coverPush y using 1
  rw [hx]
  exact LinearMap.ext fun v ↦ (congrArg (fun f ↦ f v) hc.mfderiv).symm

/-- The constant orientation of the cover. -/
def coverManifoldOrientation : ManifoldOrientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  .ofVectorSpace coverOrientation

/-- The orientation of the open solid torus `Circle × ℂ`: the circle counterclockwise, then the
plane with its standard orientation.


-/
def orientation : ManifoldOrientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
  ManifoldOrientation.ofMap (fun y ↦ coverPush (Function.surjInv surjective_cover y)) fun y ↦ by
    obtain ⟨x, rfl⟩ := surjective_cover y
    refine ⟨coverManifoldOrientation, cover, x, rfl,
      (contMDiff_cover.contMDiffAt).of_le (by simp), isOpenMap_cover.nhds_le x,
      .of_forall fun z ↦ ?_⟩
    rw [coverPush_eq_of_cover_eq (Function.surjInv_eq surjective_cover (cover z))]
    exact preserves_coverPush z

theorem preserves_orientation_cover (x : ℝ × ℂ) :
    PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover x).toLinearMap
      coverOrientation (orientation.orient (cover x)) := by
  show PreservesOrientation _ _ (coverPush _)
  rw [coverPush_eq_of_cover_eq (Function.surjInv_eq surjective_cover (cover x))]
  exact preserves_coverPush x

end SolidTorus

namespace LensGluing

open SolidTorus

variable (G : LensGluing)

/-- The change of torus in logarithmic polar coordinates. -/
def polarMatrix : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ where
  toFun x := (G.a * x.1 + G.p * x.2.im,
    ((-x.2.re : ℝ) : ℂ) + ((G.b * x.1 + G.q * x.2.im : ℝ) : ℂ) * Complex.I)
  map_add' x y := by simp [Complex.ext_iff]; constructor <;> ring_nf; simp
  map_smul' c x := by simp [Complex.ext_iff]; constructor <;> ring

theorem det_polarMatrix : LinearMap.det G.polarMatrix = 1 := by
  rw [← LinearMap.det_toMatrix coverBasis, Matrix.det_fin_three]
  have h := G.det_eq
  simp [LinearMap.toMatrix_apply, coverBasis, polarMatrix]
  exact_mod_cast (by linarith : -(G.a * G.q) + G.p * G.b = 1)

/-- Logarithmic polar coordinates `(t, log r + iφ) ↦ (t, r exp (iφ))` on the cover. -/
def polar (x : ℝ × ℂ) : ℝ × ℂ := (x.1, Complex.exp x.2)

theorem cover_polar_polarMatrix (x : ℝ × ℂ) :
    G.torusChange (cover (polar x)) = cover (polar (G.polarMatrix x)) := by
  have he : Complex.exp x.2 = ((Real.exp x.2.re : ℝ) : ℂ) * (Circle.exp x.2.im : ℂ) := by
    rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hphase : phase (Complex.exp x.2) = Circle.exp x.2.im := by
    rw [he, phase_ofReal_mul (Real.exp_pos _)]
  simp only [torusChange, cover, polar, polarMatrix, LinearMap.coe_mk, AddHom.coe_mk, hphase,
    Complex.norm_exp, ← Circle.exp_zsmul, ← Circle.exp_add, Complex.exp_add]
  refine Prod.ext (by simp [zsmul_eq_mul]) ?_
  simp [zsmul_eq_mul, Circle.coe_exp, ← Real.exp_neg]
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, add_mul, mul_assoc,
    mul_assoc]

theorem det_fderiv_polar_pos (x : ℝ × ℂ) :
    0 < LinearMap.det (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) polar x).toLinearMap := by
  have hd : HasFDerivAt polar ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((Complex.exp x.2 • (ContinuousLinearMap.id ℝ ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) x :=
    hasFDerivAt_fst.prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := x)).cexp.congr_fderiv (by ext v <;> simp))
  rw [differential, hd.hasMFDerivAt.mfderiv]
  have e : ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((Complex.exp x.2 •
      (ContinuousLinearMap.id ℝ ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).toLinearMap =
        LinearMap.id.prodMap (Algebra.lmul ℝ ℂ (Complex.exp x.2)) := by ext v <;> simp
  show 0 < LinearMap.det (ContinuousLinearMap.toLinearMap _)
  rw [e, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  exact (Algebra.norm_complex_apply _).symm ▸ Complex.normSq_pos.2 (Complex.exp_ne_zero _)

theorem contMDiff_polar : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ polar :=
  (contDiff_fst.prodMk contDiff_snd.cexp).contMDiff

theorem preserves_cover_polar (x : ℝ × ℂ) :
    PreservesOrientation
      (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ polar) x).toLinearMap
      coverOrientation (SolidTorus.orientation.orient (cover (polar x))) := by
  have hc := mfderiv_comp x (contMDiff_cover.mdifferentiableAt (by simp))
    (contMDiff_polar.mdifferentiableAt (by simp) (x := x))
  rw [differential, hc]
  exact ((preservesOrientation_self_iff_det_pos _ coverOrientation).2
    (det_fderiv_polar_pos x)).comp (preserves_orientation_cover (polar x))

end LensGluing

namespace LensSpace

open LensGluing SolidTorus

variable {G : LensGluing}

theorem bijective_differential_left (x : Circle × ℂ) :
    Function.Bijective (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (left G) x) :=
  ⟨injective_mfderiv_left x, LinearMap.injective_iff_surjective
    (f := (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (left G) x).toLinearMap)
    |>.1 (injective_mfderiv_left x)⟩

theorem bijective_differential_right (x : Circle × ℂ) :
    Function.Bijective (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (right G) x) :=
  ⟨injective_mfderiv_right x, LinearMap.injective_iff_surjective
    (f := (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (right G) x).toLinearMap)
    |>.1 (injective_mfderiv_right x)⟩

/-- The orientation that the inclusion of the torus of a point gives at the image of the point. -/
def pushAt (G : LensGluing) : (Circle × ℂ) ⊕ (Circle × ℂ) →
    Orientation ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)))
  | .inl x => pushOrientation (LinearEquiv.ofBijective _ (bijective_differential_left (G := G) x))
      (SolidTorus.orientation.orient x)
  | .inr x => pushOrientation (LinearEquiv.ofBijective _ (bijective_differential_right (G := G) x))
      (SolidTorus.orientation.orient x)

theorem preserves_pushAt_left (x : Circle × ℂ) :
    PreservesOrientation
      (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (left G) x).toLinearMap
      (SolidTorus.orientation.orient x) (pushAt G (.inl x)) :=
  preservesOrientation_push _ _

theorem preserves_pushAt_right (x : Circle × ℂ) :
    PreservesOrientation
      (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (right G) x).toLinearMap
      (SolidTorus.orientation.orient x) (pushAt G (.inr x)) :=
  preservesOrientation_push _ _

theorem pushAt_change {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    pushAt G (.inl x) = pushAt G (.inr (G.torusChange x)) := by
  obtain ⟨w, hw⟩ := surjective_cover x
  obtain ⟨u, rfl⟩ : ∃ u, cover (polar u) = x :=
    ⟨(w.1, Complex.log x.2), by
      rw [← hw] at hx ⊢
      exact Prod.ext rfl (Complex.exp_log hx)⟩
  rw [cover_polar_polarMatrix]
  refine (preserves_pushAt_left _).unique ((preserves_cover_polar u).of_comp_right ?_)
  have hfun : left G ∘ (cover ∘ polar) = (right G ∘ (cover ∘ polar)) ∘ G.polarMatrix := by
    funext v
    show left G (cover (polar v)) = right G (cover (polar (G.polarMatrix v)))
    rw [left_eq_right_torusChange (by simp [cover, polar]), cover_polar_polarMatrix]
  have hP : MDifferentiable 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ polar) :=
    (contMDiff_cover.comp contMDiff_polar).mdifferentiable (by simp)
  have hl := mfderiv_comp u (contMDiff_left.mdifferentiableAt (by simp) (x := cover (polar u)))
    (hP u) (g := left G)
  have hr := mfderiv_comp (G.polarMatrix u)
    (contMDiff_right.mdifferentiableAt (by simp) (x := cover (polar (G.polarMatrix u))))
    (hP (G.polarMatrix u)) (g := right G)
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ := LinearMap.toContinuousLinearMap G.polarMatrix
  have hm : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) G.polarMatrix u A :=
    A.hasFDerivAt.hasMFDerivAt
  have hc := mfderiv_comp u
    ((contMDiff_right.mdifferentiable (by simp)).comp hP (G.polarMatrix u)) hm.mdifferentiableAt
    (g := right G ∘ (cover ∘ polar)) (f := G.polarMatrix)
  rw [← hfun, hl, hr] at hc
  have hkey := (((preservesOrientation_self_iff_det_pos G.polarMatrix coverOrientation).2
    (by rw [det_polarMatrix]; exact one_pos)).comp (preserves_cover_polar (G.polarMatrix u))).comp
      (preserves_pushAt_right (G := G) _)
  rw [show (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (left G)
      (cover (polar u))).toLinearMap ∘ₗ
      (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ polar) u).toLinearMap =
    (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (right G)
      (cover (polar (G.polarMatrix u)))).toLinearMap ∘ₗ
      ((differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ polar)
        (G.polarMatrix u)).toLinearMap ∘ₗ G.polarMatrix) from
    LinearMap.ext fun v ↦ (congrArg (fun f ↦ f v) hc).trans
      (congrArg (fun f ↦ differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (right G) _
        (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ polar) _ (f v))) hm.mfderiv)]
  exact hkey

theorem pushAt_eq_of_glued {u v : (Circle × ℂ) ⊕ (Circle × ℂ)} (h : proj G u = proj G v) :
    pushAt G u = pushAt G v := by
  rcases u with x | x <;> rcases v with y | y
  · rw [show x = y from left_injective h]
  · obtain ⟨hx, rfl⟩ := left_eq_right_iff.1 h
    exact pushAt_change hx
  · obtain ⟨hy, rfl⟩ := left_eq_right_iff.1 h.symm
    exact (pushAt_change hy).symm
  · rw [show x = y from right_injective h]

/-- The orientation of a lens space: both solid tori are included with their orientations.


-/
def orientation (G : LensGluing) : ManifoldOrientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (LensSpace G) :=
  ManifoldOrientation.ofMap (fun z ↦ pushAt G (Function.surjInv surjective_proj z)) fun z ↦ by
    obtain ⟨x | x, rfl⟩ := surjective_proj z
    · refine ⟨SolidTorus.orientation, left G, x, rfl, contMDiff_left.contMDiffAt.of_le (by simp),
        isOpenEmbedding_left.isOpenMap.nhds_le x, .of_forall fun y ↦ ?_⟩
      rw [pushAt_eq_of_glued (Function.surjInv_eq surjective_proj (left G y))]
      exact preserves_pushAt_left y
    · refine ⟨SolidTorus.orientation, right G, x, rfl, contMDiff_right.contMDiffAt.of_le (by simp),
        isOpenEmbedding_right.isOpenMap.nhds_le x, .of_forall fun y ↦ ?_⟩
      rw [pushAt_eq_of_glued (Function.surjInv_eq surjective_proj (right G y))]
      exact preserves_pushAt_right y

end LensSpace

end Canon
