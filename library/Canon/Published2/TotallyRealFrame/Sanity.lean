/-
Tests for frames along totally real submanifolds.
-/
import Canon.Lemmas.Links2.TangentPlanes
import Canon.Published2.TotallyRealFrame

/-!
# Tests for frames along totally real submanifolds

Turned real planes and the unit circle have frames; points and complex lines have none.  Tangent
spaces with a frame are totally real. -/

namespace Published2.TotallyRealFrame.Sanity

open Set HeegaardFloer TangentPlanes

open scoped Manifold ContDiff

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : Set X} {Φ : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Totally real.**  A submanifold with such a trivialisation has no tangent vector `v ≠ 0` for
which `J v` is a tangent vector too. -/
theorem eq_zero_of_mem_of_mem (h : IsFrame J T Φ) {x : X} (hx : x ∈ T) {v : Fin d → ℂ}
    (hv : v ∈ tangentVectors T x) (hJ : J x v ∈ tangentVectors T x) : v = 0 := by
  rw [← h.image_realVectors x hx] at hv hJ
  obtain ⟨a, ha, rfl⟩ := hv
  obtain ⟨b, hb, hab⟩ := hJ
  have h1 := (h.bijective x hx).1 (hab.trans (h.map_I_smul x hx a).symm)
  have h2 : a = 0 := funext fun k => by
    have h3 := congrArg Complex.im (congrFun h1 k)
    exact Complex.ext (by simpa [hb k] using h3.symm) (ha k)
  rw [h2, map_zero]

end General

variable {d : ℕ}

/-- The complex structure of `ℂ^d`. -/
noncomputable def flat (x : Fin d → ℂ) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))

/-- The multiplication of the coordinates by the numbers `w k`. -/
noncomputable def scaling (w : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k => w k • ContinuousLinearMap.proj k

@[simp]
theorem scaling_apply (w v : Fin d → ℂ) (k : Fin d) : scaling w v k = w k * v k := rfl

/-- **Turned real planes.**  A constant frame of `ℂ^d` with the directions `w k` is a frame of the
plane that it spans over the reals. -/
theorem isFrame_scaling {w : Fin d → ℂ} (hw : ∀ k, w k ≠ 0) :
    IsFrame flat (scaling w '' realVectors d) fun _ => scaling w where
  bijective x hx := ⟨fun u v h => funext fun k => mul_left_cancel₀ (hw k) (congrFun h k), fun v =>
    ⟨fun k => (w k)⁻¹ * v k, funext fun k => by simp [hw k]⟩⟩
  map_I_smul x hx v := funext fun k => by
    show w k * (Complex.I * v k) = Complex.I * (w k * v k)
    ring
  image_realVectors x hx :=
    (tangentVectors_submodule ((realPlane d).map (scaling w).toLinearMap) hx).symm
  contMDiffOn c s hc hs v := contMDiffOn_field contDiff_const hc

/-- The tangent vectors of the unit circle are the imaginary multiples of its points. -/
theorem tangentVectors_circle {x : Fin 1 → ℂ} (hx : ‖x 0‖ = 1) :
    tangentVectors {x : Fin 1 → ℂ | ‖x 0‖ = 1} x =
      scaling (fun k => Complex.I * x k) '' realVectors 1 := by
  ext v
  constructor
  · rintro ⟨c, hc, hr, rfl, rfl⟩
    rw [mfderiv_eq_fderiv]
    have h1 : HasDerivAt c (deriv c 0) 0 :=
      ((contMDiff_iff_contDiff.1 hc).differentiable (by simp) 0).hasDerivAt
    have h2 := hasDerivAt_pi.1 h1 0
    have h3 := h2.norm_sq
    have h4 : (fun t => ‖c t 0‖ ^ 2) = fun _ => 1 := funext fun t => by
      have : ‖c t 0‖ = 1 := hr (mem_range_self t)
      rw [this, one_pow]
    rw [h4] at h3
    have h5 : ((starRingEnd ℂ) (c 0 0) * deriv c 0 0).re = 0 := by
      have := h3.unique (hasDerivAt_const 0 1)
      rw [Complex.inner, mul_eq_zero] at this
      rw [mul_comm]
      exact this.resolve_left two_ne_zero
    refine ⟨fun _ => (((starRingEnd ℂ) (c 0 0) * deriv c 0 0).im : ℂ), fun _ => Complex.ofReal_im _,
      funext fun k => ?_⟩
    rw [Subsingleton.elim k 0, scaling_apply]
    have h6 : (starRingEnd ℂ) (c 0 0) * deriv c 0 0 =
        Complex.I * (((starRingEnd ℂ) (c 0 0) * deriv c 0 0).im : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im ((starRingEnd ℂ) (c 0 0) * deriv c 0 0), h5]
      simp [mul_comm]
    have h7 : c 0 0 * (starRingEnd ℂ) (c 0 0) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
      norm_num
    rw [mul_comm Complex.I, mul_assoc, ← h6, ← mul_assoc, h7, one_mul]
    rfl
  · rintro ⟨r, hr, rfl⟩
    have h1 : HasDerivAt (fun (t : ℝ) k => x k * Complex.exp (Complex.I * r k * t))
        (scaling (fun k => Complex.I * x k) r) 0 := hasDerivAt_pi.2 fun k => by
      have h2 := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (Complex.I * r k)).cexp).const_mul
        (x k)
      exact h2.congr_deriv (by simp; ring)
    refine ⟨fun (t : ℝ) k => x k * Complex.exp (Complex.I * r k * t),
      contMDiff_iff_contDiff.2 ?_, ?_, ?_, ?_⟩
    · exact contDiff_pi.2 fun k => contDiff_const.mul
        (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    · rintro _ ⟨t, rfl⟩
      have h3 : r 0 = (r 0).re := Complex.ext rfl (by simp [hr 0])
      have h4 : Complex.I * (r 0).re * t = ((r 0).re * t : ℝ) * Complex.I := by
        push_cast
        ring
      show ‖x 0 * Complex.exp (Complex.I * r 0 * t)‖ = 1
      rw [h3, h4, norm_mul, Complex.norm_exp_ofReal_mul_I, hx, mul_one]
    · exact funext fun k => by simp
    · rw [mfderiv_eq_fderiv]
      exact h1.deriv

/-- **The circle.**  On the unit circle of the plane the tangent vectors `i x` are a frame. -/
theorem isFrame_circle :
    IsFrame flat {x : Fin 1 → ℂ | ‖x 0‖ = 1} fun x => scaling fun k => Complex.I * x k where
  bijective x hx := by
    have h0 : ∀ k, Complex.I * x k ≠ 0 := fun k => by
      rw [Subsingleton.elim k 0]
      exact mul_ne_zero Complex.I_ne_zero (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero))
    exact (isFrame_scaling h0).bijective 0 ⟨0, fun _ => rfl, map_zero _⟩
  map_I_smul x hx v := funext fun k => by
    show Complex.I * x k * (Complex.I * v k) = Complex.I * (Complex.I * x k * v k)
    ring
  image_realVectors x hx := (tangentVectors_circle hx).symm
  contMDiffOn c s hc hs v := contMDiffOn_field (V := fun x k => Complex.I * x k * v k)
    (contDiff_pi.2 fun k => by fun_prop) hc

/-- The constant frame `1` is no frame of the circle. -/
theorem not_isFrame_circle :
    ¬ IsFrame flat {x : Fin 1 → ℂ | ‖x 0‖ = 1} fun _ => ContinuousLinearMap.id ℝ (Fin 1 → ℂ) :=
  fun h => by
  have h1 : (1 : Fin 1 → ℂ) ∈ tangentVectors {x : Fin 1 → ℂ | ‖x 0‖ = 1} 1 := by
    rw [← h.image_realVectors 1 (by simp)]
    exact ⟨1, fun _ => by simp, rfl⟩
  rw [tangentVectors_circle (by simp)] at h1
  obtain ⟨r, hr, h2⟩ := h1
  have h3 := congrArg Complex.re (congrFun h2 0)
  simp [hr 0] at h3

/-- The first complex coordinate line of `ℂ²`. -/
noncomputable def complexLine : Submodule ℝ (Fin 2 → ℂ) :=
  LinearMap.ker (LinearMap.proj 1)

/-- **Complex lines** have no frame. -/
theorem not_isFrame_complexLine (Φ : (Fin 2 → ℂ) → (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)) :
    ¬ IsFrame flat (complexLine : Set (Fin 2 → ℂ)) Φ := fun h => by
  have h0 := tangentVectors_submodule complexLine (zero_mem _)
  have h1 := eq_zero_of_mem_of_mem h (x := 0) (zero_mem _) (v := Pi.single 0 1)
    (by rw [h0]; simp [complexLine]) (by
      rw [h0]
      show Complex.I • (Pi.single 0 1 : Fin 2 → ℂ) 1 = 0
      simp)
  simpa using congrFun h1 0

/-- **A point** of the plane is too small to have a frame. -/
theorem not_isFrame_point :
    ¬ IsFrame (fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) ({0} : Set (Fin 1 → ℂ))
      fun _ => 0 := fun h => by
  have := (h.bijective 0 rfl).1 (a₁ := 0) (a₂ := 1) rfl
  simpa using congrFun this 0

/-- The identity is no frame of the real line for the opposite complex structure. -/
theorem not_isFrame_opposite :
    ¬ IsFrame (fun _ => -Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) (realVectors 1)
      fun _ => ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := fun h => by
  have h1 : Complex.I • (1 : Fin 1 → ℂ) = -Complex.I • 1 := h.map_I_smul 0 (fun _ => rfl) 1
  have h2 := congrArg Complex.im (congrFun h1 0)
  norm_num at h2

/-- The vector `i` is no frame of the real line, as it is normal to the line. -/
theorem not_isFrame_normal :
    ¬ IsFrame (fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) (realVectors 1)
      fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := fun h => by
  have h1 : Complex.I • (1 : Fin 1 → ℂ) ∈ tangentVectors (realVectors 1) 0 := by
    rw [← h.image_realVectors 0 fun _ => rfl]
    exact ⟨1, fun _ => by simp, rfl⟩
  rw [tangentVectors_realVectors fun _ => rfl] at h1
  simpa using h1 0

/-- A frame of the real line may not jump. -/
theorem not_isFrame_jump :
    ¬ IsFrame (fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) (realVectors 1)
      fun x => (if (x 0).re < 0 then -1 else 1 : ℝ) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) :=
  fun h => by
  have h1 := h.contMDiffOn (fun t _ => t) univ
    (contMDiff_iff_contDiff.2 (contDiff_pi.2 fun _ => Complex.ofRealCLM.contDiff)).contMDiffOn
    (fun t _ _ => Complex.ofReal_im t) 1
  have h2 := (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
    𝓘(ℝ, Fin 1 → ℂ)).continuous.comp (contMDiffOn_univ.1 h1).continuous))
  have h3 : Continuous fun t : ℝ => if t < 0 then (-1 : ℝ) else 1 := by
    have := Complex.continuous_re.comp ((continuous_apply 0).comp h2)
    refine this.congr fun t => ?_
    show ((if t < 0 then (-1 : ℝ) else 1) • (1 : ℂ)).re = _
    split_ifs <;> simp
  have h4 := (h3.tendsto 0).eventually
    (lt_mem_nhds (by norm_num : (0 : ℝ) < if (0 : ℝ) < 0 then -1 else 1))
  obtain ⟨t, ht, ht'⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  rw [if_pos ht'] at ht
  norm_num at ht

end Published2.TotallyRealFrame.Sanity
