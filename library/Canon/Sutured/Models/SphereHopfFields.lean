/-
Fields on the 3-sphere that are homotopic off a point but not on the whole sphere.
-/
import Canon.Lemmas.Brouwer.HopfMap
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sphere
import Canon.Sutured.Spinc
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hopf fields of the 3-sphere

On the 3-sphere, with the empty decoration, a vector `w` at the unit quaternion `q` is the same as
the imaginary quaternion `q̄ w`.  The field of the constant `i` and the field of the Hopf map
`q ↦ q̄ i q` are homotopic through fields without zeros off any point, as the sphere without the
point contracts, and are not homotopic on the whole sphere, as the Hopf map is essential.

## Main results

* `Sutured.Test.SphereHopfFields.exists_spinc_mk_eq_not_homotopic`: one `Spin^c` structure with
  two fields that are not homotopic.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Metric Manifold

noncomputable section

namespace Sutured.Test.SphereHopfFields

/-- Four-space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Four-space has dimension four. -/
theorem fact_finrank_four : Fact (Module.finrank ℝ E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_four

/-- The 3-sphere, charted over the half-space. -/
abbrev ThreeSphere : Type :=
  OverHalfSpace 3 (sphere (0 : E4) 1)

/-- The empty decoration of the 3-sphere. -/
def sutured : SuturedManifold (OverHalfSpace.orientation 3 (sphereOrientation 3)) where
  numAnnuli := 0
  collar i := i.elim0
  collar_isEmbedding i := i.elim0
  collar_subset i := i.elim0
  collar_disjoint i := i.elim0
  tori := ∅
  rPlus := ∅
  rMinus := ∅
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_empty
  isClosed_rMinus := isClosed_empty
  disjoint_rPlus_rMinus := disjoint_empty _
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar i := i.elim0
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    simp
  mem_rPlus_iff i := i.elim0
  mem_rMinus_iff i := i.elim0
  positive i := i.elim0

/-- The identity of the sphere. -/
def toSphere : ThreeSphere ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ sphere (0 : E4) 1 :=
  (OverHalfSpace.diffeomorph 3 (sphere (0 : E4) 1) ∞).symm

/-- A point of the sphere in four-space. -/
def vec (p : ThreeSphere) : E4 :=
  (toSphere p : E4)

/-- Four-space as the quaternions. -/
def quatEquiv : E4 ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm

/-- The point with a given unit quaternion. -/
def point (q : sphere (0 : ℍ[ℝ]) 1) : ThreeSphere :=
  toSphere.symm ⟨quatEquiv.symm q, by
    simpa only [mem_sphere_zero_iff_norm, quatEquiv.symm.norm_map] using q.2⟩

theorem quat_point (q : sphere (0 : ℍ[ℝ]) 1) : quatEquiv (vec (point q)) = q := by
  simp [vec, point]

theorem continuous_point : Continuous point :=
  toSphere.symm.continuous.comp
    ((quatEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _)

theorem norm_quat (p : ThreeSphere) : ‖quatEquiv (vec p)‖ = 1 := by
  rw [quatEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.1 (toSphere p).2

theorem star_quat_mul (p : ThreeSphere) : star (quatEquiv (vec p)) * quatEquiv (vec p) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_quat]
  norm_num

theorem contMDiff_vec : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E4) ∞ vec :=
  contMDiff_coe_sphere.comp toSphere.contMDiff

/-- The imaginary quaternion `q̄ w` of the vector `w` at `q`. -/
def spatial (p : ThreeSphere) (w : TangentSpace (𝓡∂ 3) p) : ℍ[ℝ] :=
  star (quatEquiv (vec p)) * quatEquiv (mvfderiv (𝓡∂ 3) vec p w)

theorem spatial_re (p : ThreeSphere) (w : TangentSpace (𝓡∂ 3) p) : (spatial p w).re = 0 := by
  have hT : MDifferentiableAt (𝓡∂ 3) (𝓡 3) toSphere p :=
    (toSphere.contMDiff p).mdifferentiableAt (by simp)
  have ha : mvfderiv (𝓡∂ 3) vec p w = mvfderiv (𝓡 3) (Subtype.val : sphere (0 : E4) 1 → E4)
      (toSphere p) (mfderiv (𝓡∂ 3) (𝓡 3) toSphere p w) :=
    (congrArg (NormedSpace.fromTangentSpace (vec p))
      (mfderiv_comp_apply (g := (Subtype.val : sphere (0 : E4) 1 → E4)) p
        ((contMDiff_coe_sphere (m := ∞) (E := E4) (n := 3) _).mdifferentiableAt (by simp)) hT w) :)
  have h : ⟪vec p, mvfderiv (𝓡∂ 3) vec p w⟫ = 0 := by
    rw [ha]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
      ((range_mvfderiv_subtypeVal (E := E4) (n := 3) (toSphere p)).le ⟨_, rfl⟩)
  rw [← quatEquiv.inner_map_map, Quaternion.inner_def] at h
  rw [spatial]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] at h ⊢
  linarith

theorem spatial_ne_zero {p : ThreeSphere} {w : TangentSpace (𝓡∂ 3) p} (hw : w ≠ 0) :
    spatial p w ≠ 0 := by
  intro h
  have hq : star (quatEquiv (vec p)) ≠ 0 := fun hq => by
    have := congrArg norm hq
    rw [norm_star, norm_quat, norm_zero] at this
    exact one_ne_zero this
  have hd : mvfderiv (𝓡∂ 3) vec p w = 0 :=
    quatEquiv.toLinearEquiv.map_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_left hq)
  have hT : MDifferentiableAt (𝓡∂ 3) (𝓡 3) toSphere p :=
    (toSphere.contMDiff p).mdifferentiableAt (by simp)
  have ha : mvfderiv (𝓡∂ 3) vec p w = mvfderiv (𝓡 3) (Subtype.val : sphere (0 : E4) 1 → E4)
      (toSphere p) (mfderiv (𝓡∂ 3) (𝓡 3) toSphere p w) :=
    (congrArg (NormedSpace.fromTangentSpace (vec p))
      (mfderiv_comp_apply (g := (Subtype.val : sphere (0 : E4) 1 → E4)) p
        ((contMDiff_coe_sphere (m := ∞) (E := E4) (n := 3) _).mdifferentiableAt (by simp)) hT w) :)
  have h0 := (injective_iff_map_eq_zero _).1
    (injective_mvfderiv_subtypeVal_sphere (E := E4) (n := 3) (toSphere p)) _ (ha.symm.trans hd)
  exact hw ((toSphere.mfderivToContinuousLinearEquiv (by simp) p).injective
    (h0.trans (map_zero _).symm))

theorem continuousOn_spatial {X : Type*} [TopologicalSpace X] {A : Set X}
    {b : X → ThreeSphere} {w : ∀ x, TangentSpace (𝓡∂ 3) (b x)}
    (hw : ContinuousOn (fun x => (⟨b x, w x⟩ : TangentBundle (𝓡∂ 3) ThreeSphere)) A) :
    ContinuousOn (fun x => spatial (b x) (w x)) A := by
  have hb : ContinuousOn b A :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡∂ 3) : ThreeSphere → Type _)).comp_continuousOn hw
  have hd : ContinuousOn (fun x => mvfderiv (𝓡∂ 3) vec (b x) (w x)) A :=
    ((continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E4)).continuous.comp
      (contMDiff_vec.continuous_tangentMap (by simp)))).comp_continuousOn hw :)
  exact (continuous_star.comp_continuousOn (quatEquiv.continuous.comp_continuousOn
    (contMDiff_vec.continuous.comp_continuousOn hb))).mul
      (quatEquiv.continuous.comp_continuousOn hd)

variable {u : ℍ[ℝ]}

theorem norm_cos_add_sin (hr : u.re = 0) (hn : Quaternion.normSq u = 1) (t : ℝ) :
    ‖Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • u‖ = 1 := by
  rw [← mul_self_inj (norm_nonneg _) zero_le_one, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  rw [Quaternion.normSq_def', hr] at hn
  simp [hr]
  linear_combination (Real.sin t) ^ 2 * hn + Real.sin_sq_add_cos_sq t

/-- The great circle through a point in the direction of `q u`. -/
def turn (hr : u.re = 0) (hn : Quaternion.normSq u = 1) (a : ℝ × ThreeSphere) : ThreeSphere :=
  toSphere.symm ⟨Real.cos a.1 • vec a.2 +
      Real.sin a.1 • quatEquiv.symm (quatEquiv (vec a.2) * u), by
    rw [mem_sphere_zero_iff_norm, ← quatEquiv.norm_map, map_add, map_smul, map_smul,
      quatEquiv.apply_symm_apply,
      show Real.cos a.1 • quatEquiv (vec a.2) + Real.sin a.1 • (quatEquiv (vec a.2) * u) =
        quatEquiv (vec a.2) * (Real.cos a.1 • 1 + Real.sin a.1 • u) by
          rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one],
      norm_mul, norm_quat, norm_cos_add_sin hr hn, mul_one]⟩

/-- The velocity of the great circles. -/
def frameField (hr : u.re = 0) (hn : Quaternion.normSq u = 1) (p : ThreeSphere) :
    TangentSpace (𝓡∂ 3) p :=
  (tangentMap (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) (turn hr hn)
    ⟨(0, p), ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))⟩).2

theorem turn_zero (hr : u.re = 0) (hn : Quaternion.normSq u = 1) (p : ThreeSphere) :
    turn hr hn (0, p) = p :=
  toSphere.injective (Subtype.ext (by simp [turn, vec]))

theorem contMDiff_turn (hr : u.re = 0) (hn : Quaternion.normSq u = 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (turn hr hn) := by
  have hL : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ fun v => quatEquiv.symm (quatEquiv v * u) :=
    (quatEquiv.symm.toContinuousLinearEquiv.contDiff.comp
      (quatEquiv.toContinuousLinearEquiv.contDiff.mul contDiff_const)).contMDiff
  have hv := contMDiff_vec.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡∂ 3) (M := ℝ)
    (N := ThreeSphere) (n := ∞))
  exact toSphere.symm.contMDiff.comp (ContMDiff.codRestrict_sphere
    (((Real.contDiff_cos.contMDiff.comp contMDiff_fst).smul hv).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_fst).smul (hL.comp hv))) _)

theorem continuous_frameField (hr : u.re = 0) (hn : Quaternion.normSq u = 1) :
    Continuous fun p => (⟨p, frameField hr hn p⟩ : TangentBundle (𝓡∂ 3) ThreeSphere) := by
  have hz : Continuous fun p : ThreeSphere =>
      (⟨p, 0⟩ : TangentBundle (𝓡∂ 3) ThreeSphere) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 3) : ThreeSphere → Type _)
      (IB := 𝓡∂ 3) (n := ∞)).continuous
  have h := ((contMDiff_turn hr hn).continuous_tangentMap (by simp)).comp
    ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 3) (M := ℝ)
      (M' := ThreeSphere) (n := ∞)).continuous.comp
        (Continuous.prodMk (continuous_const (y := (⟨0, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))) hz))
  exact h.congr fun p => Bundle.TotalSpace.ext (turn_zero hr hn p) HEq.rfl

theorem spatial_frameField (hr : u.re = 0) (hn : Quaternion.normSq u = 1) (p : ThreeSphere) :
    spatial p (frameField hr hn p) = u := by
  have hd := ((contMDiff_vec (turn hr hn (0, p))).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (0 : ℝ) (((contMDiff_turn hr hn (0, p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
      ((hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const p (0 : ℝ))))
  have he : mvfderiv (𝓡∂ 3) vec p (frameField hr hn p) =
      deriv (fun t : ℝ => vec (turn hr hn (t, p))) 0 := by
    have e : fderiv ℝ (fun t : ℝ => vec (turn hr hn (t, p))) 0 (1 : ℝ) =
        deriv (fun t : ℝ => vec (turn hr hn (t, p))) 0 := fderiv_apply_one_eq_deriv
    rw [← e, ← mfderiv_eq_fderiv]
    refine Eq.trans ?_ (congrArg (fun L => L (1 : ℝ)) hd.mfderiv).symm
    rw [turn_zero]
    rfl
  have hf : (fun t : ℝ => vec (turn hr hn (t, p))) = fun t =>
      Real.cos t • vec p + Real.sin t • quatEquiv.symm (quatEquiv (vec p) * u) := by
    funext t
    simp [turn, vec]
  have h1 := ((Real.hasDerivAt_cos 0).smul_const (vec p)).add
    ((Real.hasDerivAt_sin 0).smul_const (quatEquiv.symm (quatEquiv (vec p) * u)))
  rw [Real.sin_zero, neg_zero, Real.cos_zero, zero_smul, zero_add, one_smul] at h1
  rw [spatial, he, hf, (h1.congr_of_eventuallyEq (f₁ := fun t => Real.cos t • vec p +
    Real.sin t • quatEquiv.symm (quatEquiv (vec p) * u)) (.of_forall fun _ => rfl)).deriv, quatEquiv.apply_symm_apply, ← mul_assoc, star_quat_mul,
    one_mul]

/-- The quaternion `i`. -/
def unitI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def unitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The quaternion `k`. -/
def unitK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

theorem normSq_units :
    Quaternion.normSq unitI = 1 ∧ Quaternion.normSq unitJ = 1 ∧ Quaternion.normSq unitK = 1 :=
  ⟨by rw [Quaternion.normSq_def']; norm_num [unitI],
    by rw [Quaternion.normSq_def']; norm_num [unitJ],
    by rw [Quaternion.normSq_def']; norm_num [unitK]⟩

/-- The vector at `p` whose quaternion is the imaginary part of `a`. -/
def lift (p : ThreeSphere) (a : ℍ[ℝ]) : TangentSpace (𝓡∂ 3) p :=
  a.imI • frameField (u := unitI) rfl normSq_units.1 p +
    (a.imJ • frameField (u := unitJ) rfl normSq_units.2.1 p +
      a.imK • frameField (u := unitK) rfl normSq_units.2.2 p)

theorem spatial_lift (p : ThreeSphere) {a : ℍ[ℝ]} (ha : a.re = 0) : spatial p (lift p a) = a := by
  have h : ∀ w w' : TangentSpace (𝓡∂ 3) p, ∀ c : ℝ,
      spatial p (c • w + w') = c • spatial p w + spatial p w' := fun w w' c => by
    simp only [spatial, map_add, map_smul, mul_add, mul_smul_comm]
  have h' : ∀ w : TangentSpace (𝓡∂ 3) p, ∀ c : ℝ, spatial p (c • w) = c • spatial p w :=
    fun w c => by simp only [spatial, map_smul, mul_smul_comm]
  rw [lift, h, h, h']
  erw [spatial_frameField (u := unitI), spatial_frameField (u := unitJ),
    spatial_frameField (u := unitK)]
  ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul] <;>
    norm_num [ha, unitI, unitJ, unitK]

theorem lift_ne_zero (p : ThreeSphere) {a : ℍ[ℝ]} (ha : a.re = 0) (h : a ≠ 0) : lift p a ≠ 0 :=
  fun h0 => h (by rw [← spatial_lift p ha, h0, spatial, map_zero, map_zero, mul_zero])

theorem continuousOn_lift {X : Type*} [TopologicalSpace X] {A : Set X} {b : X → ThreeSphere}
    {a : X → ℍ[ℝ]} (hb : ContinuousOn b A) (ha : ContinuousOn a A) :
    ContinuousOn (fun x => (⟨b x, lift (b x) (a x)⟩ : TangentBundle (𝓡∂ 3) ThreeSphere)) A := by
  rw [continuousOn_iff_continuous_domRestrict] at hb ha ⊢
  have hw : ∀ {u : ℍ[ℝ]} (hr : u.re = 0) (hn : Quaternion.normSq u = 1), Continuous fun x : A =>
      (⟨b x, frameField hr hn (b x)⟩ : TangentBundle (𝓡∂ 3) ThreeSphere) :=
    fun hr hn => (continuous_frameField hr hn).comp hb
  have h := Manifold.continuous_tangent_smul_add_smul (p := fun x : A => b x)
    (hw (u := unitI) rfl normSq_units.1)
    (Manifold.continuous_tangent_smul_add_smul (p := fun x : A => b x)
      (hw (u := unitJ) rfl normSq_units.2.1)
      (hw (u := unitK) rfl normSq_units.2.2)
      (Quaternion.continuous_imJ.comp ha) (Quaternion.continuous_imK.comp ha))
    (Quaternion.continuous_imI.comp ha) (continuous_const (y := (1 : ℝ)))
  refine h.congr fun x => ?_
  simp only [one_smul]
  rfl

/-- The Hopf map, on all quaternions. -/
def hopf (q : ℍ[ℝ]) : ℍ[ℝ] :=
  star q * unitI * q

theorem hopf_re (q : ℍ[ℝ]) : (hopf q).re = 0 := by
  have e : unitI.re = 0 ∧ unitI.imI = 1 ∧ unitI.imJ = 0 ∧ unitI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [hopf, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, e.1, e.2.1,
    e.2.2.1, e.2.2.2]
  ring

theorem hopf_ne_zero {q : ℍ[ℝ]} (hq : q ≠ 0) : hopf q ≠ 0 :=
  mul_ne_zero (mul_ne_zero (star_ne_zero.2 hq)
    fun h => one_ne_zero (α := ℝ) (congrArg (fun w : ℍ[ℝ] => w.imI) h)) hq

theorem hopf_one : hopf 1 = unitI := by
  simp [hopf]

theorem continuous_hopf : Continuous hopf :=
  (continuous_star.mul continuous_const).mul continuous_id

theorem isBoundaryVector (p : ThreeSphere) (w : TangentSpace (𝓡∂ 3) p) :
    sutured.IsBoundaryVector p w :=
  ⟨fun h => h.1.elim, fun h => h.1.elim, fun i => i.elim0⟩

/-- The field of the Hopf map of `f p` is compatible when `f` has no zeros. -/
theorem isBoundaryCompatible_lift {f : ThreeSphere → ℍ[ℝ]} (hf : Continuous f)
    (hne : ∀ p, f p ≠ 0) : sutured.IsBoundaryCompatible fun p => lift p (hopf (f p)) :=
  ⟨continuousOn_univ.1 (continuousOn_lift continuous_id.continuousOn
      (continuous_hopf.comp hf).continuousOn),
    fun p => lift_ne_zero p (hopf_re _) (hopf_ne_zero (hne p)),
    fun p => isBoundaryVector p _, rfl⟩

/-- The field of the constant `i` and the field of the Hopf map are homotopic off any point. -/
theorem areHomologousFields :
    sutured.AreHomologousFields (fun p => lift p (hopf 1))
      fun p => lift p (hopf (quatEquiv (vec p))) := by
  intro x _
  set a := -quatEquiv (vec x)
  have hna : ‖a‖ = 1 := by rw [norm_neg, norm_quat]
  have ha : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; exact zero_ne_one hna
  obtain ⟨γ, hγ⟩ := ((isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]; norm_num)
      (0 : ℍ[ℝ])).joinedIn a⁻¹ (inv_ne_zero ha) 1 one_ne_zero)
  let W : ℝ → ThreeSphere → ℍ[ℝ] := fun t p =>
    (t • quatEquiv (vec p) + (1 - t) • a) * γ.extend t
  have hWc : Continuous fun q : ℝ × ThreeSphere => W q.1 q.2 :=
    ((continuous_fst.smul (quatEquiv.continuous.comp (contMDiff_vec.continuous.comp
      continuous_snd))).add ((continuous_const.sub continuous_fst).smul continuous_const)).mul
        (γ.continuous_extend.comp continuous_fst)
  refine ⟨fun t p => lift p (hopf (W t p)),
    (continuousOn_lift continuous_snd.continuousOn (continuous_hopf.comp hWc).continuousOn),
    fun t ht p hp => ⟨lift_ne_zero p (hopf_re _) (hopf_ne_zero (mul_ne_zero (fun h => ?_) ?_)),
      isBoundaryVector p _⟩,
    fun p _ => ⟨by simp [W, mul_inv_cancel₀ ha], by simp [W]⟩⟩
  · have h1 : t • quatEquiv (vec p) = (1 - t) • quatEquiv (vec x) := by
      simpa [a, add_neg_eq_zero] using h
    have h2 := congrArg norm h1
    rw [norm_smul, norm_smul, norm_quat, norm_quat, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.2 ht.2), mul_one, mul_one] at h2
    rw [← h2] at h1
    exact hp.2 (toSphere.injective (Subtype.ext (quatEquiv.injective
      (smul_right_injective ℍ[ℝ] (show t ≠ 0 by linarith) h1))))
  · rw [γ.extend_apply ht]
    exact hγ ⟨t, ht⟩

/-- The two fields are not homotopic through fields without zeros on the whole sphere. -/
theorem not_homotopic :
    ¬ ∃ F : ℝ → ∀ y : ThreeSphere, TangentSpace (𝓡∂ 3) y,
      ContinuousOn (fun p : ℝ × ThreeSphere => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) ThreeSphere))
        (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, F t y ≠ 0) ∧
      ∀ y, F 0 y = lift y (hopf 1) ∧ F 1 y = lift y (hopf (quatEquiv (vec y))) := by
  rintro ⟨F, hF, hne, h01⟩
  refine Brouwer.not_homotopic_hopf_const (fun z => spatial (point z.2) (F z.1 (point z.2)))
    ((continuousOn_spatial hF).comp_continuous
      (f := fun z : unitInterval × sphere (0 : ℍ[ℝ]) 1 => ((z.1 : ℝ), point z.2))
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_point.comp continuous_snd))
      fun z => ⟨z.1.2, mem_univ _⟩)
    (fun z => spatial_re _ _) (fun z => spatial_ne_zero (hne _ z.1.2 _)) (fun q => ?_) fun q => ?_
  · simp only [Icc.coe_zero, (h01 _).1]
    rw [spatial_lift _ (hopf_re _), hopf_one]
    rfl
  · simp only [Icc.coe_one, (h01 _).2]
    rw [spatial_lift _ (hopf_re _), quat_point]
    rfl

/-- Homotopy off a point is weaker than homotopy: one structure of a connected sutured manifold
has two fields that no homotopy of fields with the boundary condition and without zeros joins on
the whole manifold. -/
theorem exists_spinc_mk_eq_not_homotopic :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (u v : ∀ x : X, TangentSpace (𝓡∂ 3) x) (hu : γ.IsBoundaryCompatible u)
      (hv : γ.IsBoundaryCompatible v),
        SuturedManifold.Spinc.mk γ u hu = SuturedManifold.Spinc.mk γ v hv ∧
          ¬ ∃ F : ℝ → ∀ y : X, TangentSpace (𝓡∂ 3) y,
            ContinuousOn (fun p : ℝ × X => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) X))
              (Icc 0 1 ×ˢ univ) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) ∧
            ∀ y, F 0 y = u y ∧ F 1 y = v y := by
  have hc : ConnectedSpace (sphere (0 : E4) 1) := Subtype.connectedSpace (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have hu := isBoundaryCompatible_lift continuous_const fun _ : ThreeSphere => one_ne_zero
  have hv := isBoundaryCompatible_lift (quatEquiv.continuous.comp contMDiff_vec.continuous)
    fun p => norm_ne_zero_iff.1 (by rw [Function.comp_apply, norm_quat]; exact one_ne_zero)
  refine ⟨ThreeSphere, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    toSphere.symm.toHomeomorph.surjective.connectedSpace toSphere.symm.continuous,
    _, sutured, _, _, hu, hv, Quot.sound areHomologousFields, ?_⟩
  rintro ⟨F, hF, hne, h01⟩
  exact not_homotopic ⟨F, hF, fun t ht y => (hne t ht y).1, h01⟩

end Sutured.Test.SphereHopfFields
