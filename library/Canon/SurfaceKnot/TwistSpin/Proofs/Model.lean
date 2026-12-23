/-
The twist spin of a trefoil and its model.
-/
import Canon.SurfaceKnot.Basic.Proofs.Equivalent
import Canon.SurfaceKnot.TwistSpin.Proofs.BallIsotopy
import Canon.Lemmas.SurfaceKnot.TwistSpun.ProfileExists
import Canon.SurfaceKnot.TwistSpin.Proofs.BallArc
import Canon.Lemmas.SurfaceKnot.TwistSpun.Outer
import Canon.Lemmas.SurfaceKnot.TwistSpun.SpinDiffeo
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# A model equivalent to the twist spin

The arc of a trefoil is a profile moved by a diffeomorphism supported in the ball, so its twice
twist-spun surface is carried onto that of the profile by the spun diffeomorphism.  A profile of
the other hand is the mirror image in `y = 0`, and its surface is carried onto that of the first
hand by the half turn `(x, y, z, w) ↦ (x, -y, z, -w)`, which reverses the sphere.

## Main results

* `SurfaceKnot.TwistSpun.exists_model`: a twist spin of a trefoil arc with an orientation is
  equivalent to a model with sign one, and its reverse to one with sign minus one.
-/

noncomputable section

open Real Set Metric Filter
open scoped Manifold ContDiff Topology

namespace SurfaceKnot.TwistSpun

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- A surface-knot followed by a diffeomorphism that preserves orientation is equivalent to it. -/
theorem equivalent_of_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M]
    [T2Space M] {K L : SurfaceKnot M} (h : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4)
    (hh : IsOrientationPreserving h) (ho : K.orientation = L.orientation)
    (hf : ∀ u, h (K.toFun u) = L.toFun u) : K.Equivalent L :=
  ⟨h, Diffeomorph.refl _ _ _, hh, ho ▸ Manifold.Orientation.Preserves.id _, funext hf⟩

/-- A linear automorphism of `ℝ⁴` with positive determinant preserves orientation. -/
theorem isOrientationPreserving_of_det_pos (A : E4 ≃L[ℝ] E4) (hA : 0 < (A : E4 →L[ℝ] E4).det) :
    IsOrientationPreserving A.toDiffeomorph := fun x => by
  change 0 < (fderiv ℝ A x).det
  rwa [A.fderiv]

variable {Θ : ℝ → E3 → E3} {γ : ℝ → E3}

/-- A profile moved by a diffeomorphism supported in the ball is a profile for spinning. -/
theorem IsSpinProfile.comp_supported (h : IsSpinProfile γ)
    (hΘ : Manifold.IsSupportedFamily (ball twistCentre 1) Θ) :
    IsSpinProfile fun v => Θ 1 (γ v) := by
  obtain ⟨C, hC, hCO, hid⟩ := hΘ.2.2.2
  have hI : ∀ e ∈ ({π / 3, 2 * π / 3} : Set ℝ), e ∈ Icc 0 π ∧ e ∉ Ioo (π / 3) (2 * π / 3) := by
    rintro e (rfl | rfl) <;> exact ⟨⟨by positivity, by linarith [pi_pos]⟩, by simp⟩
  have hout : ∀ e ∈ Icc 0 π, e ∉ Ioo (π / 3) (2 * π / 3) → ∀ᶠ v in 𝓝 e, Θ 1 (γ v) = γ v :=
    fun e he he' =>
      ((h.contDiff.continuous.tendsto e).eventually (hC.isClosed.isOpen_compl.mem_nhds fun hc =>
        he' ((h.mem_ball_iff e he).1 (hCO hc)))).mono fun v hv => hid 1 _ hv
  refine ⟨(hΘ.contDiff 1).comp h.contDiff, fun v hv e => ?_,
    fun v hv w hw e => h.injOn hv hw ((hΘ.bijective 1).1 e), fun e he => ?_, fun v hv => ?_,
    fun v hv => (hΘ.mem_iff 1 _).trans (h.mem_ball_iff v hv), fun e he => ?_⟩
  · have hd := (((hΘ.contDiff 1).differentiable (by simp) (γ v)).hasFDerivAt.comp_hasDerivAt v
      ((h.contDiff.differentiable (by simp) v).hasDerivAt)).deriv
    exact h.deriv_ne_zero v hv ((hΘ.bijective_fderiv 1 (γ v)).1
      ((hd.symm.trans e).trans (map_zero _).symm))
  · have he' : e ∈ Icc 0 π ∧ e ∉ Ioo (π / 3) (2 * π / 3) := by
      rcases he with rfl | rfl
      · exact ⟨left_mem_Icc.2 pi_pos.le, fun h => by linarith [h.1, pi_pos]⟩
      · exact ⟨right_mem_Icc.2 pi_pos.le, fun h => by linarith [h.2, pi_pos]⟩
    filter_upwards [h.vertical e he, hout e he'.1 he'.2] with v hv hv'
    rw [hv', (hout e he'.1 he'.2).self_of_nhds, hv]
  · show 0 < Θ 1 (γ v) 2
    by_cases hb : γ v ∈ ball twistCentre 1
    · by_contra hle
      exact notMem_ball_of_le_one (le_trans (not_lt.1 hle) zero_le_one) (hΘ.mapsTo 1 hb)
    · rw [hΘ.eq_of_notMem 1 hb]
      exact h.pos v hv
  · filter_upwards [h.axial e he, hout e (hI e he).1 (hI e he).2] with v hv hv'
    rwa [hv']

/-- The coordinate reflection of `ℝ³` in `u₂ = 0`. -/
def sphereReflection : E3 ≃ₗᵢ[ℝ] E3 :=
  (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection

theorem sphereReflection_apply (x : E3) : sphereReflection x = !₂[x 0, x 1, -x 2] := by
  rw [sphereReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left]
  ring

theorem det_sphereReflection_neg :
    LinearMap.det (sphereReflection.toLinearEquiv : E3 →ₗ[ℝ] E3) < 0 := by
  have h := (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h
  exact h.trans_lt (by norm_num)

/-- The reflection of the sphere in `u₂ = 0`. -/
def sphereReflectionDiffeomorph : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 where
  toEquiv := Manifold.sphereEquiv sphereReflection
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv sphereReflection).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv sphereReflection.symm).of_le le_top

/-- The half turn `(x, y, z, w) ↦ (x, -y, z, -w)`. -/
def halfTurn : E4 ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => !₂[a 0, -a 1, a 2, -a 3]
      invFun := fun a => !₂[a 0, -a 1, a 2, -a 3]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r a => by ext i; fin_cases i <;> simp
      left_inv := fun a => by ext i; fin_cases i <;> simp
      right_inv := fun a => by ext i; fin_cases i <;> simp }

theorem halfTurn_apply (a : E4) : halfTurn a = !₂[a 0, -a 1, a 2, -a 3] := rfl

theorem det_halfTurn : (halfTurn : E4 →L[ℝ] E4).det = 1 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (halfTurn : E4 →L[ℝ] E4).toLinearMap =
      Matrix.diagonal ![1, -1, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, halfTurn_apply]
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- The twist-spun point of the mirror image. -/
theorem spunPoint_flipY (γ : ℝ → E3) (θ v : ℝ) :
    spunPoint (fun v => flipY (γ v)) θ v = halfTurn (spunPoint γ (-θ) v) := by
  have hrot : ∀ φ p, axisRotation φ (flipY p) = flipY (axisRotation (-φ) p) := fun φ p => by
    ext i
    fin_cases i <;> simp [axisRotation, flipY]
    ring
  have hs : ∀ q, spinPoint θ (flipY q) = halfTurn (spinPoint (-θ) q) := fun q => by
    ext i
    fin_cases i <;> simp [spinPoint, flipY, halfTurn_apply]
  rw [spunPoint, spunPoint, ← hs, mul_neg]
  congr 1
  by_cases hb : γ v ∈ ball twistCentre 1
  · rw [ballTurn, if_pos (flipY_mem_ball.2 hb), ballTurn, if_pos hb, hrot]
  · rw [ballTurn, if_neg (mt flipY_mem_ball.1 hb), ballTurn, if_neg hb]

/-- A profile's surface is equivalent to that of the mirror image with the opposite orientation. -/
theorem equivalent_flipY (h : IsSpinProfile γ) (h' : IsSpinProfile fun v => flipY (γ v)) :
    (h'.spunKnot (-Manifold.sphereOrientation 2)).Equivalent
      (h.spunKnot (Manifold.sphereOrientation 2)) := by
  refine ⟨halfTurn.toDiffeomorph, sphereReflectionDiffeomorph,
    isOrientationPreserving_of_det_pos _ (det_halfTurn.symm ▸ one_pos), ?_, funext fun u => ?_⟩
  · have h := Manifold.Orientation.preserves_neg_neg_iff.2
      ((Manifold.reverses_sphereEquiv_iff 2 sphereReflection).2 det_sphereReflection_neg)
    rwa [Manifold.Orientation.neg_neg] at h
  · obtain ⟨θ, v, hv, rfl⟩ := exists_spherePoint u
    have hu : sphereReflectionDiffeomorph (spherePoint θ v) =
        spherePoint (-θ) v := Subtype.ext (by
      change sphereReflection (spherePoint θ v : E3) = _
      rw [sphereReflection_apply]
      ext i
      fin_cases i <;> simp [spherePoint])
    change halfTurn (spun (fun v => flipY (γ v)) (spherePoint θ v)) = spun γ _
    rw [h'.spun_spherePoint θ hv, hu, h.spun_spherePoint (-θ) hv, spunPoint_flipY]
    simp [halfTurn_apply]
    ext i
    fin_cases i <;> simp

/-- The twice twist-spun surface of a profile moved in the ball is equivalent to that of the
profile. -/
theorem equivalent_supported (h : IsSpinProfile γ)
    (hΘ : Manifold.IsSupportedFamily (ball twistCentre 1) Θ)
    (h' : IsSpinProfile fun v => Θ 1 (γ v))
    (o : Manifold.Orientation (𝓡 2) S2) :
    (h.spunKnot o).Equivalent (h'.spunKnot o) := by
  obtain ⟨H, hH, hHp⟩ := exists_spinDiffeomorph hΘ
  refine equivalent_of_comp H hH rfl fun u => ?_
  obtain ⟨θ, v, hv, rfl⟩ := exists_spherePoint u
  simp only [IsSpinProfile.spunKnot]
  rw [h.spun_spherePoint θ hv, h'.spun_spherePoint θ hv]
  refine hHp θ (γ v) ?_
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hv with rfl | rfl | hv'
  · exact le_of_eq ((congrArg (fun p : E3 => p 2) (h.vertical 0 (Or.inl rfl)).self_of_nhds).trans
      (by simp)).symm
  · exact le_of_eq ((congrArg (fun p : E3 => p 2) (h.vertical π (Or.inr rfl)).self_of_nhds).trans
      (by simp)).symm
  · exact (h.pos v hv').le

/-- **The model.**  The twice twist spin of an arc with a trefoil as its knot can be oriented so
that it is equivalent to a model with sign one; then its reverse is equivalent to a model with
sign minus one. -/
theorem exists_model (c : TwistSpinArc)
    (hc : c.knot.IsotopicB Knot.leftTrefoil ∨ c.knot.IsotopicB Knot.rightTrefoil) :
    ∃ K L : SurfaceKnot S2, IsTwistSpin 2 c K ∧ IsModel L 1 ∧ IsModel L.reverse (-1) ∧
      K.Equivalent L ∧ K.reverse.Equivalent L.reverse := by
  obtain ⟨γ, hγ⟩ := exists_isProfile c (σ := 1) (one_pow 2)
  obtain ⟨σ, hσ, Θ, hΘ, himg⟩ := exists_supportedFamily_ballArc c hc
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  -- the profile with the hand of the knot, and its orientation
  obtain ⟨η, hη, o, heq⟩ : ∃ η, ∃ hη : IsProfile c σ η, ∃ o,
      (hη.isSpinProfile.spunKnot o).Equivalent
        (hγ.isSpinProfile.spunKnot (Manifold.sphereOrientation 2)) := by
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · exact ⟨γ, hγ, _, Equivalent.refl _⟩
    · exact ⟨_, hγ.flipY_comp, _, equivalent_flipY hγ.isSpinProfile hγ.flipY_comp.isSpinProfile⟩
  have hδ := hη.isSpinProfile.comp_supported hΘ'
  have hKη : (hδ.spunKnot o).Equivalent (hη.isSpinProfile.spunKnot o) :=
    (equivalent_supported hη.isSpinProfile hΘ' hδ o).symm
  -- the coordinates of the model
  set P := modelCoordinates
  have hP : IsOrientationPreserving P.toDiffeomorph :=
    isOrientationPreserving_of_det_pos _ (det_modelCoordinates.symm ▸ one_pos)
  let G := hγ.isSpinProfile.spunKnot (Manifold.sphereOrientation 2)
  let L : SurfaceKnot S2 :=
    { orientation := Manifold.sphereOrientation 2
      toFun := fun u => P (spun γ u)
      contMDiff := P.contDiff.contMDiff.comp G.contMDiff
      injective := P.injective.comp G.injective
      mfderiv_injective := fun a => by
        rw [show (fun u => P (spun γ u)) = ⇑P ∘ G.toFun from rfl,
          mfderiv_comp a (P.differentiableAt.mdifferentiableAt)
            (G.contMDiff.mdifferentiable (by simp) a), mfderiv_eq_fderiv, P.fderiv]
        exact P.injective.comp (G.mfderiv_injective a) }
  have hKL : (hδ.spunKnot o).Equivalent L :=
    hKη.trans (heq.trans (equivalent_of_comp P.toDiffeomorph hP rfl fun _ => rfl))
  refine ⟨hδ.spunKnot o, L, ?_, ⟨Or.inl rfl, ?_, IsProfile.toFun_sheetPoint L hγ rfl, hγ.outer L rfl⟩,
    ⟨Or.inr rfl, ?_, IsProfile.toFun_sheetPoint L hγ rfl, hγ.outer L rfl⟩, hKL, hKL.reverse⟩
  · -- the surface is swept out by the arc
    have hset : (fun v => Θ' 1 (η v)) '' Icc 0 π = c.knot 0 '' Icc 0 π := by
      have h1 : Θ' 1 '' (ballArc σ '' Icc (-1) 1) = c.knot 0 '' Icc (π / 3) (2 * π / 3) := by
        rw [← himg, image_image, image_congr fun x _ => (hinv 1 x).1, image_id']
      have h2 : Θ' 1 '' (c.knot 0 '' (Icc 0 π \ window)) = c.knot 0 '' (Icc 0 π \ window) := by
        rw [image_image]
        exact image_congr fun v hv => hΘ'.eq_of_notMem 1 (c.not_mem_ball v hv)
      rw [← image_image (g := Θ' 1), hη.image_eq, image_union, h1, h2, ← image_union]
      congr 1
      refine Subset.antisymm (union_subset sdiff_subset
        (Icc_subset_Icc (by positivity) (by linarith [pi_pos]))) fun v hv => ?_
      by_cases hw : v ∈ window
      · exact Or.inr (Ioo_subset_Icc_self hw)
      · exact Or.inl ⟨hv, hw⟩
    have key : ∀ f : ℝ → E3, (fun q : ℝ × ℝ => spinPoint q.1 (ballTurn (2 * q.1) (f q.2))) ''
        (univ ×ˢ Icc 0 π) = (fun q : ℝ × E3 => spinPoint q.1 (ballTurn (2 * q.1) q.2)) ''
          (univ ×ˢ (f '' Icc 0 π)) := fun f => by
      rw [show univ ×ˢ (f '' Icc 0 π) = Prod.map id f '' (univ ×ˢ Icc (0 : ℝ) π) by
        rw [Set.prodMap_image_prod, image_id], image_image]
      rfl
    simp only [IsTwistSpin, IsSpinProfile.spunKnot]
    show range (spun fun v => Θ' 1 (η v)) =
      (fun q : ℝ × ℝ => spinPoint q.1 (ballTurn (((2 : ℤ) : ℝ) * q.1) (c.knot 0 q.2))) ''
        (univ ×ˢ Icc 0 π)
    have h2 : ((2 : ℤ) : ℝ) = 2 := Int.cast_two
    rw [hδ.range_spun, h2]
    simp only [spunPoint]
    rw [key (fun v => Θ' 1 (η v)), key (c.knot 0), hset]
  · simp [L, signedOrientation]
  · simp [L, signedOrientation, SurfaceKnot.reverse]

end SurfaceKnot.TwistSpun

end
