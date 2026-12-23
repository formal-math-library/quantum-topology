/-
Tests for the projective line in real projective three-space.
-/
import Canon.Published3.Knot.ProjectiveLine
import Canon.Manifold3.LensSpaceProjection.Sanity
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Tests for `Published3.projectiveLine`

* The knot is the image of the great circle `w = 0`, and this circle is its whole preimage.  The
  parameter is twice the angle along the circle.
* Example: every manifold that is real projective three-space contains projective lines.
* The line is a core of one of the two solid tori that make up projective space.
* The line is not contractible: it represents the generator of the fundamental group, which has two
  elements.
* The choices do not matter up to diffeomorphism: the line covered by any other great circle is the
  image of this one under a diffeomorphism of projective space, and two projections of the sphere
  give lines that differ by a diffeomorphism.
-/

noncomputable section

namespace Published3.ProjectiveLineSanity

open Metric Set Topology
open scoped Manifold ContDiff

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

/-- The points `(e^{iθ}, 0)` are the points of the sphere with `w = 0`. -/
theorem range_greatCirclePoint :
    range greatCirclePoint =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rw [range_subset_iff]
    intro t
    simp [greatCirclePoint]
  · have hx' : (x : EuclideanSpace ℂ (Fin 2)) 1 = 0 := hx
    have h1 := Manifold3.ComplexSphere.norm_sq_add x
    rw [hx', norm_zero, zero_pow two_ne_zero, add_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _)
      two_ne_zero] at h1
    refine ⟨((x : EuclideanSpace ℂ (Fin 2)) 0).arg, Subtype.ext (PiLp.ext fun i => ?_)⟩
    have h2 := Complex.norm_mul_exp_arg_mul_I ((x : EuclideanSpace ℂ (Fin 2)) 0)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    fin_cases i
    · simpa [greatCirclePoint] using h2
    · simpa [greatCirclePoint] using hx'.symm

/-- The knot is the image of the great circle `w = 0`. -/
theorem carrier_projectiveLine (h : Manifold3.IsLensSpaceProjection I 2 1 π) :
    (projectiveLine h).carrier = π '' {x | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} := by
  rw [← range_greatCirclePoint, ← range_comp, Knot.Link.carrier]
  refine (ciSup_unique (s := fun i => range (projectiveLine h i))).trans ?_
  exact Function.Surjective.range_comp (fun s => ⟨2 * s, by ring⟩ : Function.Surjective
    fun t : ℝ => t / 2) (π ∘ greatCirclePoint)

/-- The great circle `w = 0` is the whole preimage of the knot. -/
theorem preimage_carrier_projectiveLine (h : Manifold3.IsLensSpaceProjection I 2 1 π) :
    π ⁻¹' (projectiveLine h).carrier =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} := by
  rw [carrier_projectiveLine, h.preimage_image_setOf_eq_zero]

/-- The point of the great circle with the angle `θ` covers the point of the knot with the parameter
`2θ`. -/
theorem projectiveLine_two_mul (h : Manifold3.IsLensSpaceProjection I 2 1 π)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (θ : ℝ)
    (h0 : (x : EuclideanSpace ℂ (Fin 2)) 0 = Complex.exp (θ * Complex.I))
    (h1 : (x : EuclideanSpace ℂ (Fin 2)) 1 = 0) : projectiveLine h 0 (2 * θ) = π x := by
  refine congrArg π (Subtype.ext (PiLp.ext fun i => ?_))
  fin_cases i <;> simp [greatCirclePoint, h0, h1]

/-- Example. Real projective three-space contains projective lines. -/
theorem exists_projectiveLine (h : Manifold3.IsRealProjectiveSpace I M) :
    ∃ (π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M)
      (h : Manifold3.IsLensSpaceProjection I 2 1 π), (projectiveLine h).carrier.Nonempty := by
  obtain ⟨π, hπ⟩ := Manifold3.IsLensSpaceProjection.Sanity.exists_of_isRealProjectiveSpace h
  exact ⟨π, hπ, projectiveLine hπ 0 0, mem_iUnion.2 ⟨0, mem_range_self _⟩⟩

/-- The projective line is a core of one of the two solid tori that make up projective space. -/
theorem isSolidTorusCore (h : Manifold3.IsLensSpaceProjection I 2 1 π) :
    Manifold3.IsSolidTorusCore
      (π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖})
      (projectiveLine h).carrier := by
  rw [carrier_projectiveLine]
  exact h.isSolidTorusCore two_pos

/-- The projective line is not contractible. -/
theorem mk_ne_one (h : Manifold3.IsLensSpaceProjection I 2 1 π)
    (γ : Path (projectiveLine h 0 0) (projectiveLine h 0 0))
    (hγ : ∀ s : unitInterval, γ s = projectiveLine h 0 (2 * Real.pi * s)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ≠ 1 := by
  intro h1
  have h2 : γ.Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1 h1
  have cov := h.isCoveringMap two_pos
  have hΓ : Continuous fun s : unitInterval => greatCirclePoint (2 * Real.pi * s / 2) :=
    contMDiff_greatCirclePoint_half.continuous.comp (by fun_prop)
  have h3 := cov.liftPath_apply_one_eq_of_homotopicRel h2 (greatCirclePoint (0 / 2)) γ.source rfl
  have h4 := (cov.eq_liftPath_iff' γ.source (Γ := ⟨_, hΓ⟩)).2
    ⟨funext fun s => (hγ s).symm, by simp⟩
  have h5 := (cov.eq_liftPath_iff' (γ := (Path.refl (projectiveLine h 0 0)).toContinuousMap)
    (e := greatCirclePoint (0 / 2)) rfl (Γ := .const _ (greatCirclePoint (0 / 2)))).2 ⟨rfl, rfl⟩
  rw [← h4, ← h5] at h3
  obtain ⟨k, hk⟩ := greatCirclePoint_eq_iff.1 h3
  have hk' : Real.pi * (1 - 2 * k) = 0 := by
    have h01 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h01] at hk
    linarith
  rcases mul_eq_zero.1 hk' with h0 | h0
  · exact Real.pi_ne_zero h0
  · have : (1 : ℤ) - 2 * k = 0 := by exact_mod_cast h0
    omega

/-- The projective line represents the generator of the fundamental group. -/
theorem zpowers_mk (h : Manifold3.IsLensSpaceProjection I 2 1 π)
    (γ : Path (projectiveLine h 0 0) (projectiveLine h 0 0))
    (hγ : ∀ s : unitInterval, γ s = projectiveLine h 0 (2 * Real.pi * s)) :
    Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = ⊤ := by
  have hc := h.card_fundamentalGroup two_pos (projectiveLine h 0 0)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact zpowers_eq_top_of_prime_card hc (mk_ne_one h γ hγ)

/-- Two projections of the sphere onto projective space give lines that differ by a
diffeomorphism. -/
theorem exists_diffeomorph {π' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    (h : Manifold3.IsLensSpaceProjection I 2 1 π) (h' : Manifold3.IsLensSpaceProjection I 2 1 π') :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ M, ∀ t, Φ (projectiveLine h 0 t) = projectiveLine h' 0 t := by
  obtain ⟨Φ, hΦ⟩ := h.exists_diffeomorph h'
  exact ⟨Φ, fun t => hΦ _⟩

/-- Only antipodal points have the same image under the projection. -/
theorem apply_eq_iff (h : Manifold3.IsLensSpaceProjection I 2 1 π)
    (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : π x = π y ↔ y = x ∨ y = -x := by
  rw [h.eq_iff_exists_zpow, Manifold3.ComplexSphere.exists_zpow_iff_eq_or_eq_neg
    Circle.coe_exp_two_pi_div_two odd_one]

/-- The projection of the sphere may be preceded by an isometry of the sphere. -/
theorem comp_isometry (h : Manifold3.IsLensSpaceProjection I 2 1 π)
    (A : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2)) :
    Manifold3.IsLensSpaceProjection I 2 1 (π ∘ Manifold.sphereEquiv A) := by
  let Φ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    { toEquiv := Manifold.sphereEquiv A
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv A).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top }
  refine ⟨fun x => (Φ.isLocalDiffeomorph x).comp I M (h.1 (Φ x)),
    h.2.1.comp (Manifold.sphereEquiv A).surjective, fun x y => ?_⟩
  have hneg : -Manifold.sphereEquiv A x = Manifold.sphereEquiv A (-x) := Subtype.ext (by simp)
  rw [Function.comp_apply, Function.comp_apply, apply_eq_iff h, hneg, EmbeddingLike.apply_eq_iff_eq,
    EmbeddingLike.apply_eq_iff_eq, Manifold3.LensSpace.mk_eq_mk_iff,
    Manifold3.ComplexSphere.exists_zpow_iff_eq_or_eq_neg Circle.coe_exp_two_pi_div_two odd_one]

/-- An isometry carries the plane `w = 0` onto any other plane. -/
theorem exists_isometry (V : Submodule ℝ (EuclideanSpace ℂ (Fin 2)))
    (hV : Module.finrank ℝ V = 2) :
    ∃ A : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2), ∀ x, A x ∈ V ↔ x 1 = 0 := by
  let f : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] ℂ :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).restrictScalars ℝ).toLinearMap
  have hf : Function.Surjective f := fun z => ⟨EuclideanSpace.single 1 z, by simp [f]⟩
  have hker : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ V := by
    have h1 := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hf, finrank_top, Complex.finrank_real_complex,
      Manifold3.finrank_real_complexPlane_eq_three_add_one.out] at h1
    omega
  let e : LinearMap.ker f ≃ₗᵢ[ℝ] V :=
    (stdOrthonormalBasis ℝ (LinearMap.ker f)).equiv (stdOrthonormalBasis ℝ V) (finCongr hker)
  let L := V.subtypeₗᵢ.comp e.toLinearIsometry
  have hL : ∀ w : LinearMap.ker f, L.extend w = e w := L.extend_apply
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 : L.extend x = L.extend (e.symm ⟨_, hx⟩) := by
      rw [hL, e.apply_symm_apply]
      rfl
    rw [L.extend.injective h1]
    exact LinearMap.mem_ker.1 (e.symm ⟨_, hx⟩).2
  · have h1 := hL ⟨x, LinearMap.mem_ker.2 hx⟩
    exact h1 ▸ (e ⟨x, _⟩).2

/-- All projective lines are alike: the line covered by the great circle in any plane `V` is the
image of this one under a diffeomorphism of projective space. -/
theorem exists_diffeomorph_plane (h : Manifold3.IsLensSpaceProjection I 2 1 π)
    (V : Submodule ℝ (EuclideanSpace ℂ (Fin 2))) (hV : Module.finrank ℝ V = 2) :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ M,
      Φ '' (projectiveLine h).carrier = π '' {x | (x : EuclideanSpace ℂ (Fin 2)) ∈ V} := by
  obtain ⟨A, hA⟩ := exists_isometry V hV
  obtain ⟨Φ, hΦ⟩ := h.exists_diffeomorph (comp_isometry h A)
  refine ⟨Φ, ?_⟩
  rw [carrier_projectiveLine, image_image]
  simp only [hΦ, Function.comp_apply]
  rw [← image_image π]
  refine congrArg (π '' ·) (Subset.antisymm ?_ fun y hy => ?_)
  · rintro - ⟨x, hx, rfl⟩
    exact (hA x).2 hx
  · obtain ⟨x, rfl⟩ := (Manifold.sphereEquiv A).surjective y
    exact ⟨x, (hA x).1 hy, rfl⟩

end Published3.ProjectiveLineSanity

end
