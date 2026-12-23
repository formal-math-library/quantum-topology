/-
Tests for orientation-preserving maps in the topological category.
-/
import Canon.Topology.OrientationPreserving
import Canon.Lemmas.Topology.ConeExtension
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.PlanarLocalDegree
import Canon.Lemmas.Topology.PlanarSignConstant
import Canon.Lemmas.Topology.SphereIsotopyOrientation
import Canon.Lemmas.Topology.SphereSmoothOrientation
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Module

/-!
# Tests for orientation-preserving continuous maps

* Examples for `IsOrientationPreservingAt`: the identity, translations, homotheties of positive
  ratio, the cube on the real line (no derivative is needed), rotations (linear isometries of
  determinant one), multiplication by a nonzero complex number, the map `y ↦ -y` in even
  dimensions.
* Non-examples: constant maps, the map `y ↦ -y` in odd dimensions, the square and the absolute
  value on the real line, a discontinuous map, reflections in hyperplanes in every dimension,
  complex conjugation, the complex square at its branch point (local degree two).
* Properties: on the real line the notion means increasing through the point; the value at the
  point is isolated; the map is continuous near the point; the notion depends only on the germ;
  composites and local inverses; a linear isometry preserves orientation exactly when its
  determinant is one, a linear map exactly when its determinant is positive, and a linear map
  fixing a hyperplane pointwise exactly when it multiplies the transverse direction by a positive
  factor, and the linear automorphisms of this kind form a group isomorphic to the semidirect
  product of the hyperplane with the positive reals; a differentiable map preserves orientation
  where its derivative has positive determinant and does not where the determinant is negative;
  holomorphic functions preserve orientation where the derivative does not vanish, for instance
  the Möbius maps `w ↦ (a w + b) / (c w + d)` with real coefficients and `a d - b c > 0` on the
  upper half-plane; in the plane the notion means winding number one on small circles, and the
  power map `w ↦ w ^ n` has it at the origin only for `n = 1`; an injective continuous map of an
  open set of the plane has a sign at each point (exactly one of the map and its composite with
  the complex conjugation preserves orientation there), the sign is constant on a connected open
  set, and need not be on a disconnected one; the notion is invariant under conjugation by linear
  homeomorphisms, so it does not depend on the norm.
* Examples for `Sphere.IsOrientationPreserving`: the identity of any subset of a sphere, for
  instance of the complement of a knot in the `3`-sphere or of a closed cap; restrictions of
  rotations, and the homeomorphism that a rotation of the `3`-sphere induces from the complement
  of a set onto the complement of the rotated set; the antipodal map of the `3`-sphere; the end
  of an isotopy of the sphere.
* Non-examples: the restriction of a reflection to a subset with an interior point, the mirror
  image on the complement of a closed subset of the `3`-sphere, the antipodal map of a sphere of
  even dimension, for instance of the `2`-sphere, the exchange of the two points of the
  `0`-sphere.
* Properties: the map of the ambient space used in the definition plays no role; only the
  interior of the domain matters, and on a set without interior points the condition is empty;
  continuity, local injectivity, composites, inverses, restriction; the restriction of a linear
  isometry to a subset with an interior point preserves orientation exactly when the isometry
  has determinant one, and the map `p ↦ A p / ‖A p‖` induced by an invertible linear map `A`
  exactly when `A` has positive determinant; the criterion by the derivative of a radial
  extension.
* Comparison with the smooth notions of the library: for a differentiable map with invertible
  derivative, `IsOrientationPreservingAt` is `Manifold.Orientation.PreservesAt` for a constant
  orientation; for a map between open subsets of the sphere that is differentiable with
  invertible differential, `Sphere.IsOrientationPreserving` is `Manifold.Orientation.PreservesAt`
  at every point for the standard orientation of the sphere, and for diffeomorphisms and linear
  isometries of the sphere it is `Manifold.Orientation.Preserves`.
-/

namespace OrientationPreservingSanity

open Metric Filter Topology Set

section LocalDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Examples -/

/-- The identity preserves orientation at every point. -/
theorem id_preserves (x : E) : IsOrientationPreservingAt (id : E → E) x :=
  isOrientationPreservingAt_id x

/-- The identity of the real line preserves orientation at every point. -/
theorem id_real_preserves (x : ℝ) : IsOrientationPreservingAt (id : ℝ → ℝ) x :=
  isOrientationPreservingAt_id x

/-- Translations preserve orientation at every point. -/
theorem translation_preserves (c x : E) : IsOrientationPreservingAt (fun y : E => y + c) x :=
  isOrientationPreservingAt_add_right c x

/-- A homothety of positive ratio preserves orientation at every point. -/
theorem homothety_preserves {a : ℝ} (ha : 0 < a) (x : E) :
    IsOrientationPreservingAt (fun y : E => a • y) x := by
  refine isOrientationPreservingAt_of_segment one_pos (by fun_prop) fun t ht y hy => ?_
  have h1 : (1 - t) • (a • y - a • x) + t • (y - x) = ((1 - t) * a + t) • (y - x) := by
    rw [← smul_sub, smul_smul, add_smul]
  rw [h1]
  refine smul_ne_zero ?_ (sub_ne_zero.2 hy.2)
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
    simpa using ha.ne'
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) ha.le) h0).ne'

/-- The cube `y ↦ y ^ 3` of the real line preserves orientation at the origin, although its
derivative vanishes there: the notion is topological. -/
theorem cube_preserves : IsOrientationPreservingAt (fun y : ℝ => y ^ 3) 0 := by
  rw [isOrientationPreservingAt_real_iff]
  refine ⟨1, one_pos, by fun_prop, fun y hy => ?_⟩
  have hy0 : y ≠ 0 := hy.2
  have : (y ^ 3 - 0 ^ 3) * (y - 0) = y ^ 4 := by ring
  rw [this]
  positivity

/-! ### Non-examples -/

/-- The map `y ↦ -y` of the real line reverses orientation: it does not preserve orientation at
the origin. -/
theorem neg_real_not_preserves : ¬ IsOrientationPreservingAt (fun y : ℝ => -y) 0 := by
  rw [isOrientationPreservingAt_real_iff]
  rintro ⟨ε, hε, -, hpos⟩
  have h := hpos (ε / 2) ⟨by simp [abs_of_pos hε, hε], (half_pos hε).ne'⟩
  have h2 : (-(ε / 2) - -0) * (ε / 2 - 0) = -(ε / 2) ^ 2 := by ring
  rw [h2] at h
  nlinarith [sq_nonneg (ε / 2)]

/-- The square of the real line folds at the origin: it does not preserve orientation there. -/
theorem sq_not_preserves : ¬ IsOrientationPreservingAt (fun y : ℝ => y ^ 2) 0 := by
  rw [isOrientationPreservingAt_real_iff]
  rintro ⟨ε, hε, -, hpos⟩
  have h := hpos (-(ε / 2)) ⟨by simp [abs_of_pos hε, hε], (neg_neg_of_pos (half_pos hε)).ne⟩
  have h2 : ((-(ε / 2)) ^ 2 - 0 ^ 2) * (-(ε / 2) - 0) = -(ε / 2) ^ 3 := by ring
  rw [h2] at h
  have := pow_pos (half_pos hε) 3
  linarith

/-- The absolute value of the real line does not preserve orientation at the origin. -/
theorem abs_not_preserves : ¬ IsOrientationPreservingAt (fun y : ℝ => |y|) 0 := by
  rw [isOrientationPreservingAt_real_iff]
  rintro ⟨ε, hε, -, hpos⟩
  have h := hpos (-(ε / 2)) ⟨by simp [abs_of_pos hε, hε], (neg_neg_of_pos (half_pos hε)).ne⟩
  rw [abs_neg, abs_of_pos (half_pos hε), abs_zero] at h
  nlinarith [half_pos hε]

/-- A constant map of a space of positive dimension preserves orientation nowhere. -/
theorem const_not_preserves [Nontrivial E] (c x : E) :
    ¬ IsOrientationPreservingAt (fun _ : E => c) x := by
  intro h
  have := Module.punctured_nhds_neBot ℝ E x
  obtain ⟨y, hy⟩ := h.eventually_ne.exists
  exact hy rfl

/-- The sign function of the real line, which is not continuous at the origin, does not preserve
orientation there, although `sign y - sign 0` has the sign of `y`. -/
theorem sign_not_preserves : ¬ IsOrientationPreservingAt Real.sign 0 := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 h.1 (1 / 2) (by norm_num)
  have h1 := hball (x := δ / 2) (by simp [abs_of_pos hδ, hδ])
  rw [Real.sign_of_pos (half_pos hδ), Real.sign_zero, dist_zero_right, norm_one] at h1
  norm_num at h1

/-! ### Properties -/

/-- On the real line, a map preserves orientation at `x` exactly when it is continuous near `x`
and increases through `x`. -/
theorem real_iff (g : ℝ → ℝ) (x : ℝ) :
    IsOrientationPreservingAt g x ↔ ∃ ε : ℝ, 0 < ε ∧ ContinuousOn g (ball x ε) ∧
      ∀ y ∈ ball x ε \ {x}, 0 < (g y - g x) * (y - x) :=
  isOrientationPreservingAt_real_iff

/-- A map that preserves orientation at `x` is continuous at `x`. -/
theorem continuousAt_of_preserves {g : E → E} {x : E} (h : IsOrientationPreservingAt g x) :
    ContinuousAt g x :=
  h.1

/-- A map that preserves orientation at `x` is continuous at all points near `x`. -/
theorem eventually_continuousAt_of_preserves {g : E → E} {x : E}
    (h : IsOrientationPreservingAt g x) : ∀ᶠ y in 𝓝 x, ContinuousAt g y :=
  h.eventually_continuousAt

/-- A map that preserves orientation at `x` takes the value `g x` only at `x`, near `x`. -/
theorem eventually_ne_of_preserves {g : E → E} {x : E} (h : IsOrientationPreservingAt g x) :
    ∀ᶠ y in 𝓝[≠] x, g y ≠ g x :=
  h.eventually_ne

/-- Two maps that agree near `x` preserve orientation at `x` together. -/
theorem preserves_congr {g g' : E → E} {x : E} (hgg' : g =ᶠ[𝓝 x] g') :
    IsOrientationPreservingAt g x ↔ IsOrientationPreservingAt g' x :=
  ⟨fun h => h.congr hgg', fun h => h.congr hgg'.symm⟩

/-- The notion is invariant under translations of the source and of the target. -/
theorem preserves_iff_zero (g : E → E) (x : E) :
    IsOrientationPreservingAt g x ↔ IsOrientationPreservingAt (fun v => g (x + v) - g x) 0 :=
  isOrientationPreservingAt_iff_zero

/-- The notion is invariant under conjugation by a linear homeomorphism onto another normed
space; in particular it does not depend on the norm of the space. -/
theorem preserves_conj_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (L : E ≃L[ℝ] E') (g : E → E) (x : E) :
    IsOrientationPreservingAt (L ∘ g ∘ L.symm) (L x) ↔ IsOrientationPreservingAt g x :=
  isOrientationPreservingAt_conj_iff L

/-- Composites of maps that preserve orientation preserve orientation. -/
theorem comp_preserves {g k : E → E} {x : E} (hk : IsOrientationPreservingAt k (g x))
    (hg : IsOrientationPreservingAt g x) : IsOrientationPreservingAt (k ∘ g) x :=
  hk.comp hg

/-- The inverse of a homeomorphism that preserves orientation at `x` preserves orientation at the
image of `x`. -/
theorem symm_preserves (g : E ≃ₜ E) {x : E} (h : IsOrientationPreservingAt g x) :
    IsOrientationPreservingAt g.symm (g x) :=
  h.of_leftInverse (g.symm_apply_apply x)
    (Eventually.of_forall fun _ => g.symm.continuous.continuousAt)
    (Eventually.of_forall g.apply_symm_apply)

/-- A map that preserves orientation at `x` can be deformed, on every small sphere around `x`, to
the inclusion of the sphere without passing through the centre. -/
theorem exists_sphere_homotopy_of_preserves {g : E → E} {x : E}
    (h : IsOrientationPreservingAt g x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      ∃ F : unitInterval × sphere (0 : E) 1 → E, Continuous F ∧ (∀ p, F p ≠ 0) ∧
        (∀ u, F (0, u) = g (x + r • (u : E)) - g x) ∧ ∀ u, F (1, u) = r • (u : E) :=
  h.exists_sphere_homotopy

end LocalDegree

section Isometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear isometry preserves orientation at a point exactly when its determinant is `1`:
rotations preserve orientation, reflections do not. -/
theorem isometry_preserves_iff (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    IsOrientationPreservingAt R x ↔ LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 :=
  R.isOrientationPreservingAt_iff_det_eq_one x

/-- The reflection in the hyperplane orthogonal to a nonzero vector preserves orientation at no
point, in every dimension. -/
theorem reflection_not_preserves {v : E} (hv : v ≠ 0) (x : E) :
    ¬ IsOrientationPreservingAt (ℝ ∙ v)ᗮ.reflection x := by
  intro h
  have h1 := LinearIsometryEquiv.det_eq_one_of_isOrientationPreservingAt _ h
  rw [SphereDegree.det_reflection_orthogonal_singleton hv] at h1
  norm_num at h1

/-- The mirror image `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of `ℝ⁴` preserves orientation at no
point. -/
theorem mirror_not_preserves {g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hg : ∀ (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4), g y i = if i = 2 then -y i else y i)
    (x : EuclideanSpace ℝ (Fin 4)) : ¬ IsOrientationPreservingAt g x := by
  have e : g = SphereDegree.coordReflection (2 : Fin 4) := by
    funext y
    ext i
    rw [hg, SphereDegree.coordReflection_apply]
  rw [e]
  intro h
  have h1 := LinearIsometryEquiv.det_eq_one_of_isOrientationPreservingAt _ h
  rw [SphereDegree.det_coordReflection] at h1
  norm_num at h1

/-- The map `y ↦ -y` preserves orientation exactly in even dimensions. -/
theorem neg_preserves_iff (x : E) :
    IsOrientationPreservingAt (fun y : E => -y) x ↔ Even (Module.finrank ℝ E) := by
  have h := (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).isOrientationPreservingAt_iff_det_eq_one x
  rw [LinearIsometryEquiv.det_neg] at h
  rw [← neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)]
  exact h

/-- Multiplication by a nonzero complex number preserves orientation at every point of the
plane. -/
theorem complex_mul_preserves {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    IsOrientationPreservingAt (fun w : ℂ => c * w) z := by
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨a, ha⟩ : ∃ a : Circle, (a : ℂ) = c / (‖c‖ : ℂ) := by
    refine ⟨⟨c / (‖c‖ : ℂ), ?_⟩, rfl⟩
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self hn.ne']
  have h1 : IsOrientationPreservingAt (rotation a) z :=
    (rotation a).isOrientationPreservingAt_of_det_eq_one (det_rotation a) z
  have h2 : IsOrientationPreservingAt ((fun w : ℂ => ‖c‖ • w) ∘ rotation a) z :=
    (homothety_preserves hn _).comp h1
  have e : ((fun w : ℂ => ‖c‖ • w) ∘ rotation a) = fun w : ℂ => c * w := by
    funext w
    rw [Function.comp_apply, rotation_apply, ha, Complex.real_smul, ← mul_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')]
  rwa [e] at h2

/-- Complex conjugation does not preserve orientation. -/
theorem complex_conj_not_preserves (z : ℂ) :
    ¬ IsOrientationPreservingAt (fun w : ℂ => (starRingEnd ℂ) w) z := by
  intro h
  have h1 := Complex.conjLIE.det_eq_one_of_isOrientationPreservingAt (x := z) h
  rw [Complex.det_conjLIE] at h1
  norm_num at h1

end Isometry

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear map preserves orientation at a point exactly when its determinant is positive. -/
theorem linear_preserves_iff (L : E →L[ℝ] E) (x : E) :
    IsOrientationPreservingAt L x ↔ 0 < L.det :=
  L.isOrientationPreservingAt_iff_det_pos x

/-- A linear map `L` that fixes pointwise the hyperplane `φ = 0` preserves orientation exactly
when it multiplies the transverse direction by a positive factor: if `φ e = 1`, then in a basis
of the hyperplane followed by `e` the matrix of `L` has the blocks `1`, `V` over `0`, `r`, where
`r = φ (L e)`, and `L` preserves orientation if and only if `r > 0`. -/
theorem linear_fixing_hyperplane_preserves_iff (L : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) {e : E}
    (he : φ e = 1) (hfix : ∀ w, φ w = 0 → L w = w) (x : E) :
    IsOrientationPreservingAt L x ↔ 0 < φ (L e) := by
  have hL : (L : E →ₗ[ℝ] E) = LinearMap.transvection (φ : E →ₗ[ℝ] ℝ) (L e - e) := by
    ext w
    have h0 : φ (w - φ w • e) = 0 := by
      rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self]
    have h1 := hfix _ h0
    rw [map_sub, map_smul] at h1
    rw [LinearMap.transvection.apply]
    show L w = w + φ w • (L e - e)
    rw [eq_add_of_sub_eq h1, smul_sub]
    abel
  have hdet : L.det = φ (L e) := by
    show LinearMap.det (L : E →ₗ[ℝ] E) = _
    rw [hL, LinearMap.transvection.det]
    show 1 + φ (L e - e) = _
    rw [map_sub, he]
    ring
  rw [L.isOrientationPreservingAt_iff_det_pos x, hdet]

/-- The orientation-preserving linear automorphisms of `E` that fix pointwise the hyperplane
`φ = 0` form a subgroup of the group of linear automorphisms, and this subgroup is isomorphic to
the semidirect product of the hyperplane, a group under addition, with the multiplicative group
of positive real numbers, which act on the hyperplane by scalar multiplication. -/
theorem linear_fixing_hyperplane_mulEquiv_semidirectProduct (φ : E →L[ℝ] ℝ) (hφ : φ ≠ 0) :
    ∃ G : Subgroup (E ≃L[ℝ] E),
      (∀ L : E ≃L[ℝ] E, L ∈ G ↔ (∀ w, φ w = 0 → L w = w) ∧ IsOrientationPreservingAt L (0 : E)) ∧
      Nonempty (G ≃* Multiplicative (LinearMap.ker (φ : E →ₗ[ℝ] ℝ)) ⋊[
        (MulAutMultiplicative _).symm.toMonoidHom.comp
          (DistribMulAction.toAddAut (Units.posSubgroup ℝ) (LinearMap.ker (φ : E →ₗ[ℝ] ℝ)))]
        Units.posSubgroup ℝ) := by
  obtain ⟨e, he⟩ : ∃ e, φ e = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
      by_contra h
      exact hφ (ContinuousLinearMap.ext fun v => by_contra fun hv => h ⟨v, hv⟩)
    exact ⟨(φ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  -- a linear map fixing the hyperplane is determined by the image of `e`
  have form : ∀ L : E ≃L[ℝ] E, (∀ w, φ w = 0 → L w = w) → ∀ w, L w = w + φ w • (L e - e) := by
    intro L hfix w
    have h0 : φ (w - φ w • e) = 0 := by
      rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self]
    have h1 := hfix _ h0
    rw [map_sub, map_smul] at h1
    rw [eq_add_of_sub_eq h1, smul_sub]
    abel
  have key : ∀ L : E ≃L[ℝ] E, (∀ w, φ w = 0 → L w = w) →
      (IsOrientationPreservingAt L (0 : E) ↔ 0 < φ (L e)) := fun L hfix =>
    linear_fixing_hyperplane_preserves_iff (L : E →L[ℝ] E) φ he (fun w hw => hfix w hw) (0 : E)
  have hmul : ∀ L₁ L₂ : E ≃L[ℝ] E, (∀ w, φ w = 0 → L₁ w = w) →
      φ ((L₁ * L₂) e) = φ (L₁ e) * φ (L₂ e) := by
    intro L₁ L₂ h₁
    show φ (L₁ (L₂ e)) = _
    rw [form L₁ h₁ (L₂ e), map_add, map_smul, map_sub, he, smul_eq_mul]
    ring
  let G : Subgroup (E ≃L[ℝ] E) :=
    { carrier := {L | (∀ w, φ w = 0 → L w = w) ∧ IsOrientationPreservingAt L (0 : E)}
      mul_mem' := by
        rintro L₁ L₂ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
        have hfix : ∀ w, φ w = 0 → (L₁ * L₂) w = w := fun w hw => by
          show L₁ (L₂ w) = w
          rw [h₂ w hw, h₁ w hw]
        refine ⟨hfix, (key _ hfix).2 ?_⟩
        rw [hmul L₁ L₂ h₁]
        exact mul_pos ((key L₁ h₁).1 h₁') ((key L₂ h₂).1 h₂')
      one_mem' := ⟨fun w _ => rfl, id_preserves (0 : E)⟩
      inv_mem' := by
        rintro L ⟨h, h'⟩
        have hfix : ∀ w, φ w = 0 → L⁻¹ w = w := fun w hw => by
          show L.symm w = w
          rw [ContinuousLinearEquiv.symm_apply_eq, h w hw]
        refine ⟨hfix, (key _ hfix).2 ?_⟩
        have h1 : φ (L e) * φ (L⁻¹ e) = 1 := by
          rw [← hmul L L⁻¹ h, mul_inv_cancel]
          exact he
        have h2 := (key L h).1 h'
        exact (pos_iff_pos_of_mul_pos (by rw [h1]; exact one_pos)).1 h2 }
  refine ⟨G, fun L => Iff.rfl, ⟨?_⟩⟩
  -- the automorphism `w ↦ w + φ w • a` with inverse `w ↦ w + φ w • b`
  have hT : ∀ a b : E, b + (1 + φ b) • a = 0 → a + (1 + φ a) • b = 0 →
      ∃ L : E ≃L[ℝ] E, ∀ w, L w = w + φ w • a := by
    intro a b hab hba
    refine ⟨ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.id ℝ E + φ.smulRight a) (ContinuousLinearMap.id ℝ E + φ.smulRight b)
      (fun w => ?_) (fun w => ?_), fun w => rfl⟩
    · show w + φ w • a + φ (w + φ w • a) • b = w
      have : φ w • a + φ (w + φ w • a) • b = φ w • (a + (1 + φ a) • b) := by
        rw [map_add, map_smul, smul_eq_mul]
        module
      rw [add_assoc, this, hba, smul_zero, add_zero]
    · show w + φ w • b + φ (w + φ w • b) • a = w
      have : φ w • b + φ (w + φ w • b) • a = φ w • (b + (1 + φ b) • a) := by
        rw [map_add, map_smul, smul_eq_mul]
        module
      rw [add_assoc, this, hab, smul_zero, add_zero]
  have hr : ∀ L : G, 0 < φ ((L : E ≃L[ℝ] E) e) := fun L => (key L.1 L.2.1).1 L.2.2
  -- the coordinates of an element of `G`: the part in the hyperplane and the factor
  let f : G → Multiplicative (LinearMap.ker (φ : E →ₗ[ℝ] ℝ)) ⋊[
      (MulAutMultiplicative _).symm.toMonoidHom.comp
        (DistribMulAction.toAddAut (Units.posSubgroup ℝ) (LinearMap.ker (φ : E →ₗ[ℝ] ℝ)))]
      Units.posSubgroup ℝ := fun L =>
    ⟨Multiplicative.ofAdd ⟨(φ (L.1 e))⁻¹ • (L.1 e - φ (L.1 e) • e), by
        show φ _ = 0
        rw [map_smul, map_sub, map_smul, he, smul_eq_mul, smul_eq_mul, mul_one, sub_self,
          mul_zero]⟩,
      ⟨Units.mk0 (φ (L.1 e))⁻¹ (inv_ne_zero (hr L).ne'), inv_pos.2 (hr L)⟩⟩
  have hf_right : ∀ L : G, (((f L).right : ℝˣ) : ℝ) = (φ (L.1 e))⁻¹ := fun L => rfl
  have hf_left : ∀ L : G, ((Multiplicative.toAdd (f L).left : LinearMap.ker (φ : E →ₗ[ℝ] ℝ)) : E) =
      (φ (L.1 e))⁻¹ • (L.1 e - φ (L.1 e) • e) := fun L => rfl
  have hf_mul : ∀ L₁ L₂ : G, f (L₁ * L₂) = f L₁ * f L₂ := by
    intro L₁ L₂
    have h12 : φ ((L₁ * L₂).1 e) = φ (L₁.1 e) * φ (L₂.1 e) := hmul L₁.1 L₂.1 L₁.2.1
    have e12 : (L₁ * L₂).1 e = L₂.1 e + φ (L₂.1 e) • (L₁.1 e - e) := form L₁.1 L₁.2.1 (L₂.1 e)
    have h1 := (hr L₁).ne'
    have h2 := (hr L₂).ne'
    refine SemidirectProduct.ext ?_ ?_
    · rw [SemidirectProduct.mul_left]
      refine congrArg Multiplicative.ofAdd (Subtype.ext ?_)
      show (φ ((L₁ * L₂).1 e))⁻¹ • ((L₁ * L₂).1 e - φ ((L₁ * L₂).1 e) • e) =
        (φ (L₁.1 e))⁻¹ • (L₁.1 e - φ (L₁.1 e) • e) +
          (φ (L₁.1 e))⁻¹ • ((φ (L₂.1 e))⁻¹ • (L₂.1 e - φ (L₂.1 e) • e))
      rw [h12, e12]
      match_scalars <;> field_simp
      ring
    · rw [SemidirectProduct.mul_right]
      refine Subtype.ext (Units.ext ?_)
      show (φ ((L₁ * L₂).1 e))⁻¹ = (φ (L₁.1 e))⁻¹ * (φ (L₂.1 e))⁻¹
      rw [h12, mul_inv]
  refine MulEquiv.ofBijective (MonoidHom.mk' f hf_mul) ⟨?_, ?_⟩
  · intro L₁ L₂ h
    have hR : (φ (L₁.1 e))⁻¹ = (φ (L₂.1 e))⁻¹ := by
      rw [← hf_right L₁, ← hf_right L₂]
      exact congrArg (fun x => (((SemidirectProduct.right x : Units.posSubgroup ℝ) : ℝˣ) : ℝ)) h
    have hR' : φ (L₁.1 e) = φ (L₂.1 e) := inv_injective hR
    have hL : (φ (L₁.1 e))⁻¹ • (L₁.1 e - φ (L₁.1 e) • e) =
        (φ (L₂.1 e))⁻¹ • (L₂.1 e - φ (L₂.1 e) • e) := by
      rw [← hf_left L₁, ← hf_left L₂]
      exact congrArg (fun x => ((Multiplicative.toAdd (SemidirectProduct.left x) :
        LinearMap.ker (φ : E →ₗ[ℝ] ℝ)) : E)) h
    have he12 : L₁.1 e = L₂.1 e := by
      rw [hR'] at hL
      have := smul_right_injective E (inv_ne_zero (hr L₂).ne') hL
      exact sub_left_injective this
    refine Subtype.ext (ContinuousLinearEquiv.ext (funext fun w => ?_))
    rw [form L₁.1 L₁.2.1 w, form L₂.1 L₂.2.1 w, he12]
  · intro x
    set n : E := ((Multiplicative.toAdd x.left : LinearMap.ker (φ : E →ₗ[ℝ] ℝ)) : E) with hn
    have hnφ : φ n = 0 := (Multiplicative.toAdd x.left : LinearMap.ker (φ : E →ₗ[ℝ] ℝ)).2
    set h : ℝ := ((x.right : ℝˣ) : ℝ) with hh
    have hpos : 0 < h := x.right.2
    have h0 : h ≠ 0 := hpos.ne'
    have hφa : φ (h⁻¹ • n + (h⁻¹ - 1) • e) = h⁻¹ - 1 := by
      rw [map_add, map_smul, map_smul, hnφ, he, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
        mul_one]
    have hφb : φ (-n + (h - 1) • e) = h - 1 := by
      rw [map_add, map_neg, map_smul, hnφ, he, smul_eq_mul, neg_zero, zero_add, mul_one]
    obtain ⟨L, hL⟩ := hT (h⁻¹ • n + (h⁻¹ - 1) • e) (-n + (h - 1) • e)
      (by rw [hφb]; match_scalars <;> field_simp <;> ring)
      (by rw [hφa]; match_scalars <;> field_simp <;> ring)
    have hLe : L e = e + (h⁻¹ • n + (h⁻¹ - 1) • e) := by rw [hL e, he, one_smul]
    have hφL : φ (L e) = h⁻¹ := by rw [hLe, map_add, hφa, he]; ring
    have hfix : ∀ w, φ w = 0 → L w = w := fun w hw => by rw [hL w, hw, zero_smul, add_zero]
    have hmem : L ∈ G := ⟨hfix, (key L hfix).2 (by rw [hφL]; exact inv_pos.2 hpos)⟩
    refine ⟨⟨L, hmem⟩, SemidirectProduct.ext ?_ ?_⟩
    · refine congrArg Multiplicative.ofAdd (Subtype.ext ?_)
      show (φ (L e))⁻¹ • (L e - φ (L e) • e) = n
      rw [hφL, hLe, inv_inv]
      match_scalars <;> field_simp
      ring
    · refine Subtype.ext (Units.ext ?_)
      show (φ (L e))⁻¹ = h
      rw [hφL, inv_inv]

/-- A map that is continuous near `x` and differentiable at `x`, with a derivative of positive
determinant, preserves orientation at `x`. -/
theorem hasFDerivAt_preserves {g : E → E} {x : E} {L : E →L[ℝ] E} (hg : HasFDerivAt g L x)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hL : 0 < L.det) : IsOrientationPreservingAt g x :=
  isOrientationPreservingAt_of_hasFDerivAt hg hc hL

/-- A map that is differentiable at `x`, with a derivative of negative determinant, does not
preserve orientation at `x`. -/
theorem hasFDerivAt_not_preserves {g : E → E} {x : E} {L : E →L[ℝ] E} (hg : HasFDerivAt g L x)
    (hL : L.det < 0) : ¬ IsOrientationPreservingAt g x :=
  not_isOrientationPreservingAt_of_hasFDerivAt hg hL

/-- A holomorphic function preserves orientation at every point where its derivative does not
vanish. -/
theorem holomorphic_preserves {f : ℂ → ℂ} {z : ℂ} (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hz : deriv f z ≠ 0) : IsOrientationPreservingAt f z := by
  have h1 := (hf.self_of_nhds.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  refine isOrientationPreservingAt_of_hasFDerivAt h1 (hf.mono fun w hw => hw.continuousAt) ?_
  rw [← ContinuousLinearMap.isOrientationPreservingAt_iff_det_pos _ z]
  have e : (fun w : ℂ => deriv f z * w) =
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ : ℂ → ℂ) := by
    funext w
    simp [mul_comm]
  rw [← e]
  exact complex_mul_preserves hz z

/-- A Möbius map `w ↦ (a w + b) / (c w + d)` with real coefficients and `a d - b c > 0`, an
isometry of the hyperbolic plane in the upper half-plane model, preserves orientation at every
point of the upper half-plane. -/
theorem moebius_preserves {a b c d : ℝ} (h : 0 < a * d - b * c) {z : ℂ} (hz : 0 < z.im) :
    IsOrientationPreservingAt (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d)) z := by
  have hden : ∀ w : ℂ, 0 < w.im → (c : ℂ) * w + d ≠ 0 := fun w hw h0 => by
    have him : ((c : ℂ) * w + d).im = c * w.im := by simp
    have hre : ((c : ℂ) * w + d).re = c * w.re + d := by simp
    rw [h0, Complex.zero_im] at him
    rw [h0, Complex.zero_re] at hre
    have hc : c = 0 := by
      rcases mul_eq_zero.1 him.symm with hc | hc
      · exact hc
      · exact absurd hc hw.ne'
    have hd : d = 0 := by rw [hc, zero_mul, zero_add] at hre; exact hre.symm
    rw [hc, hd] at h
    simp at h
  have hopen : ∀ᶠ w in 𝓝 z, 0 < w.im :=
    (Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hz
  have hderiv : ∀ w : ℂ, 0 < w.im →
      HasDerivAt (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d))
        (((a : ℂ) * ((c : ℂ) * w + d) - ((a : ℂ) * w + b) * c) / ((c : ℂ) * w + d) ^ 2) w :=
    fun w hw => by
      have h1 : HasDerivAt (fun w : ℂ => (a : ℂ) * w + b) a w := by
        simpa using ((hasDerivAt_id w).const_mul (a : ℂ)).add_const (b : ℂ)
      have h2 : HasDerivAt (fun w : ℂ => (c : ℂ) * w + d) c w := by
        simpa using ((hasDerivAt_id w).const_mul (c : ℂ)).add_const (d : ℂ)
      exact h1.div h2 (hden w hw)
  refine holomorphic_preserves
    (hopen.mono fun w hw => (hderiv w hw).differentiableAt) ?_
  rw [(hderiv z hz).deriv]
  refine div_ne_zero ?_ (pow_ne_zero 2 (hden z hz))
  have e : (a : ℂ) * ((c : ℂ) * z + d) - ((a : ℂ) * z + b) * c = ((a * d - b * c : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  exact Complex.ofReal_ne_zero.2 h.ne'

end Derivative

section Plane

/-! ### The plane: local degree one is winding number one -/

/-- A map `g` of the complex plane preserves orientation at `x` if and only if, on some disc
around `x`, it is continuous, takes the value `g x` only at `x`, and on every circle of the disc
around `x` the loop `u ↦ g (x + r u) - g x` has a direction `f` that is homotopic to the identity
of the circle: the loop winds once around the origin, counterclockwise. -/
theorem complex_preserves_iff_winding (g : ℂ → ℂ) (x : ℂ) :
    IsOrientationPreservingAt g x ↔ ∃ ε : ℝ, 0 < ε ∧ ContinuousOn g (ball x ε) ∧
      (∀ y ∈ ball x ε \ {x}, g y ≠ g x) ∧ ∀ r : ℝ, 0 < r → r < ε →
        ∃ f : C(Circle, Circle), (∀ u : Circle,
          g (x + r * u) - g x = ‖g (x + r * u) - g x‖ * f u) ∧
          f.Homotopic (ContinuousMap.id Circle) :=
  Complex.isOrientationPreservingAt_iff

/-- The power map `w ↦ w ^ n` of the complex plane preserves orientation at `z` exactly when it
is the identity (`n = 1`), or it is not constant (`n ≠ 0`) and `z` is not the branch point `0`:
at the origin its local degree is `n`, which is positive but not one. -/
theorem complex_pow_preserves_iff (n : ℕ) (z : ℂ) :
    IsOrientationPreservingAt (fun w : ℂ => w ^ n) z ↔ n = 1 ∨ (n ≠ 0 ∧ z ≠ 0) :=
  Complex.isOrientationPreservingAt_pow_iff n z

/-- The squaring map of the plane, which is two-to-one around the origin, does not preserve
orientation there, although it does at every other point. -/
theorem complex_sq_not_preserves : ¬ IsOrientationPreservingAt (fun w : ℂ => w ^ 2) 0 := by
  rw [complex_pow_preserves_iff]
  simp

/-! ### The plane: an injective continuous map has a sign, constant on connected open sets -/

/-- An injective continuous map of an open set of the plane has local degree `1` or `-1` at each
point: of the map and its composite with the complex conjugation, exactly one preserves
orientation there. -/
theorem complex_injOn_preserves_iff_not_conj {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {x : ℂ} (hx : x ∈ U) :
    IsOrientationPreservingAt g x ↔
      ¬ IsOrientationPreservingAt (fun z => (starRingEnd ℂ) (g z)) x :=
  ⟨Complex.not_isOrientationPreservingAt_conj,
    fun h => (Complex.isOrientationPreservingAt_or_conj hU hc hi hx).resolve_right h⟩

/-- An injective continuous map of a connected open set of the plane that preserves orientation
at one point preserves orientation at every point: the points where it does and the points
where its composite with the conjugation does form two disjoint open sets that cover the
domain. -/
theorem complex_injOn_preserves_of_isPreconnected {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hc : ContinuousOn g U) (hi : InjOn g U) {x y : ℂ} (hx : x ∈ U)
    (hy : y ∈ U) (h : IsOrientationPreservingAt g x) : IsOrientationPreservingAt g y := by
  have hc' : ContinuousOn (fun z => (starRingEnd ℂ) (g z)) U :=
    Complex.continuous_conj.comp_continuousOn hc
  have hi' : InjOn (fun z => (starRingEnd ℂ) (g z)) U := fun a ha b hb hab =>
    hi ha hb ((starRingEnd ℂ).injective hab)
  have hopen : ∀ k : ℂ → ℂ, ContinuousOn k U → InjOn k U →
      IsOpen {z | z ∈ U ∧ IsOrientationPreservingAt k z} := fun k hk hk' =>
    isOpen_iff_mem_nhds.2 fun z hz => by
      filter_upwards [hU.mem_nhds hz.1,
        Complex.eventually_isOrientationPreservingAt hU hk hk' hz.1 hz.2] with w hw hw'
      exact ⟨hw, hw'⟩
  by_contra hy'
  obtain ⟨z, -, hz, hz'⟩ := hU' _ _ (hopen g hc hi) (hopen _ hc' hi')
    (fun z hz => (Complex.isOrientationPreservingAt_or_conj hU hc hi hz).imp
      (fun h1 => ⟨hz, h1⟩) fun h1 => ⟨hz, h1⟩)
    ⟨x, hx, hx, h⟩
    ⟨y, hy, hy, (Complex.isOrientationPreservingAt_or_conj hU hc hi hy).resolve_left hy'⟩
  exact Complex.not_isOrientationPreservingAt_conj hz.2 hz'.2

/-- On an open set that is not connected the sign need not be constant: the map that is the
identity on the disc of radius one around `-2` and the complex conjugation on the disc of radius
one around `2` is injective and continuous on the union of the two discs; it preserves
orientation at `-2` and not at `2`. -/
theorem complex_injOn_not_preserves_of_not_connected :
    ∃ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ ContinuousOn g U ∧ InjOn g U ∧ (-2 : ℂ) ∈ U ∧
      (2 : ℂ) ∈ U ∧ IsOrientationPreservingAt g (-2) ∧ ¬ IsOrientationPreservingAt g 2 := by
  classical
  set g : ℂ → ℂ := fun z => if z ∈ ball (-2 : ℂ) 1 then z else (starRingEnd ℂ) z with hg
  have hdisj : ∀ z ∈ ball (2 : ℂ) 1, z ∉ ball (-2 : ℂ) 1 := fun z hz hz' => by
    have h4 : dist (2 : ℂ) (-2) = 4 := by
      rw [Complex.dist_eq]; norm_num
    have := dist_triangle (2 : ℂ) z (-2)
    rw [mem_ball] at hz hz'
    rw [dist_comm] at hz
    linarith
  have hconj : ∀ z ∈ ball (2 : ℂ) 1, (starRingEnd ℂ) z ∈ ball (2 : ℂ) 1 := fun z hz => by
    rw [mem_ball, Complex.dist_eq] at hz ⊢
    have : (starRingEnd ℂ) z - 2 = (starRingEnd ℂ) (z - 2) := by rw [map_sub, map_ofNat]
    rwa [this, RCLike.norm_conj]
  have hleft : ∀ z ∈ ball (-2 : ℂ) 1, g z = z := fun z hz => if_pos hz
  have hright : ∀ z ∈ ball (2 : ℂ) 1, g z = (starRingEnd ℂ) z := fun z hz =>
    if_neg (hdisj z hz)
  refine ⟨g, ball (-2) 1 ∪ ball 2 1, isOpen_ball.union isOpen_ball, ?_, ?_,
    Or.inl (mem_ball_self one_pos), Or.inr (mem_ball_self one_pos), ?_, ?_⟩
  · intro z hz
    rcases hz with hz | hz
    · exact (continuousAt_id.congr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => (hleft w hw).symm)
        ).continuousWithinAt
    · exact (Complex.continuous_conj.continuousAt.congr
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => (hright w hw).symm)
        ).continuousWithinAt
  · intro a ha b hb hab
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rwa [hleft a ha, hleft b hb] at hab
    · rw [hleft a ha, hright b hb] at hab
      exact absurd (hab ▸ ha) (hdisj _ (hconj b hb))
    · rw [hright a ha, hleft b hb] at hab
      exact absurd (hab ▸ hb) (hdisj _ (hconj a ha))
    · rw [hright a ha, hright b hb] at hab
      exact (starRingEnd ℂ).injective hab
  · have : g =ᶠ[𝓝 (-2 : ℂ)] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hleft
    exact (isOrientationPreservingAt_id (-2 : ℂ)).congr this.symm
  · intro h
    have h2 : g =ᶠ[𝓝 (2 : ℂ)] fun w => (starRingEnd ℂ) w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hright
    have h3 := h.congr h2
    have h1 := Complex.conjLIE.det_eq_one_of_isOrientationPreservingAt (x := (2 : ℂ)) h3
    rw [Complex.det_conjLIE] at h1
    norm_num at h1

end Plane

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V W U' V' : Set (sphere (0 : E) 1)}

/-! ### Examples on spheres -/

/-- The identity of a subset of a sphere preserves orientation: of an open subset, and also of a
subset with boundary such as a closed cap. -/
theorem sphere_id_preserves : Sphere.IsOrientationPreserving (id : U → U) :=
  Sphere.isOrientationPreserving_id

/-- The identity homeomorphism of the complement of a subset of the `3`-sphere, for instance of a
knot complement, preserves orientation. -/
theorem sphere_refl_compl_preserves (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Sphere.IsOrientationPreserving (Homeomorph.refl ↥Kᶜ) :=
  Sphere.isOrientationPreserving_id

/-- The restriction of a rotation, a linear isometry of determinant `1`, to a subset of the unit
sphere preserves orientation. -/
theorem sphere_rotation_preserves (R : E ≃ₗᵢ[ℝ] E)
    (hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1) {f : U → V}
    (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) = R (p : sphere (0 : E) 1)) :
    Sphere.IsOrientationPreserving f :=
  Sphere.isOrientationPreserving_of_det_eq_one R hR hf

/-- A rotation of the `3`-sphere maps the complement of a set `K`, for instance of a knot,
homeomorphically onto the complement of the rotated set, and this homeomorphism preserves
orientation. -/
theorem sphere_rotation_compl_preserves (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1) :
    ∃ f : ↥Kᶜ ≃ₜ ↥({q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ p ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = R p}ᶜ),
      (∀ p : ↥Kᶜ, ((f p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        R (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧ Sphere.IsOrientationPreserving f := by
  let S : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    R.toHomeomorph.subtype (fun x => by
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
      exact (congrArg (· = (1 : ℝ)) (R.norm_map x)).to_iff.symm)
  have hS : ∀ q, ((S q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      R q := fun q => rfl
  have hmem : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, q ∈ Kᶜ ↔
      S q ∈ {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ p ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = R p}ᶜ := by
    intro q
    rw [mem_compl_iff, mem_compl_iff, mem_ofPred_eq, not_iff_not]
    constructor
    · intro hq
      exact ⟨q, hq, hS q⟩
    · rintro ⟨p, hp, hpq⟩
      rw [hS q] at hpq
      rwa [Subtype.ext (R.injective hpq)]
  refine ⟨S.subtype hmem, fun p => rfl, ?_⟩
  exact Sphere.isOrientationPreserving_of_det_eq_one R hR (fun p => rfl)

/-- The antipodal map of the `3`-sphere, the unit sphere of a space of dimension `4`, preserves
orientation on every subset. -/
theorem sphere_three_antipodal_preserves (hE : Module.finrank ℝ E = 4) {f : U → V}
    (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) = -((p : sphere (0 : E) 1) : E)) :
    Sphere.IsOrientationPreserving f := by
  refine Sphere.isOrientationPreserving_of_det_eq_one (LinearIsometryEquiv.neg ℝ) ?_
    (fun p => by rw [hf p]; rfl)
  rw [LinearIsometryEquiv.det_neg, hE]
  norm_num

/-- The end of an isotopy of the sphere, a continuous family of injective maps of the sphere that
starts at the identity, preserves orientation on every open subset. -/
theorem sphere_isotopy_preserves (hU : IsOpen U)
    {h : sphere (0 : E) 1 × unitInterval → sphere (0 : E) 1} (hc : Continuous h)
    (hinj : ∀ t, Function.Injective fun x => h (x, t)) (h0 : ∀ x, h (x, 0) = x)
    {f : U → V} (hf : ∀ p : U, (f p : sphere (0 : E) 1) = h (p, 1)) :
    Sphere.IsOrientationPreserving f :=
  Sphere.isOrientationPreserving_of_isotopy hU hc hinj h0 hf

/-! ### Non-examples on spheres -/

/-- The restriction of the reflection in a hyperplane to a subset of the unit sphere with an
interior point does not preserve orientation, in every dimension. -/
theorem sphere_reflection_not_preserves {v : E} (hv : v ≠ 0) (hne : (interior U).Nonempty)
    {f : U → V}
    (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) = (ℝ ∙ v)ᗮ.reflection (p : sphere (0 : E) 1)) :
    ¬ Sphere.IsOrientationPreserving f := by
  intro h
  have h1 := Sphere.det_eq_one_of_isOrientationPreserving _ hne hf h
  rw [SphereDegree.det_reflection_orthogonal_singleton hv] at h1
  norm_num at h1

/-- The mirror image `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` does not preserve the orientation of
the `3`-sphere: no homeomorphism between the complements of two closed proper subsets of the
`3`-sphere, for instance between the complements of a knot and of its mirror image, that is
given by this formula preserves orientation. -/
theorem sphere_mirror_compl_not_preserves {K K' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsClosed K) (hne : K ≠ univ) (f : ↥Kᶜ ≃ₜ ↥K'ᶜ)
    (hf : ∀ (p : ↥Kᶜ) (i : Fin 4),
      ((f p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i =
        if i = 2 then -((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i
        else ((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i) :
    ¬ Sphere.IsOrientationPreserving f := by
  intro h
  have hne' : (interior (Kᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).Nonempty := by
    rw [hK.isOpen_compl.interior_eq, nonempty_compl]
    exact hne
  have hf' : ∀ p : ↥Kᶜ, ((f p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = SphereDegree.coordReflection (2 : Fin 4)
        (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    intro p
    ext i
    rw [hf p i, SphereDegree.coordReflection_apply]
  have h1 := Sphere.det_eq_one_of_isOrientationPreserving _ hne' hf' h
  rw [SphereDegree.det_coordReflection] at h1
  norm_num at h1

/-- The antipodal map preserves orientation on a subset of the unit sphere of `E` with an interior
point exactly when the dimension of `E` is even: on the `3`-sphere it does, on the `2`-sphere it
does not. -/
theorem sphere_antipodal_preserves_iff (hne : (interior U).Nonempty) {f : U → V}
    (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) = -((p : sphere (0 : E) 1) : E)) :
    Sphere.IsOrientationPreserving f ↔ Even (Module.finrank ℝ E) := by
  have h := Sphere.isOrientationPreserving_iff_det_eq_one (LinearIsometryEquiv.neg ℝ) hne
    (f := f) (fun p => by rw [hf p]; rfl)
  rw [LinearIsometryEquiv.det_neg] at h
  rw [← neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)]
  exact h

/-- The antipodal map of the `2`-sphere, the unit sphere of a space of dimension `3`, does not
preserve orientation on any subset with an interior point. -/
theorem sphere_two_antipodal_not_preserves (hE : Module.finrank ℝ E = 3)
    (hne : (interior U).Nonempty) {f : U → V}
    (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) = -((p : sphere (0 : E) 1) : E)) :
    ¬ Sphere.IsOrientationPreserving f := by
  rw [sphere_antipodal_preserves_iff hne hf, hE]
  decide

/-- The exchange of the two points of the `0`-sphere, the unit sphere of a line, does not
preserve orientation. -/
theorem sphere_zero_swap_not_preserves (hE : Module.finrank ℝ E = 1)
    (hne : (interior U).Nonempty) {f : U → V}
    (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) = -((p : sphere (0 : E) 1) : E)) :
    ¬ Sphere.IsOrientationPreserving f := by
  rw [sphere_antipodal_preserves_iff hne hf, hE]
  decide

/-! ### Properties on spheres -/

/-- The map of the ambient space used to test a map `f` between subsets of a sphere plays no
role: `f` preserves orientation if and only if any given map `F` that restricts to the radial
extension `s • p ↦ s • f p` on the cone over the domain `U` preserves orientation at every point
of the interior of `U`. -/
theorem sphere_preserves_iff_of_radial_extension {f : U → V} {F : E → E}
    (hF : ∀ (p : U) (s : ℝ), 0 < s →
      F (s • ((p : sphere (0 : E) 1) : E)) = s • ((f p : sphere (0 : E) 1) : E)) :
    Sphere.IsOrientationPreserving f ↔
      ∀ x ∈ interior U, IsOrientationPreservingAt F ((x : sphere (0 : E) 1) : E) :=
  Sphere.isOrientationPreserving_iff_of_radial hF

/-- Only the interior of the domain matters: a map between subsets of a sphere preserves
orientation if and only if its restriction to the interior of its domain does. -/
theorem sphere_preserves_iff_restrict_interior {f : U → V} :
    Sphere.IsOrientationPreserving f ↔
      Sphere.IsOrientationPreserving fun p : interior U => f ⟨p, interior_subset p.2⟩ :=
  Sphere.isOrientationPreserving_iff_restrict_interior

/-- On a subset of a sphere without interior points the condition is empty: every map defined
on it preserves orientation. -/
theorem sphere_preserves_of_interior_eq_empty (hU : interior U = ∅) (f : U → V) :
    Sphere.IsOrientationPreserving f :=
  Sphere.isOrientationPreserving_iff_coneExtension.2 fun x hx => by
    rw [hU] at hx
    exact hx.elim

/-- A map defined on an open subset of a sphere that preserves orientation is continuous. -/
theorem sphere_continuous_of_preserves (hU : IsOpen U) {f : U → V}
    (h : Sphere.IsOrientationPreserving f) : Continuous f :=
  h.continuous hU

/-- A map between subsets of a sphere that preserves orientation is locally injective at the
interior points of its domain: near such a point it takes the value at the point only there. -/
theorem sphere_eventually_ne_of_preserves {f : U → V} (h : Sphere.IsOrientationPreserving f)
    {x : U} (hx : (x : sphere (0 : E) 1) ∈ interior U) : ∀ᶠ p in 𝓝[≠] x, f p ≠ f x :=
  h.eventually_ne hx

/-- Composites of orientation-preserving maps between open subsets of a sphere preserve
orientation. -/
theorem sphere_comp_preserves (hV : IsOpen V) {g : V → W} {f : U → V}
    (hg : Sphere.IsOrientationPreserving g) (hf : Sphere.IsOrientationPreserving f) :
    Sphere.IsOrientationPreserving (g ∘ f) :=
  hg.comp hV hf

/-- The composite of two orientation-preserving homeomorphisms between open subsets of a sphere
preserves orientation. -/
theorem sphere_trans_preserves (hV : IsOpen V) (f : U ≃ₜ V) (g : V ≃ₜ W)
    (hf : Sphere.IsOrientationPreserving f) (hg : Sphere.IsOrientationPreserving g) :
    Sphere.IsOrientationPreserving (f.trans g) :=
  hg.comp hV hf

/-- The inverse of an orientation-preserving homeomorphism between open subsets of a sphere
preserves orientation. -/
theorem sphere_symm_preserves (hU : IsOpen U) (hV : IsOpen V) (f : U ≃ₜ V)
    (hf : Sphere.IsOrientationPreserving f) : Sphere.IsOrientationPreserving f.symm :=
  hf.symm hU hV

/-- The restriction of an orientation-preserving map to a subset of its domain preserves
orientation, whatever subset of the sphere its values are taken in. -/
theorem sphere_restrict_preserves {f : U → V} (hf : Sphere.IsOrientationPreserving f)
    (hUU' : U' ⊆ U) (f' : U' → V')
    (h : ∀ p : U', ((f' p : sphere (0 : E) 1) : E) = f ⟨p, hUU' p.2⟩) :
    Sphere.IsOrientationPreserving f' :=
  hf.restrict hUU' f' h

/-- The restriction of a linear isometry to a subset of the unit sphere with an interior point
preserves orientation exactly when the isometry has determinant `1`. -/
theorem sphere_isometry_preserves_iff (R : E ≃ₗᵢ[ℝ] E) (hne : (interior U).Nonempty)
    {f : U → V} (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) = R (p : sphere (0 : E) 1)) :
    Sphere.IsOrientationPreserving f ↔ LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 :=
  Sphere.isOrientationPreserving_iff_det_eq_one R hne hf

/-- An invertible linear map `A` induces the map `p ↦ A p / ‖A p‖` of the unit sphere; its
restriction to a subset with an interior point preserves orientation exactly when `A` has
positive determinant. -/
theorem sphere_normalize_preserves_iff (A : E ≃L[ℝ] E) (hne : (interior U).Nonempty)
    {f : U → V} (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) =
      ‖A (p : sphere (0 : E) 1)‖⁻¹ • A (p : sphere (0 : E) 1)) :
    Sphere.IsOrientationPreserving f ↔ 0 < (A : E →L[ℝ] E).det :=
  Sphere.isOrientationPreserving_normalize_iff A hne hf

/-- A map `f` between subsets of the unit sphere preserves orientation if a map `F` of the
ambient space that restricts to the radial extension of `f` on the cone over the domain is, at
every interior point of the domain, continuous nearby and differentiable with a derivative of
positive determinant. -/
theorem sphere_hasFDerivAt_preserves {f : U → V} {F : E → E}
    (hF : ∀ (p : U) (s : ℝ), 0 < s →
      F (s • ((p : sphere (0 : E) 1) : E)) = s • ((f p : sphere (0 : E) 1) : E))
    (h : ∀ x ∈ interior U, (∀ᶠ y in 𝓝 ((x : sphere (0 : E) 1) : E), ContinuousAt F y) ∧
      ∃ L : E →L[ℝ] E, HasFDerivAt F L ((x : sphere (0 : E) 1) : E) ∧ 0 < L.det) :
    Sphere.IsOrientationPreserving f :=
  (Sphere.isOrientationPreserving_iff_of_radial hF).2 fun x hx => by
    obtain ⟨hc, L, hL, hdet⟩ := h x hx
    exact isOrientationPreservingAt_of_hasFDerivAt hL hc hdet

/-- A map `f` between subsets of the unit sphere does not preserve orientation if a map `F` of
the ambient space that restricts to the radial extension of `f` on the cone over the domain is
differentiable at some interior point of the domain with a derivative of negative determinant. -/
theorem sphere_hasFDerivAt_not_preserves {f : U → V} {F : E → E}
    (hF : ∀ (p : U) (s : ℝ), 0 < s →
      F (s • ((p : sphere (0 : E) 1) : E)) = s • ((f p : sphere (0 : E) 1) : E))
    {x : sphere (0 : E) 1} (hx : x ∈ interior U) {L : E →L[ℝ] E}
    (hL : HasFDerivAt F L (x : E)) (hdet : L.det < 0) :
    ¬ Sphere.IsOrientationPreserving f := fun h =>
  not_isOrientationPreservingAt_of_hasFDerivAt hL hdet
    ((Sphere.isOrientationPreserving_iff_of_radial hF).1 h x hx)

end Sphere

section Smooth

open Module
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a map that is continuous near `x` and differentiable at `x` with invertible derivative,
local degree one at `x` is the same as preserving at `x`, in the sense of the derivative, a
constant orientation of `E` regarded as a manifold. -/
theorem preserves_iff_preservesAt_ofModel {g : E → E} {x : E}
    (hg : DifferentiableAt ℝ g x) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g y)
    (hdet : LinearMap.det (fderiv ℝ g x : E →ₗ[ℝ] E) ≠ 0)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    IsOrientationPreservingAt g x ↔
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) o).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, E) o) g x := by
  have key : (Manifold.Orientation.ofModel 𝓘(ℝ, E) o).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, E) o) g x ↔
      0 < LinearMap.det (fderiv ℝ g x : E →ₗ[ℝ] E) := by
    refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff g x o o).trans ?_
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact h
      · exact absurd h (Module.Ray.ne_neg_self o)
    · exact fun h => Or.inl ⟨h, rfl⟩
  rw [key]
  constructor
  · intro h
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · exact absurd h (not_isOrientationPreservingAt_of_hasFDerivAt hg.hasFDerivAt hneg)
    · exact hpos
  · intro hpos
    exact isOrientationPreservingAt_of_hasFDerivAt hg.hasFDerivAt hc hpos

/-- For the restriction to the unit sphere of a linear isometry of `ℝⁿ⁺¹`, preserving orientation
in the sense of local degree is the same as preserving, in the sense of the derivative, the
standard orientation of the sphere as a smooth manifold. -/
theorem sphere_isometry_preserves_iff_preserves_sphereOrientation (n : ℕ)
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    Sphere.IsOrientationPreserving
        (fun p : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =>
          (⟨Manifold.sphereEquiv A p, trivial⟩ :
            (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))) ↔
      (Manifold.sphereOrientation n).Preserves (Manifold.sphereOrientation n)
        (Manifold.sphereEquiv A) := by
  rw [Manifold.preserves_sphereEquiv_iff]
  have hne : (interior (univ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))).Nonempty := by
    rw [interior_univ]
    exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, trivial⟩
  rw [Sphere.isOrientationPreserving_iff_det_eq_one A hne (fun p => rfl),
    ← A.isOrientationPreservingAt_iff_det_eq_one 0]
  exact (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (n + 1))).isOrientationPreservingAt_iff_det_pos 0

/-- Let `f` be a self-map of the sphere `Sⁿ` that maps the open set `U` into `V` and is
differentiable with injective differential at the points of `U`.  Then the map `U → V` induced by
`f` preserves orientation in the sense of local degree exactly when `f` preserves, in the sense
of the differential, the standard orientation of the sphere at every point of `U`. -/
theorem sphere_preserves_iff_preservesAt_sphereOrientation (n : ℕ)
    {U V : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} (hU : IsOpen U)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hUV : MapsTo f U V)
    (hf : ∀ x ∈ U, MDifferentiableAt (𝓡 n) (𝓡 n) f x)
    (hinj : ∀ x ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    Sphere.IsOrientationPreserving (hUV.restrict f U V) ↔
      ∀ x ∈ U,
        (Manifold.sphereOrientation n).PreservesAt (Manifold.sphereOrientation n) f x := by
  have h := Sphere.isOrientationPreserving_restrict_iff_forall_preservesAt n hUV
    (by rwa [hU.interior_eq]) (by rwa [hU.interior_eq])
  rwa [hU.interior_eq] at h

/-- A diffeomorphism of the sphere `Sⁿ` preserves orientation in the sense of local degree
exactly when it preserves, in the sense of the differential, the standard orientation of the
sphere as a smooth manifold. -/
theorem sphere_diffeomorph_preserves_iff_preserves_sphereOrientation (n : ℕ)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^1⟮𝓡 n, 𝓡 n⟯
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Sphere.IsOrientationPreserving
        (fun p : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =>
          (⟨φ p, trivial⟩ : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))) ↔
      (Manifold.sphereOrientation n).Preserves (Manifold.sphereOrientation n) φ := by
  have h := sphere_preserves_iff_preservesAt_sphereOrientation n isOpen_univ
    (f := φ) (mapsTo_univ _ _) (fun x _ => φ.mdifferentiable one_ne_zero x)
    (fun x _ => (φ.mfderivToContinuousLinearEquiv one_ne_zero x).injective)
  exact h.trans ⟨fun h x => h x trivial, fun h x _ => h x⟩

end Smooth

end OrientationPreservingSanity
