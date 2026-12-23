/-
The standard stable framing of the sphere and the Lie framing of the circle.
-/
import Canon.Lemmas.Tangle.Higher.StableFramingContinuity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Framings of spheres

The tangent space of the unit sphere of `ℝⁿ⁺¹` at the point `z`, together with the line through `z`,
is `ℝⁿ⁺¹`.  So the tangent bundle of the sphere becomes trivial after adding one trivial line.  The
circle is a Lie group, and its tangent bundle itself is trivial.

## Main definitions

* `Published3.sphereStableFraming n`: the standard stable framing of the sphere of dimension `n`.
* `Published3.circleLieFraming`: the framing of the circle by its unit tangent vectors.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Published3

/-- The linear map `(v, s) ↦ v + s z` from `T_z Sⁿ × ℝ` to `ℝⁿ⁺¹`, with the tangent vector `v` taken
in `ℝⁿ⁺¹`. -/
def sphereFramingMap (n : ℕ) (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (TangentSpace (𝓡 n) z × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (mvfderiv (𝓡 n) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) z).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ (z : EuclideanSpace ℝ (Fin (n + 1))))

/-- The map `(v, s) ↦ v + s z` is bijective. -/
theorem bijective_sphereFramingMap (n : ℕ)
    (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Function.Bijective (sphereFramingMap n z) := by
  have hz : inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1))) z = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hr := range_mvfderiv_subtypeVal (n := n) z
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨v, s⟩ h
    have h1 : mvfderiv (𝓡 n) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) z v +
        s • (z : EuclideanSpace ℝ (Fin (n + 1))) = 0 := h
    have h2 : inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1)))
        (mvfderiv (𝓡 n) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) z v) = 0 := by
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
      rw [← hr]
      exact ⟨v, rfl⟩
    have hs : s = 0 := by
      have h3 := congrArg (inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1)))) h1
      rwa [inner_add_right, h2, inner_smul_right, hz, mul_one, zero_add, inner_zero_right] at h3
    subst hs
    rw [zero_smul, add_zero] at h1
    have hv : v = 0 := injective_mvfderiv_subtypeVal_sphere z (h1.trans (map_zero _).symm)
    rw [hv]
    rfl
  · intro u
    have hu : u - inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1))) u • (z : EuclideanSpace ℝ _) ∈
        (ℝ ∙ (z : EuclideanSpace ℝ (Fin (n + 1))))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hz,
        mul_one, sub_self]
    rw [← hr] at hu
    obtain ⟨v, hv⟩ := hu
    refine ⟨(v, inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1))) u), ?_⟩
    exact (congrArg (· + _) hv).trans (sub_add_cancel _ _)

/-- The tangent vectors of the sphere, taken in `ℝⁿ⁺¹`, depend continuously on the points of the
tangent bundle. -/
theorem continuous_mvfderiv_sphere (n : ℕ) :
    Continuous fun v : TangentBundle (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =>
      mvfderiv (𝓡 n) (Subtype.val : _ → EuclideanSpace ℝ (Fin (n + 1))) v.proj v.2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : Continuous (tangentMap (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _)) :=
    ContMDiff.continuous_tangentMap (contMDiff_coe_sphere (m := 1)) le_rfl
  exact (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))).continuous).comp h

/-- The **standard stable framing of the sphere** of dimension `n`: the isomorphism of the sum of
the tangent bundle and the trivial line bundle with the trivial bundle `ℝⁿ⁺¹` which at the point `z`
sends a tangent vector `v` and a number `s` to `v + s z`. So the trivial line is the normal line of
the sphere in `ℝⁿ⁺¹`, with the outward unit normal vector as its basis.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.218.
See more: Freed, Bordism: Old and New, (5.10)–(5.14); Lück, A Basic Introduction to Surgery Theory,
Definition 6.7; Mnev, Lecture notes on torsions, arXiv:1406.3705 -/
def sphereStableFraming (n : ℕ) : HigherTangle.StableFraming (𝓡 n)
    (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  .ofContinuous (fun z =>
    have : T2Space (TangentSpace (𝓡 n) z) := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin n)))
    have : FiniteDimensional ℝ (TangentSpace (𝓡 n) z) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    (LinearEquiv.ofBijective (sphereFramingMap n z).toLinearMap
      (bijective_sphereFramingMap n z)).toContinuousLinearEquiv)
    (((continuous_mvfderiv_sphere n).comp continuous_fst).add (continuous_snd.smul
      (continuous_subtype_val.comp ((FiberBundle.continuous_proj _ _).comp continuous_fst))))

/-- The unit tangent vector `(-y, x)` of the unit circle at the point `(x, y)`, in the direction of
the anticlockwise rotation. -/
def circleTangent (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-z 1, z 0]

/-- The coordinate of the tangent vectors of the circle at `z` with respect to the unit tangent
vector of the anticlockwise rotation. -/
def circleFramingMap (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (TangentSpace (𝓡 1) z × (Fin 0 → ℝ)) →L[ℝ] ℝ :=
  (innerSL ℝ (circleTangent z)).comp ((mvfderiv (𝓡 1)
    (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) z).comp (.fst ℝ _ _))

/-- The coordinate is an isomorphism of the tangent line with `ℝ`. -/
theorem bijective_circleFramingMap (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Function.Bijective (circleFramingMap z) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hr := range_mvfderiv_subtypeVal (n := 1) z
  have hz : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere z
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one] at h
    simpa using h
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨v, w⟩ h
    set u := mvfderiv (𝓡 1)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) z v with hu
    have h1 : inner ℝ (circleTangent z) u = 0 := h
    have h2 : inner ℝ z.1 u = 0 := by
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
      rw [← hr]
      exact ⟨v, rfl⟩
    simp only [PiLp.inner_apply, Fin.sum_univ_two, circleTangent, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hu0 : u = 0 := by
      ext i
      fin_cases i
      · change u 0 = 0
        linear_combination z.1 0 * h2 - z.1 1 * h1 - u 0 * hz
      · change u 1 = 0
        linear_combination z.1 1 * h2 + z.1 0 * h1 - u 1 * hz
    have hv : v = 0 := injective_mvfderiv_subtypeVal_sphere z (hu0.trans (map_zero _).symm)
    exact Prod.ext hv (Subsingleton.elim _ _)
  · intro t
    have ht : t • circleTangent z ∈ (ℝ ∙ z.1)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [PiLp.inner_apply, Fin.sum_univ_two, circleTangent]
      ring
    rw [← hr] at ht
    obtain ⟨v, hv⟩ := ht
    refine ⟨(v, 0), (congrArg (inner ℝ (circleTangent z)) hv).trans ?_⟩
    simp [PiLp.inner_apply, Fin.sum_univ_two, circleTangent]
    linear_combination t * hz

/-- The **Lie framing of the circle**: the isomorphism of the tangent bundle of the unit circle with
the trivial line bundle which sends the unit tangent vector `(-y, x)` at the point `(x, y)` to `1`.
These vectors are the invariant vector field of the group of rotations.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.221.
See more: Freed, Bordism: Old and New, (5.52)–(5.54), Proposition 5.55, (5.57); Nicolaescu, Lectures on
the Geometry of Manifolds, Example 2.1.47
Convention: the tangent line at the identity is identified with `ℝ` by the anticlockwise unit vector; nothing is added to the tangent bundle, so that the stabilising space is `ℝ⁰`. -/
def circleLieFraming : HigherTangle.StableFraming (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (Fin 0 → ℝ) ℝ :=
  .ofContinuous (fun z =>
    have : T2Space (TangentSpace (𝓡 1) z) := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 1)))
    have : FiniteDimensional ℝ (TangentSpace (𝓡 1) z) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
    (LinearEquiv.ofBijective (circleFramingMap z).toLinearMap
      (bijective_circleFramingMap z)).toContinuousLinearEquiv) (by
    have hc : Continuous circleTangent := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).neg
      · exact (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    exact (hc.comp (continuous_subtype_val.comp
      ((FiberBundle.continuous_proj _ _).comp continuous_fst))).inner
        ((continuous_mvfderiv_sphere 1).comp continuous_fst))

end Published3
