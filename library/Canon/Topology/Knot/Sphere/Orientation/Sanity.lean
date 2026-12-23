/-
Tests for orientation-preserving homeomorphisms of knot complements.
-/
import Canon.Topology.Knot.Sphere.Orientation
import Canon.Knot.PiecewiseLinear.Sanity
import Canon.Knot.SphereUnknot
import Canon.Lemmas.Topology.ConeExtension
import Canon.Lemmas.Topology.SphereIsotopyOrientation
import Canon.Lemmas.Topology.SphereSmoothOrientation
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Tests for `SphereKnot.ComplementPreserves`

* The notion: it is `Sphere.IsOrientationPreserving` for the complements; for a closed set, such
  as a knot, it says that a radial extension of the homeomorphism has local degree one at every
  point of the complement.
* The orientation of the sphere: for a homeomorphism that is the restriction of a differentiable
  map with injective differentials, the notion says that the map preserves, at every point of the
  complement, an orientation of the 3-sphere as a smooth manifold, whichever of its orientations
  is fixed.
* Examples: the identity of a complement; the homeomorphism that a rotation of the 3-sphere
  induces from the complement of a set onto the complement of the rotated set; the restriction of
  the end of an isotopy of the sphere; ambient isotopic knots have complements that are
  homeomorphic by an orientation-preserving homeomorphism.
* Values: a homeomorphism of complements of closed proper subsets that is the restriction of a
  linear isometry of `ℝ⁴` is orientation-preserving exactly when the isometry has determinant `1`.
* Non-examples: the restriction of the reflection `x₂ ↦ -x₂` to the complement of a closed
  proper subset, which goes onto the complement of the mirror image; the unknot is its own
  mirror image, and the reflection gives a homeomorphism of its complement onto itself that is
  not orientation-preserving.
* Properties: composites and inverses of orientation-preserving homeomorphisms of complements of
  closed sets are orientation-preserving.
-/

namespace SphereKnot

open Metric Set
open scoped Manifold

variable {K K' K'' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-! ### The notion -/

/-- Link. The notion is `Sphere.IsOrientationPreserving` for the homeomorphism, as a map between
subsets of the unit sphere of `ℝ⁴`. -/
theorem complementPreserves_iff_isOrientationPreserving (h : ↥Kᶜ ≃ₜ ↥K'ᶜ) :
    ComplementPreserves h ↔ Sphere.IsOrientationPreserving h :=
  Iff.rfl

/-- The notion of the source. The complement of a closed set `K`, such as a knot, is open, and a
homeomorphism `h` of it onto another complement is orientation-preserving exactly when a map `F`
of `ℝ⁴` that restricts to the radial extension `s • p ↦ s • h p` of `h` has local degree one at
every point of the complement of `K`.  The map `F` chosen plays no role. -/
theorem complementPreserves_iff_forall_isOrientationPreservingAt (hK : IsClosed K)
    (h : ↥Kᶜ ≃ₜ ↥K'ᶜ) {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hF : ∀ (p : ↥Kᶜ) (s : ℝ), 0 < s →
      F (s • ((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) =
        s • ((h p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) :
    ComplementPreserves h ↔
      ∀ p : ↥Kᶜ, IsOrientationPreservingAt F
        ((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) := by
  refine (Sphere.isOrientationPreserving_iff_of_radial hF).trans ?_
  rw [hK.isOpen_compl.interior_eq]
  exact ⟨fun H p => H p p.2, fun H x hx => H ⟨x, hx⟩⟩

/-- Link with the orientations of the 3-sphere as a smooth manifold.  Fix an orientation `o` of
the sphere, as the source does.  Let the homeomorphism `h` of the complement of a closed set `K`
onto the complement of `K'` be the restriction of a self-map `f` of the sphere that is
differentiable with injective differential at the points of the complement of `K`.  Then `h` is
orientation-preserving exactly when `f` preserves the orientation `o` at every point of the
complement of `K`.  The orientation `o` is arbitrary: the condition does not depend on it. -/
theorem complementPreserves_iff_forall_preservesAt
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : IsClosed K) (h : ↥Kᶜ ≃ₜ ↥K'ᶜ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hh : ∀ p : ↥Kᶜ, (h p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = f p)
    (hf : ∀ x ∈ Kᶜ, MDifferentiableAt (𝓡 3) (𝓡 3) f x)
    (hinj : ∀ x ∈ Kᶜ, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    ComplementPreserves h ↔ ∀ x ∈ Kᶜ, o.PreservesAt o f x := by
  have hUV : MapsTo f Kᶜ K'ᶜ := fun x hx => by
    have hx' := (h ⟨x, hx⟩).2
    rwa [hh ⟨x, hx⟩] at hx'
  have hfun : (h : ↥Kᶜ → ↥K'ᶜ) = hUV.restrict f Kᶜ K'ᶜ := funext fun p => Subtype.ext (hh p)
  have key : ComplementPreserves h ↔ ∀ x ∈ Kᶜ,
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) f x := by
    have h1 := Sphere.isOrientationPreserving_restrict_iff_forall_preservesAt 3 hUV
      (by rwa [hK.isOpen_compl.interior_eq]) (by rwa [hK.isOpen_compl.interior_eq])
    rw [hK.isOpen_compl.interior_eq, ← hfun] at h1
    exact h1
  have hconn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  rcases Manifold.Orientation.eq_or_eq_neg o (Manifold.sphereOrientation 3) with rfl | rfl
  · exact key
  · rw [key]
    exact forall₂_congr fun x _ => Manifold.Orientation.preservesAt_neg_neg_iff.symm

/-! ### Examples -/

/-- Example. The identity of the complement of a subset of the 3-sphere, for instance of a knot,
is orientation-preserving. -/
theorem complementPreserves_refl (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ComplementPreserves (Homeomorph.refl ↥Kᶜ) :=
  Sphere.isOrientationPreserving_id

/-- A linear isometry `R` of `ℝ⁴` that carries the subset `K` of the 3-sphere onto the subset
`K'` induces a homeomorphism from the complement of `K` onto the complement of `K'`. -/
theorem exists_homeomorph_compl_of_isometry
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hKK' : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      q ∈ K' ↔ ∃ p ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = R p) :
    ∃ f : ↥Kᶜ ≃ₜ ↥K'ᶜ, ∀ p : ↥Kᶜ,
      ((f p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        R (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let S : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    R.toHomeomorph.subtype fun x => by
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
      exact (congrArg (· = (1 : ℝ)) (R.norm_map x)).to_iff.symm
  have hS : ∀ q, ((S q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      R q := fun q => rfl
  have hmem : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, q ∈ Kᶜ ↔ S q ∈ K'ᶜ := by
    intro q
    rw [mem_compl_iff, mem_compl_iff, not_iff_not, hKK']
    constructor
    · intro hq
      exact ⟨q, hq, hS q⟩
    · rintro ⟨p, hp, hpq⟩
      rw [hS q] at hpq
      rwa [Subtype.ext (R.injective hpq)]
  exact ⟨S.subtype hmem, fun p => rfl⟩

/-- Example. A rotation `R` of the 3-sphere, a linear isometry of `ℝ⁴` of determinant `1`, maps
the complement of a set `K`, for instance of a knot, homeomorphically onto the complement of the
rotated set, and this homeomorphism is orientation-preserving. -/
theorem exists_complementPreserves_rotation (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1) :
    ∃ f : ↥Kᶜ ≃ₜ ↥({q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ p ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = R p}ᶜ),
      (∀ p : ↥Kᶜ, ((f p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        R (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧ ComplementPreserves f := by
  obtain ⟨f, hf⟩ := exists_homeomorph_compl_of_isometry (K := K) R fun q => Iff.rfl
  exact ⟨f, hf, Sphere.isOrientationPreserving_of_det_eq_one R hR hf⟩

/-- Example. The end of an isotopy of the 3-sphere, a continuous family of injective maps of the
sphere that starts at the identity, restricts to an orientation-preserving homeomorphism on the
complement of a closed set: a homeomorphism of complements given by the end of the isotopy is
orientation-preserving. -/
theorem complementPreserves_of_isotopy (hK : IsClosed K)
    {H : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc : Continuous H)
    (hinj : ∀ t, Function.Injective fun x => H (x, t)) (h0 : ∀ x, H (x, 0) = x)
    (h : ↥Kᶜ ≃ₜ ↥K'ᶜ)
    (hh : ∀ p : ↥Kᶜ, (h p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = H (p, 1)) :
    ComplementPreserves h :=
  Sphere.isOrientationPreserving_of_isotopy hK.isOpen_compl hc hinj h0 hh

/-- Property. Equivalent knots have complements that are homeomorphic by an orientation-preserving
homeomorphism: if the piecewise linear knot `K` is piecewise linearly ambient isotopic to `K'`,
then some homeomorphism of the complement of `K` onto the complement of `K'` is
orientation-preserving. -/
theorem exists_complementPreserves_of_plAmbientIsotopic (hK : Knot.IsPiecewiseLinearKnot K)
    (h : Knot.PLAmbientIsotopic K K') : ∃ f : ↥Kᶜ ≃ₜ ↥K'ᶜ, ComplementPreserves f :=
  h.exists_orientationPreserving_homeomorph_compl hK.isCompact.isClosed

/-! ### Values and non-examples -/

/-- Value. Let `K` be a closed proper subset of the 3-sphere, for instance a knot.  A
homeomorphism of its complement onto another complement that is the restriction of a linear
isometry `R` of `ℝ⁴` is orientation-preserving exactly when `R` has determinant `1`. -/
theorem complementPreserves_iff_det_eq_one (hK : IsClosed K) (hne : K ≠ univ)
    (h : ↥Kᶜ ≃ₜ ↥K'ᶜ) (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hh : ∀ p : ↥Kᶜ, ((h p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ComplementPreserves h ↔ LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 :=
  Sphere.isOrientationPreserving_iff_det_eq_one R
    (by rw [hK.isOpen_compl.interior_eq]; exact nonempty_compl.2 hne) hh

/-- Non-example. The mirror image.  A homeomorphism from the complement of a closed proper subset
of the 3-sphere, for instance of a knot, onto another complement that is given by the reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` is not orientation-preserving. -/
theorem not_complementPreserves_of_mirror (hK : IsClosed K) (hne : K ≠ univ) (h : ↥Kᶜ ≃ₜ ↥K'ᶜ)
    (hh : ∀ (p : ↥Kᶜ) (i : Fin 4),
      ((h p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i =
        if i = 2 then -((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i
        else ((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i) :
    ¬ ComplementPreserves h := by
  have hh' : ∀ p : ↥Kᶜ, ((h p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = SphereDegree.coordReflection (2 : Fin 4)
        (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    intro p
    ext i
    rw [hh p i, SphereDegree.coordReflection_apply]
  rw [complementPreserves_iff_det_eq_one hK hne h _ hh', SphereDegree.det_coordReflection]
  norm_num

/-- Example and non-example on a knot.  The unknot `Knot.sphereUnknot`, the great circle
`x₂ = x₃ = 0` of the 3-sphere, is its own mirror image under the reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)`.  So the reflection restricts to a homeomorphism of the
complement of the unknot onto itself, and this homeomorphism is not orientation-preserving,
whereas the identity of the complement is. -/
theorem exists_homeomorph_compl_sphereUnknot_not_complementPreserves :
    ∃ f : ↥Knot.sphereUnknotᶜ ≃ₜ ↥Knot.sphereUnknotᶜ,
      (∀ (p : ↥Knot.sphereUnknotᶜ) (i : Fin 4),
        ((f p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i =
          if i = 2 then
            -((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i
          else ((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i) ∧
        ¬ ComplementPreserves f ∧ ComplementPreserves (Homeomorph.refl ↥Knot.sphereUnknotᶜ) := by
  have hfix : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, p ∈ Knot.sphereUnknot →
      SphereDegree.coordReflection (2 : Fin 4) (p : EuclideanSpace ℝ (Fin 4)) = p := by
    intro p hp
    ext i
    rw [SphereDegree.coordReflection_apply]
    split_ifs with hi
    · rw [hi, hp.1, neg_zero]
    · rfl
  obtain ⟨f, hf⟩ := exists_homeomorph_compl_of_isometry (K := Knot.sphereUnknot)
    (K' := Knot.sphereUnknot) (SphereDegree.coordReflection (2 : Fin 4)) fun q =>
      ⟨fun hq => ⟨q, hq, (hfix q hq).symm⟩, fun ⟨p, hp, hpq⟩ => by
        rw [hfix p hp] at hpq
        rwa [Subtype.ext hpq]⟩
  have hf' : ∀ (p : ↥Knot.sphereUnknotᶜ) (i : Fin 4),
      ((f p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i =
        if i = 2 then
          -((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i
        else ((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i := by
    intro p i
    rw [hf p, SphereDegree.coordReflection_apply]
  have hcl : IsClosed Knot.sphereUnknot :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  have hne : Knot.sphereUnknot ≠ univ := by
    intro h
    have h2 : (⟨EuclideanSpace.single 2 (1 : ℝ), by simp⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Knot.sphereUnknot := h ▸ mem_univ _
    have h3 := h2.1
    simp at h3
  exact ⟨f, hf', not_complementPreserves_of_mirror hcl hne f hf', complementPreserves_refl _⟩

/-! ### Properties -/

/-- Property. The composite of two orientation-preserving homeomorphisms of complements of closed
sets, for instance of knots, is orientation-preserving. -/
theorem ComplementPreserves.trans (hK' : IsClosed K') {f : ↥Kᶜ ≃ₜ ↥K'ᶜ} {g : ↥K'ᶜ ≃ₜ ↥K''ᶜ}
    (hf : ComplementPreserves f) (hg : ComplementPreserves g) :
    ComplementPreserves (f.trans g) :=
  Sphere.IsOrientationPreserving.comp hK'.isOpen_compl hg hf

/-- Property. The inverse of an orientation-preserving homeomorphism of complements of closed
sets, for instance of knots, is orientation-preserving. -/
theorem ComplementPreserves.symm (hK : IsClosed K) (hK' : IsClosed K') {f : ↥Kᶜ ≃ₜ ↥K'ᶜ}
    (hf : ComplementPreserves f) : ComplementPreserves f.symm :=
  Sphere.IsOrientationPreserving.symm hK.isOpen_compl hK'.isOpen_compl hf

end SphereKnot
