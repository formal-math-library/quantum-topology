/-
Tests for the Kauffman bracket of the skeins of the 3-sphere.
-/
import Canon.Lemmas.Skein.FramingTwist
import Canon.Published3.Skein.SphereBracket
import Canon.Skein.PeripheralAction.Witnesses.TrefoilValue
import Canon.Skein.PeripheralColouredJones

/-!
# Tests for `Published3.sphereBracket`

* The empty link has the value `1`, and this determines the bracket.
* The Kauffman relations: the skein relation, the value of a trivial component, and the change of
  the framing.
* On the links of euclidean space, carried to the sphere, it is the Kauffman bracket of these links.
* The values of the longitude of a knot are the coloured Jones polynomials.
* The value of the left trefoil.
-/

namespace Published3

namespace SphereBracketSanity

open Metric Skein
open scoped Manifold ContDiff

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- Value. The empty link has the value `1`. -/
theorem sphereBracket_empty (R : Type*) [CommRing R] (A : Rˣ) :
    sphereBracket R A (SphereSkeinModule.empty R A) = 1 :=
  (LinearEquiv.symm_apply_eq _).2
    (one_smul R (SphereSkeinModule.empty R A)).symm

/-- Property. A linear map with the value `1` at the empty link is the Kauffman bracket. -/
theorem eq_sphereBracket (f : SphereSkeinModule R A →ₗ[R] R)
    (hf : f (SphereSkeinModule.empty R A) = 1) (x : SphereSkeinModule R A) :
    f x = sphereBracket R A x := by
  have hx : sphereBracket R A x • SphereSkeinModule.empty R A = x :=
    (sphereBracket R A).symm_apply_apply x
  conv_lhs => rw [← hx, map_smul, hf, smul_eq_mul, mul_one]

/-- Property. The skein relation `⟨L₊⟩ = A ⟨L₀⟩ + A⁻¹ ⟨L∞⟩`. -/
theorem sphereBracket_skeinTriple
    {Lp L0 Li : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsSkeinTriple (Manifold.sphereOrientation 3) Lp L0 Li) :
    sphereBracket R A (SkeinModule.mk _ R A Lp) =
      A * sphereBracket R A (SkeinModule.mk _ R A L0) +
        (A⁻¹ : Rˣ) * sphereBracket R A (SkeinModule.mk _ R A Li) := by
  rw [SkeinModule.mk_skeinTriple _ R A h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Property. A trivial component has the value `-A² - A⁻²`: the bracket of the union of a framed
link `L` with a trivial framed knot is this multiple of that of `L`. -/
theorem sphereBracket_trivialUnion
    {L L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsTrivialUnion (Manifold.sphereOrientation 3) L L') :
    sphereBracket R A (SkeinModule.mk _ R A L') =
      (-(A : R) ^ 2 - (A⁻¹ : Rˣ) ^ 2) * sphereBracket R A (SkeinModule.mk _ R A L) := by
  rw [SkeinModule.mk_trivialUnion _ R A h, map_neg, map_smul, smul_eq_mul]
  ring

/-- Property. One positive twist of the framing multiplies the bracket by `-A³`. -/
theorem sphereBracket_framingTwist
    {L L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsFramingTwist (Manifold.sphereOrientation 3) L L') :
    sphereBracket R A (SkeinModule.mk _ R A L') =
      -(A : R) ^ 3 * sphereBracket R A (SkeinModule.mk _ R A L) := by
  rw [SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist _ R A h, map_neg, map_smul,
    smul_eq_mul, neg_mul]

/-- Link. On the framed links of euclidean space, carried to the sphere by the inverse of the
stereographic projection, it is the Kauffman bracket. -/
theorem sphereBracket_euclidean (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ ε : ℝ, ε * ε = 1 ∧ ∀ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      sphereBracket R A (SkeinModule.mk _ R A (L.map (signedStereoInv ε))) =
        L.bracket A := by
  obtain ⟨e, ε, hε, he, h⟩ := SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  exact ⟨ε, hε, fun L => (eq_sphereBracket e.toLinearMap he _).symm.trans (h L)⟩

/-- Link. The coloured Jones polynomial `J_n` of a knot is the bracket of `S_{n-1}` of its
longitude, applied to the empty link. -/
theorem isColouredJones_iff_sphereBracket
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) (J : R) :
    IsColouredJones K A n J ↔ ∃ ρ, IsKnotPeripheralAction (R := R) K A ρ ∧
      sphereBracket R A (inclusionToSphere K R A
        (ρ (Polynomial.aeval (QuantumTorus.threaded A detForm (0, 1))
          (Polynomial.Chebyshev.S R ((n : ℤ) - 1))) (KnotSkeinModule.empty K R A))) = J := by
  refine exists_congr fun ρ => and_congr_right fun _ => ?_
  rw [← LinearEquiv.eq_symm_apply]
  rfl

/-- Example. The left trefoil, with the zero framing, has the bracket
`(A² + A⁻²) (A¹⁶ - A¹² - A⁴)`; the trefoil is given here as the longitude in its complement. -/
theorem sphereBracket_leftTrefoil {T : Knot.Tube Knot.leftTrefoil.toSphere} (hT : T.IsZeroFramed)
    (h : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens Knot.leftTrefoil.toSphere.complement)
      (tubeCollar T)) :
    sphereBracket R A (inclusionToSphere Knot.leftTrefoil.toSphere R A
        (collarAction h R A (torusThreaded R A (0, 1))
          (KnotSkeinModule.empty Knot.leftTrefoil.toSphere R A))) =
      ((A : R) ^ 2 + (A⁻¹ : Rˣ) ^ 2) * ((A : R) ^ 16 - (A : R) ^ 12 - (A : R) ^ 4) := by
  have h1 := inclusion_collarAction_longitude_leftTrefoil (R := R) (A := A) hT h
  rw [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.aeval_X] at h1
  rw [h1, map_smul, sphereBracket_empty, smul_eq_mul, mul_one]

end SphereBracketSanity

end Published3
