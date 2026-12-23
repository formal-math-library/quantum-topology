/-
Mirror images of knots and of their surgeries.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Knot.Framing
import Canon.Lemmas.Alexander.Unknot
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Manifold3.OrientedSurgeryMirror
import Canon.Surgery.UnknotCharacterisation.Proofs.LensLSpace

/-!
# Mirror images in the surgery characterisation of the unknot

With the orientation of the result reversed, the `p / q` surgery on a knot is the `-p / q`
surgery on its mirror image.  The unknot is its own mirror image and mirror images have
homeomorphic complements, so the question for a negative slope is the one for a positive slope.

## Main results

* `Knot.exists_mirror_surgery`, `Knot.exists_mirror_surgery_unknot`: the mirror surgeries.
* `Knot.isotopicB_unknot_mapDiffeo_reflect_iff`: the mirror image is the unknot exactly when the
  knot is.
* `Knot.isNormalizedAlexanderPolynomial_mapDiffeo_iff`: mirror images have the same normalised
  Alexander polynomials, so the same `Γ`.
* `Knot.exists_mirror_of_homeomorphPreserves`: all the data of the characterisation reflected.
-/

noncomputable section

open Metric
open scoped Manifold ContDiff LaurentPolynomial

namespace Knot

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- Reflecting a link of the sphere twice gives it back. -/
theorem mapDiffeo_reflect_reflect {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (L.mapDiffeo Braid.reflectDiffeomorph).mapDiffeo Braid.reflectDiffeomorph = L :=
  Link.ext fun i t => sphereReflect_sphereReflect (L i t)

/-- The reflection of the sphere fixes the unknot. -/
theorem mapDiffeo_reflect_unknot :
    unknot.toSphere.mapDiffeo Braid.reflectDiffeomorph = unknot.toSphere := by
  rw [← Braid.mirror_toSphere_eq_mapDiffeo, mirror_unknot_eq]

/-- The mirror image of a knot is the unknot exactly when the knot is. -/
theorem isotopicB_unknot_mapDiffeo_reflect_iff
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    (K.mapDiffeo Braid.reflectDiffeomorph).IsotopicB unknot.toSphere ↔
      K.IsotopicB unknot.toSphere := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> have h' := h.mapDiffeo Braid.reflectDiffeomorph
  · rwa [mapDiffeo_reflect_reflect, mapDiffeo_reflect_unknot] at h'
  · rwa [mapDiffeo_reflect_unknot] at h'

/-- The complements of a knot and of its image under a diffeomorphism of the sphere have the same
normalised Alexander polynomials. -/
theorem isNormalizedAlexanderPolynomial_mapDiffeo_iff {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsNormalizedAlexanderPolynomial (L.mapDiffeo Φ).complement Δ ↔
      Alexander.IsNormalizedAlexanderPolynomial L.complement Δ :=
  and_congr_left' (Alexander.isAlexanderPolynomial_iff_of_homeomorph
    (L.mapDiffeoComplementHomeomorph Φ) Δ)

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The mirror surgery.** With the opposite orientation, the `p / q` surgery on a knot is the
`-p / q` surgery along a zero-framed tube of the mirror image. -/
theorem exists_mirror_surgery (hT : T.IsZeroFramed) {p q : ℤ}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    ∃ T' : Tube (K.mapDiffeo Braid.reflectDiffeomorph), T'.IsZeroFramed ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![-p] ![q] (-oM) := by
  refine ⟨(T.mapDiffeo Braid.reflectDiffeomorph).conj, (Tube.isZeroFramed_conj_iff _).2
    ((Tube.isZeroFramed_mapDiffeo_iff T _).2 hT), ?_⟩
  have e : (![-p] : Fin 1 → ℤ) = fun i => -(![p] i) := funext fun i => by fin_cases i; rfl
  rw [e]
  exact hM.mapDiffeo_conj Braid.reflectDiffeomorph_reverses

/-- With the opposite orientation, the `p / q` surgery on the unknot is a `-p / q` surgery on
the unknot. -/
theorem exists_mirror_surgery_unknot {U : Tube unknot.toSphere} (hU : U.IsZeroFramed) {p q : ℤ}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oM) :
    ∃ U' : Tube unknot.toSphere, U'.IsZeroFramed ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U' ![-p] ![q] (-oM) := by
  have h := exists_mirror_surgery hU hM
  rwa [mapDiffeo_reflect_unknot] at h

/-- **Negative slopes reduce to positive ones.** If the `p / q` surgeries on `K` and on the
unknot are homeomorphic by a map preserving orientation, so are the `-p / q` surgeries on the
mirror image and on the unknot, with the opposite orientations. -/
theorem exists_mirror_of_homeomorphPreserves (hT : T.IsZeroFramed) {U : Tube unknot.toSphere}
    (hU : U.IsZeroFramed) {p q : ℤ}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN)
    {f : M ≃ₜ N} (hf : oM.HomeomorphPreserves oN f) :
    ∃ (T' : Tube (K.mapDiffeo Braid.reflectDiffeomorph)) (U' : Tube unknot.toSphere),
      T'.IsZeroFramed ∧ U'.IsZeroFramed ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![-p] ![q] (-oM) ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U' ![-p] ![q] (-oN) ∧
      (-oM).HomeomorphPreserves (-oN) f := by
  obtain ⟨T', hT', hM'⟩ := exists_mirror_surgery hT hM
  obtain ⟨U', hU', hN'⟩ := exists_mirror_surgery_unknot hU hN
  exact ⟨T', U', hT', hU', hM', hN', hf.neg_neg⟩

/-- A space homeomorphic to a surgery with non-zero integral slope on the unknot is an
L-space. -/
theorem isLSpace_of_homeomorph_surgery_unknot_of_ne_zero {U : Tube unknot.toSphere}
    (hU : U.IsZeroFramed) {n : ℤ} (hn : n ≠ 0)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![n] ![1] oM)
    {X : Type*} [TopologicalSpace X] [T2Space X] (f : X ≃ₜ M) : HeegaardFloer.IsLSpace X := by
  rcases hn.lt_or_gt with h | h
  · obtain ⟨U', hU', hM'⟩ := exists_mirror_surgery_unknot hU hM
    exact isLSpace_of_homeomorph_surgery_unknot U' hU' (by omega) hM' f
  · exact isLSpace_of_homeomorph_surgery_unknot U hU (by omega) hM f

end Knot

end
