/-
Tests for the Hopf link of the 3-sphere.
-/
import Canon.Knot.SphereUnknot
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Knot.BingBorromean
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.TrivialLink
import Canon.Published2.HopfLink.Sphere

/-!
# Tests for the Hopf link of the 3-sphere

The first component is the standard unknot of the 3-sphere, the image of the unit circle of the
plane under the inverse stereographic projection.  The two components are disjoint and have linking
number `1`, so the link is not trivial.  With the second component reversed it is the Hopf link of
space, seen in the 3-sphere.
-/

namespace Published2.HopfLink.SphereSanity

open Metric
open scoped Manifold

/-- The link is the pair of the great circles of the library's constructions. -/
theorem sphereLink_eq_complexHopf : sphereLink = Kirby.complexHopf :=
  Kirby.eq_complexHopf (fun _ => rfl) fun _ => rfl

/-- The first component corresponds to the unit circle of the plane under the stereographic
projection. -/
theorem toSphere_unknot : Knot.unknot.toSphere = sphereLink.component 0 :=
  Knot.Link.ext fun i t => Subtype.ext (Knot.OpenBook.unknot_toSphere_apply i t)

/-- The first component is the circle `z₂ = 0`, the standard unknot of the 3-sphere. -/
theorem carrier_first : (sphereLink.component 0).carrier = Knot.sphereUnknot := by
  rw [← toSphere_unknot, Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot]

/-- The second component is the circle `z₁ = 0`. -/
theorem range_second : Set.range (sphereLink 1) =
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} := by
  refine Set.ext fun p => ⟨?_, fun h => ?_⟩
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, rfl⟩
  · let x : EuclideanSpace ℝ (Fin 4) := p
    have h0 : x 0 = 0 := h.1
    have h1 : x 1 = 0 := h.2
    have hn : ‖(⟨x 2, x 3⟩ : ℂ)‖ = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq x
      rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_four, h0, h1] at h
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      linarith
    obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff _).1 hn
    refine ⟨t, Subtype.ext ?_⟩
    have h2 : x 2 = Real.cos t := by simpa using (congrArg Complex.re ht).symm
    have h3 : x 3 = Real.sin t := by simpa using (congrArg Complex.im ht).symm
    ext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm

/-- The linking number of the two components is `1`. -/
theorem sphereLinkingNumber_sphereLink : sphereLink.sphereLinkingNumber 0 1 = 1 := by
  rw [sphereLink_eq_complexHopf, Kirby.sphereLinkingNumber_complexHopf]

/-- The Hopf link of the 3-sphere is not a trivial link. -/
theorem not_isotopic_trivialLink : ¬ sphereLink.IsotopicB (Knot.trivialLink 2).toSphere := by
  intro h
  have h1 := h.sphereLinkingNumber_eq 0 1
  rw [sphereLinkingNumber_sphereLink, Knot.Link.sphereLinkingNumber_toSphere,
    (Knot.trivialLink_isotopic_unlink 2).linkingNumber_eq, Knot.Link.linkingNumber_unlink] at h1
  exact one_ne_zero h1

/-- The Hopf link of space, seen in the 3-sphere, is this link with its second component
reversed. -/
theorem toSphere_hopfLink_isotopic :
    Knot.hopfLink.toSphere.IsotopicB (sphereLink.reorient ![false, true]) := by
  rw [sphereLink_eq_complexHopf]
  exact Knot.BingBorromean.isotopic_toSphere_hopfLink

end Published2.HopfLink.SphereSanity
