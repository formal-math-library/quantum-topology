import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.CollarPlane
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.States
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The picture functional of the four-punctured sphere

A skein of the thickened punctured plane, placed in the middle slab of space, is closed by a state
above and a state below on the four vertical strands over the three points and the point `2`. The
four brackets form a matrix, linear in the skein.

## Main definitions

* `Canon.FourPuncturedSphere.closureLink`: the closure of a state above and a state below;
* `Canon.FourPuncturedSphere.pictureFunctional`: the matrix of brackets.
-/

noncomputable section

open Set Bundle
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.FourPuncturedSphere

open QuantumRep Skein Skein.PlanePicture

/-- The framed link of a state closed above and a state closed below. -/
def closureLink (i j : Fin 2) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (exists_link_closedState i j).choose

/-- The closure lies in the picture, framed by its normal. -/
theorem support_closureLink (i j : Fin 2) :
    (closureLink i j).support = framedPoint '' closedState i j :=
  (exists_link_closedState i j).choose_spec.2

/-- A cap of a state in the low part of its picture is vertical over one of four abscissae. -/
theorem stateCap_low {i b : Fin 2} {u : ℝ} (h : (stateCap i b u).im < 2) :
    (stateCap i b u).re ∈ ({-1, 0, 1, 2} : Set ℝ) := by
  rcases lt_or_ge |u| (1 / 2) with hu | hu
  · have h1 := (cap_core (c := capCentre i b) (h := capHeight i b) (capWidth_pos i b) hu).2.1
    have h2 : 3 ≤ capHeight i b := by fin_cases i <;> fin_cases b <;> norm_num [capHeight]
    rw [stateCap] at h
    linarith
  · rcases le_abs'.1 hu with h' | h'
    · rw [stateCap, cap_re_of_le h']
      fin_cases i <;> fin_cases b <;> norm_num [capCentre, capWidth]
    · rw [stateCap, cap_re_of_ge h']
      fin_cases i <;> fin_cases b <;> norm_num [capCentre, capWidth]

/-- Strictly between the heights `±1` a closure is on the four vertical lines. -/
theorem closedState_re {i j : Fin 2} {w : ℂ} (hw : w ∈ closedState i j) (h : |w.im| < 1) :
    w.re ∈ ({-1, 0, 1, 2} : Set ℝ) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases hw with hw | ⟨v, hw, rfl⟩
  · obtain ⟨b, u, -, rfl⟩ := mem_iUnion.1 hw
    simp only [topPiece, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im] at h1 h2
    simpa [topPiece] using stateCap_low (i := i) (b := b) (u := u) (by norm_num at h1 h2; linarith)
  · obtain ⟨b, u, -, rfl⟩ := mem_iUnion.1 hw
    simp only [topPiece, Complex.conj_im, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im] at h1 h2
    simpa [topPiece] using stateCap_low (i := j) (b := b) (u := u) (by norm_num at h1 h2; linarith)

/-- A closure is on or beyond the planes of height `±1` or on the four vertical lines. -/
theorem closureLink_image_subset (i j : Fin 2) :
    (closureLink i j).image ⊆ {p | 1 ≤ |p 2|} ∪ {p | planeCoord p = 2 ∨ planeCoord p ∈ points} := by
  rw [FramedLink.image, support_closureLink, image_image]
  rintro _ ⟨w, hw, rfl⟩
  show spacePoint w ∈ _
  rcases le_or_gt 1 |w.im| with h | h
  · exact .inl (by simpa [spacePoint] using h)
  refine .inr ?_
  have hre := closedState_re hw h
  have hp : planeCoord (spacePoint w) = (w.re : ℂ) := by
    apply Complex.ext <;> simp [planeCoord_apply, spacePoint]
  show planeCoord (spacePoint w) = 2 ∨ planeCoord (spacePoint w) ∈ points
  rw [hp]
  simp only [mem_insert_iff, mem_singleton_iff] at hre
  rcases hre with h | h | h | h <;> simp [h, points]

/-- The closures miss the thickened punctured plane. -/
theorem disjoint_closureLink (i j : Fin 2) :
    Disjoint (closureLink i j).image (range collarPlane) :=
  disjoint_range_collarPlane (closureLink_image_subset i j)

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The brackets of a skein closed by the states, a matrix linear in the skein. -/
def pictureFunctional :
    SkeinAlgebra (Manifold.planeOrientation.restrict (puncturedOpens points)) R A →ₗ[R]
      Matrix (Fin 2) (Fin 2) R :=
  LinearMap.pi fun i => LinearMap.pi fun j => (SpaceBracket.spaceBracket A).comp
    (SkeinModule.unionMap R A contMDiff_collarPlane injective_collarPlane
      isOrientationPreserving_collarPlane (closureLink i j) (disjoint_closureLink i j))

/-- The entries of the functional are brackets. -/
theorem pictureFunctional_apply
    (x : SkeinAlgebra (Manifold.planeOrientation.restrict (puncturedOpens points)) R A)
    (i j : Fin 2) : pictureFunctional A x i j =
      SpaceBracket.spaceBracket A
        (SkeinModule.unionMap R A contMDiff_collarPlane injective_collarPlane
          isOrientationPreserving_collarPlane (closureLink i j) (disjoint_closureLink i j) x) :=
  rfl

end Canon.FourPuncturedSphere

end
