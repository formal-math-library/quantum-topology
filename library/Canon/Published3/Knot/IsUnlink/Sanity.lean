/-
Tests for trivial links.
-/
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Links3.Knot.PlaneCircles
import Canon.Published3.Knot.IsUnlink

/-!
# Tests for `Published3.IsUnlink`

* A link is trivial exactly when it is isotopic to a link whose components are round circles in the
  plane `z = 0`, side by side or nested.
* A knot is a trivial link exactly when it is an unknot.
* A trivial link stays trivial when its components are renumbered or reversed, or when some of them
  are left out.
* The Hopf link and the trefoil are not trivial.
-/

namespace Published3
namespace IsUnlinkSanity

open scoped Manifold ContDiff
open Real (cos sin)

/-- Property: a link is trivial exactly when it is isotopic to a link whose components are round
circles in the plane `z = 0`. -/
theorem isUnlink_iff_exists_planeCircles {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    IsUnlink L ↔
      ∃ (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (a b ρ : Fin n → ℝ), (∀ i, 0 < ρ i) ∧
          (∀ i t, C i t = !₂[a i + ρ i * cos t, b i + ρ i * sin t, 0]) ∧ L.IsotopicB C := by
  constructor
  · intro h
    refine ⟨Knot.trivialLink n, fun i => i, 0, fun _ => 1 / 4, fun _ => by norm_num, fun i t => ?_,
      h⟩
    rw [Knot.trivialLink_apply]
    ext k
    fin_cases k <;> simp [Knot.latticeCircle] <;> ring
  · rintro ⟨C, a, b, ρ, hρ, hC, h⟩
    exact h.trans (Knot.Link.isotopic_trivialLink_iff.2
      (Knot.Link.isotopicB_unlink_of_planeCircles a b ρ hρ hC))

/-- Property: a link with one component is trivial exactly when it is an unknot. -/
theorem isUnlink_iff_isUnknot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsUnlink K ↔ K.IsUnknot :=
  ⟨fun h => h.trans Knot.trivialLink_one_isotopic_unknot,
    fun h => h.trans Knot.trivialLink_one_isotopic_unknot.symm⟩

/-- Property: a part of a trivial link, with its components in any order, is trivial. -/
theorem IsUnlink.sublink {m n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (h : IsUnlink L)
    (f : Fin m ↪ Fin n) : IsUnlink (L.sublink f) := by
  obtain ⟨C, a, b, ρ, hρ, hC, h⟩ := (isUnlink_iff_exists_planeCircles L).1 h
  exact (isUnlink_iff_exists_planeCircles _).2 ⟨C.sublink f, a ∘ f, b ∘ f, ρ ∘ f, fun i => hρ (f i),
    fun i => hC (f i), h.sublink f⟩

/-- Property: a trivial link stays trivial when some of its components are reversed. -/
theorem IsUnlink.reorient {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (h : IsUnlink L)
    (ε : Fin n → Bool) : IsUnlink (L.reorient ε) :=
  ((Knot.Link.isotopic_trivialLink_iff.1 h).reorient ε).trans
    ((Knot.Link.reorient_isotopic_of_xyCircle (Knot.unlink n) (fun i => 3 * (i : ℝ))
      (fun _ _ => rfl) ε).trans (Knot.unlink_isotopic_trivialLink n))

/-- Non-example: the Hopf link is not trivial. -/
theorem not_isUnlink_hopfLink : ¬ IsUnlink Knot.hopfLink := fun h =>
  Knot.not_isotopic_hopfLink_unlink (Knot.Link.isotopic_trivialLink_iff.1 h)

/-- Non-example: the trefoil is not trivial. -/
theorem not_isUnlink_leftTrefoil : ¬ IsUnlink Knot.leftTrefoil := fun h =>
  Knot.not_isotopic_leftTrefoil_unknot ((isUnlink_iff_isUnknot _).1 h)

end IsUnlinkSanity
end Published3
