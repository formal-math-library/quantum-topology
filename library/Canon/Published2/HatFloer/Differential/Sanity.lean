import Canon.Lemmas.Links2.HatFloer.PlaneOrientation
import Canon.Published2.HatFloer.Differential

/-!
# Tests for the differential of the hat complex over the integers

In the plane the real axis and the punctured unit circle bound one bigon, which runs from `-1` to
`1`. The differential counts it, with a sign, when all basepoints lie outside, and it is zero when
one lies inside. Coherent systems of orientations exist.
-/

namespace Published2.HatFloer.Sanity

open HeegaardFloer HeegaardFloer.PlaneModel Set
open scoped Manifold ContDiff

noncomputable section

/-- The differential for the real axis and the punctured unit circle in the plane, with the
basepoints `w` and the standard complex structure. -/
abbrev planeDifferential {k : ℕ} (w : Fin k → ℂ)
    (o : CoherentOrientation ({standardStructure} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ)
      (Fin 1 → ℂ))) realAxisTorus puncturedCircleTorus) :
    (↥(univ : Set ↥(realAxisTorus ∩ puncturedCircleTorus)) →₀ ℤ) →ₗ[ℤ]
      (↥(univ : Set ↥(realAxisTorus ∩ puncturedCircleTorus)) →₀ ℤ) :=
  hatDifferential.model (fun p : Fin 1 → ℂ => p) (fun _ => {z : ℂ | z.im = 0})
    (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -Complex.I}) w o standardStructure univ

/-- No class of disks from a point to itself has index one. -/
theorem not_forall_hasClassMaslovIndex_iff_one (x : ↥(realAxisTorus ∩ puncturedCircleTorus))
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus (x : Fin 1 → ℂ) x) :
    ¬ ∀ μ, HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {z : ℂ | z.im = 0})
      (fun _ => {z : ℂ | ‖z‖ = 1 ∧ z ≠ -Complex.I}) φ μ ↔ μ = 1 := fun h => by
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
    exact one_ne_zero ((hasClassMaslovIndex_same_iff _ φ 1).1 ((h 1).2 rfl))

/-- With a basepoint off the bigon the differential sends `-1` to `± 1` and `1` to zero. -/
theorem planeDifferential_off (o) : ∃ ε : ℤˣ,
    planeDifferential (fun _ : Fin 1 => 2 * Complex.I) o (Finsupp.single ⟨genMinus, trivial⟩ 1) =
        Finsupp.single ⟨genPlus, trivial⟩ (ε : ℤ) ∧
      planeDifferential (fun _ : Fin 1 => 2 * Complex.I) o
        (Finsupp.single ⟨genPlus, trivial⟩ 1) = 0 := by
  obtain ⟨ε, h⟩ := exists_signedDifferential_plane o rfl
  refine ⟨ε, (h _ fun x φ hx => ?_).1 ⟨hasClassMaslovIndex_bigon_iff _, fun _ _ =>
    hasClassMultiplicity_bigonClass_iff_of_off (Or.inr (by norm_num))⟩, (h _ fun x φ hx => ?_).2.2⟩
  iterate 2 exact not_forall_hasClassMaslovIndex_iff_one x φ hx.1

/-- With a second basepoint inside the bigon the differential sends `-1` to zero. -/
theorem planeDifferential_inside (o) :
    planeDifferential ![2 * Complex.I, Complex.I / 2] o (Finsupp.single ⟨genMinus, trivial⟩ 1) =
      0 := by
  obtain ⟨ε, h⟩ := exists_signedDifferential_plane o rfl
  refine (h _ fun x φ hx => not_forall_hasClassMaslovIndex_iff_one x φ hx.1).2.1 fun hx => ?_
  exact one_ne_zero ((hx.2 1 1).1
    ((hasClassMultiplicity_bigonClass_iff_of_im_pos (by norm_num) (by norm_num)).2 rfl))

end

end Published2.HatFloer.Sanity
