/-
Tests for the reverse of a presentation of a Seifert manifold.
-/
import Canon.Lemmas.Links3.Seifert.PresentationAction
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Published3.Seifert.ReversePresentation

/-!
# Tests for `Published3.SeifertPresentation.reverse`

* The pieces stay the same subsets of the manifold (`range_reverse_bundle`, `range_reverse_tube`),
  and the circle turns the fibres in the opposite direction (`reverse_smul`).
* The manifold with the slopes `α_i/β_i` and the opposite orientation is the one with the slopes
  `-α_i/β_i` (`nonempty_neg_iff`).
* The section `{t = 1}` of the circle bundle stays (`reverse_bundle_one`), and reversing twice
  gives the pieces back (`reverse_reverse_bundle`, `reverse_reverse_tube`).
-/

namespace Published3.SeifertPresentation

open Set Topology Manifold3 Metric
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {α β : Fin (n + 2) → ℤ}
  (P : SeifertPresentation o α β)

/-- Property. The circle bundle stays the same part of the manifold. -/
theorem range_reverse_bundle : range P.reverse.bundle = range P.bundle := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(y.1, y.2⁻¹), congrArg P.bundle (Prod.ext rfl (inv_inv y.2))⟩

/-- Property. The solid tori stay the same parts of the manifold. -/
theorem range_reverse_tube (i : Fin (n + 2)) : range (P.reverse.tube i) = range (P.tube i) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(y.1, y.2⁻¹), congrArg (P.tube i) (Prod.ext rfl (inv_inv y.2))⟩

/-- Property. The circle turns the fibres of the reverse in the opposite direction. -/
theorem reverse_smul (θ : Circle) (x : M) :
    (letI := P.reverse.circleAction; θ • x) = (letI := P.circleAction; θ⁻¹ • x) := by
  rcases P.reverse.exists_eq x with ⟨⟨z, t⟩, rfl⟩ | ⟨i, ⟨z, w⟩, rfl⟩
  · refine (P.reverse.circleAction_bundle θ z t).trans (Eq.trans ?_
      (P.circleAction_bundle θ⁻¹ z t⁻¹).symm)
    exact congrArg P.bundle (Prod.ext rfl (mul_inv θ t))
  · refine (P.reverse.circleAction_tube θ i z w).trans (Eq.trans ?_
      (P.circleAction_tube θ⁻¹ i z w⁻¹).symm)
    refine congrArg (P.tube i) (Prod.ext (Subtype.ext ?_) ?_)
    · show ((θ ^ (-P.b i) : Circle) : ℂ) * z = ((θ⁻¹ ^ P.b i : Circle) : ℂ) * z
      rw [inv_zpow, zpow_neg]
    · show (θ ^ (-β i) * w)⁻¹ = θ⁻¹ ^ (-β i) * w⁻¹
      rw [mul_inv, inv_zpow]

/-- Property. The manifold with the opposite orientation has the slopes `-α_i/β_i`. -/
theorem nonempty_neg_iff :
    Nonempty (SeifertPresentation (-o) (fun i => -α i) β) ↔
      Nonempty (SeifertPresentation o α β) := by
  refine ⟨fun ⟨P⟩ => ⟨?_⟩, fun ⟨P⟩ => ⟨P.reverse⟩⟩
  have h := P.reverse
  simp only [neg_neg, Manifold.Orientation.neg_neg] at h
  exact h

/-- Value. The fibres are reflected in the section `{t = 1}`, which stays. -/
theorem reverse_bundle_one (z : holedAnnulus n) : P.reverse.bundle (z, 1) = P.bundle (z, 1) :=
  congrArg P.bundle (Prod.ext rfl inv_one)

/-- Property. Reversing twice gives the circle bundle back. -/
theorem reverse_reverse_bundle : P.reverse.reverse.bundle = P.bundle :=
  funext fun x => congrArg P.bundle (Prod.ext rfl (inv_inv x.2))

/-- Property. Reversing twice gives the solid tori back. -/
theorem reverse_reverse_tube (i : Fin (n + 2)) : P.reverse.reverse.tube i = P.tube i :=
  funext fun x => congrArg (P.tube i) (Prod.ext rfl (inv_inv x.2))

end Published3.SeifertPresentation
