import Canon.TangleGeneral.Local.Proofs.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix

/-!
# Forgetting labels with a right inverse up to equivalence

Let a map `φ` have a map `ψ` before it such that `Z` sees the composite `ψ ≫ φ` as an equivalence,
as happens for the completed families of labels, which every family deforms to.  If `Z` also sees
`p ≫ ψ` as one for some map `p`, it sees `φ` as one, by two out of six.

## Main results

* `TangleGeneral.isWeakEquivalence_precomp_of_rightInverse`
-/

open CategoryTheory
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral

variable {N : ℕ} {Z P A B T : Local.Diagram N} {ψ : A ⟶ B} {φ : B ⟶ T} {p : P ⟶ A}

/-- **A right inverse up to equivalence.** If restriction along `ψ ≫ φ` and along `p ≫ ψ` are weak
equivalences on maps into `Z`, so is restriction along `φ`. -/
theorem isWeakEquivalence_precomp_of_rightInverse
    (h : Canon.IsWeakEquivalence (mapSpace.precomp (ψ ≫ φ) Z))
    (hp : Canon.IsWeakEquivalence (mapSpace.precomp (p ≫ ψ) Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp φ Z) := by
  rw [mapSpace.precomp_comp] at h hp
  exact h.of_comp_comp hp

end TangleGeneral
