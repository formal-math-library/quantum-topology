import Canon.Other.Proofs.Lemmas.Algebra.FGUpToExponent
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereRealisation
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereZero
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionWedge

/-!
# Spheres are finitely generated up to exponents

Stable stems are trivial in negative degrees and `ℤ` in degree zero. So when each positive stem is
killed by a positive number, every stem, and so the stable homotopy of every sphere, is finitely
generated up to an exponent.

## Main results

* `Canon.StableHomotopy.fgUpToExponent_stem`, `Canon.StableHomotopy.fgUpToExponent_sphereWedge`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Spectrum LinkHomology

/-- When the positive stems have exponents, every stem is finitely generated up to an exponent. -/
theorem fgUpToExponent_stem
    (hstem : ∀ k : ℤ, 0 < k → ∃ e : ℕ, 0 < e ∧
      ∀ c : sphereSpectrum.StableHomotopyGroup k, e • c = 0) (k : ℤ) :
    FGUpToExponent (sphereSpectrum.StableHomotopyGroup k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have := subsingleton_sphereSpectrum_of_neg hk
    exact FGUpToExponent.of_subsingleton
  · exact FGUpToExponent.of_fg.of_equiv (AddEquiv.ofBijective _ bijective_zmultiples_sphereClass)
  · obtain ⟨e, he, h⟩ := hstem k hk
    exact FGUpToExponent.of_nsmul_eq_zero he h

/-- When the positive stems have exponents, the stable homotopy of every sphere is finitely
generated up to an exponent. -/
theorem fgUpToExponent_sphereWedge
    (hstem : ∀ k : ℤ, 0 < k → ∃ e : ℕ, 0 < e ∧
      ∀ c : sphereSpectrum.StableHomotopyGroup k, e • c = 0) (m : ℕ) (k : ℤ) :
    FGUpToExponent ((suspensionSpectrum (sphereWedge m Unit)
      SphereWedge.base).StableHomotopyGroup k) :=
  (fgUpToExponent_stem hstem (k - m)).of_equiv
    ((wedgeSuspensionEquiv Unit m k).trans (cellSphereEquiv m k)).symm

end StableHomotopy

end Canon

end
