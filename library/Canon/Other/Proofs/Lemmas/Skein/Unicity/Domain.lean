import Canon.Other.Proofs.Lemmas.Skein.BandModel.SkeinStep
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Domain
import Canon.Other.Proofs.Lemmas.Skein.Unicity.PlaneModels
import Mathlib.Analysis.Complex.Basic

/-!
# Skein algebras at roots of unity are finite over their centres

With `N` the order of `ζ⁴`, the parameter `ε = ζ ^ (N²)` of the Chebyshev–Frobenius homomorphism
is `1`, `-1` or a square root of `-1`. The band graphs of plane models obey the rules of the chord
calculus, so the skein algebra of a surface of finite type at a root of unity is finite over its
centre.

## Main results

* `Canon.pow_sq_orderOf_pow_four_trichotomy`
* `Canon.IsFiniteTypeSurface.moduleFinite_center`
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

/-- With `N` the order of `ζ⁴`, the square of `ε = ζ ^ (N²)` is `1` or `-1`. -/
theorem pow_sq_orderOf_pow_four_trichotomy (ζ : ℂˣ) :
    ζ ^ (orderOf (ζ ^ 4) ^ 2) = 1 ∨ ζ ^ (orderOf (ζ ^ 4) ^ 2) = -1 ∨
      (↑(ζ ^ (orderOf (ζ ^ 4) ^ 2)) : ℂ) * ↑(ζ ^ (orderOf (ζ ^ 4) ^ 2)) = -1 := by
  set N := orderOf (ζ ^ 4)
  set ε := ζ ^ (N ^ 2)
  have h : (ε * ε) * (ε * ε) = 1 := by
    have : ε * ε * (ε * ε) = ((ζ ^ 4) ^ N) ^ N := by
      simp only [ε, ← pow_add, ← pow_mul]
      congr 1
      ring
    rw [this, pow_orderOf_eq_one, one_pow]
  rcases mul_self_eq_one_iff.1
      (show ((ε * ε : ℂˣ) : ℂ) * ((ε * ε : ℂˣ) : ℂ) = 1 by rw [← Units.val_mul, h, Units.val_one])
    with h1 | h1
  · rw [Units.val_mul] at h1
    rcases mul_self_eq_one_iff.1 h1 with h2 | h2
    · exact .inl (Units.ext h2)
    · exact .inr (.inl (Units.ext (by rw [h2, Units.val_neg, Units.val_one])))
  · exact .inr (.inr (by rwa [Units.val_mul] at h1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- The skein algebra at a root of unity of every surface of finite type is finite over its
centre. -/
theorem IsFiniteTypeSurface.moduleFinite_center (o : ManifoldOrientation I F)
    (hF : IsFiniteTypeSurface I F) {ζ : ℂˣ} (hζ : IsOfFinOrder ζ) :
    Module.Finite (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)) (SkeinAlgebra o ℂ ζ) :=
  hF.moduleFinite_center_of_planar_rules hζ o fun _ _ _ _ _ _ _ hG =>
    hG.exists_rules ℂ ζ finrank_euclideanSpace_fin

end Canon

end
