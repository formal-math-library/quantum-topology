/-
The trichotomy for the surfaces whose Euler characteristic is not negative.
-/
import Canon.Surface.NielsenThurstonTypes.Proofs.SmallTypes.Sphere
import Canon.Surface.NielsenThurstonTypes.Proofs.SmallTypes.Torus

/-!
# Surfaces of Euler characteristic at least zero

These are the spheres with at most two punctures, all of whose classes are periodic, and the
closed torus, whose classes are sorted by trace and determinant of their matrices.

## Main results

* `Surface.trichotomy_of_small`: the trichotomy when `2g + n ≤ 2`.
-/

open scoped Manifold

namespace Surface

/-- The trichotomy for spheres with at most two punctures and for the closed torus. -/
theorem trichotomy_of_small {S Sbar : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
    {o : Manifold.Orientation (𝓡 2) S} {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (hsmall : 2 * g + n ≤ 2) (f : HomeoMod o (∅ : Set S)) :
    IsPeriodicClass f ∨ IsReducibleClass f ∨ IsPseudoAnosovClass ι f := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact .inl (isPeriodicClass_of_sphere hS (by omega) f)
  · obtain rfl : g = 1 := by omega
    obtain rfl : n = 0 := by omega
    exact trichotomy_of_torus hS f

end Surface
