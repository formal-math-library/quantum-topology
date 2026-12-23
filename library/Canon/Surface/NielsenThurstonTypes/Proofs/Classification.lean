/-
The Nielsen–Thurston classification.
-/
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Minimal
import Canon.Surface.NielsenThurstonTypes.Proofs.Efficient
import Canon.Surface.NielsenThurstonTypes.Proofs.Gluing.Compose
import Canon.Surface.NielsenThurstonTypes.Proofs.SmallTypes

/-!
# The classification of mapping classes

* `Surface.isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass_proved`: every class is
  periodic, reducible or pseudo-Anosov.
-/

open scoped Manifold

namespace Surface

/-- Nielsen–Thurston trichotomy.

Route: departure from the survey, which quotes the classification: Bestvina–Handel's combinatorial
proof.  Spheres with at most two punctures and the torus are sorted by hand
(`trichotomy_of_small`); with punctures, a least fat map representing a class which is not
reducible has words of one dart and is periodic, or carries gluing data
(`FatGraph.exists_efficient`), whose rectangles glue to a stretched representative
(`FatGraph.Represents.isPseudoAnosovClass_of_gluingData`); a closed surface is punctured at a
periodic orbit of least growth (`isPseudoAnosovClass_of_not_periodic_of_not_reducible`). -/
theorem isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass_proved {S Sbar : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [TopologicalSpace Sbar] (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar) (g n : ℕ)
    (hS : IsPuncturedSurface ι g n) (f : HomeoMod o (∅ : Set S)) :
    IsPeriodicClass f ∨ IsReducibleClass f ∨ IsPseudoAnosovClass ι f := by
  by_cases hsmall : 2 * g + n ≤ 2
  · exact trichotomy_of_small hS hsmall f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hper : IsPeriodicClass f
    · exact Or.inl hper
    by_cases hred : IsReducibleClass f
    · exact Or.inr (Or.inl hred)
    exact Or.inr (Or.inr
      (isPseudoAnosovClass_of_not_periodic_of_not_reducible hS (by omega) f hper hred))
  · refine (FatGraph.exists_efficient hS hn (by omega) f).imp id (Or.imp id ?_)
    rintro ⟨G, gm, h, -, -, -, -, -, ⟨D⟩⟩
    exact h.isPseudoAnosovClass_of_gluingData hS (by omega) D

end Surface
