import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.SelfCrossing
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.FigureEightThreading

/-!
# A threaded crossing of a component with itself

A crossing of a component with itself is the figure eight of the twice-punctured disc, or the one
with the other branch raised, beside the other components, so threading `T_N` satisfies the
crossing relation with `A ^ (N²)` in place of `A`, as it does for those two.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

open Skein Skein.TwicePuncturedDisc Skein.Plumbing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {A : ℂˣ} {N : ℕ}

/-- A crossing of a component with itself resolves after threading `T_N` with `A ^ (N²)` in place
of `A`. -/
theorem SkeinModule.threaded_crossing_of_disc (hN : 0 < N)
    (hroot : IsPrimitiveRoot ((A : ℂ) ^ 4) N)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ)
    {K : Set (TangentBundle I M)} {L LA LB : FramedLink I M}
    (hL : AgreesWith φ K crossingModel L) (hA : AgreesWith φ K smoothingModelA LA)
    (hB : AgreesWith φ K smoothingModelB LB) {i : Fin L.numComponents}
    (htop : φ (overLine 0) ∈ range (L.curve i)) (hbot : φ 0 ∈ range (L.curve i))
    {x xA xB : SkeinModule o ℂ A} (hx : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) L x)
    (hxA : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) LA xA)
    (hxB : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) LB xB) :
    x = ((A ^ N ^ 2 : ℂˣ) : ℂ) • xA + (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • xB := by
  have hdisc := isThreading_chebyshev_figureEights A hN hroot
  obtain ⟨Φ, hΦ, hinj, ho, C, hC, h⟩ :=
    DiscPlumbing.exists_embedding_of_selfCrossing hφ hL hA hB htop hbot
  rcases h with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
  · exact threaded_relation_of_embedding hΦ hinj ho C hC _ h₀ _ h₁ _ h₂ hdisc.1
      (SkeinAlgebra.isThreading_stack (SkeinAlgebra.isThreading_flatLift loopLeft)
        (SkeinAlgebra.isThreading_flatLift loopRight))
      (SkeinAlgebra.isThreading_flatLift loopOuter) rfl hx hxA hxB
  · exact threaded_relation_of_embedding hΦ hinj ho C hC _ h₀ _ h₁ _ h₂ hdisc.2
      (SkeinAlgebra.isThreading_flatLift loopOuter)
      (SkeinAlgebra.isThreading_stack (SkeinAlgebra.isThreading_flatLift loopLeft)
        (SkeinAlgebra.isThreading_flatLift loopRight)) rfl hx hxA hxB

end Canon

end
