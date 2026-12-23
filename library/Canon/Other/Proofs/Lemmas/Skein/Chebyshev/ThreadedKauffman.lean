import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadedSelfCrossing
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadedCrossing
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Crossing

/-!
# Threading respects the skein relation

At a Kauffman triple the two strands of the crossing lie on one component or on two. In either
case threading `T_N` satisfies the crossing relation with `A ^ (N²)` in place of `A`.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

open Skein Skein.Plumbing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)} {L : FramedLink I M}

variable [I.Boundaryless] [T2Space M] {o : ManifoldOrientation I M} {A : ℂˣ} {N : ℕ}

/-- A crossing of two components resolves after threading `T_N` with `A ^ (N²)` in place of `A`. -/
theorem SkeinModule.threaded_crossing_of_two_components (hN : 0 < N)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N) (hφ : IsPositiveEmbedding o φ)
    {LA LB : FramedLink I M} (hL : AgreesWith φ K crossingModel L)
    (hLA : AgreesWith φ K smoothingModelA LA) (hLB : AgreesWith φ K smoothingModelB LB)
    (hne : ∀ i, φ (overLine 0) ∈ range (L.curve i) → φ 0 ∉ range (L.curve i))
    {x xA xB : SkeinModule o ℂ A} (hx : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) L x)
    (hxA : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) LA xA)
    (hxB : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) LB xB) :
    x = ((A ^ N ^ 2 : ℂˣ) : ℂ) • xA + (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • xB := by
  obtain ⟨D⟩ := nonempty_crossingEmbedding hφ hL hne
  exact threaded_crossing_of_torus hN hA D.contMDiff D.injective D.isOrientationPreserving
    D.spectators D.disjoint_closure _
    (D.isIsotopic_union isStandardModel_crossingModel agreesWith_crossingLink hL
      isIsotopic_crossingLink) _
    (D.isIsotopic_union isStandardModel_smoothingModelA agreesWith_smoothingLinkA hLA
      isIsotopic_smoothingLinkA) _
    (D.isIsotopic_union isStandardModel_smoothingModelB agreesWith_smoothingLinkB hLB
      isIsotopic_smoothingLinkB) hx hxA hxB

/-- Threading `T_N` satisfies the crossing relation with `A ^ (N²)` in place of `A` at every
Kauffman triple. -/
theorem SkeinModule.threaded_kauffmanTriple (hN : 0 < N)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N)
    (L LA LB : FramedLink I M) (x xA xB : SkeinModule o ℂ A)
    (h : IsKauffmanTriple o L LA LB) (hx : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) L x)
    (hxA : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) LA xA)
    (hxB : IsThreading o A (Chebyshev.C ℂ (N : ℤ)) LB xB) :
    x = ((A ^ N ^ 2 : ℂˣ) : ℂ) • xA + (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • xB := by
  obtain ⟨φ, K, hφ, hL, hLA, hLB⟩ := h
  by_cases hone : ∃ i, φ (overLine 0) ∈ range (L.curve i) ∧ φ 0 ∈ range (L.curve i)
  · obtain ⟨i, htop, hbot⟩ := hone
    exact threaded_crossing_of_disc hN hA hφ hL hLA hLB htop hbot hx hxA hxB
  · exact threaded_crossing_of_two_components hN hA hφ hL hLA hLB
      (fun i ht hb => hone ⟨i, ht, hb⟩) hx hxA hxB

end Canon

end
