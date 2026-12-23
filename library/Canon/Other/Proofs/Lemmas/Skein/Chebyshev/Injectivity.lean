import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.LeadingTerms
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.SurfaceData

/-!
# Injectivity of Chebyshev–Frobenius homomorphisms

Where band graphs obey the rules of the chord calculus, a Chebyshev–Frobenius homomorphism of
positive degree of a connected surface of finite type is injective, by leading terms.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [ConnectedSpace F] {o : ManifoldOrientation I F}

/-- A Chebyshev–Frobenius homomorphism of positive degree is injective, given the rules of band
graphs. -/
theorem IsFiniteTypeSurface.injective_of_isChebyshevThreading (hF : IsFiniteTypeSurface I F)
    {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (hrules : ∀ (A : kˣ) (G : BandData F), IsBandGraph o G →
      ∃ C : ChordCalculus.Rules (Fin G.numEdges) k (SkeinAlgebra o k A),
        C.pos = G.sidePos ∧ C.disc = G.sideDisc ∧ C.val = diagramSkein o k A G)
    {ε ζ : kˣ} {m : ℕ} [NeZero m] {Ch : SkeinAlgebra o k ε →ₐ[k] SkeinAlgebra o k ζ}
    (hCh : IsChebyshevThreading m Ch) : Function.Injective Ch := by
  obtain ⟨ι, -, S, D, hloops⟩ := exists_surfaceData hF k h2 hrules
  exact hCh.injective_of_loops (D ε) (D ζ) (hloops ε ζ)

end Canon

end
