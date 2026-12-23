import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Main
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Closed
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.MullerBasis

/-!
# The cases of Müller's basis theorem

Müller's basis theorem for all punctured bordered and closed surfaces follows from that for
triangulated surfaces and for discs with at most two marked points: every connected punctured
bordered surface with boundary is of one of these two kinds.

## Main results

* `Canon.Skein.ReducedStatedSkeinAlgebra.signedMullerBasis_of_cases`.
-/

noncomputable section

open Set Metric

namespace Canon.Skein.ReducedStatedSkeinAlgebra

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- Müller's basis theorem follows from the triangulated case and that of discs with at most two
marked points. -/
theorem signedMullerBasis_of_cases
    (htri : ∀ T : MarkedSurface, IdealTriangulation T →
      LinearIndepOn R id (signedMullerBasis T u) ∧
        Submodule.span R (signedMullerBasis T u) = ⊤)
    (hdisc : ∀ T : MarkedSurface, T.carrier ≃ₜ closedBall (0 : ℂ) 1 → T.BoundaryMarked →
      T.IsPuncturedBordered → T.marked.card ≤ 2 →
      LinearIndepOn R id (signedMullerBasis T u) ∧
        Submodule.span R (signedMullerBasis T u) = ⊤)
    (S : MarkedSurface) (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    LinearIndepOn R id (signedMullerBasis S u) ∧
      Submodule.span R (signedMullerBasis S u) = ⊤ := by
  refine signedMullerBasis_of_connected u (fun T hT h => ?_) S hS
  rcases h with h | h
  · rcases h.nonempty_idealTriangulation_or_exceptional with ⟨⟨t⟩⟩ | h' | ⟨⟨e⟩, hM, hc⟩
    exacts [htri T t, signedMullerBasis_of_boundary_eq_empty h', hdisc T e hM h hc]
  · exact signedMullerBasis_of_boundary_eq_empty h

end Canon.Skein.ReducedStatedSkeinAlgebra

end
