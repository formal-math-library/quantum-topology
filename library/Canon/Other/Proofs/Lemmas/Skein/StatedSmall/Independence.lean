import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.BigonBasis
import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.Monogon

/-!
# Independence of Müller's basis of a disc with at most two marked points

An algebra map of the bigon algebra to the ring that takes the arcs to the Kronecker delta makes
Müller's basis of every disc with one or two marked points on the boundary linearly independent.

## Main results

* `Canon.Skein.ReducedStatedSkeinAlgebra.linearIndepOn_signedMullerBasis_disc`
-/

noncomputable section

open Set Metric

namespace Canon.Skein.ReducedStatedSkeinAlgebra

variable {S : MarkedSurface} {R : Type*} [CommRing R] (u : Rˣ)

/-- Müller's basis of a disc with one or two marked points, all on the boundary, is linearly
independent. -/
theorem linearIndepOn_signedMullerBasis_disc (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (hM : S.BoundaryMarked) (hne : S.marked.Nonempty) (hc : S.marked.card ≤ 2)
    (χ : BigonSkeinAlgebra u →ₐ[R] R)
    (hχ : ∀ ν μ, χ (BigonSkeinAlgebra.arc u ν μ) = if ν = μ then (1 : R) else 0) :
    LinearIndepOn R id (signedMullerBasis S u) := by
  rcases (Nat.le_succ_iff.1 hc) with h | h
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (le_antisymm h (Finset.card_pos.2 hne))
    exact linearIndepOn_signedMullerBasis_monogon e u hM hq χ
  · exact linearIndepOn_signedMullerBasis_bigon e u hM h χ hχ

end Canon.Skein.ReducedStatedSkeinAlgebra

end
