/-
The space of a sphere in the SO(3) theories is a line.
-/
import Canon.Bridge.Proofs.BHMV.SplittingFinite
import Canon.Bridge.Proofs.GilmerMasbaum.OddDimension
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.Dimension
import Canon.Surface.ClosedOriented

/-!
# The space of a sphere

A Heegaard splitting of genus zero cuts the 3-sphere into two balls.  At a root of unity of order
`2r`, `r` odd, the space of such a splitting has dimension one, and so every subspace of it is
trivial.

## Main results

* `RefinedNotions.SO3Theory.finrank_bhmvSpace_le_one`: the dimension is at most one.
* `RefinedNotions.SO3Theory.eq_bot_or_eq_top_of_genus_zero`: there are no subspaces but zero and the
  whole space.
-/

open scoped Manifold ContDiff
open WRT

namespace RefinedNotions.SO3Theory

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {r : ℕ} {A : ℂˣ}

/-- The space of a Heegaard splitting of genus zero has dimension at most one. -/
theorem finrank_bhmvSpace_le_one [CompactSpace F] {oF : Manifold.Orientation (𝓡 2) F}
    (s : HeegaardSplitting oF 0) (hr : 3 ≤ r) (hr' : Odd r) (hA : IsPrimitiveRoot A (2 * r)) :
    Module.finrank ℂ (BHMVSpace s ℂ A) ≤ 1 := by
  obtain ⟨m, rfl⟩ := hr'
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.2 hA
  rw [FurtherNotions.QuantumAction.finrank_bhmvSpace_eq hr hA' s]
  refine (Canon.BHMVPlanar.finrank_bhmvStateSpace_le_card_colouredPath (g := 0) (by omega) hA').2
    |>.trans (Fintype.card_le_one_iff.2 fun x y => Subtype.ext (Prod.ext (Subsingleton.elim _ _)
      (funext fun t => Fin.ext ?_)))
  obtain rfl : t = 0 := Fin.ext (by omega)
  exact (Finset.mem_filter.1 x.2).2.1.trans (Finset.mem_filter.1 y.2).2.1.symm

/-- **The space of the sphere is a line**: the space of a Heegaard splitting of genus zero has no
subspaces but zero and itself. -/
theorem eq_bot_or_eq_top_of_genus_zero {Fg : Surface.ClosedOriented F 0}
    (s : HeegaardSplitting Fg.orientation 0) (hr : 3 ≤ r) (hr' : Odd r)
    (hA : IsPrimitiveRoot A (2 * r)) (W : Submodule ℂ (BHMVSpace s ℂ A)) : W = ⊥ ∨ W = ⊤ := by
  have : CompactSpace F := Fg.isOfType.compactSpace
  have := s.finite_bhmvSpace hr (IsPrimitiveRoot.coe_units_iff.2 hA)
  refine or_iff_not_imp_left.2 fun hW => Submodule.eq_top_of_finrank_eq
    ((Submodule.finrank_le W).antisymm ((finrank_bhmvSpace_le_one s hr hr' hA).trans ?_))
  exact Submodule.one_le_finrank_iff.2 hW

end RefinedNotions.SO3Theory
