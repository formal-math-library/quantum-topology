/-
Connected subsets of a link in space.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Connected subsets of a link

A connected set inside the union of the components of a link in three-dimensional Euclidean
space lies on one component.
-/

open scoped Manifold

namespace Port

/-- A nonempty connected subset of the image of a link in three-dimensional Euclidean space lies
in the image of one of the components.

Catalogue: qt-thm-w-alias-exists-subset-range -/
theorem exists_subset_range {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsConnected A) (hAL : A ⊆ L.carrier) :
    ∃ m, A ⊆ Set.range (L m) :=
  sorry

end Port
