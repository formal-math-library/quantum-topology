/-
Proof that a connected subset of a link lies on one component.
-/
import Canon.Port.LinkCarrier.Statements
import Canon.Lemmas.Knot.Isotopy

/-!
# Proof: connected subsets of a link
-/

open scoped Manifold

namespace Port

/-- A nonempty connected subset of the image of a link in three-dimensional Euclidean space lies
in the image of one of the components.

Route: the components are disjoint compact, hence closed, subsets, so a connected subset of their
union lies in one of them (`Knot.Link.exists_subset_range_of_subset_carrier`). -/
theorem exists_subset_range_proved {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsConnected A) (hAL : A ⊆ L.carrier) :
    ∃ m, A ⊆ Set.range (L m) :=
  L.exists_subset_range_of_subset_carrier hA.isPreconnected hA.nonempty hAL

end Port
