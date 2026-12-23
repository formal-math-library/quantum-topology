import Canon.Published2.VectorConfiguration.Triangulation
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Flips of triangulations of a vector configuration

A minimal linearly dependent set of vectors, a circuit, splits into two parts by the signs of the
coefficients in its linear relation. The cone over a circuit has two triangulations, and a flip
exchanges one of them for the other one inside a triangulation of a larger configuration.
-/

namespace Published2.VectorConfiguration

/-- The sets `P` and `N` of labels are the two parts of a **circuit** of the configuration of the
vectors `v j`: the vectors with labels in `P ∪ N` are linearly dependent, those with labels in any
proper subset are linearly independent, and in the linear relation between them the coefficients of
the vectors in `P` have one sign and those of the vectors in `N` the other one.

See more: ghrs-1-efficient-triangulations p.35
Convention: a point configuration is given by the vectors `(1, p j)`; for other vectors one of the two parts may be empty. -/
structure IsCircuit {J V : Type*} [DecidableEq J] (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (v : J → V) (P N : Finset J) : Prop where
  nonempty : (P ∪ N).Nonempty
  disjoint : Disjoint P N
  exists_sum_eq : ∃ c : J → 𝕜, (∀ j ∈ P ∪ N, 0 < c j) ∧ ∑ j ∈ P, c j • v j = ∑ j ∈ N, c j • v j
  linearIndepOn : ∀ C ⊂ P ∪ N, LinearIndepOn 𝕜 v (C : Set J)

variable {J V : Type*} [DecidableEq J] (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
  [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The triangulation `T'` arises from the triangulation `T` by a **flip** on a circuit with the parts
`P` and `N`. The cells of `T` that contain `N` are the sets `N ∪ Q ∪ E` for the proper subsets `Q` of
`P` and the sets `E` in some set `L`; they are replaced by the sets `P ∪ M ∪ E` for the proper subsets
`M` of `N` and the same sets `E`.

See more: ghrs-1-efficient-triangulations p.37
Convention: the flip is described by its circuit, and `L` is the common link of the cells of the circuit. -/
def IsFlip (v : J → V) (T T' : Set (Finset J)) : Prop :=
  ∃ (P N : Finset J) (L : Set (Finset J)), IsCircuit 𝕜 v P N ∧ N.Nonempty ∧ N ∈ T ∧
    (∀ E ∈ L, Disjoint E (P ∪ N)) ∧ {C ∈ T | N ⊆ C} = {C | ∃ Q ⊂ P, ∃ E ∈ L, C = N ∪ Q ∪ E} ∧
      T' = {C ∈ T | ¬N ⊆ C} ∪ {C | ∃ M ⊂ N, ∃ E ∈ L, C = P ∪ M ∪ E}

/-- The **flip graph** of the configuration of the vectors `v j` with labels in `A`: its vertices are
the triangulations, and two of them are joined when they differ by a flip.

See more: ghrs-1-efficient-triangulations p.37 -/
def flipGraph (v : J → V) (A : Set J) : SimpleGraph {T : Set (Finset J) // IsTriangulation 𝕜 v A T} :=
  SimpleGraph.fromRel fun T T' => IsFlip 𝕜 v T.1 T'.1

end Published2.VectorConfiguration
