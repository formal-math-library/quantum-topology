/-
Restriction to an open subset of the cohomology classes with compact support there.
-/
import Canon.Published3.AlgebraicTopology.SupportedClasses

/-!
# Restriction of cohomology classes with compact support

A class of a space with compact support in an open subset restricts to a class of that subset with
compact support.

## Main definition

* `Published3.restrictClasses R A i hi q`: this restriction, for an open embedding `i`.
-/

universe u v w

open AlgebraicTopology Topology

noncomputable section

namespace Published3

variable (R : Type w) [CommRing R] {U X : Type u} [TopologicalSpace U] [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- For an open embedding `i : U → X` the **restriction of the classes with compact support in
`U`**: the pull-back `i^*` sends the classes of `X` with compact support in the image of `i` to
classes of `U` with compact support.

Original citation: Hatcher, Algebraic Topology, 3.3.
See more: standard notion (Druţu, Kapovich, Geometric Group Theory) -/
def restrictClasses (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ) :
    supportedClasses R A (Set.range i) q →ₗ[R] supportedClasses R A (Set.univ : Set U) q :=
  (singularCohomologyB.map R A q i).restrict <| by
    rintro _ ⟨K, hK, c, rfl⟩
    refine ⟨inducedPreimage i hi.isInducing K hK, Set.subset_univ _, ?_⟩
    rw [map_forget q i (mapsTo_compl_inducedPreimage i hi.isInducing K hK) c]
    exact ⟨_, rfl⟩

end Published3
