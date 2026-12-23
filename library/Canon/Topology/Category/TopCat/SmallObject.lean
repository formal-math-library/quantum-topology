import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic

universe u

open CategoryTheory

namespace Topology

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- A map `f : A → B` of topological spaces is a *relative T1 inclusion* if it is an inclusion
(a topological embedding: injective, with `A` carrying the topology induced from `B`) and, for
every open subset `U` of `A` and every point `b` of `B` not in the image of `f`, there is an open
subset `V` of `B` containing the image of `U` but not containing `b`. No separation axiom is
imposed on `A` or `B`, and the image of `f` need not be closed.
Original citation: Riehl, Categorical Homotopy Theory, §14.5.
See more: Dugger–Isaksen, Hypercovers in topology, arXiv:math/0111287, Appendix A, definition before
Lemma A.2.
Catalogue: ht-def-relative-t1-inclusion. -/
structure IsRelativeT1Inclusion (f : A → B) : Prop where
  /-- A relative T1 inclusion is an inclusion: a topological embedding.
  Original citation: Riehl, Categorical Homotopy Theory, §14.5.
  See more: Dugger–Isaksen, Hypercovers in topology, arXiv:math/0111287, Appendix A, definition before
  Lemma A.2.
  Catalogue: ht-def-relative-t1-inclusion. -/
  isEmbedding : IsEmbedding f
  /-- Every open subset of `A` is contained in an open subset of `B` missing a given point of
  `B` outside the image of `f`.
  Original citation: Riehl, Categorical Homotopy Theory, §14.5.
  See more: Dugger–Isaksen, Hypercovers in topology, arXiv:math/0111287, Appendix A, definition before
  Lemma A.2.
  Catalogue: ht-def-relative-t1-inclusion. -/
  exists_isOpen_image_subset_notMem :
    ∀ U : Set A, IsOpen U → ∀ b ∉ Set.range f,
      ∃ V : Set B, IsOpen V ∧ f '' U ⊆ V ∧ b ∉ V

end Topology

namespace TopCat

open Topology

/-- The class of relative T1 inclusions in `TopCat`: a morphism `f : X ⟶ Y` belongs to it when
its underlying continuous map is a relative T1 inclusion in the sense of
`Topology.IsRelativeT1Inclusion` (an embedding such that every open of `X` extends to an open of
`Y` avoiding any given point of `Y` outside the image). This is the class whose sequential
composites the tower lemma for compact spaces is about.
Original citation: Riehl, Categorical Homotopy Theory, §14.5.
See more: Dugger–Isaksen, Hypercovers in topology, arXiv:math/0111287, Appendix A, definition before
Lemma A.2.
Catalogue: ht-def-relative-t1-inclusion. -/
def relativeT1Inclusions : MorphismProperty TopCat.{u} :=
  fun _ _ f => IsRelativeT1Inclusion f

end TopCat
