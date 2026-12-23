import Canon.WFoam.Expansion

/-!
# v-small expansions of w-tangled foams

The v-small expansions of Bar-Natan and Dancso, *Finite type invariants of w-knotted
objects II*, Section 4.4: the homomorphic expansions `Z : wTF → 𝒜ˢʷ` of w-tangled foams whose
value `V` on the vertex has a term of degree one without short arrows.

## Main definitions

* `WFoamB.IsVSmallExpansion`: `Z` is a homomorphic expansion of w-tangled foams and the term of
  degree one of its value on the vertex, read in `𝒜ˢʷ(↑₂)`, is a combination of the two arrows
  that run from one strand to the other.
* `WFoamB.IsVSmallExpansion.NoShortArrows`: the condition on the value on the vertex alone, for
  any family of maps on w-tangled foams or on orientable w-tangled foams.

`WFoamB.ArrowSpace.IsVSmall` states the condition on the vertex for a value `V = e^v` with `v`
primitive; `VSmall/Sanity.lean` proves that it implies the condition here and that the two
agree on the exponentials of wheels, trees and short arrows.
-/

namespace WFoamB

variable (K : Type*) [Field K]

/-- The value on the vertex of a family of maps `Z` from the foams of each skeleton to
sequences of arrow diagrams **has no short arrows in degree one**. The value of `Z` on the
vertex is read as an element `V` of the completed algebra `𝒜ˢʷ(↑₂)` of arrow diagrams on the
two strands that merge at the vertex, the stem carrying no arrow end
(`ArrowSpace.IsVertexValue`). Its term `V₁` of degree one is a combination of diagrams with a
single arrow, and the condition is that `V₁` is a combination of the diagrams whose arrow has
its tail on one of the two strands and its head on the other: no short arrow, with both ends
on one strand, is needed. Here `o = false` gives the w-tangled foams and `o = true` the
orientable ones. -/
def IsVSmallExpansion.NoShortArrows (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) : Prop :=
  ∃ V : GradedCompletion (ArrowAlgebra.degreePart K 2), ArrowSpace.IsVertexValue K o Z V ∧
    GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 V ∈
      Submodule.span K {x : ArrowAlgebra K 2 |
        ∃ i j : Fin 2, i ≠ j ∧ x = ArrowAlgebra.of K (StrandDiagram.arrow i j)}

/-- A **v-small expansion**: a homomorphic expansion `Z : wTF → 𝒜ˢʷ` of w-tangled foams such
that the term of degree one of its value on the vertex has no short arrows. The value of `Z`
on the vertex is read as an element `V` of the completed algebra `𝒜ˢʷ(↑₂)` of arrow diagrams on
the two strands that merge at the vertex, the stem carrying no arrow end. Its term `V₁` of
degree one is a combination of diagrams with a single arrow, and `Z` is v-small when `V₁` is a
combination of the diagrams whose arrow has its tail on one of the two strands and its head on
the other: no short arrow, with both ends on one strand, occurs.

See more: bar-natan-dancso-w-knotted-ii p.40
Convention: K is any field, in the source the rationals; V is named by ArrowSpace.IsVertexValue, as the element that, placed on the two edges merging at the vertex, is Z of the vertex; "no short arrows" says that the degree-one term of V lies in the span of the two arrows between the strands. -/
def IsVSmallExpansion
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m) : Prop :=
  IsHomomorphicExpansion K Z ∧ IsVSmallExpansion.NoShortArrows K false Z

end WFoamB
