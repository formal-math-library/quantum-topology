import Mathlib.Topology.PartitionOfUnity

universe u v w

section ParacompactT2

/-- A topological space `X` is *paracompact* in the sense of Milnor–Stasheff and Hatcher if it is
a Hausdorff space and every open covering `{U α}` of `X` has an open covering `{V β}` which
refines it (each `V β` lies in some `U α`) and is locally finite (each point has a neighbourhood
meeting only finitely many `V β`). This is Mathlib's `ParacompactSpace` (which omits the
Hausdorff condition) together with `T2Space`.

Original citation: Milnor, Stasheff, Characteristic Classes, §5.8.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, 3.5; Wikipedia,
Paracompact space.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I-VI, §2.13, Definition; Theorem 2.79; Wikipedia, Paracompact
space; Bauer, Characteristic classes in topology, geometry, and algebra, 3.5.
Catalogue: ht-def-paracompact-space. -/
class ParacompactT2Space (X : Type u) [TopologicalSpace X] : Prop
    extends ParacompactSpace X, T2Space X

/-- A space that is paracompact in Mathlib's sense (every open cover has a locally finite open
refinement) and Hausdorff is paracompact in the sense of Milnor–Stasheff and Hatcher.

Original citation: Milnor, Stasheff, Characteristic Classes, §5.8.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, 3.5; Wikipedia,
Paracompact space.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I-VI, §2.13, Definition; Theorem 2.79; Wikipedia, Paracompact
space; Bauer, Characteristic classes in topology, geometry, and algebra, 3.5.
Catalogue: ht-def-paracompact-space. -/
instance (priority := 100) ParacompactT2Space.of_paracompactSpace_t2Space (X : Type u)
    [TopologicalSpace X] [ParacompactSpace X] [T2Space X] : ParacompactT2Space X :=
  ⟨⟩

end ParacompactT2

namespace PartitionOfUnity

variable {ι : Type u} {κ : Type v} {X : Type w} [TopologicalSpace X] {s : Set X}

/-- A partition of unity `ρ = {φ β}` on `X` is *subordinate to the cover* `U = {U α}` if the
support of each `φ β` (the closure of the set where `φ β` is nonzero, Mathlib's `tsupport`) is
contained in *some* `U α`. The cover may be indexed by a type `κ` different from the index type
`ι` of the partition; Mathlib's `PartitionOfUnity.IsSubordinate` is the variant with `κ = ι` and
`tsupport (φ i) ⊆ U i`. Continuity, the values in `[0, 1]`, local finiteness and the sum `1` on
`s` are part of Mathlib's `PartitionOfUnity ι X s`; the usual case is `s = univ`. That `U` is
an open cover is not required here.
See more: standard textbooks
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I-VI, §2.13, Definition (3); Etingof, Lie groups and Lie algebras,
arXiv:2201.09397, Definition 33.3; Robbin–Salamon, Introduction to Differential Topology -/
def IsSubordinateToCover (ρ : PartitionOfUnity ι X s) (U : κ → Set X) : Prop :=
  ∀ i, ∃ a, tsupport (ρ i) ⊆ U a

end PartitionOfUnity
