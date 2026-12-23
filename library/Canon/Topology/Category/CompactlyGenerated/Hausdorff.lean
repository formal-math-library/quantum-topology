import Mathlib.Topology.Compactness.CompactlyCoherentSpace

universe u

/-- A topological space `X` is a *(Hausdorff) compactly generated space*, in the convention of
Davis–Kirk, if `X` is Hausdorff and a subset `A` of `X` is closed iff `A ∩ C` is closed for every
compact subset `C` of `X`. Equivalently, `X` is a Hausdorff space whose topology is coherent with
its family of compact subsets: Mathlib's `T2Space X` together with `CompactlyCoherentSpace X`. For
`X : Type u` this is `T2Space X ∧ CompactlyGeneratedSpace X`.
* Examples: every locally compact Hausdorff space and every metrizable space.
* Non-examples: every non-Hausdorff space (for instance the Sierpiński space), and every Hausdorff
  space that is not a k-space (for instance an uncountable product of copies of `ℝ`).
* The empty space and every discrete space are Hausdorff compactly generated spaces.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.1.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, compactly generated
Hausdorff spaces; Freed, Bordism: old and new, Definition 4.28; Hovey–Shipley–Smith, Symmetric
spectra, arXiv:math/9801077, Definition 6.1.1.
Catalogue: ht-def-compactly-generated-space-2. -/
class HausdorffCompactlyGeneratedSpace (X : Type u) [TopologicalSpace X] : Prop
    extends T2Space X, CompactlyCoherentSpace X
