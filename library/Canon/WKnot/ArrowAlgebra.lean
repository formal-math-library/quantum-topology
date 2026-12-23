import Canon.Lemmas.WKnot.Juxtaposition
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Topology.Constructions

/-!
# The algebra of arrow diagrams

The space `𝒜ˢʷ(↑)` of arrow diagrams on a long line is a graded algebra under the
juxtaposition product (Bar-Natan and Dancso, *Finite type invariants of w-knotted objects I*,
Section 3.2). This file defines the product, the homogeneous parts of an element, and the
corresponding structure on the graded completion: its topology, the inclusion of the space
and the product of two series.
-/

namespace WKnot

namespace ArrowSpace

/-- The **juxtaposition product** on the space of arrow diagrams on a long line: the bilinear
map whose value on the classes of two diagrams is the class of the diagram obtained by placing
the second after the first along the skeleton.

See more: bar-natan-dancso-w-knotted-i p.27
Convention: the diagram of the first factor comes first along the skeleton; the product of this space is commutative, so the other order gives the same map. -/
noncomputable def mul : ArrowSpace →ₗ[ℚ] ArrowSpace →ₗ[ℚ] ArrowSpace :=
  ((Finsupp.lsum ℚ fun D => LinearMap.toSpanSingleton ℚ (_ →ₗ[ℚ] ArrowDiagram →₀ ℚ)
      (Finsupp.lmapDomain ℚ ℚ (ArrowDiagram.juxtapose D))).compr₂
    (Submodule.mkQ (Submodule.span ℚ arrowRelations))).liftQ₂ _ _
    span_le_ker_freeMul span_le_ker_freeMul_flip

/-- The homogeneous part of degree `m` of an element of the space of arrow diagrams: in a
combination of diagrams, the diagrams with exactly `m` arrows keep their coefficients and the
others are dropped. -/
noncomputable def component (m : ℕ) : ArrowSpace →ₗ[ℚ] degreePart m :=
  Submodule.liftQ _ (freeComponent m) (span_le_ker_freeComponent m)

namespace Completion

/-- The topology of the graded completion: the product of the discrete topologies of the
parts of each degree, so that a sequence converges exactly when its terms in each degree are
eventually constant. -/
instance : TopologicalSpace Completion :=
  Pi.topologicalSpace (t₂ := fun _ => ⊥)

/-- The inclusion of the space of arrow diagrams into its graded completion: an element is
sent to the series of its homogeneous parts. -/
noncomputable def of (x : ArrowSpace) : Completion :=
  fun m => component m x

/-- The **product** of the graded completion of the space of arrow diagrams, which extends
the juxtaposition product to formal infinite sums: the term of degree `m` of a product is the
sum of the products of the term of degree `i` of the first factor and the term of degree `j`
of the second, over all `i + j = m`.

See more: bar-natan-dancso-w-knotted-i p.27
See more: bar-natan-dancso-w-knotted-i p.13 -/
noncomputable def mul (a b : Completion) : Completion :=
  fun m => ∑ p ∈ Finset.antidiagonal m, component m (ArrowSpace.mul (a p.1) (b p.2))

end Completion

end ArrowSpace

end WKnot
