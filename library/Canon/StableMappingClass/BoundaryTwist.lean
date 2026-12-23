/-
The left Dehn twist along a boundary circle.
-/
import Canon.Surface.DehnTwist

/-!
# The boundary twist

A surface with a boundary circle has a distinguished mapping class: the Dehn twist of a collar of
that circle. With the left twist as positive, it generates, for a surface with one boundary
circle, the kernel of capping the boundary with a disc with a marked centre.

## Main definition

* `StableMappingClass.IsLeftBoundaryTwist o t`: `t` is the left twist along a boundary circle.
-/

open scoped Manifold ContDiff
open Set Topology

namespace StableMappingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The mapping class `t` of the oriented surface `S` is the **left Dehn twist along a boundary
circle**: for an orientation-preserving collar `a` of the circle, an embedded annulus with its
bottom circle in the boundary, `t` is represented by the left twist
`Surface.AnnulusTwist.twist (-1)` of the collar, extended by the identity. The annulus is oriented
angle first, height second; read with the angle to the right and the height upwards, going up
while the angle falls is turning to the left. When the boundary of `S` is one circle this is the
boundary twist.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: standard notion (Lentner, Mierach, Schweigert, Sommerhäuser, Hochschild Cohomology, Modular Tensor
Categories, and Mapping Class Groups I, arXiv:2003.06527, §1.4 (Definition 1.2 and the twists d_j):
the boundary twist; Wajnryb, An elementary approach to the mapping class group of a surface,
arXiv:math/9912248, Definition 1; Canary, McCullough, Homotopy Equivalences of 3-Manifolds and
Deformation Theory of Kleinian Groups)
Convention: positive is left, as in `Surface.IsPositiveDehnTwist`, the annulus angle first: this is the case of that Dehn twist whose curve is parallel to the boundary, the middle of the collar; the circle is no datum, any serves; with one boundary circle the bottom is the whole boundary and the class unique. -/
def IsLeftBoundaryTwist (t : Surface.Mod o (∅ : Set S)) : Prop :=
  ∃ (a : Circle × Icc (0 : ℝ) 1 → S) (f : Surface.diffeoGroup o (∅ : Set S)),
    IsEmbedding a ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ a ∧
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a ∧
    a '' {p | (p.2 : ℝ) = 0} ⊆ I.boundary S ∧
    (∀ p, (f : S ≃ₜ S) (a p) = a (Surface.AnnulusTwist.twist (-1) p)) ∧
    (∀ x, x ∉ range a → (f : S ≃ₜ S) x = x) ∧
    (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = t

end StableMappingClass
