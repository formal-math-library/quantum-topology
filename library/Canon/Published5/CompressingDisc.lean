/-
Compressing discs of surfaces in 3-manifolds.
-/
import Canon.Surface.Curve

/-!
# Compressing discs

A surface `F` in a 3-manifold `M` is simplified by surgery along a disc `D` of `M` that meets `F`
exactly in its boundary circle.  The surgery is of use only if the circle does not already bound a
disc in `F`; then `D` is a compressing disc.  The notion is stated in the topological category, for
subsets of a space `M`.

## Main definition

* `Published5.IsCompressingDisc F D`: `D` is a compressing disc for the surface `F`.
-/

open Set Topology

namespace Published5

variable {M : Type*} [TopologicalSpace M]

/-- The subset `D` of the 3-manifold `M` is a **compressing disc** for the surface `F`: it is the
image of an embedding of the closed unit disc that sends exactly the unit circle into `F`, so that
`D ∩ F` is the boundary circle of `D`, and this circle is not the boundary of a disc embedded
in `F`.

See more: purcell-hyperbolic-knot-theory p.162; thurston-gt3m-notes p.82
Convention: the inside of the disc misses the surface; discs are topologically embedded, with no transversality along the boundary circle; stated for every subset `F` of a space `M`, in the sources a surface properly embedded in a 3-manifold. -/
def IsCompressingDisc (F D : Set M) : Prop :=
  ∃ d : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding d ∧ range d = D ∧
    d ⁻¹' F = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ∧
      ¬ Surface.BoundsDisk (X := F) (Subtype.val ⁻¹' D)

end Published5
