import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Other.Proofs.Manifold.TopologicalOrientation
import Mathlib.Data.Setoid.Partition
import Mathlib.Topology.NhdsSet

/-!
# Seifert fibrations of three-manifolds

The fibred solid torus of type `(p, q)` and partitions of a space into circles modelled on it.
-/

noncomputable section

open Set Topology

namespace Canon

/-- The disc rotated by a unit complex number. -/
def rotateDisc (u : Circle) (w : ClosedDisc) : ClosedDisc :=
  ⟨u * w, by
    have := mem_closedBall_zero_iff.mp w.2
    simpa [Circle.norm_coe] using this⟩

/-- The fibre through `x` of the fibred solid torus of type `(p, q)`: the set of points
`(u ^ q * z, u ^ (-p) * w)`, for `x = (z, w)` and `u` running over the circle. It is the union of
the vertical segments of the solid cylinder that the gluing by a rotation through `2πp/q`
joins up.

-/
def fibredSolidTorusFiber (p : ℤ) (q : ℕ) (x : SolidTorus) : Set SolidTorus :=
  range fun u : Circle => (u ^ q * x.1, rotateDisc (u ^ (-p)) x.2)

variable {M : Type*} [TopologicalSpace M]

/-- A Seifert fibration of a space: a partition into circles, the fibres, such that each fibre
has a neighbourhood that is the image of some fibred solid torus of type `(p, q)`, `q > 0`,
under an embedding that carries each of the model fibres onto a fibre.

-/
def IsSeifertFibration (F : Set (Set M)) : Prop :=
  Setoid.IsPartition F ∧
    (∀ C ∈ F, Nonempty (C ≃ₜ Circle)) ∧
    ∀ C ∈ F, ∃ (p : ℤ) (q : ℕ) (φ : SolidTorus → M),
      0 < q ∧ IsCoprime p (q : ℤ) ∧ IsEmbedding φ ∧ range φ ∈ 𝓝ˢ C ∧
        ∀ x, φ '' fibredSolidTorusFiber p q x ∈ F

/-- A Seifert fibred space: an orientable topological 3-manifold, possibly with boundary and
possibly non-compact, that has a Seifert fibration.

-/
def IsSeifertFibred (M : Type*) [TopologicalSpace M] : Prop :=
  IsOrientableManifold 3 M ∧ ∃ F : Set (Set M), IsSeifertFibration F

end Canon
