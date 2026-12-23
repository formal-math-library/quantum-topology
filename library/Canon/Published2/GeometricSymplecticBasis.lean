/-
Geometric symplectic bases of a surface.
-/
import Canon.Published2.Heegaard.DualCurves
import Canon.Surface.Basic

/-!
# Geometric symplectic bases

On a closed surface of genus `g` one can draw `2g` simple closed curves `α i`, `β i`, two around
each handle, such that `α i` and `β i` cross once and all other pairs of curves are disjoint.  Their
homology classes, suitably directed, form a symplectic basis of the first homology of the surface.

## Main definitions

* `Published2.IsSymplecticSystem J α β`: the curves `α i`, `β i` intersect in this way.
* `Published2.IsGeometricSymplecticBasis J α β`: they are as many pairs as the surface has handles.
-/

open Set
open scoped Manifold

namespace Published2

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The smooth simple closed curves `α i` and `β i` on the surface `S` form a **symplectic system**:
they intersect like the curves of a geometric symplectic basis.  So `α i` and `β i` have exactly one
common point, at which they are transverse, and any two other curves of the system are disjoint.

See more: gjs-finiteness-skein-modules p.24
Convention: any number of pairs of curves on any surface; in the source there are as many as the genus, which is asked of a geometric symplectic basis only. The curves are given with parametrisations, and not as embedded annuli. -/
structure IsSymplecticSystem {ι : Type*} (α β : ι → Circle → S) : Prop
    extends Heegaard.IsGeometricallyDual J α β where
  /-- Neither two of the curves `α i` nor two of the curves `β i` meet. -/
  disjoint_pairs : Pairwise fun i j =>
    Disjoint (range (α i)) (range (α j)) ∧ Disjoint (range (β i)) (range (β j))

/-- The smooth simple closed curves `α 0, β 0, …, α (g - 1), β (g - 1)` are a **geometric symplectic
basis** of the surface `S` of genus `g`: `α i` and `β i` have exactly one common point, at which
they are transverse, and any two other curves are disjoint.

See more: putman-johnson-homomorphism-its p.28
See more: gjs-finiteness-skein-modules p.24
Convention: the surface is closed or has one boundary circle; the curves are given with parametrisations and in pairwise minimal position. -/
structure IsGeometricSymplecticBasis {g : ℕ} (α β : Fin g → Circle → S) : Prop
    extends IsSymplecticSystem J α β where
  /-- The surface has genus `g`, and it is closed or has one boundary circle. -/
  isOfType : ∃ n ≤ 1, Surface.IsOfType S g n 0

end Published2
