/-
Heegaard diagrams of splittings of oriented three-manifolds.
-/
import Canon.Manifold.BicollarSide
import Canon.Manifold3.HeegaardSplitting
import Canon.Published2.BoundingDiscs
import Canon.Skein.Algebra

/-!
# Heegaard diagrams of a splitting

A Heegaard splitting of an oriented three-manifold is specified by its oriented surface with two
systems of curves: the lower curves bound disjoint discs in one handlebody, the upper curves in the
other, and each system cuts the surface into a connected piece.

## Main definition

* `Published2.Heegaard.IsSplittingDiagram oF o C U α β`: the surface with the curves `α` and `β` is
  a Heegaard diagram of the splitting along the frontier of `U`.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Heegaard

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ}

/-- The oriented surface `F` with the curves `α 0, …, α (g - 1)` and `β 0, …, β (g - 1)` is a
**Heegaard diagram** of the splitting of the oriented three-manifold `M` into the closure of the
open set `U` and the complement of `U`. The surface is placed in `M` as the level `0` of the
bicollar `C : F × ℝ → M`; it is the oriented boundary of the lower handlebody `closure U`, in which
the curves `α` bound disjoint discs, and the curves `β` bound disjoint discs in the upper one.

See more: ozsvath-szabo-holomorphic-disks p.5
See more: jtz-naturality-mapping-class p.13
Convention: the surface comes with a bicollar that preserves orientation, for its inclusion in `M`; the curves are subsets, without directions; linear independence of the disjoint curves in homology is stated as connectedness of their complement. -/
structure IsSplittingDiagram [T2Space M] (oF : Manifold.Orientation J F)
    (o : Manifold.Orientation (𝓡 3) M) (C : F × ℝ → M) (U : Set M) (α β : Fin g → Set F) :
    Prop where
  /-- The two pieces form a Heegaard splitting. -/
  isHeegaardSplitting : Manifold3.IsSmoothHeegaardSplitting g (closure U) Uᶜ
  /-- The surface with its bicollar is the boundary of the lower piece. -/
  isBicollarBounding : Manifold.IsBicollarBounding J (𝓡 3) C U
  /-- The surface followed by the direction out of the lower piece has the orientation of `M`. -/
  preserves : (Skein.thickenedOrientation oF).Preserves o C
  /-- The curves `α` bound disjoint discs in the lower piece. -/
  lower_bounds : BoundingDiscs.BoundDisjointDiscsIn U fun i => (fun p => C (p, 0)) '' α i
  /-- The curves `β` bound disjoint discs in the upper piece. -/
  upper_bounds :
    BoundingDiscs.BoundDisjointDiscsIn (closure U)ᶜ fun i => (fun p => C (p, 0)) '' β i
  /-- The curves `α` do not separate the surface. -/
  lower_connected : IsConnected (⋃ i, α i)ᶜ
  /-- The curves `β` do not separate the surface. -/
  upper_connected : IsConnected (⋃ i, β i)ᶜ

end Published2.Heegaard
