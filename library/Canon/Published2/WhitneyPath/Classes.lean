/-
Homotopy classes of Whitney disks as homotopy classes of paths in the space of paths that join two
subsets.
-/
import Canon.Published2.WhitneyPath

/-!
# Classes of Whitney disks as classes of paths

A Whitney disk is a path in the space of the paths that join two subsets, and a homotopy of Whitney
disks is a homotopy of such paths.

## Main definition

* `Published2.WhitneyPath.ofClass hx hy`: the classes of Whitney disks from `x` to `y` are the
  homotopy classes of paths from the constant path at `x` to the constant path at `y`.
-/

open HeegaardFloer

namespace Published2.WhitneyPath

variable {X : Type*} [TopologicalSpace X]

/-- The set `π₂(x, y)` of homotopy classes of Whitney disks from `x` to `y`, **identified** with the
set of homotopy classes of paths in the space `Ω(Tα, Tβ)` from the constant path at `x` to the
constant path at `y`.  The class of a disk goes to the class of the disk viewed as a path.  For
`x = y` the paths are loops, and `π₂(x, x)` is the fundamental group of `Ω(Tα, Tβ)` at the constant
path.

See more: ozsvath-szabo-holomorphic-disks p.13
Convention: for any two common points of any two subsets of a topological space; the source has `x = y` and the tori of a Heegaard diagram. -/
noncomputable def ofClass {Tα Tβ : Set X} {x y : X} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    WhitneyClass Tα Tβ x y ≃ Path.Homotopic.Quotient (X := PathSpace Tα Tβ)
      (WhitneyPath.constArc x hx) (WhitneyPath.constArc y hy) :=
  WhitneyPath.classEquiv hx hy

end Published2.WhitneyPath
