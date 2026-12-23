/-
Whitney disks as paths in the space of paths that join two subsets.
-/
import Canon.Lemmas.HeegaardFloer.WhitneyPath

/-!
# Whitney disks as paths of paths

The horizontal chords sweep out the closed unit disk from `-i` to `i`.  So a Whitney disk from `x`
to `y` is a path in the space of all paths that join the two subsets `Tα` and `Tβ`, from the
constant path at `x` to the constant path at `y`.

## Main definitions

* `Published2.WhitneyPath.PathSpace Tα Tβ`: the space `Ω(Tα, Tβ)` of the paths that join `Tα` and
  `Tβ`.
* `Published2.WhitneyPath.ofDisk hx hy u`: the Whitney disk `u` as a path in it.
-/

open Metric HeegaardFloer

namespace Published2.WhitneyPath

variable {X : Type*} [TopologicalSpace X]

/-- The **space of paths** `Ω(Tα, Tβ)` in the space `X` that join the subsets `Tα` and `Tβ`, with
the compact-open topology.

See more: ozsvath-szabo-holomorphic-disks p.13
Convention: the paths run from `Tβ` to `Tα`, as the segments across the strip `[0, 1] × ℝ` do in the source; for any two subsets of a topological space. -/
abbrev PathSpace (Tα Tβ : Set X) : Type _ :=
  ArcSpace Tα Tβ

/-- A Whitney disk `u` from `x` to `y`, **viewed as a path** in the space `Ω(Tα, Tβ)`: it runs from
the constant path at `x` to the constant path at `y`, and at the time `t` it is the restriction of
`u` to the horizontal chord of the disk at the height `sin (π (t - 1 / 2))`.

See more: ozsvath-szabo-holomorphic-disks p.41
Convention: the source leaves open how the segments sweep out the disk; another choice gives a homotopic path. -/
noncomputable def ofDisk {Tα Tβ : Set X} {x y : X} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}) :
    Path (X := PathSpace Tα Tβ) (WhitneyPath.constArc x hx) (WhitneyPath.constArc y hy) :=
  WhitneyPath.toPath u

end Published2.WhitneyPath
