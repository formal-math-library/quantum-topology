/-
Families of super Euclidean manifolds of dimension 1|1.
-/
import Canon.Lemmas.Supergeometry.Values
import Canon.Supergeometry.EuclideanLine

/-!
# Families of super Euclidean lines and circles

A family of super Euclidean manifolds of dimension `1|1` over a supermanifold `S` is built from open
pieces of `S × ℝ^{1|1}` by isometries that depend on the parameters.

## Main definitions

* `Supermanifold.LineChart M`: open sets of a supermanifold with coordinates in `ℝ^{1|1}`.
* `Supermanifold.LineFamily S`: the families over `S`, with their isometries `LineFamily.Isometry`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

variable {M N S S' : Supermanifold.{u}}

/-- An open set of a supermanifold with coordinates in the super Euclidean line, which are a point
of the line over the functions on the open set. -/
abbrev LineChart (M : Supermanifold.{u}) : Type u :=
  Σ U : Opens M.space, LinePoint (M.functions U)

namespace LineChart

/-- The open set. -/
abbrev domain (c : LineChart M) : Opens M.space :=
  c.1

/-- The coordinates. -/
abbrev coords (c : LineChart M) : LinePoint (M.functions c.domain) :=
  c.2

/-- The coordinates composed with a morphism. -/
def pullback (c : LineChart N) (f : Hom M N) : LineChart M :=
  ⟨Opens.comap f.toContinuousMap c.domain, c.coords.map (f.pullback c.domain)⟩

/-- The position of a point of the domain in the reduced space of `S × ℝ^{1|1}`. -/
def position (p : Hom M S) (c : LineChart M) (y : c.domain) : S.space × ℝ :=
  (p.toContinuousMap y.1, M.evalAt y c.coords.time)

/-- The projection to `S` and the coordinates identify the domain of `c` with an open part of
`S × ℝ^{1|1}`: the positions form an open embedding, and for every supermanifold `T` a morphism
`T → S` and a point of the line over `T` whose values are such positions come from exactly one
morphism of `T` to the domain. -/
def IsOpenEmbedding (p : Hom M S) (c : LineChart M) : Prop :=
  Topology.IsOpenEmbedding (c.position p) ∧
    ∀ (T : Supermanifold.{u}) (f : Hom T S) (m : LinePoint (T.functions ⊤)),
      (∀ t : (⊤ : Opens T.space),
        (f.toContinuousMap t.1, T.evalAt t m.time) ∈ range (c.position p)) →
      ∃! g : Hom T M, (∀ t, g.toContinuousMap t ∈ c.domain) ∧ p.comp g = f ∧
        (c.pullback g).coords = m.map (T.restrict le_top)

/-- Near the point `y` an isometry over the parameter space sends the coordinates `c` to `c'`. -/
def IsometricAt (p : Hom M S) (c c' : LineChart M) (y : M.space) : Prop :=
  ∃ (V : Opens S.space) (g : LineIsometry (S.functions V)) (W : Opens M.space) (h : W ≤ c.domain)
    (h' : W ≤ c'.domain) (hV : W ≤ Opens.comap p.toContinuousMap V),
    y ∈ W ∧ c'.coords.map (M.restrict h') =
      (g.map ((M.restrict hV).comp (p.pullback V))).apply (c.coords.map (M.restrict h))

end LineChart

/-- A family of super Euclidean manifolds of dimension `1|1` over a supermanifold `S`: a
supermanifold over `S` with an atlas of charts, which identify open sets with open parts of
`S × ℝ^{1|1}` and differ, near each point, by an isometry of the line that depends on the
parameters.

See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: real supermanifolds, with which the Remark on p.48 works in dimension `1|1`; an atlas stands for the maximal one; the isometries between charts are asked for near each point of the overlap, where the charts determine them, and are no further data; some atlas has one isometry for each whole overlap. In full: an atlas stands for the maximal one that contains it. -/
structure LineFamily (S : Supermanifold.{u}) : Type (u + 1) where
  /-- The total space. -/
  total : Supermanifold.{u}
  /-- The projection to the parameters. -/
  proj : Hom total S
  /-- The charts. -/
  atlas : Set (LineChart total)
  isOpenEmbedding : ∀ c ∈ atlas, c.IsOpenEmbedding proj
  exists_chart : ∀ y, ∃ c ∈ atlas, y ∈ c.domain
  isometricAt : ∀ c ∈ atlas, ∀ c' ∈ atlas, ∀ y ∈ c.domain, y ∈ c'.domain →
    LineChart.IsometricAt proj c c' y

/-- An isometry of families of super Euclidean manifolds of dimension `1|1` over a morphism
`f : S' → S` of parameter spaces: a morphism of the total spaces over `f` that in charts is, near
each point, an isometry of the line depending on the parameters.

See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: the isometries of the line that describe the morphism in charts are asked for near each point, where the morphism determines them, and are no further data. -/
structure LineFamily.Isometry (f : Hom S' S) (Y' : LineFamily S') (Y : LineFamily S) where
  /-- The morphism of the total spaces. -/
  map : Hom Y'.total Y.total
  proj_comp : Y.proj.comp map = f.comp Y'.proj
  isometricAt : ∀ c' ∈ Y'.atlas, ∀ c ∈ Y.atlas, ∀ y ∈ c'.domain,
    map.toContinuousMap y ∈ c.domain → LineChart.IsometricAt Y'.proj c' (c.pullback map) y

end Supermanifold

end
