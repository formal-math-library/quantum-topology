/-
Smooth families of complex structures on a manifold.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Smooth families of complex structures

A complex structure on a smooth manifold `X`, for example on a surface, may vary with a parameter
`b`.  It varies smoothly when `X` is covered, near every parameter, by complex coordinates that
depend smoothly on the point and the parameter together, and are holomorphic coordinates of the
complex structure of `b` for every fixed `b`.

Such coordinates are a diffeomorphism `φ` from an open subset of `B × X` onto an open subset of
`B × V` that keeps the parameter.  Here `B` is the manifold of parameters, such as the real line,
and `V` is the complex model space, which is `ℂ` for surfaces.

## Main definitions

* `Published2.ComplexStructure.IsSmoothFamily J I 𝒜`: the charts `𝒜` are a smooth family of complex
  structures on `X` with parameters in `B`.
* `Published2.ComplexStructure.IsCompatibleChart J I 𝒜 φ`: the chart `φ` is a system of holomorphic
  coordinates of the family.
-/

open scoped Manifold ContDiff

namespace Published2.ComplexStructure

variable {P Q E H V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (J : ModelWithCorners ℝ P Q) (I : ModelWithCorners ℝ E H)
  {B X : Type*} [TopologicalSpace B] [ChartedSpace Q B] [TopologicalSpace X] [ChartedSpace H X]

/-- The charts in `𝒜` make up a **smooth family of complex structures** on the smooth manifold `X`,
with parameters in the manifold `B`.

Each chart is a diffeomorphism from an open subset of `B × X` onto an open subset of `B × V` that
keeps the parameter, so it consists of complex coordinates `z` on open subsets of `X` that depend
smoothly on the point and on the parameter `b`.  The charts cover `B × X`, and for every fixed `b`
the change of coordinates from one chart to another is holomorphic.  So for every `b` they give `X`
the structure of a complex manifold modelled on `V`, with the given smooth structure beneath it.

For a surface `X` the model space `V` is `ℂ`, and for a family that depends on a real number `t`
the manifold `B` is the real line.

See more: standard textbooks
Convention: the families of Kodaira and Spencer whose members are complex structures on one smooth manifold, neither compact nor connected; a family is given by an atlas, which need not be maximal. -/
structure IsSmoothFamily (𝒜 : Set (OpenPartialHomeomorph (B × X) (B × V))) : Prop where
  /-- The charts keep the parameter. -/
  fst_apply : ∀ φ ∈ 𝒜, ∀ p ∈ φ.source, (φ p).1 = p.1
  /-- The coordinates depend smoothly on the point and the parameter. -/
  contMDiffOn : ∀ φ ∈ 𝒜, ContMDiffOn (J.prod I) (J.prod 𝓘(ℝ, V)) ∞ φ φ.source
  /-- The point depends smoothly on its coordinates and the parameter. -/
  contMDiffOn_symm : ∀ φ ∈ 𝒜, ContMDiffOn (J.prod 𝓘(ℝ, V)) (J.prod I) ∞ φ.symm φ.target
  /-- The charts cover the manifold at every parameter. -/
  exists_mem_source : ∀ p : B × X, ∃ φ ∈ 𝒜, p ∈ φ.source
  /-- At every parameter the changes of coordinates are holomorphic. -/
  differentiableOn : ∀ φ ∈ 𝒜, ∀ ψ ∈ 𝒜, ∀ b : B,
    DifferentiableOn ℂ (fun z => (ψ (φ.symm (b, z))).2)
      {z | (b, z) ∈ φ.target ∧ φ.symm (b, z) ∈ ψ.source}

/-- The chart `φ` is a **compatible chart** of the smooth family `𝒜` of complex structures: a
smooth system of complex coordinates, depending on the parameter, whose changes of coordinates to
and from the charts of `𝒜` are holomorphic at every parameter.  In other words `φ` can be added to
the charts of the family.

See more: standard textbooks
Convention: meant for a smooth family `𝒜`; the definition asks that `𝒜` with `φ` is a smooth family. -/
def IsCompatibleChart (𝒜 : Set (OpenPartialHomeomorph (B × X) (B × V)))
    (φ : OpenPartialHomeomorph (B × X) (B × V)) : Prop :=
  IsSmoothFamily J I (insert φ 𝒜)

end Published2.ComplexStructure
