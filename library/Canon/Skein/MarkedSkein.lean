/-
The submodule of the skein module of a marked surface spanned by the links with an arc parallel
to the boundary.
-/
import Canon.Skein.MarkedSkeinModule

/-!
# Arcs parallel to the boundary

An arc of a link of a marked surface `(F, B)` is parallel to the boundary when a disc lies
between it and the boundary wall of the thickened surface and meets the link only in the arc.
The classes of the links that have such an arc span a submodule of the skein module
`Skein.MarkedSkeinModule`.  It is a two-sided ideal (`Canon.Lemmas.Skein.BoundaryParallel`), and
the quotient by it is the reduced skein algebra of `Canon.Skein.ReducedSkein`.

## Main definitions

* `Skein.MarkedLink.HasBoundaryParallelArc L`: the link `L` has an arc that a disc joins to the
  boundary wall of the thickened surface.
* `Skein.boundaryParallelSubmodule o B R A`: the span of the classes of such links.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {B : Set F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The link `L` of the marked surface `(F, B)` has an arc that can be pushed into the boundary
wall `∂F × ℝ` of the thickened surface without meeting the rest of the link.  Precisely, for
some parametrisation of `L` by bands there are a band with ends `a j`, one of its two long edges
`t ↦ a j (t, e)`, `e = 1` or `e = -1`, and a continuous injective map `h` of the closed unit
square into `F × ℝ` such that `h (t, 0)` is the point `a j (t, e)` of that edge, the three other
sides of the square are sent into the boundary `∂F × ℝ` of the thickened surface, and the image
of the square meets `L` exactly in that edge.  The image of the square is a disc between the
edge and an arc of the wall `∂F × ℝ`.  That arc of the wall may pass over marked points, and it
may pass above or below other ends of `L`. -/
def MarkedLink.HasBoundaryParallelArc (L : MarkedLink I B) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
    IsMarkedLinkParam I B c a ∧ L.1 = bandSystemSet c a ∧
    ∃ (j : Fin m) (e : ℝ) (h : ℝ × ℝ → F × ℝ), |e| = 1 ∧
      ContinuousOn h (Icc 0 1 ×ˢ Icc 0 1) ∧ InjOn h (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, h (t, 0) = a j (t, e)) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
        h p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) ∧
      h '' (Icc 0 1 ×ˢ Icc 0 1) ∩ L.1 = a j '' (Icc 0 1 ×ˢ {e})

/-- The submodule `S'(F, B)` of the skein algebra of the marked surface `(F, B)` spanned by the
classes of the links with an arc parallel to the boundary of the surface: the links that have an
arc with a disc between it and the boundary wall `∂F × ℝ` of the thickened surface which meets
the link only in the arc (`Skein.MarkedLink.HasBoundaryParallelArc`).  The arc of the wall on
the other side of the disc may pass over marked points; the ends of the link over such a point
then lie above or below that arc.

See more: przytycki-sikora-skein-algebras-surfaces p.2
Convention: links are in the source's first model, ends over marked points; an arc is parallel to the boundary when a disc lies between it and the wall ∂F × ℝ and meets the link only in the arc; the arc of the wall may pass over marked points, above or below the ends of the link there. -/
def boundaryParallelSubmodule (o : Manifold.Orientation I F) (B : Set F) (R : Type*)
    [CommRing R] (A : Rˣ) : Submodule R (MarkedSkeinModule o B R A) :=
  Submodule.span R
    {x | ∃ L : MarkedLink I B, L.HasBoundaryParallelArc ∧ x = MarkedSkeinModule.mk o R A L}

end Skein
