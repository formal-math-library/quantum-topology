import Canon.Lemmas.Links2.MarkedSurface.ArcImage

/-!
# The image of an ideal arc under an isomorphism

Ideal arcs can be pushed forward: composing one with an isomorphism of marked surfaces yields an
ideal arc on the target surface. When source and target coincide, this is how the mapping class
group acts on arcs.

## Main definitions

* `Published2.MarkedSurface.Iso.arcImage g β`: the ideal arc `g ∘ β`, for an isomorphism `g` and an
  ideal arc `β` of its source.
-/

namespace Published2

namespace MarkedSurface.Iso

open scoped ContDiff Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {B : Type*} [TopologicalSpace B] {J : ModelWithCorners ℝ V B}
  {X : Type*} [TopologicalSpace X]
  [ChartedSpace B X] [IsManifold J ∞ X]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {D : Type*} [TopologicalSpace D] {K : ModelWithCorners ℝ W D}
  {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace D Y] [IsManifold K ∞ Y]

variable {oX : Manifold.Orientation J X} {P : Set X} {oY : Manifold.Orientation K Y} {Q : Set Y}

/-- The **image** of a smooth ideal arc `β` of `(X, P)` under an isomorphism of marked surfaces
`g : (X, P) → (Y, Q)`. It is the smooth ideal arc of `(Y, Q)` whose value at time `t` is `g(β(t))`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.43
See more: fomin-shapiro-thurston-triangulated-surfaces p.6 -/
noncomputable def arcImage
    (g : Iso oX P oY Q) (β : {γ : C(unitInterval, X) // IsSmoothIdealArc J P γ}) :
    {γ : C(unitInterval, Y) // IsSmoothIdealArc K Q γ} :=
  ⟨ContinuousMap.comp (g.toDiffeomorph.toHomeomorph : C(X, Y)) β.1, isSmoothIdealArc_comp β.2⟩

end MarkedSurface.Iso

end Published2
