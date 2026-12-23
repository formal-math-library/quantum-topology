/-
Connected sums of triples of a 3-manifold, a coloured ribbon graph and a cohomology class.
-/
import Canon.Published3.CGP.ColouredTriple
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Connected sums of triples

Two triples `(M₁, T₁, ω₁)` and `(M₂, T₂, ω₂)` are summed by removing a ball from each manifold and
gluing the boundary spheres.  The balls either miss the graphs, or each meets an edge of the same
colour in an unknotted arc; then the rests of the two edges are joined at the two ends of the arcs.
The two balls may also lie in one triple, so that the gluing attaches a handle.

## Main definitions

* `Published3.RibbonGraph.MeetsBall T i e`: the ribbon graph `T` misses the ball with the chart `i`,
  for `e = none`, or meets it in an unknotted arc of colour `X`, for `e = some X`.
* `Published3.ColouredTriple.IsSphereSum e X₁ X₂ Y`: the triple `Y` is a connected sum of `X₁` and
  `X₂` along two balls that meet the graphs in this way.
* `Published3.ColouredTriple.IsSelfSum e X Y`: the triple `Y` is obtained from `X` by removing two
  balls that meet the graph in this way and gluing their boundary spheres.
-/

open AlgebraicTopology CategoryTheory Metric RibbonGraphB Set
open QuantumGroup.UnrolledSl2 (WeightModuleB)
open scoped Manifold ContDiff

noncomputable section

namespace Published3

/-- How a ribbon graph `T` of a 3-manifold **meets a ball**, the image of the closed unit ball of
`ℝ³` under the ball chart `i`.

* For `none`, the graph misses the ball.
* For `some X`, the ball meets one edge of the graph, of colour `X`, in an unknotted arc: in the
  chart it is the diameter from `-p` to `p`, for a unit vector `p`, run in this direction and with a
  constant framing vector `w`.

See more: costantino-geer-patureau-surgery-non-semisimple p.12
See more: costantino-geer-patureau-surgery-non-semisimple p.26 -/
def RibbonGraph.MeetsBall {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {o : Manifold.Orientation I M} (T : InManifold C o)
    (i : EuclideanSpace ℝ (Fin 3) → M) : Option C → Prop
  | none => Disjoint T.support (i '' closedBall 0 1)
  | some X => ∃ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ w : EuclideanSpace ℝ (Fin 3),
      T.support ∩ i '' closedBall 0 1 = (fun s : ℝ => i (s • p)) '' Icc (-1) 1 ∧
      ∀ s ∈ Icc (-1 : ℝ) 1,
        (⟨i (s • p), mfderiv (𝓡 3) I i (s • p) p, mfderiv (𝓡 3) I i (s • p) w, X⟩ :
          Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands

namespace ColouredTriple

variable {r : ℕ} [NeZero r]

/-- The map `j` carries the part of the triple `X` in the set `K` onto the part of the triple `Y` in
the image of `K`: the ribbons and the coupons of `Y` there are the images of those of `X` in `K`,
and the class of `Y` pulls back along `j` to the restriction of the class of `X` to `K` without the
graph. -/
def CarriesPart (X Y : ColouredTriple r) (K : Set X.manifold.carrier)
    (j : X.manifold.carrier → Y.manifold.carrier) : Prop :=
  {z ∈ Y.graph.strands | z.1 ∈ j '' K} =
      (fun z => ⟨j z.1, mfderiv (𝓡 3) (𝓡 3) j z.1 z.2.1, mfderiv (𝓡 3) (𝓡 3) j z.1 z.2.2.1,
        z.2.2.2⟩) '' {z ∈ X.graph.strands | z.1 ∈ K} ∧
    {w ∈ Y.graph.coupons | (range w.1 ∩ j '' K).Nonempty} =
      {w | ∃ w₀ ∈ X.graph.coupons, range w₀.1 ⊆ K ∧ w.2 = w₀.2 ∧ IsSameCoupon (j ∘ w₀.1) w.1} ∧
    ∃ (ι : C(↥(K \ X.graph.support), ↥(X.graph.support)ᶜ))
      (κ : C(↥(K \ X.graph.support), ↥(Y.graph.support)ᶜ)),
      (∀ x, (ι x : X.manifold.carrier) = x) ∧ (∀ x, (κ x : Y.manifold.carrier) = j x) ∧
        singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ Y.cohomologyClass =
          singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι X.cohomologyClass

/-- The triple `Y` is a **connected sum** of the triples `X₁ = (M₁, T₁, ω₁)` and `X₂ = (M₂, T₂, ω₂)`
along balls that miss the graphs, for `e = none`, or that meet them in an unknotted arc of an edge
of colour `V`, for `e = some V`.

There are ball charts `i₁` of `M₁` and `i₂` of `M₂`, the first orientation-preserving and the
second orientation-reversing.  The manifold `P` of `Y` is `M₁` without the open unit ball of `i₁`,
glued along the unit spheres by `i₁ x ↦ i₂ x` to `M₂` without the open unit ball of `i₂`.  In
detail, `P` is covered by copies of `M₁ ∖ {i₁ 0}` and `M₂ ∖ {i₂ 0}`, embedded by `j₁` and `j₂`,
which overlap in the punctured balls, matched by the inversion in the unit sphere.  The graph of
`Y` is the union of the parts of `T₁` and `T₂` outside the open unit balls, and its class restricts
to `ω₁` and to `ω₂` there.

See more: costantino-geer-patureau-surgery-non-semisimple p.12
See more: costantino-geer-patureau-surgery-non-semisimple p.26
See more: bcgp-non-semisimple-tqft p.23 -/
def IsSphereSum (e : Option (WeightModuleB r)) (X₁ X₂ Y : ColouredTriple r) : Prop :=
  ∃ (i₁ : EuclideanSpace ℝ (Fin 3) → X₁.manifold.carrier)
    (i₂ : EuclideanSpace ℝ (Fin 3) → X₂.manifold.carrier)
    (j₁ : X₁.manifold.carrier → Y.manifold.carrier) (j₂ : X₂.manifold.carrier → Y.manifold.carrier),
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₁ ∧ Function.Injective i₁ ∧
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₂ ∧ Function.Injective i₂ ∧
    (∃ o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (Module.finrank ℝ _)),
      (Manifold.Orientation.ofModel (𝓡 3) o).Preserves X₁.manifold.orientation i₁ ∧
        (Manifold.Orientation.ofModel (𝓡 3) o).Reverses X₂.manifold.orientation i₂) ∧
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j₁ {i₁ 0}ᶜ ∧ InjOn j₁ {i₁ 0}ᶜ ∧
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j₂ {i₂ 0}ᶜ ∧ InjOn j₂ {i₂ 0}ᶜ ∧
    (∀ x, x ≠ i₁ 0 → X₁.manifold.orientation.PreservesAt Y.manifold.orientation j₁ x) ∧
    (∀ x, x ≠ i₂ 0 → X₂.manifold.orientation.PreservesAt Y.manifold.orientation j₂ x) ∧
    j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ ∧
    j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) ∧
    (∀ v, v ≠ 0 → j₁ (i₁ v) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 v))) ∧
    RibbonGraph.MeetsBall X₁.graph i₁ e ∧ RibbonGraph.MeetsBall X₂.graph i₂ e ∧
    X₁.CarriesPart Y (i₁ '' ball 0 1)ᶜ j₁ ∧ X₂.CarriesPart Y (i₂ '' ball 0 1)ᶜ j₂

/-- The triple `Y` is a **self-sum** of the triple `X = (M, T, ω)`, the result of a 1-surgery, along
two balls that miss the graph, for `e = none`, or that each meet an edge of colour `V` in an
unknotted arc, for `e = some V`.

There are disjoint ball charts `i₁` and `i₂` of `M`, the first orientation-preserving and the
second orientation-reversing.  The manifold `P` of `Y` is `M` without the open unit balls of the
charts, with the two boundary spheres glued by `i₁ x ↦ i₂ x`.  In detail, `P` is the image of `M`
without the centres of the balls under a local diffeomorphism `j`, which identifies the punctured
balls by the inversion in the unit sphere and is injective otherwise.  The graph of `Y` is the part
of `T` outside the open unit balls, and its class restricts to `ω` there.

See more: bcgp-non-semisimple-tqft p.22
Convention: the value of the class of `Y` on the curves that pass through the glued sphere is free. -/
def IsSelfSum (e : Option (WeightModuleB r)) (X Y : ColouredTriple r) : Prop :=
  ∃ (i₁ i₂ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier)
    (j : X.manifold.carrier → Y.manifold.carrier),
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₁ ∧ Function.Injective i₁ ∧
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₂ ∧ Function.Injective i₂ ∧ Disjoint (range i₁) (range i₂) ∧
    (∃ o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (Module.finrank ℝ _)),
      (Manifold.Orientation.ofModel (𝓡 3) o).Preserves X.manifold.orientation i₁ ∧
        (Manifold.Orientation.ofModel (𝓡 3) o).Reverses X.manifold.orientation i₂) ∧
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j {i₁ 0, i₂ 0}ᶜ ∧
    (∀ x ∉ ({i₁ 0, i₂ 0} : Set _),
      X.manifold.orientation.PreservesAt Y.manifold.orientation j x) ∧
    j '' {i₁ 0, i₂ 0}ᶜ = univ ∧
    (∀ v, v ≠ 0 → j (i₁ v) = j (i₂ (EuclideanGeometry.inversion 0 1 v))) ∧
    (∀ x ∉ ({i₁ 0, i₂ 0} : Set _), ∀ y ∉ ({i₁ 0, i₂ 0} : Set _), j x = j y → x = y ∨
      ∃ v ≠ 0, ({x, y} : Set _) = {i₁ v, i₂ (EuclideanGeometry.inversion 0 1 v)}) ∧
    RibbonGraph.MeetsBall X.graph i₁ e ∧ RibbonGraph.MeetsBall X.graph i₂ e ∧
    X.CarriesPart Y (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1)ᶜ j

end ColouredTriple

end Published3

end
