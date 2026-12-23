/-
Handleslides of circles on a surface along an arc.
-/
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Handleslides along an arc

Let `δ₁` and `δ₂` be two disjoint simple closed curves on a surface and `a` an arc from one to the
other.  The three of them have a neighbourhood with three boundary circles, one parallel to `δ₁`,
one parallel to `δ₂` and a third one, which is the curve that arises when `δ₁` slides over `δ₂`
along `a`.

## Main definitions

* `Published3.Heegaard.IsHandleslideAlong avoid δ₁ δ₂ a δ₁'`: the curve `δ₁'` is obtained by sliding
  `δ₁` over `δ₂` along the arc `a`, away from the set `avoid`.
-/

open Set Topology

namespace Published3.Heegaard

variable {S : Type*} [TopologicalSpace S]

/-- The simple closed curve `δ₁'` is obtained by **handle-sliding** the simple closed curve `δ₁`
over `δ₂` along the arc `a`, away from the set `avoid`, which consists of the other curves of the
family and the marked points.  The arc is embedded and runs from a point of `δ₁` to a point of `δ₂`,
and the three curves bound an embedded pair of pants that has no point in `avoid` and has the
interior of the arc in its interior.  So `δ₁'` is, up to isotopy, the third boundary circle of a
regular neighbourhood of the graph `δ₁ ∪ a ∪ δ₂`.

The pair of pants is the image of the closed disc of radius `3` about `0` without the open discs of
radius `1 / 4` about `0` and `1`, and its boundary circles are the three curves in some order.

See more: jtz-naturality-mapping-class p.12
See more: ozsvath-szabo-holomorphic-disks p.5
Convention: the pair of pants ends at `δ₁` and `δ₂` and leaves out the two annuli of the regular neighbourhood beyond these curves; curves and arcs are continuous embeddings, and the surface may be any topological space. -/
def IsHandleslideAlong (avoid : Set S) (δ₁ δ₂ : Circle → S) (a : unitInterval → S)
    (δ₁' : Circle → S) : Prop :=
  IsEmbedding δ₁ ∧ IsEmbedding δ₂ ∧ IsEmbedding δ₁' ∧
    IsEmbedding a ∧ a 0 ∈ range δ₁ ∧ a 1 ∈ range δ₂ ∧
    ∃ P : C(Manifold3.discWithHoles 2, S), IsEmbedding P ∧ Disjoint (range P) avoid ∧
      ({P '' {z | ‖(z : ℂ)‖ = 3}, P '' {z | ‖(z : ℂ)‖ = 1 / 4}, P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} :
          Set (Set S)) = {range δ₁, range δ₂, range δ₁'} ∧
      ∀ t ∈ Ioo (0 : unitInterval) 1, a t ∈ range P \ (range δ₁ ∪ range δ₂ ∪ range δ₁')

end Published3.Heegaard
