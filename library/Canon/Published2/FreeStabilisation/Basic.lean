/-
Free stabilisations of pointed Heegaard diagrams.
-/
import Canon.FloerAnalysis.Moves
import Canon.Published2.AttachingCircles.Basic

/-!
# Free stabilisations

A pointed Heegaard diagram can be enlarged by a lower circle, an upper circle and a basepoint.  In a
free stabilisation the two new circles lie in a small disc around the new basepoint and meet in two
points.

## Main definitions

* `Published2.FreeStabilisation.NewPair`: two circles and a basepoint that can be added to a
  diagram.
* `Published2.FreeStabilisation.NewPair.diagram`: the diagram with them.
* `Published2.FreeStabilisation.NewPair.IsFree`: the new circles are small and meet in two points.
* `Published2.FreeStabilisation.IsFreeStabilisation`: a diagram is a free stabilisation of another.
-/

open Set Matrix
open scoped Manifold ContDiff ComplexConjugate

namespace Published2.FreeStabilisation

open FloerAnalysis AttachingCircles

/-- A **new pair of circles** for the pointed Heegaard diagram `D`: a lower circle, an upper circle
and a basepoint with which the circles and basepoints of `D` form a pointed diagram again.  So the
new lower circle is disjoint from the old ones, with the new basepoint every component of the
complement of the lower circles holds exactly one basepoint, the same is true of the upper circles,
and lower and upper circles are transverse.

See more: manolescu-ozsvath-sarkar-combinatorial p.6 -/
structure NewPair (D : PointedDiagram) where
  /-- The new lower circle. -/
  lower : Circle → D.Surface
  /-- The new upper circle. -/
  upper : Circle → D.Surface
  /-- The new basepoint. -/
  w : D.Surface
  /-- All the lower circles are attaching circles for all the basepoints. -/
  lower_isPointedSet : IsPointedSet (vecCons w D.w) (vecCons lower D.lower)
  /-- All the upper circles are attaching circles for all the basepoints. -/
  upper_isPointedSet : IsPointedSet (vecCons w D.w) (vecCons upper D.upper)
  /-- At a common point of a lower and an upper circle their velocities are linearly independent
  over the reals. -/
  transverse : ∀ i j s t, vecCons lower D.lower i s = vecCons upper D.upper j t →
    (conj (HeegaardFloer.velocity (vecCons lower D.lower i) s) *
      HeegaardFloer.velocity (vecCons upper D.upper j) t).im ≠ 0

namespace NewPair

variable {D : PointedDiagram} (P : NewPair D)

/-- The **enlarged diagram**: the diagram `D` with the two circles and the basepoint of a new pair
added.

See more: manolescu-ozsvath-sarkar-combinatorial p.6
Convention: the new circles and the new basepoint come first. -/
@[reducible] def diagram : PointedDiagram where
  genus := D.genus
  k := D.k + 1
  d := D.d + 1
  d_add_one := by rw [D.d_add_one, add_assoc]
  d_pos := D.d.succ_pos
  Surface := D.Surface
  isOfType := D.isOfType
  lower := vecCons P.lower D.lower
  upper := vecCons P.upper D.upper
  w := vecCons P.w D.w
  lower_isSmoothEmbedding := P.lower_isPointedSet.isCircleSystem.1
  upper_isSmoothEmbedding := P.upper_isPointedSet.isCircleSystem.1
  lower_disjoint := P.lower_isPointedSet.isCircleSystem.2.1
  upper_disjoint := P.upper_isPointedSet.isCircleSystem.2.1
  transverse := P.transverse
  w_injective m n h := by
    have hm : vecCons P.w D.w m ∉ ⋃ i, range (vecCons P.lower D.lower i) := fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (P.lower_isPointedSet.isCircleSystem.2.2 i) hi ⟨m, rfl⟩
    exact (P.lower_isPointedSet.existsUnique_mem _ hm).unique (mem_connectedComponentIn hm)
      (h ▸ mem_connectedComponentIn hm)
  w_notMem m h := by
    obtain h | h := h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (P.lower_isPointedSet.isCircleSystem.2.2 i) hi ⟨m, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (P.upper_isPointedSet.isCircleSystem.2.2 i) hi ⟨m, rfl⟩
  lower_component := P.lower_isPointedSet.existsUnique_mem
  upper_component := P.upper_isPointedSet.existsUnique_mem

/-- The new pair is **free**: its two circles meet in exactly two points, and they lie with the new
basepoint in a closed disc of the surface which contains no other basepoint and meets no other
circle.

See more: zemke-link-cobordisms-functoriality p.120 -/
def IsFree : Prop :=
  (range P.lower ∩ range P.upper).ncard = 2 ∧
    ∃ φ : Metric.closedBall (0 : ℂ) 1 → D.Surface, Topology.IsEmbedding φ ∧
      insert P.w (range P.lower ∪ range P.upper) ⊆ range φ ∧
      Disjoint (range φ) ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w)

end NewPair

/-- The pointed Heegaard diagram `D'` is a **free stabilisation** of `D`: up to a diffeomorphism it
is `D` with a free pair of circles and its basepoint added.

See more: zemke-link-cobordisms-functoriality p.120 -/
def IsFreeStabilisation (D D' : PointedDiagram) : Prop :=
  ∃ P : NewPair D, P.IsFree ∧ PointedDiagram.AreDiffeomorphic P.diagram ∅ D' ∅

end Published2.FreeStabilisation
