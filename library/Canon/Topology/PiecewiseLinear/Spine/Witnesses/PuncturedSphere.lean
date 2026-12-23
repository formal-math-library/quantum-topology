/-
The boundary of the 4-simplex without five balls, and two collapses of it.
-/
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.FlagCoordinates

/-!
# The 3-sphere without five balls

In the first barycentric subdivision of the boundary of the 4-simplex one tetrahedron next to each
corner is replaced by a shell around a smaller one.  The manifold that is left collapses onto the
polyhedron dual to the five facets, and also onto three of the facets with the part dual to the two
others.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex PreAbstractSimplicialComplex

namespace SpineModels

/-- The number with digits at the labels of some sets of corners. -/
def star (l : List (List ℕ)) : ℕ := digits (l.map digits)

/-- The flags with a hole, in the order of their corners. -/
def holes : List (ℕ × ℕ × ℕ × ℕ) :=
    [(0, 1, 2, 3), (1, 2, 0, 3), (2, 0, 1, 3), (3, 0, 1, 2), (4, 0, 1, 2)]

/-- The tetrahedra of the sphere without five balls. -/
def punctured : List ℕ :=
  (flags flag (List.finRange 5)).filter
      (fun t => !holes.any fun (a, b, c, d) => Nat.beq (flag a b c d) t) ++
    holes.flatMap fun (a, b, c, d) => shell [digits [a], digits [a, b], digits [a, b, c],
      digits [a, b, c, d], 32 + 4 * a, 33 + 4 * a, 34 + 4 * a, 35 + 4 * a]

/-- Steps that clear away the shell next to the corner `a`. -/
def shellSteps (a : ℕ) : List ℕ :=
  [2 ^ (32 + 4 * a), 2 ^ (33 + 4 * a), 2 ^ (34 + 4 * a), 2 ^ (35 + 4 * a)]

/-- Steps that clear away all that surrounds the corners. -/
def cornerSteps : List ℕ := holes.flatMap fun (a, b, c, d) => shellSteps a ++
  [[[a], [a, b], [a, b, c]], [[a], [a, b, c]], [[a], [a, b], [a, b, c, d]],
    [[a], [a, b], [a, b, d]], [[a], [a, b]], [[a], [a, b, d]], [[a], [a, b, c, d]],
    [[a], [a, c, d]], [[a], [a, c]], [[a], [a, d]], [[a]]].map star

/-- Steps that clear away what surrounds the corners on one side of the triangle `0 1 2`. -/
def sideSteps : List ℕ :=
  ([(0, 1, 2), (1, 2, 0), (2, 0, 1)].flatMap fun (a, b, c) => shellSteps a ++
    ([[[a], [a, b], [a, b, c]], [[a], [a, b, c]]] ++ [3, 4].flatMap fun d =>
      [[[a], [a, b], [a, b, c, d]], [[a], [a, c], [a, b, c, d]], [[a], [a, b, c, d]]]).map star) ++
  [3, 4].flatMap fun a => shellSteps a ++
    [[[a], [a, 0], [a, 0, 1, 2]], [[a], [a, 0, 1], [a, 0, 1, 2]], [[a], [a, 1], [a, 0, 1, 2]],
      [[a], [a, 0, 1, 2]]].map star

/-- Steps in the two facets on the triangle `0 1 2` that leave the dual part. -/
def facetSteps : List ℕ :=
  ([(0, 1, 2), (1, 2, 0), (2, 0, 1)].flatMap fun (a, b, c) => [[[a], [a, 3]], [[a], [a, 4]],
    [[a], [a, b, 3]], [[a], [a, c, 3]], [[a], [a, b, c, 3]], [[a]]].map star) ++
      [star [[3]], star [[4]]]

/-- The 3-sphere without five balls. -/
def puncturedSphere : SimplicialComplex ℝ (Fin 52 → ℝ) := realise (numbered 52 punctured)

theorem lt_of_mem_punctured : ∀ t ∈ punctured, t < 2 ^ 52 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The dual polyhedron is reached by a collapse. -/
theorem polyhedronCollapses_dualPart :
    PolyhedronCollapses puncturedSphere.space (dualPart (List.finRange 5)).space :=
  ⟨_, _, finite_faces_realise _, rfl, rfl,
    reflTransGen_collapse_numbered cornerSteps lt_of_mem_punctured (by decide +kernel)⟩

set_option maxRecDepth 100000 in
/-- On one side of the triangle `0 1 2` the facets may be kept. -/
theorem polyhedronCollapses_side : PolyhedronCollapses puncturedSphere.space
    ((solidPart [0, 1, 2]).space ∪ (dualPart [3, 4]).space) := by
  refine ⟨_, realise (numbered 52 (flags flag [0, 1, 2] ++ flags dualFlag [3, 4])),
    finite_faces_realise _, rfl, Set.ext fun x => ?_,
    reflTransGen_collapse_numbered sideSteps lt_of_mem_punctured (by decide +kernel)⟩
  simp only [solidPart, dualPart, mem_union, mem_space_numbered_iff, List.mem_append, or_and_right,
    exists_or]

set_option maxRecDepth 100000 in
/-- Two facets collapse onto the part dual to them. -/
theorem polyhedronCollapses_facets :
    PolyhedronCollapses (solidPart [3, 4]).space (dualPart [3, 4]).space :=
  ⟨_, _, finite_faces_realise _, rfl, rfl, reflTransGen_collapse_numbered facetSteps
    (by decide +kernel) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
/-- **Spines of the punctured sphere** among the polyhedra on flags. -/
theorem isSpine_puncturedSphere {P : Set (Fin 52 → ℝ)}
    (hP : PolyhedronCollapses puncturedSphere.space P)
    (hP' : P ⊆ (solidPart (List.finRange 5)).space) : puncturedSphere.IsSpine P := by
  refine isSpine_numbered (I := 2 ^ 32 - 1) (k := 5) (t := digits [1, 32, 33, 34]) (x := 1)
    lt_of_mem_punctured (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP fun p hp => ?_
  obtain ⟨a, b, c, d, e, q, h, -, -, hq, rfl⟩ := mem_solidPart_iff.1 (hP' hp)
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := flagPoint_apply (nodup_init h) q
  by_contra! hn
  have hS : ∀ S, flagPoint a b c d q (label S) = 0 := fun S => hn _ (by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact (Finset.sum_le_sum_of_subset S.subset_univ).trans_lt (by decide +kernel))
  rw [← h₁, ← h₂, ← h₃, ← h₄, hS, hS, hS, hS] at hq
  norm_num at hq

end SpineModels

end
