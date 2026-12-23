/-
Tests for partial hierarchies.
-/
import Canon.Manifold3.Hierarchy.Sanity
import Canon.Published2.Hierarchy.Partial

/-!
# Tests for partial hierarchies

* Link: the hierarchies of the library are the partial hierarchies that end with balls.
* Examples: the solid torus with no surface, which is not yet a hierarchy; the solid torus cut along
  its meridian disc.
* Non-examples: a part of the solid torus; the cylinder cut along its middle disc, which is parallel
  to the boundary; the solid torus followed by the empty set.
* Property: the first steps of a partial hierarchy form one.
-/

namespace Published2.Hierarchy.Sanity

open Manifold3 Metric Set

/-- Link.  A hierarchy in the sense of the library is a partial hierarchy whose last manifold
consists of balls. -/
theorem isHierarchy_iff {M : Type*} [TopologicalSpace M] {n : ℕ} {X : Fin (n + 1) → Set M}
    {S : Fin n → Set M} :
    IsHierarchy X S ↔ IsPartialHierarchy X S ∧
      ∀ x ∈ X (Fin.last n), Nonempty (connectedComponentIn (X (Fin.last n)) x ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  simp only [IsHierarchy, IsPartialHierarchy, and_assoc]

/-- Example.  The solid torus with no surface is a partial hierarchy of length zero, but no
hierarchy. -/
theorem isPartialHierarchy_solidTorus :
    IsPartialHierarchy (fun _ : Fin 1 => (univ : Set (closedBall (0 : ℂ) 1 × Circle)))
        (fun i : Fin 0 => i.elim0) ∧
      ¬ IsHierarchy (fun _ : Fin 1 => (univ : Set (closedBall (0 : ℂ) 1 × Circle)))
        (fun i : Fin 0 => i.elim0) :=
  ⟨⟨CompactOrientableModels.solidTorus, rfl, fun i => i.elim0⟩,
    HierarchySanity.not_isHierarchy_solidTorus⟩

/-- Example.  The solid torus is cut along its meridian disc into the half torus. -/
theorem isPartialHierarchy_halfTorus :
    IsPartialHierarchy
      ![(univ : Set (closedBall (0 : ℂ) 1 × Circle)), {p | (p.2 : ℂ).re ≤ 0}]
      ![SolidTorus.spanningDisc] :=
  (isHierarchy_iff.1 HierarchySanity.isHierarchy_solidTorus).1

/-- Non-example.  A partial hierarchy starts with the whole manifold, not with half of it. -/
theorem not_isPartialHierarchy_part :
    ¬ IsPartialHierarchy (fun _ : Fin 1 => {p : closedBall (0 : ℂ) 1 × Circle | (p.2 : ℂ).re ≤ 0})
      (fun i : Fin 0 => i.elim0) := fun h =>
  HierarchySanity.not_isHierarchy_part.2
    (isHierarchy_iff.2 ⟨h, HierarchySanity.not_isHierarchy_part.1⟩)

/-- Non-example.  The middle disc of the cylinder is parallel to the boundary, so it is no step of a
partial hierarchy, though it cuts the cylinder into two slabs. -/
theorem not_isPartialHierarchy_midDisc :
    IsCutAlong BoundaryParallelDisc.disc
        {p : closedBall (0 : ℂ) 1 × unitInterval | (p.2 : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (p.2 : ℝ)} ∧
      ¬ IsPartialHierarchy ![univ,
          {p : closedBall (0 : ℂ) 1 × unitInterval | (p.2 : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (p.2 : ℝ)}]
        ![BoundaryParallelDisc.disc] :=
  ⟨HierarchySanity.not_isHierarchy_midDisc.1.1, fun h => HierarchySanity.not_isHierarchy_midDisc.2
    (isHierarchy_iff.2 ⟨h, HierarchySanity.not_isHierarchy_midDisc.1.2⟩)⟩

/-- Non-example.  The solid torus is not followed by the empty set. -/
theorem not_isPartialHierarchy_empty :
    (IsTopologicalHaken.IsWitness SolidTorus.spanningDisc ∧ IsCompact SolidTorus.spanningDisc) ∧
      ¬ IsPartialHierarchy ![(univ : Set (closedBall (0 : ℂ) 1 × Circle)), ∅]
        ![SolidTorus.spanningDisc] :=
  ⟨HierarchySanity.not_isHierarchy_solidTorus_empty.1, fun h =>
    HierarchySanity.not_isHierarchy_solidTorus_empty.2
      (isHierarchy_iff.2 ⟨h, fun x (hx : x ∈ (∅ : Set _)) => hx.elim⟩)⟩

/-- Property.  The first steps of a partial hierarchy form a partial hierarchy. -/
theorem castSucc {M : Type*} [TopologicalSpace M] {n : ℕ} {X : Fin (n + 2) → Set M}
    {S : Fin (n + 1) → Set M} (h : IsPartialHierarchy X S) :
    IsPartialHierarchy (fun i : Fin (n + 1) => X i.castSucc) (fun i : Fin n => S i.castSucc) :=
  ⟨h.1, h.2.1, fun i => h.2.2 i.castSucc⟩

end Published2.Hierarchy.Sanity
