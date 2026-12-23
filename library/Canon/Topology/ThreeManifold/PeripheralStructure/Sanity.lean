/-
Tests for isomorphisms that respect the peripheral structures.
-/
import Canon.Topology.ThreeManifold.PeripheralStructure
import Canon.Lemmas.FundamentalGroup.PeripheralIso
import Canon.Lemmas.FundamentalGroup.TorusCollar

/-!
# Tests for isomorphisms respecting the peripheral structure

Properties: an isomorphism respects the peripheral structures exactly when the peripheral
structure of the target is the image of that of the source, and exactly when it matches the
subgroups carried by the two boundaries; the identity, inverses and composites of respecting
isomorphisms respect; an isomorphism induced by a homeomorphism, a change of base point and an
inner automorphism respect; a respecting isomorphism preserves the number of classes; for
3-manifolds in Mathlib's sense the boundary is Mathlib's.

Examples: every isomorphism between fundamental groups of the thickened torus `T² × [0, 1]`
respects the peripheral structures.

Non-examples: no isomorphism between the trivial fundamental groups of the 3-ball and of `ℝ³`
respects them, in either direction, since only the ball has a boundary; on a collar over the
torus, whose boundary is a torus and an open annulus, the automorphism that exchanges the two
circle directions does not, although source and target have the same two classes.
-/

namespace MulEquiv

open FundamentalGroup unitInterval

open scoped Manifold

section Properties

variable {N M L : Type*} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace L]
  {y₀ : N} {x₀ : M} {z₀ : L}

/-- Property: an isomorphism respects the peripheral structures exactly when the peripheral
structure of `M` is the image of the peripheral structure of `N`.  This is the form of the
hypothesis of `Manifold3.exists_homeomorph_inducing_of_isHaken`. -/
theorem respectsPeripheralStructure_iff_image_eq
    (φ : FundamentalGroup N y₀ ≃* FundamentalGroup M x₀) :
    φ.RespectsPeripheralStructure ↔
      Set.image (Set.image (Subgroup.map φ.toMonoidHom)) (peripheralStructureB 3 N y₀) =
        peripheralStructureB 3 M x₀ :=
  bijOn_image_map_iff φ _ _

/-- Property, in terms of subgroups: an isomorphism `φ` respects the peripheral structures
exactly when a subgroup `H` of `π₁(N, y₀)` is carried by the boundary of `N` (it is the image of
the fundamental group of the boundary at a boundary point, read along a path to the base point)
if and only if `φ(H)` is carried by the boundary of `M`. -/
theorem respectsPeripheralStructure_iff_forall_peripheralSubgroup
    (φ : FundamentalGroup N y₀ ≃* FundamentalGroup M x₀) :
    φ.RespectsPeripheralStructure ↔ ∀ H : Subgroup (FundamentalGroup N y₀),
      (∃ (a : TopManifold.boundary 3 N) (γ : Path (a : N) y₀),
        H = peripheralSubgroupB (TopManifold.boundary 3 N) a γ) ↔
      ∃ (b : TopManifold.boundary 3 M) (δ : Path (b : M) x₀),
        H.map φ.toMonoidHom = peripheralSubgroupB (TopManifold.boundary 3 M) b δ := by
  rw [respectsPeripheralStructure_iff_image_eq, image_image_map_eq_iff_forall_mem_sUnion φ
    (fun _ h => exists_eq_setOf_conj_of_mem_peripheralStructure 3 h)
    (fun _ h => exists_eq_setOf_conj_of_mem_peripheralStructure 3 h)]
  simp only [mem_sUnion_peripheralStructure_iff]

/-- Property: the identity respects the peripheral structure. -/
theorem respectsPeripheralStructure_refl :
    (MulEquiv.refl (FundamentalGroup N y₀)).RespectsPeripheralStructure :=
  (respectsPeripheralStructure_iff_image_eq _).2 (image_image_map_refl _)

/-- Property: the inverse of an isomorphism that respects the peripheral structures respects
them. -/
theorem respectsPeripheralStructure_symm {φ : FundamentalGroup N y₀ ≃* FundamentalGroup M x₀}
    (h : φ.RespectsPeripheralStructure) : φ.symm.RespectsPeripheralStructure := by
  rw [respectsPeripheralStructure_iff_image_eq] at h ⊢
  rw [← h, image_image_map_symm]

/-- Property: a composite of isomorphisms that respect the peripheral structures respects
them. -/
theorem respectsPeripheralStructure_trans {φ : FundamentalGroup N y₀ ≃* FundamentalGroup M x₀}
    {ψ : FundamentalGroup M x₀ ≃* FundamentalGroup L z₀} (hφ : φ.RespectsPeripheralStructure)
    (hψ : ψ.RespectsPeripheralStructure) : (φ.trans ψ).RespectsPeripheralStructure := by
  rw [respectsPeripheralStructure_iff_image_eq] at hφ hψ ⊢
  rw [image_image_map_trans, hφ, hψ]

/-- Property: an isomorphism induced by a homeomorphism respects the peripheral structures.
Here `φ` is induced by the homeomorphism `h : N ≃ₜ M` when it is `h_*` followed by the change of
base point along some path `γ` from `h y₀` to `x₀`, as in the conclusion of
`Manifold3.exists_homeomorph_inducing_of_isHaken`. -/
theorem respectsPeripheralStructure_of_homeomorph (h : N ≃ₜ M) (γ : Path (h y₀) x₀)
    (φ : FundamentalGroup N y₀ ≃* FundamentalGroup M x₀)
    (hφ : ∀ g, φ g = fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map (h : C(N, M)) y₀ g)) :
    φ.RespectsPeripheralStructure :=
  (respectsPeripheralStructure_iff_image_eq φ).2
    (image_peripheralStructure_of_homeomorph_of_path 3 h γ φ hφ)

/-- Property: the change of base point along a path respects the peripheral structure. -/
theorem respectsPeripheralStructure_mulEquivOfPath {y₁ : N} (δ : Path y₀ y₁) :
    (fundamentalGroupMulEquivOfPath δ).RespectsPeripheralStructure :=
  (respectsPeripheralStructure_iff_image_eq _).2 (image_peripheralStructure_path 3 δ)

/-- Property: whether an isomorphism respects the peripheral structures does not depend on the
base point of the target: it may be followed by the change of base point along any path. -/
theorem respectsPeripheralStructure_trans_mulEquivOfPath_iff {x₁ : M}
    (φ : FundamentalGroup N y₀ ≃* FundamentalGroup M x₀) (δ : Path x₀ x₁) :
    (φ.trans (fundamentalGroupMulEquivOfPath δ)).RespectsPeripheralStructure ↔
      φ.RespectsPeripheralStructure := by
  rw [respectsPeripheralStructure_iff_image_eq, respectsPeripheralStructure_iff_image_eq,
    image_image_map_trans, ← image_peripheralStructure_path 3 δ]
  exact (Set.image_injective.2 (image_map_injective (fundamentalGroupMulEquivOfPath δ))).eq_iff

/-- Property: every inner automorphism respects the peripheral structure. -/
theorem respectsPeripheralStructure_conj (g : FundamentalGroup N y₀) :
    MulEquiv.RespectsPeripheralStructure (MulAut.conj g) :=
  (respectsPeripheralStructure_iff_image_eq _).2 (image_peripheralStructure_conj 3 g)

/-- Property: an isomorphism that respects the peripheral structures preserves the number of
classes; in particular `N` has boundary points joined to the base point if and only if `M` has
some. -/
theorem ncard_peripheralStructure_eq_of_respectsPeripheralStructure
    {φ : FundamentalGroup N y₀ ≃* FundamentalGroup M x₀} (h : φ.RespectsPeripheralStructure) :
    (peripheralStructureB 3 M x₀).ncard = (peripheralStructureB 3 N y₀).ncard ∧
      (peripheralStructureB 3 M x₀ = ∅ ↔ peripheralStructureB 3 N y₀ = ∅) := by
  refine ⟨?_, ?_⟩
  · rw [← h.image_eq]
    exact h.injOn.ncard_image
  · rw [← h.image_eq, Set.image_eq_empty]

/-- Property: for 3-manifolds with boundary in Mathlib's sense, charted over the half-space, the
classes that an isomorphism respecting the peripheral structures matches bijectively are those
determined by the components of Mathlib's boundary. -/
theorem respectsPeripheralStructure_iff_modelBoundary {N M : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {y₀ : N} {x₀ : M}
    (φ : FundamentalGroup N y₀ ≃* FundamentalGroup M x₀) :
    φ.RespectsPeripheralStructure ↔
      Set.BijOn (Set.image (Subgroup.map φ.toMonoidHom))
        (peripheralClassesB ((𝓡∂ 3).boundary N) y₀) (peripheralClassesB ((𝓡∂ 3).boundary M) x₀) := by
  show Set.BijOn _ (peripheralClassesB (TopManifold.boundary 3 N) y₀)
    (peripheralClassesB (TopManifold.boundary 3 M) x₀) ↔ _
  rw [TopManifold.boundary_eq_modelBoundary, TopManifold.boundary_eq_modelBoundary]

end Properties

section Examples

/-- Example: the thickened torus `T² × [0, 1]` is a compact 3-manifold with incompressible
boundary, two tori which both carry the whole fundamental group.  Every isomorphism between its
fundamental groups, at any two base points, respects the peripheral structure. -/
theorem respectsPeripheralStructure_thickenedTorus (x x' : (Circle × Circle) × I)
    (φ : FundamentalGroup ((Circle × Circle) × I) x ≃* FundamentalGroup ((Circle × Circle) × I) x') :
    φ.RespectsPeripheralStructure := by
  rw [respectsPeripheralStructure_iff_image_eq, peripheralStructureB_thickenedTorus,
    peripheralStructureB_thickenedTorus, image_image_map_singleton_top]

/-- Non-example: the fundamental groups of the 3-ball and of `ℝ³` are trivial, hence isomorphic,
but no isomorphism from the group of the ball to the group of `ℝ³` respects the peripheral
structures: the ball has a boundary sphere, which gives a class, and `ℝ³` has no boundary. -/
theorem not_respectsPeripheralStructure_closedBall_euclideanSpace
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (y : EuclideanSpace ℝ (Fin 3)) :
    Nonempty (FundamentalGroup (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) x ≃*
        FundamentalGroup (EuclideanSpace ℝ (Fin 3)) y) ∧
      ∀ φ : FundamentalGroup (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) x ≃*
        FundamentalGroup (EuclideanSpace ℝ (Fin 3)) y, ¬ φ.RespectsPeripheralStructure := by
  have := Metric.simplyConnectedSpace_closedBall (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one
  have : SimplyConnectedSpace (EuclideanSpace ℝ (Fin 3)) := SimplyConnectedSpace.ofContractible _
  refine ⟨⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩⟩, fun φ h => ?_⟩
  rw [respectsPeripheralStructure_iff_image_eq, peripheralStructureB_closedBall,
    peripheralStructureB_euclideanSpace] at h
  exact Set.singleton_ne_empty _ (Set.image_eq_empty.1 h)

/-- Non-example, in the other direction: no isomorphism from the trivial fundamental group of
`ℝ³` to that of the 3-ball respects the peripheral structures, since the class of the boundary
sphere of the ball is not the image of a class of `ℝ³`. -/
theorem not_respectsPeripheralStructure_euclideanSpace_closedBall
    (y : EuclideanSpace ℝ (Fin 3)) (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (φ : FundamentalGroup (EuclideanSpace ℝ (Fin 3)) y ≃*
      FundamentalGroup (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) x) :
    ¬ φ.RespectsPeripheralStructure := by
  intro h
  rw [respectsPeripheralStructure_iff_image_eq, peripheralStructureB_closedBall,
    peripheralStructureB_euclideanSpace, Set.image_empty] at h
  exact Set.singleton_ne_empty _ h.symm

/-- Non-example with equal source and target.  The collar `T² × [0, 1) ∪ {0 < re u} × S¹ × {1}`
is a non-compact 3-manifold whose boundary, the torus at the level `0` and the open annulus at
the level `1`, is incompressible.  No automorphism of its fundamental group that turns the
winding number around the first circle `u` into the winding number around the second circle `v`
respects the peripheral structure: the annulus carries the classes that do not wind around `u`,
and every boundary component has a loop that winds once around `v`. -/
theorem not_respectsPeripheralStructure_torusCollar_of_winding
    (x : {p : (Circle × Circle) × I // p.2 = 1 → 0 < (p.1.1 : ℂ).re})
    (φ : FundamentalGroup {p : (Circle × Circle) × I // p.2 = 1 → 0 < (p.1.1 : ℂ).re} x ≃*
      FundamentalGroup {p : (Circle × Circle) × I // p.2 = 1 → 0 < (p.1.1 : ℂ).re} x)
    (hφ : ∀ g, Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
        ((ContinuousMap.snd.comp ContinuousMap.fst).comp
          ⟨Subtype.val, continuous_subtype_val⟩) x (φ g)) =
      Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
        ((ContinuousMap.fst.comp ContinuousMap.fst).comp
          ⟨Subtype.val, continuous_subtype_val⟩) x g)) :
    ¬ φ.RespectsPeripheralStructure :=
  TorusCollar.not_bijOn_image_map_of_winding x φ hφ

/-- Non-example, continued: such an automorphism exists.  The homotopy equivalence
`((u, v), t) ↦ ((v, u), t / 2)` of the collar induces an automorphism of its fundamental group
that exchanges the winding numbers around the two circles, so it does not respect the peripheral
structure, although source and target have the same classes. -/
theorem exists_not_respectsPeripheralStructure_torusCollar
    (x : {p : (Circle × Circle) × I // p.2 = 1 → 0 < (p.1.1 : ℂ).re}) :
    ∃ φ : FundamentalGroup {p : (Circle × Circle) × I // p.2 = 1 → 0 < (p.1.1 : ℂ).re} x ≃*
        FundamentalGroup {p : (Circle × Circle) × I // p.2 = 1 → 0 < (p.1.1 : ℂ).re} x,
      ¬ φ.RespectsPeripheralStructure ∧
        ∀ g, Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
            ((ContinuousMap.snd.comp ContinuousMap.fst).comp
              ⟨Subtype.val, continuous_subtype_val⟩) x (φ g)) =
          Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
            ((ContinuousMap.fst.comp ContinuousMap.fst).comp
              ⟨Subtype.val, continuous_subtype_val⟩) x g) := by
  obtain ⟨φ, hφ⟩ := TorusCollar.exists_mulEquiv_winding x
  exact ⟨φ, TorusCollar.not_bijOn_image_map_of_winding x φ fun g => (hφ g).1, fun g => (hφ g).1⟩

end Examples

end MulEquiv
