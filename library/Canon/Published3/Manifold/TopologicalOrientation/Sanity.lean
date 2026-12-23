/-
Tests for the topological orientation of an oriented smooth manifold.
-/
import Canon.Lemmas.Links3.Manifold.LocalCycleClass
import Canon.Manifold.Orientation.Sphere
import Canon.Published3.Manifold.TopologicalOrientation

/-!
# Tests for `Published3.IsTopologicalOrientation`

The manifolds are Hausdorff, without boundary, and of dimension `n`.

* There is exactly one topological orientation (`existsUnique_isTopologicalOrientation`), for
  instance of the three-sphere (`exists_isTopologicalOrientation_sphere`), and it belongs to exactly
  one orientation of the tangent spaces (`existsUnique_orientation`).
* It does not belong to the opposite orientation (`not_isTopologicalOrientation_neg`).
* At every point it is the class of the fundamental cycles
  (`relChainClass_eq_of_isFundamentalCycle`).
* A diffeomorphism preserves the topological orientations exactly when it preserves the orientations
  of the tangent spaces (`preservesOn_iff`).
-/

namespace Published3.TopologicalOrientationSanity

open AlgebraicTopology Module SharedLemmasB.UnderlyingManifold
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [BoundarylessManifold I M] {n : ℕ}

/-- The class `μ_x` is that of every chain which represents the orientation at `x`. -/
theorem relChainClass_eq (hn : finrank ℝ E = n) {o : Manifold.Orientation I M}
    {μ : TopManifold.Orientation n M} (h : IsTopologicalOrientation o μ)
    (x : ↥(TopManifold.manifoldInterior n M)) {z : singularChain M n}
    (hz : Manifold.IsLocalCycleAt o z x) :
    relChainClass {(x : M)}ᶜ n z = (homologyAlong.map ℤ Subtype.val continuous_subtype_val
      Subtype.val_injective x n).hom (μ.toFun x).val := by
  obtain ⟨z', hz', e⟩ := h x
  exact (relChainClass_eq_of_isLocalCycleAt hn BoundarylessManifold.isInteriorPoint hz hz').trans e

/-- **Property.**  A fundamental cycle of a closed manifold has the class `μ_x` at every point
`x`. -/
theorem relChainClass_eq_of_isFundamentalCycle {o : Manifold.Orientation I M}
    {μ : TopManifold.Orientation n M} (h : IsTopologicalOrientation o μ)
    (x : ↥(TopManifold.manifoldInterior n M)) {z : singularChain M n}
    (hz : Manifold.IsFundamentalCycle o z) :
    relChainClass {(x : M)}ᶜ n z = (homologyAlong.map ℤ Subtype.val continuous_subtype_val
      Subtype.val_injective x n).hom (μ.toFun x).val :=
  relChainClass_eq hz.1 h x (hz.2.2 x BoundarylessManifold.isInteriorPoint)

variable [T2Space M] [FiniteDimensional ℝ E]

/-- **Property.**  An oriented manifold of positive dimension has exactly one topological
orientation. -/
theorem existsUnique_isTopologicalOrientation (hn : finrank ℝ E = n) (h0 : n ≠ 0)
    (o : Manifold.Orientation I M) :
    ∃! μ : TopManifold.Orientation n M, IsTopologicalOrientation o μ := by
  obtain ⟨μ, hμ⟩ := exists_orientation_eq_relChainClass hn h0 o
  refine ⟨μ, hμ, fun ν hν => orientation_ext I hn fun x => ?_⟩
  obtain ⟨z, hz, e⟩ := hν x
  exact e.symm.trans (relChainClass_eq hn hμ x hz)

/-- **Property.**  Every orientation in local homology belongs to exactly one orientation of the
tangent spaces. -/
theorem existsUnique_orientation (hn : finrank ℝ E = n) (h0 : n ≠ 0)
    (μ : TopManifold.Orientation n M) :
    ∃! o : Manifold.Orientation I M, IsTopologicalOrientation o μ := by
  subst hn
  have key : ∀ o : Manifold.Orientation I M, IsTopologicalOrientation o μ ↔
      topOrientation h0 o = μ := fun o => by
    have h := fun x =>
      exists_isLocalCycleAt_of_hasSimplexClass (hasSimplexClass_topOrientation h0 o x)
    exact ⟨fun hμ => (existsUnique_isTopologicalOrientation rfl h0 o).unique h hμ, fun e => e ▸ h⟩
  simpa only [key] using (bijective_topOrientation h0).existsUnique μ

/-- **Non-example.**  The topological orientation does not belong to the opposite orientation of the
tangent spaces. -/
theorem not_isTopologicalOrientation_neg [Nonempty M] (hn : finrank ℝ E = n) (h0 : n ≠ 0)
    {o : Manifold.Orientation I M} {μ : TopManifold.Orientation n M}
    (h : IsTopologicalOrientation o μ) : ¬ IsTopologicalOrientation (-o) μ := by
  intro h'
  obtain ⟨x⟩ := ‹Nonempty M›
  have e := congrArg (fun o : Manifold.Orientation I M => o.toFun x)
    ((existsUnique_orientation hn h0 μ).unique h h')
  exact Module.Ray.ne_neg_self _ e

/-- **Property.**  A diffeomorphism preserves the topological orientations exactly when it preserves
the orientations of the tangent spaces. -/
theorem preservesOn_iff {N H' : Type} [TopologicalSpace N] [T2Space N] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E H'} [ChartedSpace H' N] [IsManifold I' 1 N]
    [BoundarylessManifold I' N] (hn : finrank ℝ E = n) (h0 : n ≠ 0) {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' N} {μ : TopManifold.Orientation n M}
    {μ' : TopManifold.Orientation n N} (h : IsTopologicalOrientation o μ)
    (h' : IsTopologicalOrientation o' μ') (φ : M ≃ₘ^1⟮I, I'⟯ N) :
    μ.PreservesOn μ' φ Set.univ ↔ o.Preserves o' φ := by
  subst hn
  obtain rfl := (existsUnique_isTopologicalOrientation rfl h0 o).unique h fun x =>
    exists_isLocalCycleAt_of_hasSimplexClass (hasSimplexClass_topOrientation h0 o x)
  obtain rfl := (existsUnique_isTopologicalOrientation rfl h0 o').unique h' fun x =>
    exists_isLocalCycleAt_of_hasSimplexClass (hasSimplexClass_topOrientation h0 o' x)
  exact preservesOn_topOrientation_iff h0 o o' φ

/-- **Example.**  The three-sphere, oriented as the boundary of the ball, has a topological
orientation.  At every point it is the class of the fundamental cycles of the sphere, and it does
not belong to the opposite orientation. -/
theorem exists_isTopologicalOrientation_sphere :
    ∃ μ : TopManifold.Orientation 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsTopologicalOrientation (Manifold.sphereOrientation 3) μ ∧
      ¬ IsTopologicalOrientation (-Manifold.sphereOrientation 3) μ ∧
      ∀ z, Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) z → ∀ x,
        relChainClass {x.1}ᶜ 3 z = (homologyAlong.map ℤ Subtype.val continuous_subtype_val
          Subtype.val_injective x 3).hom (μ.toFun x).val := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_isTopologicalOrientation finrank_euclideanSpace_fin
    three_ne_zero (Manifold.sphereOrientation 3)
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact ⟨μ, hμ, not_isTopologicalOrientation_neg finrank_euclideanSpace_fin three_ne_zero hμ,
    fun z hz x => relChainClass_eq_of_isFundamentalCycle hμ x hz⟩

end Published3.TopologicalOrientationSanity
