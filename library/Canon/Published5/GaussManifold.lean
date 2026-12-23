import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.Bordism.Higher.TautologicalBundle
import Canon.Lemmas.FurtherTheorems.TangentialFibration.PlaneFamilies
import Canon.Published5.ManifoldContinuity

/-!
# The Gauss map of a closed manifold

A closed submanifold of `ℝ^n` has a structure for the identity of `BO(d)`: the Gauss map sends a
point to its tangent plane, and a tangent vector goes to itself, as a vector of this plane. This
structure depends continuously on the manifold.

## Main definitions

* `Published5.gaussManifold M`: a closed submanifold of `ℝ^n` with its Gauss map as structure.
-/

open Bundle CobordismProgram Filter HigherBord FurtherTheorems.TangentialFibration Set TopCat Topology

noncomputable section

namespace Published5

/-- Subspaces of one dimension depend continuously on a parameter when their points form a closed
set. -/
theorem continuous_starProjection {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} {L : Y → Submodule ℝ V}
    (hd : ∀ y, Module.finrank ℝ (L y) = d) (hL : IsClosed {q : Y × V | q.2 ∈ L q.1}) :
    Continuous fun y => (L y).starProjection := by
  refine continuous_iff_ultrafilter.2 fun y 𝒰 h𝒰 => ?_
  have hmem (y : Y) : IsStarProjection (L y).starProjection ∧
      Module.finrank ℝ (L y).starProjection.range = d :=
    ⟨isStarProjection_starProjection, by rw [Submodule.range_starProjection, hd]⟩
  obtain ⟨Q, ⟨hQ, hQd⟩, h𝒰Q⟩ :=
    (StarProjection.isCompact_setOf_finrank_range_eq d).ultrafilter_le_nhds'
      (𝒰.map fun y => (L y).starProjection)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' hmem))
  suffices h : Q = (L y).starProjection from h ▸ h𝒰Q
  refine (ContinuousLinearMap.IsStarProjection.ext_iff hQ isStarProjection_starProjection).2
    (Submodule.eq_of_le_of_finrank_eq ?_ ?_)
  · rintro _ ⟨w, rfl⟩
    have h1 : Tendsto (fun y => (L y).starProjection w) 𝒰 (𝓝 (Q w)) :=
      ((ContinuousLinearMap.apply ℝ _ w).continuous.tendsto Q).comp h𝒰Q
    rw [Submodule.range_starProjection]
    exact hL.mem_of_tendsto (Tendsto.prodMk_nhds (tendsto_id'.2 h𝒰) h1)
      (Eventually.of_forall fun y => Submodule.starProjection_apply_mem (L y) w)
  · rw [hQd, Submodule.range_starProjection, hd]

variable {n d : ℕ}

/-- The tangent plane at a point of a submanifold of `ℝ^n`, as a point of `BO(d)`. -/
def tangentPlane (M : ClosedSubmanifold (univ : Set (EuclideanSpace ℝ (Fin n))) d) (x : M.1) :
    infiniteGrassmannian d :=
  ⟨(tangentSpace M.1 (x : EuclideanSpace ℝ (Fin n))).map (finiteCoordinates n), by
    rw [((tangentSpace M.1 (x : EuclideanSpace ℝ (Fin n))).equivMapOfInjective _
      (finiteCoordinates_injective n)).symm.rank_eq, ← Module.finrank_eq_rank,
      finrank_tangentSpace M.2.2.2 x.2]⟩

/-- The projections to the tangent spaces of a continuous family of closed submanifolds are
continuous. -/
theorem continuous_tangentProjection {P : Type*} [TopologicalSpace P]
    {f : P → SubmanifoldSpace (univ : Set (EuclideanSpace ℝ (Fin n))) d} (hf : Continuous f) :
    Continuous fun q : {q : P × EuclideanSpace ℝ (Fin n) // q.2 ∈ (f q.1).1} =>
      (tangentSpace (f q.1.1).1 q.1.2).starProjection := by
  refine continuous_starProjection (fun q => finrank_tangentSpace (f q.1.1).2.2.2 q.2) ?_
  have hc : Continuous fun r : {q : P × EuclideanSpace ℝ (Fin n) // q.2 ∈ (f q.1).1} ×
      EuclideanSpace ℝ (Fin n) => (r.1.1.1, r.1.1.2, r.2) := by fun_prop
  convert (isClosed_setOf_mem_tangentVectors hf).preimage hc using 1
  exact ext fun r => (and_iff_right r.1.2).symm

/-- The projections of the vectors of `ℝ^n` span the tangent plane. -/
theorem span_tangentProjection (M : ClosedSubmanifold (univ : Set (EuclideanSpace ℝ (Fin n))) d)
    (x : M.1) : Submodule.span ℝ (range fun v => finiteCoordinates n
      ((tangentSpace M.1 (x : EuclideanSpace ℝ (Fin n))).starProjection v)) =
        (tangentPlane M x).1 := by
  change Submodule.span ℝ (range (finiteCoordinates n ∘ₗ
    (tangentSpace M.1 (x : EuclideanSpace ℝ (Fin n))).starProjection.toLinearMap)) = _
  rw [← LinearMap.coe_range, Submodule.span_eq, LinearMap.range_comp]
  exact congrArg (Submodule.map _) (Submodule.range_starProjection _)

attribute [local instance] finiteSequenceTopology in
/-- The tangent planes of a continuous family of closed submanifolds are continuous. -/
theorem continuous_tangentPlane {P : Type*} [TopologicalSpace P]
    {f : P → SubmanifoldSpace (univ : Set (EuclideanSpace ℝ (Fin n))) d} (hf : Continuous f) :
    Continuous fun q : {q : P × EuclideanSpace ℝ (Fin n) // q.2 ∈ (f q.1).1} =>
      tangentPlane (f q.1.1) ⟨q.1.2, q.2⟩ :=
  have := IsModuleTopology.topologicalAddGroup ℝ (ℕ →₀ ℝ)
  continuous_of_span (fun v => (LinearMap.continuous_of_finiteDimensional
    (finiteCoordinates n)).comp ((ContinuousLinearMap.apply ℝ _ v).continuous.comp
      (continuous_tangentProjection hf))) fun q => span_tangentProjection (f q.1.1) ⟨q.1.2, q.2⟩

/-- The Gauss map of a closed submanifold of `ℝ^n`, on its tangent vectors: a tangent vector goes to
itself, as a vector of the tangent plane. -/
def gauss (M : ClosedSubmanifold (univ : Set (EuclideanSpace ℝ (Fin n))) d)
    (q : tangentVectors M.1) :
    TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (.id (infiniteGrassmannian d))) :=
  ⟨tangentPlane M ⟨q.1.1, q.2.1⟩, ⟨finiteCoordinates n q.1.2, ⟨_, q.2.2, rfl⟩⟩⟩

/-- The Gauss maps of a continuous family of closed submanifolds are continuous. -/
theorem continuous_gauss {P : Type*} [TopologicalSpace P]
    {f : P → SubmanifoldSpace (univ : Set (EuclideanSpace ℝ (Fin n))) d} (hf : Continuous f) :
    Continuous fun q : {q : P × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) //
      q.2 ∈ tangentVectors (f q.1).1} => gauss (f q.1.1) ⟨q.1.2, q.2⟩ := by
  have hc : Continuous fun q : {q : P × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) //
      q.2 ∈ tangentVectors (f q.1).1} => (⟨(q.1.1, q.1.2.1), q.2.1⟩ :
        {q : P × EuclideanSpace ℝ (Fin n) // q.2 ∈ (f q.1).1}) :=
    Continuous.subtype_mk (by fun_prop) _
  have h := (continuous_tangentPlane hf).comp hc
  refine continuous_induced_rng.2 (Continuous.prodMk h (continuous_pi fun i => ?_))
  simp only [gauss, TangentialFibre.vec, finiteCoordinates_apply]
  split_ifs <;> fun_prop

/-- A closed submanifold of `ℝ^n` with its **Gauss map** as structure for the identity of
`BO(d)`. -/
def gaussManifold (M : SubmanifoldSpace (univ : Set (EuclideanSpace ℝ (Fin n))) d) :
    ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (.id (infiniteGrassmannian d))) d
      (EuclideanSpace ℝ (Fin n)) where
  manifold := M
  toFun := gauss M
  continuous_toFun := by
    have hc : Continuous fun q : tangentVectors M.1 =>
        (⟨((), q.1), q.2⟩ : {q : Unit × _ // q.2 ∈ tangentVectors M.1}) :=
      Continuous.subtype_mk (by fun_prop) _
    exact ((continuous_gauss (f := fun _ : Unit => M) continuous_const).comp hc).congr fun q => rfl
  exists_linearEquiv x := ⟨tangentPlane M x, Submodule.equivMapOfInjective _
    (finiteCoordinates_injective n) _, fun _ => rfl⟩

/-- The Gauss structure depends continuously on the manifold. -/
theorem continuous_gaussManifold : Continuous fun M : SubmanifoldSpace
    (univ : Set (EuclideanSpace ℝ (Fin n))) d => gaussManifold M :=
  ManifoldSpace.continuous_iff.2 ⟨continuous_id, continuous_gauss continuous_id⟩

end Published5
