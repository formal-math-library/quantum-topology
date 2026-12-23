import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeValues
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Mathlib.Data.Matrix.Mul

/-!
# The relation of the exterior of tubes inside a bordism

A class of the complement of the cores of tubes inside a bordism has values on the meridians and
longitudes and a restriction to the outgoing surface. The pairs so arising form a linear relation
between `(ι → ℝ) × (ι → ℝ)` and the cohomology of the surface. Here are the containments that
hold by restriction: filling along the meridians gives the bordism, along the longitudes the
surgered bordism, and the exterior in a composite restricts to the exterior in the first factor.

## Main definitions

* `Canon.tubesForm`: the symplectic form on the values;
* `Canon.Bordism.exteriorRelation`: the relation.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Matrix

namespace Canon

/-- The symplectic form on values on meridians and longitudes: the sum of the cup forms of the
tori about the cores, in the positive frame meridian, longitude. -/
def tubesForm (ι : Type*) [Fintype ι] : LinearMap.BilinForm ℝ ((ι → ℝ) × (ι → ℝ)) :=
  LinearMap.mk₂ ℝ (fun p q => p.1 ⬝ᵥ q.2 - p.2 ⬝ᵥ q.1)
    (fun p p' q => by simp [add_dotProduct]; ring)
    (fun c p q => by simp [smul_dotProduct]; ring)
    (fun p q q' => by simp [dotProduct_add]; ring)
    (fun c p q => by simp [dotProduct_smul]; ring)

section TubesForm

variable {ι : Type*} [Fintype ι]

@[simp] theorem tubesForm_apply (p q : (ι → ℝ) × (ι → ℝ)) :
    tubesForm ι p q = p.1 ⬝ᵥ q.2 - p.2 ⬝ᵥ q.1 := rfl

theorem tubesForm_isAlt : (tubesForm ι).IsAlt := fun p => by
  simp [dotProduct_comm p.1 p.2]

theorem tubesForm_nondegenerate : (tubesForm ι).Nondegenerate := by
  classical
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa using hp (0, Pi.single i 1)
  · simpa using hp (Pi.single i 1, 0)
  · simpa using hp (0, Pi.single i 1)
  · simpa using hp (Pi.single i 1, 0)

/-- The values that vanish on the meridians form a Lagrangian. -/
theorem isLagrangian_ker_fst :
    IsLagrangian (tubesForm ι) (LinearMap.ker (LinearMap.fst ℝ (ι → ℝ) (ι → ℝ))) := by
  classical
  refine Submodule.ext fun p => ⟨fun h => ?_, fun h q hq => ?_⟩
  · refine funext fun i => ?_
    simpa using h (0, Pi.single i 1) rfl
  · show tubesForm ι q p = 0
    rw [tubesForm_apply, show q.1 = 0 from hq, show p.1 = 0 from h]
    simp

/-- The values that vanish on the longitudes form a Lagrangian. -/
theorem isLagrangian_ker_snd :
    IsLagrangian (tubesForm ι) (LinearMap.ker (LinearMap.snd ℝ (ι → ℝ) (ι → ℝ))) := by
  classical
  refine Submodule.ext fun p => ⟨fun h => ?_, fun h q hq => ?_⟩
  · refine funext fun i => ?_
    simpa using h (Pi.single i 1, 0) rfl
  · show tubesForm ι q p = 0
    rw [tubesForm_apply, show q.2 = 0 from hq, show p.2 = 0 from h]
    simp

end TubesForm

namespace Bordism

open FiniteGauge

variable {X Y Z : ClosedOrientedManifold 2} {ι : Type*}

/-- A point of the outgoing boundary is on no core of tubes inside the bordism. -/
theorem outCollar_zero_mem_coresExterior (W : Bordism X Y) {τ : ι → Circle × ℂ → W.carrier}
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier) (y : Y.carrier) :
    W.outCollar (y, 0) ∈ coresExterior τ := fun h => by
  obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
  refine disjoint_left.1 (collarModel 2).disjoint_interior_boundary (hint i ⟨(z, 0), hz⟩) ?_
  rw [W.boundary_eq]
  exact Or.inr ⟨(y, 0), rfl, rfl⟩

variable (W : Bordism X Y) {τ : ι → Circle × ℂ → W.carrier} (hτ : IsEmbeddedTubeFamily τ)
  (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier)

/-- The outgoing surface in the complement of the cores. -/
def outExteriorInclusion : C(Y.carrier, coresExterior τ) :=
  ⟨fun y => ⟨W.outCollar (y, 0), W.outCollar_zero_mem_coresExterior hint y⟩,
    (outInclusion W).continuous.subtype_mk _⟩

/-- The values on meridians and longitudes of the classes of the complement of the cores, paired
with their restrictions to the outgoing surface. -/
def exteriorRelation :
    Submodule ℝ (((ι → ℝ) × (ι → ℝ)) × RealFirstCohomology Y.carrier) :=
  LinearMap.range (hτ.values.prod (RealFirstCohomology.map (W.outExteriorInclusion hint)))

theorem mem_exteriorRelation {p : ((ι → ℝ) × (ι → ℝ)) × RealFirstCohomology Y.carrier} :
    p ∈ W.exteriorRelation hτ hint ↔ ∃ u, hτ.values u = p.1 ∧
      RealFirstCohomology.map (W.outExteriorInclusion hint) u = p.2 := by
  simp [exteriorRelation, Prod.ext_iff]

/-- What extends over the bordism extends over the exterior without values on the meridians. -/
theorem pushLagrangian_le_relationImage_ker_fst
    (L : Submodule ℝ (RealFirstCohomology X.carrier)) :
    W.pushLagrangian L ≤
      relationImage (W.exteriorRelation hτ hint) (LinearMap.ker (LinearMap.fst ℝ _ _)) := by
  rintro _ ⟨u, -, rfl⟩
  refine mem_relationImage.2 ⟨_, ?_, (W.mem_exteriorRelation hτ hint).2
    ⟨RealFirstCohomology.map (subtypeInclusion _) u, rfl, ?_⟩⟩
  · exact hτ.values_map_subtypeInclusion u
  · exact RealFirstCohomology.map_map _ _ u

variable {W}

/-- What extends over a surgered bordism extends over the exterior without values on the
longitudes. -/
theorem IsSurgeryAlong.pushLagrangian_le_relationImage_ker_snd {W' : Bordism X Y}
    {σ : ι → Circle × ℂ → W'.carrier} {ψ : W.carrier → W'.carrier}
    (h : IsSurgeryAlong W W' τ σ ψ) (L : Submodule ℝ (RealFirstCohomology X.carrier)) :
    W'.pushLagrangian L ≤
      relationImage (W.exteriorRelation h.gluing.link.isEmbeddedTubeFamily h.range_subset)
        (LinearMap.ker (LinearMap.snd ℝ _ _)) := by
  rintro _ ⟨u, -, rfl⟩
  refine mem_relationImage.2 ⟨_, ?_, (W.mem_exteriorRelation _ _).2
    ⟨RealFirstCohomology.map h.gluing.exteriorMap
      (RealFirstCohomology.map (subtypeInclusion _) u), rfl, ?_⟩⟩
  · rw [LinearMap.mem_ker, LinearMap.snd_apply, h.gluing.values_map_exteriorMap]
    exact h.gluing.isEmbeddedTubeFamily_newTube.values_map_subtypeInclusion u
  · rw [RealFirstCohomology.map_map, RealFirstCohomology.map_map]
    exact congrArg (fun f => RealFirstCohomology.map f u)
      (ContinuousMap.ext fun y => (h.comp_outCollar y).self_of_nhds)

variable (W) (V : Bordism Y Z)

/-- The tubes of the first factor, seen in a composite. -/
def compTubes (τ : ι → Circle × ℂ → W.carrier) : ι → Circle × ℂ → (W.comp V).carrier :=
  fun i => (W.gluing V).inl ∘ τ i

include hint in
/-- The tubes lie off the seam. -/
theorem tube_mem_away₁ (i : ι) (p : Circle × ℂ) : τ i p ∈ (W.gluing V).away₁ := fun ⟨y, hy⟩ => by
  refine disjoint_left.1 (collarModel 2).disjoint_interior_boundary (hint i ⟨p, hy.symm⟩) ?_
  rw [W.boundary_eq]
  exact Or.inr ⟨(y, 0), rfl, rfl⟩

include hint in
/-- The tubes of the first factor lie inside the composite. -/
theorem range_compTubes_subset (i : ι) :
    range (W.compTubes V τ i) ⊆ (collarModel 2).interior (W.comp V).carrier := by
  rintro _ ⟨p, rfl⟩
  refine ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
  have hb' : W.compTubes V τ i p ∈ (collarModel 2).boundary (W.comp V).carrier := hb
  rw [(W.comp V).boundary_eq] at hb'
  rcases hb' with ⟨⟨x, t⟩, ht, he⟩ | ⟨⟨z, t⟩, -, he⟩
  · refine disjoint_left.1 (collarModel 2).disjoint_interior_boundary
      (hint i ⟨p, ((W.gluing V).inl_injective he).symm⟩) ?_
    rw [W.boundary_eq]
    exact Or.inl ⟨(x, t), ht, rfl⟩
  · exact (W.gluing V).inl_ne_inr (W.tube_mem_away₁ hint V i p) he.symm

variable {W} in
/-- The tubes of a framed link in the first factor are those of one in the composite. -/
theorem isFramedLinkTubes_compTubes (h : IsFramedLinkTubes W.orientation τ)
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier) :
    IsFramedLinkTubes (W.comp V).orientation (W.compTubes V τ) where
  tube i := (h.tube i).comp_of_range_subset (U := (W.gluing V).away₁)
    (range_subset_iff.2 fun p => W.tube_mem_away₁ hint V i p) ((W.gluing V).inl_injective.injOn)
    (fun _ hp => (W.gluing V).isLocalDiffeomorphAt_inl hp)
    fun _ hp => (W.gluing V).preservesOrientationAt_inl (hc₁ := W.isOrientationPreserving_gluing₁ V)
      (hc₂ := W.isOrientationReversing_gluing₂ V) hp
  disjoint _ _ hij := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1 (h.disjoint hij)
    ⟨p, rfl⟩ ⟨q, (W.gluing V).inl_injective (hq.trans hp.symm)⟩
  finite := h.finite

/-- The exterior in a composite restricts to the exterior in the first factor and to the second
factor. -/
theorem relationPreimage_exteriorRelation_comp_le (hτ' : IsEmbeddedTubeFamily (W.compTubes V τ))
    (L : Submodule ℝ (RealFirstCohomology Z.carrier)) :
    relationPreimage ((W.comp V).exteriorRelation hτ' (W.range_compTubes_subset hint V)) L ≤
      relationPreimage (W.exteriorRelation hτ hint) (V.pullLagrangian L) := by
  intro v hv
  obtain ⟨w, hw, hmem⟩ := mem_relationPreimage.1 hv
  obtain ⟨u, rfl, rfl⟩ := ((W.comp V).mem_exteriorRelation _ _).1 hmem
  let l : C(coresExterior τ, coresExterior (W.compTubes V τ)) :=
    ⟨fun p => ⟨(W.gluing V).inl p, fun hc => p.2 <| by
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
      exact mem_iUnion.2 ⟨i, z, (W.gluing V).inl_injective hz⟩⟩,
      ((W.gluing V).continuous_inl.comp continuous_subtype_val).subtype_mk _⟩
  let r : C(V.carrier, coresExterior (W.compTubes V τ)) :=
    ⟨fun q => ⟨(W.gluing V).inr q, fun hc => by
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
      exact (W.gluing V).inl_ne_inr (W.tube_mem_away₁ hint V i (z, 0)) hz⟩,
      (W.gluing V).continuous_inr.subtype_mk _⟩
  refine mem_relationPreimage.2 ⟨V.restrictIn (RealFirstCohomology.map r u),
    ⟨_, ?_, rfl⟩, (W.mem_exteriorRelation hτ hint).2 ⟨RealFirstCohomology.map l u, ?_, ?_⟩⟩
  · show RealFirstCohomology.map (outInclusion V) (RealFirstCohomology.map r u) ∈ L
    rw [RealFirstCohomology.map_map]
    exact hw
  · exact hτ.values_map hτ' l (fun i p => rfl) u
  · show _ = RealFirstCohomology.map (inInclusion V) (RealFirstCohomology.map r u)
    rw [RealFirstCohomology.map_map, RealFirstCohomology.map_map]
    exact congrArg (fun f => RealFirstCohomology.map f u)
      (ContinuousMap.ext fun y => Subtype.ext ((W.gluing V).inl_collar_zero y))

end Bordism

end Canon

end
