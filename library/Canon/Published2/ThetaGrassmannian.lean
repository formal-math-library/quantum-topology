import Canon.Geometry.Manifold.Instances.Stiefel.Stable
import Canon.Lemmas.Links2.StructuredPlane.Continuous

/-!
# The Grassmannian of a tangential structure

A vector bundle `E` of rank `d` over a space `B` is a kind of tangential structure: a `d`-manifold
is given a map to `B` and an isomorphism of its tangent bundle with the pullback of `E`. For a
submanifold of a Euclidean space `V` this is a lift of the Gauss map to the space of the `d`-planes
of `V` with an isomorphism to a fibre of `E`.

## Main definitions

* `Published2.StructuredPlane d F E V`: the space of the `d`-planes of `V` with an `E`-structure.
* `Published2.StructuredPlane.map f`: the map of these spaces for an injective linear map `f`.
* `Published2.StructuredPlane.stabilise N`: the map for the inclusion of `ℝ^N` in `ℝ^(N + 1)`.
-/

open Bundle ContinuousLinearMap

noncomputable section

namespace Published2

/-- A **`d`-plane of `V` with an `E`-structure**: a linear subspace of dimension `d` of the
Euclidean space `V`, a point `b` of `B`, and a linear isomorphism of the subspace with the fibre of
`E` at `b`. If `E` is the pullback `θ^*γ_d` of the tautological bundle along a map `θ : B → BO(d)`,
this is a `θ`-structure on the plane.

See more: schommer-pries-invertible-tft p.21
See more: schommer-pries-invertible-tft p.22
Convention: the source has a vector bundle E of rank d, here any family of vector spaces is allowed; the points are the type, and the topology is the instance `StructuredPlane.instTopologicalSpace`. -/
structure StructuredPlane {B : Type*} (d : ℕ) (F : Type*) (E : B → Type*) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] where
  /-- The plane. -/
  plane : RealGrassmannian d V
  /-- The point of the base. -/
  point : B
  /-- The isomorphism of the plane with the fibre. -/
  equiv : plane.toSubmodule ≃ₗ[ℝ] E point

namespace StructuredPlane

variable {B : Type*} {d : ℕ} {F : Type*} {E : B → Type*} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The topology of the space of the `d`-planes of `V` with an `E`-structure: the coarsest one for
which the plane is continuous and, for every vector of `V`, so is the image in `E` of its orthogonal
projection to the plane.

See more: schommer-pries-invertible-tft p.21
Convention: the source has the space of pairs of a frame of the plane and a frame of a fibre, modulo GL_d; for a vector bundle the two topologies agree. -/
instance instTopologicalSpace : TopologicalSpace (StructuredPlane d F E V) :=
  .induced (fun p => (p.plane, fun v => (⟨p.point, p.equiv (p.plane.1.rangeRestrict v)⟩ :
    TotalSpace F E))) inferInstance

/-- The map that defines the topology is injective, and so it is an embedding. -/
theorem isEmbedding : Topology.IsEmbedding fun p : StructuredPlane d F E V =>
    (p.plane, fun v => (⟨p.point, p.equiv (p.plane.1.rangeRestrict v)⟩ : TotalSpace F E)) := by
  refine ⟨.induced _, ?_⟩
  rintro ⟨P, b, φ⟩ ⟨P', b', φ'⟩ h
  obtain rfl : P = P' := congrArg Prod.fst h
  have h := congrArg Prod.snd h
  obtain rfl : b = b' := congrArg TotalSpace.proj (congrFun h 0)
  congr 1
  ext l
  have hl : P.1.rangeRestrict l = l := by
    obtain ⟨v, hv⟩ := l.2
    refine Subtype.ext ?_
    rw [← hv]
    exact congr($(P.2.1.isIdempotentElem) v)
  rw [← hl]
  exact TotalSpace.mk_injective b (congrFun h l)

section VectorBundle

variable [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The **map of spaces of structured planes** for an injective linear map `f : V → W`: a plane goes
to its image under `f`, with the given structure composed with the inverse of `f`.

See more: schommer-pries-invertible-tft p.51
See more: schommer-pries-invertible-tft p.21
Convention: the source has the maps for linear isomorphisms, which form an action of GL, and those for the inclusions ℝ^N ⊂ ℝ^(N + 1); here are those for all injective linear maps. -/
def map (f : V →ₗ[ℝ] W) (hf : Function.Injective f) :
    C(StructuredPlane d F E V, StructuredPlane d F E W) where
  toFun p :=
    { plane := ⟨(p.plane.toSubmodule.map f).starProjection, isStarProjection_starProjection, by
        rw [Submodule.range_starProjection, ← (Submodule.equivMapOfInjective f hf _).finrank_eq]
        exact p.plane.2.2⟩
      point := p.point
      equiv := (LinearEquiv.ofEq _ _ (Submodule.range_starProjection _)).trans
        ((Submodule.equivMapOfInjective f hf _).symm.trans p.equiv) }
  continuous_toFun := by
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
    have h : Continuous fun p : StructuredPlane d F E V =>
        (p.plane.toSubmodule.map f).starProjection :=
      (RealGrassmannian.continuous_starProjection_map hf).comp isEmbedding.continuous.fst
    refine continuous_induced_rng.2 (.prodMk (h.subtype_mk _) (continuous_pi fun w => ?_))
    refine (continuous_linearMap_apply (Module.finBasis ℝ V)
      (L := fun p : StructuredPlane d F E V =>
        p.equiv.toLinearMap ∘ₗ p.plane.1.toLinearMap.rangeRestrict)
      ((FiberBundle.continuous_proj F E).comp
        ((continuous_apply 0).comp isEmbedding.continuous.snd))
      (fun i => (continuous_apply _).comp isEmbedding.continuous.snd)
      (g.continuous_of_finiteDimensional.comp (h.clm_apply (continuous_const (y := w))))).congr
      fun p => congrArg (fun u => TotalSpace.mk' F p.point (p.equiv u))
        ((LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)).symm
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (p.plane.toSubmodule.map f).starProjection_apply_mem w
    change (p.plane.toSubmodule.map f).starProjection w =
      f (p.plane.1 (g ((p.plane.toSubmodule.map f).starProjection w)))
    rw [← hv]
    exact congrArg f (((congrArg p.plane.1 congr($hg _)).trans
      congr($(p.plane.2.1.isIdempotentElem) v)).symm)

/-- The plane of the image of a structured plane. -/
theorem toSubmodule_map (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (p : StructuredPlane d F E V) :
    (map f hf p).plane.toSubmodule = p.plane.toSubmodule.map f :=
  Submodule.range_starProjection _

/-- The structure of the image of a structured plane. -/
theorem equiv_map (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (p : StructuredPlane d F E V)
    (v : p.plane.toSubmodule) :
    (map f hf p).equiv ⟨f v, toSubmodule_map f hf p ▸ ⟨v, v.2, rfl⟩⟩ = p.equiv v :=
  congrArg p.equiv ((LinearEquiv.symm_apply_eq _).2 (Subtype.ext rfl))

/-- The **stabilisation** from the structured planes of `ℝ^N` to those of `ℝ^(N + 1)`: a plane of
`ℝ^N` is a plane of `ℝ^(N + 1)`, with the same structure.

See more: schommer-pries-invertible-tft p.51
Convention: the new coordinate is the last one. -/
def stabilise (N : ℕ) : C(StructuredPlane d F E (EuclideanSpace ℝ (Fin N)),
    StructuredPlane d F E (EuclideanSpace ℝ (Fin (N + 1)))) :=
  map (EuclideanSpace.stageInclusion N).toLinearMap (EuclideanSpace.stageInclusion N).injective

end VectorBundle

end StructuredPlane

end Published2
