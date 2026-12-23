/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.ThreeManifold.Incompressible
import Canon.Lemmas.Manifold3.BicollarProper
import Canon.Lemmas.Manifold3.AnnulusModels
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Manifold3.Incompressible

/-!
# Tests for incompressible surfaces

Tests of `IsIncompressibleSurface`.

* `isIncompressibleSurface_iff`: the notion in short form. A map of a connected surface is an
  incompressible surface if and only if it is a closed embedding, injective on the fundamental
  group at one base point, with a bicollar that sends the collar over `∂F` into `∂M`; that the
  surface meets `∂M` exactly in `∂F` follows by invariance of domain.
* `IsIncompressibleSurface.comp_homeomorph`: homeomorphisms of the surface and of the 3-manifold
  preserve the notion; in particular it does not depend on the atlases.
* `IsIncompressibleSurface.isPi1Injective_range`, `IsIncompressibleSurface.isSurfaceIn_range`:
  the image is a π₁-injective subset, and a closed surface with its boundary in `∂M`.
* `IsIncompressibleSurface.isIncompressible_range`,
  `IsIncompressibleSurface.isIncompressible_range_of_annulus`,
  `IsIncompressibleSurface.isIncompressible_range_of_torus`: the link with
  `Manifold3.IsIncompressible`, which asks the boundary circles of compressing discs to bound
  discs in the surface.
* `IsIncompressibleSurface.subsingleton_fundamentalGroup`: in a simply connected 3-manifold the
  incompressible surfaces have trivial fundamental group.
* `isIncompressibleSurface_verticalAnnulus`, `isIncompressibleSurface_levelTorus`: the vertical
  annulus `S¹ × {1} × [0, 1]` and the level torus `S¹ × S¹ × {1/2}` of the thickened torus are
  incompressible.
* `not_isIncompressibleSurface_openAnnulus`, `not_isIncompressibleSurface_slabAnnulus`,
  `not_isIncompressibleSurface_of_isEmpty`: the open vertical annulus is not (it is not closed),
  nor is the annulus `S¹ × [0, 1]` of the slab `ℂ × [0, 1]` (it is compressible), nor the empty
  surface.
-/

section IncompressibleSurface

open Set Topology
open scoped Manifold

variable {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-! ### The notion in short form -/

/-- **Incompressible surfaces in short form.** A map `f` of a connected surface into a
3-manifold is an incompressible surface if and only if it is a closed embedding, injective on
the fundamental group at one base point `x₀`, and two-sided. The remaining clauses follow: the
bicollar restricts to bicollars near every point, it forces `f ⁻¹' ∂M = ∂F` by invariance of
domain, and the base point may be moved along paths. -/
theorem isIncompressibleSurface_iff [ConnectedSpace F] (f : C(F, M)) (x₀ : F) :
    IsIncompressibleSurface f ↔ IsClosedEmbedding f ∧
      Function.Injective (FundamentalGroup.map f x₀) ∧
      ∃ C : C(F × Icc (-1 : ℝ) 1, M), IsEmbedding C ∧
        (∀ y, C (y, ⟨0, by norm_num, by norm_num⟩) = f y) ∧
        ∀ y ∈ (𝓡∂ 2).boundary F, ∀ t, C (y, t) ∈ (𝓡∂ 3).boundary M := by
  constructor
  · exact fun h => ⟨h.isClosedEmbedding, h.injective_map x₀, h.twoSided⟩
  · rintro ⟨hcl, hinj, C, hC, h0, hb⟩
    have : LocallyPathConnectedSpace F :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) F
    have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    exact ⟨inferInstance, hcl, ContinuousMap.preimage_boundary_of_bicollar f hC h0 hb,
      ContinuousMap.exists_local_bicollar_of_bicollar f hC h0 hb,
      FundamentalGroup.map_injective_of_pathConnectedSpace f hinj, C, hC, h0, hb⟩

/-! ### Properties -/

/-- Incompressible surfaces are preserved by homeomorphisms of the surface and of the
3-manifold. The atlases on the two sides are arbitrary, so the notion does not depend on the
atlases of `F` and of `M`. -/
theorem IsIncompressibleSurface.comp_homeomorph {F' M' : Type*} [TopologicalSpace F']
    [ChartedSpace (EuclideanHalfSpace 2) F'] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] {f : C(F, M)} (h : IsIncompressibleSurface f)
    (e : F' ≃ₜ F) (g : M ≃ₜ M') :
    IsIncompressibleSurface (((g : C(M, M')).comp f).comp (e : C(F', F))) := by
  have := h.connectedSpace
  have : ConnectedSpace F' := e.symm.surjective.connectedSpace e.symm.continuous
  have : Nonempty F' := ConnectedSpace.toNonempty
  obtain ⟨x⟩ := ‹Nonempty F'›
  obtain ⟨C, hC, h0, hb⟩ := h.twoSided
  refine (isIncompressibleSurface_iff _ x).2 ⟨?_, ?_, ?_⟩
  · exact g.isClosedEmbedding.comp (h.isClosedEmbedding.comp e.isClosedEmbedding)
  · intro a b hab
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply,
      FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at hab
    exact (FundamentalGroup.map_homeomorph_bijective e x).1
      (h.injective_map _ ((FundamentalGroup.map_homeomorph_bijective g _).1 hab))
  · refine ⟨⟨fun q => g (C (e q.1, q.2)), by fun_prop⟩,
      g.isEmbedding.comp (hC.comp (e.isEmbedding.prodMap IsEmbedding.id)), fun y => ?_,
      fun y hy t => ?_⟩
    · exact congrArg g (h0 (e y))
    · have hy' : e y ∈ (𝓡∂ 2).boundary F :=
        (Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding (𝓡∂ 2) (𝓡∂ 2) e.isOpenEmbedding y).2 hy
      exact (Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding (𝓡∂ 3) (𝓡∂ 3) g.isOpenEmbedding _).2
        (hb (e y) hy' t)

/-- The image of an incompressible surface is a π₁-injective subset of the 3-manifold: the
inclusion of `f(F)` is injective on fundamental groups at every base point. -/
theorem IsIncompressibleSurface.isPi1Injective_range {f : C(F, M)}
    (h : IsIncompressibleSurface f) : Manifold3.IsPi1Injective (range f) := by
  rintro ⟨_, y, rfl⟩
  set φ : F ≃ₜ range f := h.isClosedEmbedding.isEmbedding.toHomeomorph with hφ
  have key : ∀ k : C(F, M), k = f → Function.Injective (FundamentalGroup.map k y) := by
    rintro k rfl
    exact h.injective_map y
  intro a b hab
  obtain ⟨a', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective φ y).2 a
  obtain ⟨b', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective φ y).2 b
  have hab' : FundamentalGroup.map ((⟨Subtype.val, continuous_subtype_val⟩ : C(range f, M)).comp
      (φ : C(F, range f))) y a' = FundamentalGroup.map ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(range f, M)).comp (φ : C(F, range f))) y b' := by
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
    exact hab
  rw [key _ (ContinuousMap.ext fun _ => rfl) hab']

/-- The image of an incompressible surface in a Hausdorff, second countable 3-manifold is a
closed surface in it whose boundary lies in the boundary of the 3-manifold. -/
theorem IsIncompressibleSurface.isSurfaceIn_range [T2Space M]
    [SecondCountableTopology M] {f : C(F, M)} (h : IsIncompressibleSurface f) :
    Manifold3.IsSurfaceIn (range f) := by
  have hemb := h.isClosedEmbedding.isEmbedding
  have : T2Space F := hemb.t2Space
  have : SecondCountableTopology F := hemb.secondCountableTopology
  refine ⟨.of_chartedSpace, (TopManifold.IsTopologicalManifold.of_chartedSpace (n := 2)
    (X := F)).of_homeomorph hemb.toHomeomorph, ?_, h.isClosedEmbedding.isClosed_range⟩
  rintro ⟨_, y, rfl⟩ hy
  have hy' : y ∈ TopManifold.boundary 2 F :=
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding hemb.toHomeomorph.isOpenEmbedding y).1 hy
  rw [TopManifold.boundary_eq_modelBoundary, ← h.preimage_boundary] at hy'
  rw [TopManifold.boundary_eq_modelBoundary]
  exact hy'

/-- **Link with `Manifold3.IsIncompressible`**, the notion that asks the boundary circle of
every compressing disc to bound a disc in the surface. The image of an incompressible surface in
a Hausdorff, second countable 3-manifold is incompressible in that sense, provided that it is
none of the surfaces which that notion sets aside (a sphere, a projective plane, a disc) and
that contractible simple closed curves on it bound discs in it. -/
theorem IsIncompressibleSurface.isIncompressible_range [T2Space M] [SecondCountableTopology M]
    {f : C(F, M)} (h : IsIncompressibleSurface f)
    (hsphere : ¬ Nonempty (range f ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hproj : ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → range f,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w)
    (hdisc : ¬ Nonempty (range f ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hS : ∀ C : Set (range f), Surface.IsContractibleCurve C → Surface.BoundsDisk C) :
    Manifold3.IsIncompressible (range f) :=
  have := h.connectedSpace
  (Manifold3.isIncompressible_iff_of_isConnected (isConnected_range f.continuous)).2
    ⟨h.isSurfaceIn_range, hsphere, hproj, fun hd => hdisc hd.1,
    h.isPi1Injective_range.isLoopContractible.isLoopIncompressible hS⟩

/-- An incompressible annulus in a Hausdorff, second countable 3-manifold has an incompressible
image in the sense of `Manifold3.IsIncompressible`. -/
theorem IsIncompressibleSurface.isIncompressible_range_of_annulus [T2Space M]
    [SecondCountableTopology M] {f : C(F, M)} (h : IsIncompressibleSurface f)
    (e : F ≃ₜ unitInterval × Circle) : Manifold3.IsIncompressible (range f) :=
  h.isPi1Injective_range.isLoopContractible.isIncompressible_of_annulus h.isSurfaceIn_range
    (h.isClosedEmbedding.isEmbedding.toHomeomorph.symm.trans e)

/-- An incompressible torus in a Hausdorff, second countable 3-manifold has an incompressible
image in the sense of `Manifold3.IsIncompressible`. -/
theorem IsIncompressibleSurface.isIncompressible_range_of_torus [T2Space M]
    [SecondCountableTopology M] {f : C(F, M)} (h : IsIncompressibleSurface f)
    (e : F ≃ₜ Circle × Circle) : Manifold3.IsIncompressible (range f) :=
  h.isPi1Injective_range.isLoopContractible.isIncompressible_of_torus .of_chartedSpace
    ⟨h.isClosedEmbedding.isEmbedding.toHomeomorph.symm.trans e⟩

/-- In a simply connected 3-manifold, an incompressible surface has trivial fundamental group
at every base point. -/
theorem IsIncompressibleSurface.subsingleton_fundamentalGroup [SimplyConnectedSpace M]
    {f : C(F, M)} (h : IsIncompressibleSurface f) (x : F) :
    Subsingleton (FundamentalGroup F x) :=
  (h.injective_map x).subsingleton

/-! ### The vertical annulus of the thickened torus -/

/-- **The vertical annulus is incompressible**: for all atlases on the annulus `S¹ × [0, 1]`
and on the thickened torus `(S¹ × S¹) × [0, 1]`, the vertical annulus
`(u, r) ↦ ((u, 1), r)` over the circle `S¹ × {1}` of the torus is an incompressible surface. -/
theorem isIncompressibleSurface_verticalAnnulus
    [ChartedSpace (EuclideanHalfSpace 2) (Circle × unitInterval)]
    [ChartedSpace (EuclideanHalfSpace 3) ((Circle × Circle) × unitInterval)] :
    IsIncompressibleSurface
      (⟨fun p => ((p.1, 1), p.2), by fun_prop⟩ :
        C(Circle × unitInterval, (Circle × Circle) × unitInterval)) := by
  refine (isIncompressibleSurface_iff _ (1, 0)).2
    ⟨Continuous.isClosedEmbedding (by fun_prop) fun p q hpq => ?_,
      Manifold3.AnnulusModels.injective_map_verticalAnnulus _ (fun _ => rfl) _,
      ⟨fun q => ((q.1.1, Circle.exp q.2), q.1.2), by fun_prop⟩,
      Manifold3.AnnulusModels.isEmbedding_torusCollar, fun y => ?_, fun y hy t => ?_⟩
  · have h1 : p.1 = q.1 := congrArg (fun m : (Circle × Circle) × unitInterval => m.1.1) hpq
    have h2 : p.2 = q.2 := congrArg (fun m : (Circle × Circle) × unitInterval => m.2) hpq
    exact Prod.ext h1 h2
  · simp
  · rw [Manifold3.AnnulusModels.boundary_annulus] at hy
    rw [Manifold3.AnnulusModels.boundary_thickenedTorus]
    exact hy

/-- The annulus and the thickened torus carry atlases, so that the vertical annulus is an
example of an incompressible surface. -/
theorem exists_isIncompressibleSurface_verticalAnnulus :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) (Circle × unitInterval))
      (_ : ChartedSpace (EuclideanHalfSpace 3) ((Circle × Circle) × unitInterval)),
      IsIncompressibleSurface
        (⟨fun p => ((p.1, 1), p.2), by fun_prop⟩ :
          C(Circle × unitInterval, (Circle × Circle) × unitInterval)) := by
  obtain ⟨i⟩ := Manifold3.AnnulusModels.nonempty_chartedSpace_annulus
  obtain ⟨j⟩ := Manifold3.AnnulusModels.nonempty_chartedSpace_thickenedTorus
  exact ⟨i, j, isIncompressibleSurface_verticalAnnulus⟩

/-- **A level torus is incompressible**: for all atlases on the torus and on the thickened
torus, the level torus `x ↦ (x, 1/2)` is an incompressible surface. -/
theorem isIncompressibleSurface_levelTorus
    [ChartedSpace (EuclideanHalfSpace 2) (Circle × Circle)]
    [ChartedSpace (EuclideanHalfSpace 3) ((Circle × Circle) × unitInterval)] :
    IsIncompressibleSurface
      (⟨fun x => (x, ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩ :
        C(Circle × Circle, (Circle × Circle) × unitInterval)) := by
  refine (isIncompressibleSurface_iff _ (1, 1)).2
    ⟨Continuous.isClosedEmbedding (by fun_prop) fun p q hpq => congrArg Prod.fst hpq,
      Manifold3.AnnulusModels.injective_map_levelTorus _ (fun _ => rfl) _,
      ⟨fun q => (q.1, ⟨1 / 2 + (q.2 : ℝ) / 4, by
        constructor <;> linarith [q.2.2.1, q.2.2.2]⟩), by fun_prop⟩,
      Manifold3.AnnulusModels.isEmbedding_levelTorusCollar, fun y => ?_, fun y hy t => ?_⟩
  · simp
  · rw [Manifold3.AnnulusModels.boundary_torus] at hy
    exact hy.elim

/-! ### Surfaces that are not incompressible -/

/-- **The open vertical annulus is not an incompressible surface**: the map
`(u, r) ↦ ((u, 1), r)` on `S¹ × (0, 1)` is an embedding with a bicollar and is injective on
fundamental groups, but it is not proper, its image not being closed in the thickened torus. -/
theorem not_isIncompressibleSurface_openAnnulus
    [ChartedSpace (EuclideanHalfSpace 2) (Circle × Ioo (0 : ℝ) 1)]
    [ChartedSpace (EuclideanHalfSpace 3) ((Circle × Circle) × unitInterval)] :
    ¬ IsIncompressibleSurface
      (⟨fun p => ((p.1, 1), ⟨p.2, Ioo_subset_Icc_self p.2.2⟩), by fun_prop⟩ :
        C(Circle × Ioo (0 : ℝ) 1, (Circle × Circle) × unitInterval)) :=
  fun h => Manifold3.AnnulusModels.not_isClosed_range_openAnnulus _ (fun _ => rfl)
    h.isClosedEmbedding.isClosed_range

/-- **A compressible annulus is not an incompressible surface**: the annulus
`(u, r) ↦ (u, r)` over the unit circle of the slab `ℂ × [0, 1]` is a proper two-sided
embedding, but the slab is simply connected and the annulus is not. -/
theorem not_isIncompressibleSurface_slabAnnulus
    [ChartedSpace (EuclideanHalfSpace 2) (Circle × unitInterval)]
    [ChartedSpace (EuclideanHalfSpace 3) (ℂ × unitInterval)] :
    ¬ IsIncompressibleSurface
      (⟨fun p => ((p.1 : ℂ), p.2), by fun_prop⟩ : C(Circle × unitInterval, ℂ × unitInterval)) :=
  fun h =>
    have := Manifold3.AnnulusModels.simplyConnectedSpace_slab
    Manifold3.AnnulusModels.not_subsingleton_fundamentalGroup_annulus (1, 0)
      (h.subsingleton_fundamentalGroup (1, 0))

/-- The empty surface is not an incompressible surface: a connected surface has a point. -/
theorem not_isIncompressibleSurface_of_isEmpty [IsEmpty F] (f : C(F, M)) :
    ¬ IsIncompressibleSurface f :=
  fun h => h.connectedSpace.toNonempty.elim isEmptyElim

end IncompressibleSurface
