/-
Tests for surfaces that are incompressible in the sense of fundamental groups.
-/
import Canon.Lemmas.Checks.Surface.ClosedSurfaces
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Manifold3.Incompressible.Sanity
import Canon.Manifold3.TopologicalHaken.Sanity
import Canon.Published2.ThreeManifold.Incompressible
import Canon.Surface.ProjectivePlane.Sanity

/-!
# Tests for `Published2.ThreeManifold.IsPi1Incompressible`

* Links: a properly embedded surface that is incompressible by discs is incompressible in the
  present sense exactly when it is injective on fundamental groups; the surfaces that make a
  3-manifold Haken are the connected two-sided ones.
* Examples: the torus slice of the 3-torus, the meridian disc of the solid torus, the one-sided
  Möbius band in the open solid torus, and two tori.
* Non-examples: a sphere, a projective plane and a boundary-parallel disc, all injective on
  fundamental groups; a torus with a meridian disc; a torus in the boundary; a torus of a space
  that is not a 3-manifold; the empty surface.
* Invariance under homeomorphisms.
-/

namespace Published2.ThreeManifold.IncompressibleSanity

open Set Metric Topology Manifold3

variable {M : Type*} [TopologicalSpace M]

/-! ### Links -/

/-- For a connected surface the exclusions concern the surface itself. -/
theorem isPi1Incompressible_iff_of_isConnected {S : Set M} (hc : IsConnected S) :
    IsPi1Incompressible S ↔
      (TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsProperSubmanifold 3 2 S) ∧
        ¬ Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ Surface.IsProjectivePlane S ∧
        ¬ (Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧ IsBoundaryParallel S) ∧ IsPi1Injective S := by
  have hcomp : ∀ x ∈ S, connectedComponentIn S x = S := fun x hx =>
    hc.isPreconnected.connectedComponentIn hx
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hc.nonempty
    have h1 := h.not_sphere x hx
    have h2 := h.not_projectivePlane x hx
    have h3 := h.not_disc x hx
    rw [hcomp x hx] at h1 h2 h3
    exact ⟨⟨h.1, h.2⟩, h1, h2, fun h4 => h3 h4.1 h4.2, h.isPi1Injective⟩
  · rintro ⟨⟨hM, hS⟩, h1, h2, h3, h4⟩
    refine ⟨hM, hS, hc.nonempty, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, h4⟩
    · rwa [hcomp x hx]
    · rwa [hcomp x hx]
    · rw [hcomp x hx]
      exact fun h5 h6 => h3 ⟨h5, h6⟩

/-- A properly embedded surface that is incompressible by discs is incompressible in the sense of
fundamental groups exactly when its inclusion is injective on them. -/
theorem isPi1Incompressible_iff_of_isIncompressible {S : Set M} (h : IsIncompressible S)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) : IsPi1Incompressible S ↔ IsPi1Injective S := by
  obtain ⟨hM, hne, h1, h2, h3, -⟩ := isIncompressible_iff.1 h
  refine ⟨fun h => h.isPi1Injective, fun h' => ⟨hM.1, hS, hne, h1, h2, fun x hx hd hp => ?_, h'⟩⟩
  exact h3 x hx ⟨hd, hp.isIsotopicIntoBoundary
    (IsSurfaceIn.of_isProperSubmanifold hM.1 (hS.connectedComponentIn x)).2.2.1⟩

/-- The surfaces that make a 3-manifold Haken, in the form by fundamental groups, are the
connected two-sided incompressible ones, projective planes aside. -/
theorem isWitness_iff (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hS : ¬ Surface.IsProjectivePlane S) :
    IsPi1Haken.IsWitness S ↔ IsConnected S ∧ IsTwoSided S ∧ IsPi1Incompressible S := by
  constructor
  · rintro ⟨hc, hp, h2, hs, hi, hd⟩
    exact ⟨hc, h2, (isPi1Incompressible_iff_of_isConnected hc).2 ⟨⟨hM, hp⟩, hs, hS, hd, hi⟩⟩
  · rintro ⟨hc, h2, h⟩
    obtain ⟨⟨-, hp⟩, hs, -, hd, hi⟩ := (isPi1Incompressible_iff_of_isConnected hc).1 h
    exact ⟨hc, hp, h2, hs, hi, hd⟩

/-! ### Examples -/

/-- The torus slice of the 3-torus. -/
theorem isPi1Incompressible_torusSlice :
    IsPi1Incompressible {p : (Circle × Circle) × Circle | p.2 = 1} :=
  have h := TopologicalHakenSanity.isWitness_torusSlice
  (isPi1Incompressible_iff_of_isIncompressible h.1.2.2 h.1.1).2 h.2.2.2.2.2.1

/-- The meridian disc of the solid torus: a disc that is not parallel into the boundary. -/
theorem isPi1Incompressible_spanningDisc :
    Nonempty (SolidTorus.spanningDisc ≃ₜ closedBall (0 : ℂ) 1) ∧
      IsPi1Incompressible SolidTorus.spanningDisc :=
  ⟨⟨SolidTorus.spanningDiscHomeomorph⟩,
    (isPi1Incompressible_iff_of_isIncompressible
      Manifold3.IncompressibleSanity.solidTorus_spanningDisc_isIncompressible
      (isProperSubmanifold_meridianDisc 1)).2 SolidTorus.isPi1Injective_spanningDisc⟩

/-- The Möbius band of the open solid torus, a one-sided surface. -/
theorem isPi1Incompressible_moebiusBand :
    ¬ IsTwoSided moebiusBand ∧ IsPi1Incompressible moebiusBand := by
  obtain ⟨⟨hc, hp, hs, hd, hi⟩, -⟩ := TopologicalHakenSanity.not_isWitness_moebiusBand
  refine ⟨not_isTwoSided_moebiusBand, (isPi1Incompressible_iff_of_isConnected hc).2
    ⟨⟨TopManifold.isTopologicalManifold_complex_prod_circle, hp⟩, hs, fun h => ?_,
      fun h => hd h.1, hi⟩⟩
  have : CompactSpace moebiusBand := (Checks.ClosedSurfaces.exists_chartedSpace h).1
  obtain ⟨R, hR⟩ := ((isCompact_iff_compactSpace.2 this).image
    continuous_fst).isBounded.subset_closedBall 0
  have hm : ((|R| + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R :=
    hR ⟨_, mem_moebiusBand_iff.2 ⟨|R| + 1, 1, Complex.ext (by simp) (by simp), rfl⟩, rfl⟩
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hm
  linarith [le_abs_self R]

/-- Two tori, one in each of two copies of the 3-torus: the surface need not be connected. -/
theorem isPi1Incompressible_twoTori :
    let S : Set (((Circle × Circle) ⊕ (Circle × Circle)) × Circle) := univ ×ˢ {1}
    ¬ IsConnected S ∧ IsPi1Incompressible S :=
  have h := TopologicalHakenSanity.isWitness_twoTori
  ⟨Slice.not_isConnected_sum_prod_singleton (Circle × Circle) (Circle × Circle) 1,
    (isPi1Incompressible_iff_of_isIncompressible h.1.2.2 h.1.1).2 h.2.1⟩

/-! ### Non-examples -/

/-- The sphere `{1} × S²` of `S¹ × S²` is injective on fundamental groups, but a sphere. -/
theorem not_isPi1Incompressible_sphere :
    (TopManifold.IsProperSubmanifold 3 2 CircleSphere.slice ∧ IsPi1Injective CircleSphere.slice) ∧
      ¬ IsPi1Incompressible CircleSphere.slice := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨e⟩ := CircleSphere.nonempty_homeomorph_slice
  have : SimplyConnectedSpace CircleSphere.slice := e.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨⟨CircleSphere.isProperSubmanifold_slice, isPi1Injective_of_simplyConnectedSpace⟩,
    fun h => ((isPi1Incompressible_iff_of_isConnected CircleSphere.isConnected_slice).1 h).2.1 ⟨e⟩⟩

/-- For a projective plane `P`, the slice `P × {1}` of `P × S¹` is injective on fundamental groups,
but a projective plane. -/
theorem not_isPi1Incompressible_projectivePlane (P : Type) [TopologicalSpace P]
    (hP : Surface.IsProjectivePlane P) :
    (TopManifold.IsProperSubmanifold 3 2 ((univ : Set P) ×ˢ ({1} : Set Circle)) ∧
      IsPi1Injective ((univ : Set P) ×ˢ ({1} : Set Circle))) ∧
      ¬ IsPi1Incompressible ((univ : Set P) ×ˢ ({1} : Set Circle)) := by
  obtain ⟨-, hc, -, ⟨hch⟩⟩ := Checks.ClosedSurfaces.exists_chartedSpace hP
  let e : P ≃ₜ (univ : Set P) ×ˢ ({1} : Set Circle) :=
    { toFun := fun x => ⟨(x, 1), mem_univ _, rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl (Eq.symm p.2.2))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨⟨isProperSubmanifold_slice (fun x => ⟨hch.chartAt x, hch.mem_chart_source x⟩) 1,
    isPi1Injective_univ_prod_singleton _ 1⟩,
    fun h => ((isPi1Incompressible_iff_of_isConnected
      (isConnected_univ.prod isConnected_singleton)).1 h).2.2.1
      (Surface.ProjectivePlaneSanity.isProjectivePlane_of_homeomorph e hP)⟩

/-- The middle disc of the cylinder is injective on fundamental groups, but parallel into the
boundary. -/
theorem not_isPi1Incompressible_midDisc :
    (TopManifold.IsProperSubmanifold 3 2 BoundaryParallelDisc.disc ∧
      IsPi1Injective BoundaryParallelDisc.disc) ∧
      ¬ IsPi1Incompressible BoundaryParallelDisc.disc := by
  obtain ⟨⟨hc, hp, -, -, hi⟩, -⟩ := TopologicalHakenSanity.not_isWitness_midDisc
  exact ⟨⟨hp, hi⟩, fun h => ((isPi1Incompressible_iff_of_isConnected hc).1 h).2.2.2.1
    ⟨BoundaryParallelDisc.nonempty_homeomorph_closedBall,
      BoundaryParallelDisc.isBoundaryParallel⟩⟩

/-- The standard torus of the open solid torus is neither a sphere nor a disc, but it has a
compressing disc. -/
theorem not_isPi1Incompressible_standardTorus :
    TopManifold.IsProperSubmanifold 3 2 {p : ℂ × Circle | ‖p.1‖ = 1} ∧
      ¬ IsPi1Incompressible {p : ℂ × Circle | ‖p.1‖ = 1} :=
  ⟨StandardTorus.isProperSubmanifold,
    fun h => StandardTorus.not_isLoopContractible h.isPi1Injective.isLoopContractible⟩

/-- The bottom torus of `T² × [0, 1]` is injective on fundamental groups, but it lies in the
boundary. -/
theorem not_isPi1Incompressible_bottomTorus :
    let S : Set ((Circle × Circle) × unitInterval) := univ ×ˢ {0}
    IsPi1Injective S ∧ ¬ IsPi1Incompressible S := by
  intro S
  refine ⟨isPi1Injective_of_retraction (fun p => (p.1, 0)) (by fun_prop)
    (fun _ => ⟨mem_univ _, rfl⟩) (fun p hp => Prod.ext rfl (Eq.symm hp.2)), fun h => ?_⟩
  let e : Circle × Circle ≃ₜ S :=
    { toFun := fun x => ⟨(x, 0), mem_univ _, rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl (Eq.symm p.2.2))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hb := (h.isProperSubmanifold.mem_boundary_subtype_iff (e 1)).2 (by
    rw [TopManifold.boundary_torus_prod_unitInterval]
    exact Or.inl rfl)
  rw [← TopManifold.image_boundary e, TopManifold.boundary_torus, image_empty] at hb
  exact hb

/-- The torus slice of `T³ ⊔ {pt}` is a torus that is injective on fundamental groups, but the
ambient space is not a 3-manifold. -/
theorem not_isPi1Incompressible_of_isolated_point :
    ¬ IsPi1Incompressible ((Sum.inl : (Circle × Circle) × Circle → _ ⊕ Unit) '' univ ×ˢ {1}) :=
  fun h => TopManifold.not_isTopologicalManifold_of_discreteTopology
    (h.isTopologicalManifold.of_isOpenEmbedding
      (IsOpenEmbedding.inr : IsOpenEmbedding (Sum.inr : Unit → (Circle × Circle) × Circle ⊕ Unit)))

/-- The empty surface is not incompressible. -/
theorem not_isPi1Incompressible_empty : ¬ IsPi1Incompressible (∅ : Set M) :=
  fun h => h.nonempty.ne_empty rfl

/-! ### Invariance -/

/-- Homeomorphisms carry incompressible surfaces to incompressible surfaces. -/
theorem IsPi1Incompressible.image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {S : Set M}
    (h : IsPi1Incompressible S) : IsPi1Incompressible (e '' S) := by
  have key : ∀ x ∈ S, connectedComponentIn (e '' S) (e x) = e '' connectedComponentIn S x :=
    fun x hx => (e.image_connectedComponentIn hx).symm
  refine ⟨h.isTopologicalManifold.of_homeomorph e, h.isProperSubmanifold.image_homeomorph e,
    h.nonempty.image e, ?_, ?_, ?_, h.isPi1Injective.image e⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨f⟩
    rw [key x hx] at f
    exact h.not_sphere x hx ⟨(e.image _).trans f⟩
  · rintro _ ⟨x, hx, rfl⟩ hP
    rw [key x hx] at hP
    exact h.not_projectivePlane x hx
      (Surface.ProjectivePlaneSanity.isProjectivePlane_of_homeomorph (e.image _).symm hP)
  · rintro _ ⟨x, hx, rfl⟩ ⟨f⟩ hb
    rw [key x hx] at f hb
    refine h.not_disc x hx ⟨(e.image _).trans f⟩ ?_
    have := (Transport.isBoundaryParallelRel_image_iff e (B := TopManifold.boundary 3 M)
      (S := connectedComponentIn S x)).1 (by rwa [TopManifold.image_boundary e])
    exact this

end Published2.ThreeManifold.IncompressibleSanity
