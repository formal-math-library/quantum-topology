/-
Triangulations of two manifolds around corresponding shadows.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Interior
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Uniqueness

/-!
# The setting of the reconstruction

Let a piecewise affine bijection carry a flat simple subpolyhedron of one 4-manifold onto one of
another, both in spaces of finite dimension.  There are subdivisions of the manifolds in which the
polyhedra are full subcomplexes off the boundary and the bijection is a vertex isomorphism affine
on the simplices, and centres of the simplices that it respects.

## Main results

* `HandleCalculus.exists_centres_compatible`: centres carried along an isomorphism.
* `HandleCalculus.exists_setting`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]

omit [FiniteDimensional ℝ E] [DecidableEq E] [FiniteDimensional ℝ F] in
/-- Centres of a complex are carried along an isomorphism of full subcomplexes affine on their
faces. -/
theorem exists_centres_compatible {T : SimplicialComplex ℝ E} {T' : SimplicialComplex ℝ F}
    {X : Set E} {X' : Set F} {f : E → F} (hiso : IsVertexIso f (restrict T X) (restrict T' X'))
    (haff : ∀ s ∈ (restrict T X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hinj : InjOn f (restrict T X).space) {c : Finset E → E} (hc : IsCentreMap T c) :
    ∃ c' : Finset F → F, IsCentreMap T' c' ∧
      ∀ s ∈ (restrict T X).faces, c' (s.image f) = f (c s) := by
  classical
  obtain ⟨d, hd⟩ := exists_isCentreMap T'
  let c' : Finset F → F := fun t ↦
    if h : t ∈ Finset.image f '' (restrict T X).faces then f (c h.choose) else d t
  have hcc : ∀ s ∈ (restrict T X).faces, c' (s.image f) = f (c s) := fun s hs ↦ by
    have h : s.image f ∈ Finset.image f '' (restrict T X).faces := ⟨s, hs, rfl⟩
    simp only [c', dif_pos h]
    rw [hiso.image_injOn h.choose_spec.1 hs h.choose_spec.2]
  refine ⟨c', fun t ht ↦ ?_, hcc⟩
  by_cases h : t ∈ Finset.image f '' (restrict T X).faces
  · obtain ⟨s, hs, rfl⟩ := h
    rw [hcc s hs]
    obtain ⟨g, hg⟩ := haff s hs
    have hgs : EqOn f g s := hg.mono (subset_convexHull ℝ _)
    rw [Finset.image_congr hgs, hg (openFace_subset_convexHull s (hc s hs.1))]
    exact apply_mem_openFace_image g
      ((hinj.mono ((subset_convexHull ℝ _).trans
        ((restrict T X).convexHull_subset_space hs))).congr hgs) (hc s hs.1)
  · simp only [c', dif_neg h]
    exact hd t ht

/-- **The setting.**  Subdivisions in which corresponding shadows are isomorphic full subcomplexes
off the boundary, with corresponding centres. -/
theorem exists_setting {W : SimplicialComplex ℝ E} (hW : W.IsCombinatorialManifoldWithBoundary 4)
    {X : Set E} (hX : IsFlatSimpleSubpolyhedron X W.space) {W' : SimplicialComplex ℝ F}
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4) {X' : Set F}
    (hX' : IsFlatSimpleSubpolyhedron X' W'.space) {f : E → F}
    (hf : IsPiecewiseAffineBijOn f X X') :
    ∃ (K : SimplicialComplex ℝ E) (K' : SimplicialComplex ℝ F) (c : Finset E → E)
      (c' : Finset F → F) (hc : IsCentreMap K c) (hc' : IsCentreMap K' c'),
      K.IsCombinatorialManifoldWithBoundary 4 ∧ K'.IsCombinatorialManifoldWithBoundary 4 ∧
      IsSubdivision K W ∧ IsSubdivision K' W' ∧
      fullSet K X = X ∧ fullSet K' X' = X' ∧
      Disjoint X (K.boundary 4).space ∧ Disjoint X' (K'.boundary 4).space ∧
      IsVertexIso f (restrict K X) (restrict K' X') ∧
      (∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E))) ∧
      (∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s)) ∧
      IsVertexIso f (restrict (derived K c hc) X) (restrict (derived K' c' hc') X') := by
  classical
  obtain ⟨L, hL, hLX⟩ := hX.1.2.1
  obtain ⟨L', hL', hLX'⟩ := hX'.1.2.1
  obtain ⟨K₀, hK₀, hsub₀, hfull₀, -⟩ := exists_subdivision_restrict hW.1 hL (hLX ▸ (isCompact_and_subset hX).2)
  obtain ⟨K₀', hK₀', hsub₀', hfull₀', -⟩ := exists_subdivision_restrict hW'.1 hL'
    (hLX' ▸ (isCompact_and_subset hX').2)
  rw [hLX] at hfull₀
  rw [hLX'] at hfull₀'
  obtain ⟨L₁, M₁, hL₁, hM₁, hsubL, hsubM, hfaces, haff⟩ := exists_common_subdivisions
    (hK₀.subset fun s hs ↦ hs.1 : (restrict K₀ X).faces.Finite)
    (hK₀'.subset fun s hs ↦ hs.1 : (restrict K₀' X').faces.Finite)
    (show IsPiecewiseAffineBijOn f (restrict K₀ X).space (restrict K₀' X').space by
      rwa [space_restrict, space_restrict, hfull₀, hfull₀'])
  obtain ⟨K, hK, hsub, hres, hfull⟩ := GluingSpines.exists_extension hK₀ hfull₀ hL₁ hsubL
  obtain ⟨K', hK', hsub', hres', hfull'⟩ := GluingSpines.exists_extension hK₀' hfull₀' hM₁ hsubM
  have hins : ∀ {s}, s ∈ (restrict K X).faces → convexHull ℝ (s : Set E) ⊆ X := fun hs ↦
    ((restrict K X).convexHull_subset_space hs).trans (space_restrict.trans hfull).subset
  have hiso : IsVertexIso f (restrict K X) (restrict K' X') := by
    refine ⟨fun x hx y hy h ↦ hf.bijOn.injOn (hins hx (subset_convexHull ℝ _ (by simp)))
      (hins hy (subset_convexHull ℝ _ (by simp))) h, ?_⟩
    rw [hres', hfaces, hres]
  obtain ⟨c, hc⟩ := exists_isCentreMap K
  obtain ⟨c', hc', hcc⟩ := exists_centres_compatible hiso (fun s hs ↦ haff s (hres ▸ hs))
    (hf.bijOn.injOn.mono (space_restrict.trans hfull).subset) hc
  have hKW : IsSubdivision K W := ⟨hsub.space_eq.trans hsub₀.space_eq, fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hsub.exists_face s hs
    obtain ⟨r, hr, htr⟩ := hsub₀.exists_face t ht
    exact ⟨r, hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩⟩
  have hKW' : IsSubdivision K' W' := ⟨hsub'.space_eq.trans hsub₀'.space_eq, fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hsub'.exists_face s hs
    obtain ⟨r, hr, htr⟩ := hsub₀'.exists_face t ht
    exact ⟨r, hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩⟩
  have hKm : K.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hK (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hKW.space_eq ▸ bijOn_id _⟩
  have hKm' : K'.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW' hK' (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ F) _,
        hKW'.space_eq ▸ bijOn_id _⟩
  refine ⟨K, K', c, c', hc, hc', hKm, hKm', hKW, hKW', hfull, hfull', ?_, ?_, hiso,
    fun s hs ↦ haff s (hres ▸ hs), hcc, ?_⟩
  · exact space_boundary_of_subdivision hW hKm hKW ▸ disjoint_boundary_of_flat hW hX
  · exact space_boundary_of_subdivision hW' hKm' hKW' ▸ disjoint_boundary_of_flat hW' hX'
  · rw [SimplicialComplex.ext (faces_restrict_derived hc hfull),
      SimplicialComplex.ext (faces_restrict_derived hc' hfull')]
    exact hiso.derived _ _ hcc

end HandleCalculus
