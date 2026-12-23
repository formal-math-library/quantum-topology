/-
An oriented triangulation of a manifold around a shadow and a triangulation of it.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassNames
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Refinement
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.DiscEdges
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.DerivedSignature
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.FlagVolume
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Interior

/-!
# The triangulation used for the signature

An oriented 4-manifold has a subdivision with the same signature in which a flat polyhedron is a
full subcomplex off the boundary that subdivides a given triangulation of it, each triangle of it
has an edge with just one other triangle on it, and which refines a given triangulation of the
manifold.

## Main results

* `ShadowSignature.isOrientedRefinement_derived`: derived subdivisions are oriented refinements.
* `ShadowSignature.exists_shadowTriangulation`: the subdivision.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W K : SimplicialComplex ℝ E} {c : Finset E → E} {X : Set E}

/-- A subcomplex is full in a derived subdivision. -/
theorem fullSet_derived_of_subcomplex {A : SimplicialComplex ℝ E} (hc : IsCentreMap K c)
    (hAK : A.faces ⊆ K.faces) : fullSet (derived K c hc) A.space = A.space := by
  have hmem : ∀ r ∈ K.faces, ∀ z ∈ openFace r, z ∈ A.space → r ∈ A.faces := fun r hr z hz hzA => by
    obtain ⟨t, ht, hzt⟩ := exists_face_mem_openFace A hzA
    rwa [Finset.Subset.antisymm (face_subset_of_mem hr (hAK ht) hz
      (openFace_subset_convexHull t hzt)) (face_subset_of_mem (hAK ht) hr hzt
        (openFace_subset_convexHull r hz))]
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨a, ⟨ha, haA⟩, hza⟩ := mem_iUnion₂.1 hz
    obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 ha
    obtain ⟨t, ht, htop⟩ := hC.exists_top hne
    have htA := hmem t (hC.1 t ht) _ (hc t (hC.1 t ht))
      (haA (Finset.mem_coe.2 (Finset.mem_image_of_mem c ht)))
    refine A.convexHull_subset_space htA (convexHull_min ?_ (convex_convexHull ℝ _) hza)
    rw [Finset.coe_image]
    rintro _ ⟨r, hr, rfl⟩
    exact convexHull_mono (Finset.coe_subset.2 (htop r hr))
      (openFace_subset_convexHull r (hc r (hC.1 r hr)))
  · obtain ⟨a, ha, hza⟩ := exists_face_mem_openFace (derived K c hc)
      (by
        obtain ⟨t, ht, hzt⟩ := mem_space_iff.1 hz
        rw [(isSubdivision_derived hc).space_eq]
        exact mem_space_iff.2 ⟨t, hAK ht, hzt⟩)
    obtain ⟨t, ht, hat⟩ := (isSubdivision_derived hc).exists_openFace_subset ha
    exact mem_biUnion (x := a) ⟨ha, ((subset_convexHull ℝ _).trans
      (convexHull_subset_of_openFace_subset hat)).trans
        (A.convexHull_subset_space (hmem t ht z (hat hza) hz))⟩ (openFace_subset_convexHull a hza)

variable [FiniteDimensional ℝ E]

/-- A subdivision of a manifold is a manifold with the same boundary. -/
theorem isCombinatorialManifoldWithBoundary_of_isSubdivision
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hK : K.faces.Finite)
    (hsub : IsSubdivision K W) :
    K.IsCombinatorialManifoldWithBoundary 4 ∧ (K.boundary 4).space = (W.boundary 4).space := by
  have hKm := isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hK (f := id)
    ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
      hsub.space_eq ▸ bijOn_id _⟩
  exact ⟨hKm, space_boundary_of_subdivision hW hKm hsub⟩

/-- **Derived subdivisions of oriented refinements are oriented refinements.** -/
theorem isOrientedRefinement_derived {oW : W.Orientation 4} {oK : K.Orientation 4}
    (h : IsOrientedRefinement oW oK) (hKm : K.IsCombinatorialManifoldWithBoundary 4)
    (hc : IsCentreMap K c) :
    IsOrientedRefinement oW (derivedOrientation hc h.card_le oK) := by
  obtain ⟨hDm, hb⟩ := isCombinatorialManifoldWithBoundary_of_isSubdivision hKm
    (finite_derived h.finite) (isSubdivision_derived hc)
  refine ⟨finite_derived h.finite, (isSubdivision_derived hc).space_eq.trans h.space_eq,
    fun s hs => card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hDm hs,
    hb.trans h.boundary_space_eq,
    (signature_derivedOrientation hc h.card_le oK h.finite hb).trans h.signature_eq,
    fun v hv => ?_⟩
  obtain ⟨x, π, hx, rfl⟩ := exists_flag_perm hc h.card_le hv
  obtain ⟨a, ha, hpos⟩ := h.volume_pos x hx
  obtain ⟨d, hd, hda⟩ := exists_hasSignedVolume_flag hc hx ha
  refine ⟨_, hasSignedVolume_comp_perm hda π, ?_⟩
  rw [(derivedOrientation hc h.card_le oK).toFun_comp_perm, derivedOrientation_flag hc h.card_le oK hx]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e] <;> nlinarith

/-- **The triangulation around a shadow.** -/
theorem exists_shadowTriangulation (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (oW : W.Orientation 4) (hX : IsFlatSimpleSubpolyhedron X W.space)
    {S T : SimplicialComplex ℝ E} (hS : S.faces.Finite) (hSW : S.space = W.space)
    (hT : T.faces.Finite) (hTX : T.space = X) :
    ∃ (K : SimplicialComplex ℝ E) (oK : K.Orientation 4), IsOrientedRefinement oW oK ∧
      K.IsCombinatorialManifoldWithBoundary 4 ∧ fullSet K X = X ∧
      Disjoint X (K.boundary 4).space ∧ IsSubdivision (restrict K X) T ∧
      (∀ σ ∈ (restrict K X).faces, σ.card = 3 → ∃ e σ', e ∈ (restrict K X).faces ∧ e.card = 2 ∧
        σ' ∈ (restrict K X).faces ∧ σ'.card = 3 ∧ σ' ≠ σ ∧ e ⊆ σ ∧ e ⊆ σ' ∧
        ∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ') ∧
      ∀ σ ∈ K.faces, ∃ s ∈ S.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) := by
  obtain ⟨K₀, o₀, A, h₀, href, hA⟩ := exists_orientedRefinement hW.1
    (fun _ hs => card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hW hs) oW
    (![S, T] : Fin 2 → SimplicialComplex ℝ E) (fun i => by fin_cases i <;> assumption)
  have hXW : X ⊆ W.space := (isCompact_and_subset hX).2
  have hsub₀ : IsSubdivision K₀ W := ⟨h₀.space_eq, fun s hs =>
    (href s hs).imp fun _ ht => ⟨ht.1, (subset_convexHull ℝ _).trans ht.2⟩⟩
  obtain ⟨hK₀m, -⟩ := isCombinatorialManifoldWithBoundary_of_isSubdivision hW h₀.finite hsub₀
  obtain ⟨hAK, hAsp, hAT, -⟩ := hA 1
  have hAX : (A 1).space = X := hAsp.trans (by simp [hTX, inter_eq_right.2 hXW])
  obtain ⟨c, hc⟩ := exists_isCentreMap K₀
  have hK := isOrientedRefinement_derived h₀ hK₀m hc
  obtain ⟨hKm, -⟩ := isCombinatorialManifoldWithBoundary_of_isSubdivision hK₀m hK.finite
    (isSubdivision_derived hc)
  have hfull : fullSet (derived K₀ c hc) X = X := by
    rw [← hAX]; exact fullSet_derived_of_subcomplex hc hAK
  -- once more, so that the triangles get disc edges
  obtain ⟨c₁, hc₁⟩ := exists_isCentreMap (derived K₀ c hc)
  have hK₁ := isOrientedRefinement_derived hK hKm hc₁
  obtain ⟨hK₁m, -⟩ := isCombinatorialManifoldWithBoundary_of_isSubdivision hKm hK₁.finite
    (isSubdivision_derived hc₁)
  have hfull₁ := fullSet_derived hc₁ hfull
  have hXK : IsFlatSimpleSubpolyhedron X (derived K₀ c hc).space := hK.space_eq.symm ▸ hX
  have hcoarse : ∀ s ∈ (derived (derived K₀ c hc) c₁ hc₁).faces, ∃ t ∈ (derived K₀ c hc).faces,
      openFace s ⊆ openFace t := fun s hs => (isSubdivision_derived hc₁).exists_openFace_subset hs
  refine ⟨_, _, hK₁, hK₁m, hfull₁, ?_, ⟨by rw [space_restrict, hfull₁, hTX], fun s hs => ?_⟩,
    fun σ hσ hσc => exists_discEdge_derived hc₁ hfull
      (fun r hr => card_le_three_of_subset hfull hXK.1 hr.1 hr.2) hσ hσc, fun σ hσ => ?_⟩
  · rw [hK₁.boundary_space_eq]
    exact disjoint_boundary_of_flat hW hX
  · obtain ⟨s₁, hs₁, hss⟩ := hcoarse s hs.1
    obtain ⟨t, ht, hst₁⟩ := (isSubdivision_derived hc).exists_openFace_subset hs₁
    have hst : openFace s ⊆ openFace t := hss.trans hst₁
    obtain ⟨z, hz⟩ := openFace_nonempty
      ((derived (derived K₀ c hc) c₁ hc₁).nonempty_of_mem_faces hs.1)
    obtain ⟨r, hr, hzr⟩ := exists_face_mem_openFace (A 1) (hAX.symm ▸
      (hfull₁ ▸ mem_biUnion (x := s) hs (openFace_subset_convexHull s hz) : z ∈ X))
    obtain ⟨u, hu, hru⟩ := hAT r hr
    refine ⟨u, hu, fun y hy => hru ?_⟩
    exact convexHull_mono (Finset.coe_subset.2 (face_subset_of_mem ht (hAK hr) (hst hz)
      (openFace_subset_convexHull r hzr)))
      (convexHull_subset_of_openFace_subset hst (subset_convexHull ℝ _ hy))
  · obtain ⟨s₁, hs₁, hss⟩ := hcoarse σ hσ
    obtain ⟨t, ht, hst₁⟩ := (isSubdivision_derived hc).exists_openFace_subset hs₁
    have hst : openFace σ ⊆ openFace t := hss.trans hst₁
    obtain ⟨hAK', -, hAS, hAin⟩ := hA 0
    obtain ⟨u, hu, htu⟩ := hAS t (hAin t ht (by
      show _ ⊆ S.space
      rw [hSW, ← h₀.space_eq]
      exact K₀.convexHull_subset_space ht))
    exact ⟨u, hu, (convexHull_subset_of_openFace_subset hst).trans htu⟩

end ShadowSignature
