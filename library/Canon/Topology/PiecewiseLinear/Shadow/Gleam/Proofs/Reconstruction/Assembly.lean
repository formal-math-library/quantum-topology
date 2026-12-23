/-
The reconstruction of a 4-manifold from a bijection of derived neighbourhoods of shadows.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineSubdivision
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Neighbourhood
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.InducedOrientation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Setting

/-!
# From derived neighbourhoods to manifolds

The triangulations of the setting have second centres that correspond along the polyhedra, so
their derived complexes have corresponding derived neighbourhoods of the shadows.  An orientation
keeping bijection of these neighbourhoods that extends the given one of the shadows gives such a
bijection of the manifolds.

## Main results

* `HandleCalculus.exists_derived_setting`: the setting with second centres.
* `HandleCalculus.exists_bijOn_of_nhd`: from the neighbourhoods to the manifolds.
* `HandleCalculus.HasSign.of_induced`: signs read in the orientations of subdivisions.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]

/-- The setting, with centres of the derived complexes that correspond along the shadows. -/
theorem exists_derived_setting {W : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) {W' : SimplicialComplex ℝ F}
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4) {X' : Set F}
    (hX' : IsFlatSimpleSubpolyhedron X' W'.space) {f : E → F}
    (hf : IsPiecewiseAffineBijOn f X X') :
    ∃ (K : SimplicialComplex ℝ E) (K' : SimplicialComplex ℝ F) (c : Finset E → E)
      (c' : Finset F → F) (hc : IsCentreMap K c) (hc' : IsCentreMap K' c')
      (c₁ : Finset E → E) (c₁' : Finset F → F),
      IsCentreMap (derived K c hc) c₁ ∧ IsCentreMap (derived K' c' hc') c₁' ∧
      K.IsCombinatorialManifoldWithBoundary 4 ∧ K'.IsCombinatorialManifoldWithBoundary 4 ∧
      IsSubdivision K W ∧ IsSubdivision K' W' ∧
      fullSet K X = X ∧ fullSet K' X' = X' ∧
      Disjoint X (K.boundary 4).space ∧ Disjoint X' (K'.boundary 4).space ∧
      IsVertexIso f (restrict K X) (restrict K' X') ∧
      (∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E))) ∧
      (∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s)) ∧
      IsVertexIso f (restrict (derived K c hc) X) (restrict (derived K' c' hc') X') ∧
      ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r) := by
  obtain ⟨K, K', c, c', hc, hc', hK, hK', hKW, hKW', hfull, hfull', hdisj, hdisj', hiso, haff, hcc,
    hiso₁⟩ := exists_setting hW hX hW' hX' hf
  obtain ⟨c₁, hc₁⟩ := GluingSpines.exists_isCentreMap (derived K c hc)
  have haff₁ : ∀ r ∈ (restrict (derived K c hc) X).faces,
      ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)) := fun r hr ↦ by
    rw [faces_restrict_derived hc hfull] at hr
    obtain ⟨s, hs, hrs⟩ := (isSubdivision_derived _).exists_face r hr
    obtain ⟨g, hg⟩ := haff s hs
    exact ⟨g, hg.mono (convexHull_min hrs (convex_convexHull ℝ _))⟩
  obtain ⟨c₁', hc₁', hcc₁⟩ := exists_centres_compatible hiso₁ haff₁
    (hf.bijOn.injOn.mono (space_restrict.trans (fullSet_derived hc hfull)).subset) hc₁
  exact ⟨K, K', c, c', hc, hc', c₁, c₁', hc₁, hc₁', hK, hK', hKW, hKW', hfull, hfull', hdisj, hdisj',
    hiso, haff, hcc, hiso₁, hcc₁⟩

/-- **From the derived neighbourhoods of the shadows to the manifolds.** -/
theorem exists_bijOn_of_nhd {W : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (ω : W.Orientation 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X)
    {W' : SimplicialComplex ℝ F} (hW' : W'.IsCombinatorialManifoldWithBoundary 4)
    (ω' : W'.Orientation 4) {X' : Set F} (hX' : IsFlatSimpleSubpolyhedron X' W'.space)
    (hW'X : PolyhedronCollapses W'.space X') {f : E → F} (hf : MapsTo f X X')
    {T : SimplicialComplex ℝ E} (hT : T.faces.Finite) (hTs : T.space = W.space)
    (hfull : fullSet T X = X) {c : Finset E → E} (hc : IsCentreMap T c)
    {T' : SimplicialComplex ℝ F} (hT' : T'.faces.Finite) (hTs' : T'.space = W'.space)
    (hfull' : fullSet T' X' = X') {c' : Finset F → F} (hc' : IsCentreMap T' c') {H : E → F}
    (hH : IsPiecewiseAffineBijOn H (derivedNhd T c X) (derivedNhd T' c' X'))
    (hHs : HasSign ω ω' H (derivedNhd T c X) 1) (hHf : EqOn H f X) :
    ∃ g : E → F, IsPiecewiseAffineBijOn g W.space W'.space ∧ HasSign ω ω' g W.space 1 ∧
      EqOn g f X := by
  obtain ⟨g, hg, hgX, hgs⟩ := exists_bijOn_derivedNhd_of_collapses (m := 2) hW ω
    (disjoint_plBoundary_of_flat hX) hWX hT hTs hfull hc
  obtain ⟨g', hg', hgX', hgs'⟩ := exists_bijOn_derivedNhd_of_collapses (m := 2) hW' ω'
    (disjoint_plBoundary_of_flat hX') hW'X hT' hTs' hfull' hc'
  obtain ⟨q, hq, hqinv⟩ := exists_symm_space hW'.1 hg'
  have hqs : HasSign ω' ω' q (derivedNhd T' c' X') 1 := hgs'.symm hq.bijOn.mapsTo hqinv.2
  have hKc : ∀ s ∈ W.faces, s.card ≤ 3 + 2 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary hW hs
  have hKc' : ∀ s ∈ W'.faces, s.card ≤ 3 + 2 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary hW' hs
  have hN : derivedNhd T c X ⊆ W.space := hTs ▸ derivedNhd_subset_space hc
  have hN' : derivedNhd T' c' X' ⊆ W'.space := hTs' ▸ derivedNhd_subset_space hc'
  obtain ⟨P, hP, hPs⟩ := isCompactPolyhedron_derivedNhd (T := T) (c := c) (V := X) hT
  obtain ⟨P', hP', hPs'⟩ := isCompactPolyhedron_derivedNhd (T := T') (c := c') (V := X') hT'
  have h₁ : HasSign ω ω' (H ∘ g) W.space 1 := by
    have := HasSign.comp_bijOn hW.1 hW.1 hKc hKc hW.1 hP subset_rfl (hPs.trans_subset hN)
      (hPs.symm ▸ hg) (hPs.symm ▸ hH.isPiecewiseAffineOn) hgs (hPs.symm ▸ hHs)
    simpa using this
  refine ⟨q ∘ H ∘ g, hq.comp (hH.comp hg), ?_, fun x hx ↦ ?_⟩
  · have := HasSign.comp_bijOn hW.1 hW'.1 hKc hKc' hW.1 hP' subset_rfl (hPs'.trans_subset hN')
      (hPs'.symm ▸ hH.comp hg) (hPs'.symm ▸ hq.isPiecewiseAffineOn) h₁ (hPs'.symm ▸ hqs)
    simpa using this
  · have hxW' : f x ∈ W'.space := (isCompact_and_subset hX').2 (hf hx)
    simp only [Function.comp_apply]
    rw [show g x = x from hgX hx, hHf hx]
    calc q (f x) = q (g' (f x)) := by rw [show g' (f x) = f x from hgX' (hf hx)]
      _ = f x := hqinv.1 hxW'

/-- A bijection that keeps the orientations induced on subdivisions keeps the orientations. -/
theorem HasSign.of_induced {m : ℕ} {W K : SimplicialComplex ℝ E} {W' K' : SimplicialComplex ℝ F}
    {ω : W.Orientation (m + 1)} {ω' : W'.Orientation (m + 1)} (hW : W.faces.Finite)
    (hWc : ∀ s ∈ W.faces, s.card ≤ m + 2)
    (hW'c : ∀ s ∈ W'.faces, s.card ≤ m + 2) (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hKW : IsSubdivision K W) (hKW' : IsSubdivision K' W')
    {P : SimplicialComplex ℝ E} (hP : P.faces.Finite) (hPK : P.space ⊆ K.space)
    {Q : SimplicialComplex ℝ F} (hQ : Q.faces.Finite) (hQK' : Q.space ⊆ K'.space) {g : E → F}
    (hg : IsPiecewiseAffineBijOn g P.space Q.space) {ε : ℝ}
    (h : HasSign (inducedOrientation ω hWc hKW.exists_face)
      (inducedOrientation ω' hW'c hKW'.exists_face) g P.space ε) :
    HasSign ω ω' g P.space ε := by
  have hKc : ∀ s ∈ K.faces, s.card ≤ m + 2 := fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hKW.exists_face s hs
    exact card_le_of_cover (finite_singleton t) (by simpa using hWc t ht) (K.indep hs)
      (by simpa using convexHull_min hst (convex_convexHull ℝ _))
  have hKc' : ∀ s ∈ K'.faces, s.card ≤ m + 2 := fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hKW'.exists_face s hs
    exact card_le_of_cover (finite_singleton t) (by simpa using hW'c t ht) (K'.indep hs)
      (by simpa using convexHull_min hst (convex_convexHull ℝ _))
  have h₁ := (hasSign_inducedOrientation_symm ω hK hWc hKW.exists_face).mono hPK
  have h₂ := (hasSign_inducedOrientation ω' hK' hW'c hKW'.exists_face).mono hQK'
  have h₁₂ := HasSign.comp_bijOn hW hK hWc hKc hP hP (hPK.trans hKW.space_eq.subset) hPK
    (IsPiecewiseAffineBijOn.of_affine (ContinuousAffineMap.id ℝ E) (bijOn_id _))
    hg.isPiecewiseAffineOn h₁ h
  have := HasSign.comp_bijOn hW hK' hWc hKc' hP hQ (hPK.trans hKW.space_eq.subset) hQK' hg
    (IsPiecewiseAffineBijOn.of_affine (ContinuousAffineMap.id ℝ F)
      (bijOn_id Q.space)).isPiecewiseAffineOn (by simpa using h₁₂) h₂
  simpa using this

end HandleCalculus
