import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkRegular
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.StraightPair
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Topology.ThreeManifold.Moise.Proofs.Straightening.LineLink
import Canon.Topology.ThreeManifold.Moise.Proofs.Straightening.Smoothing

/-!
# Uniqueness of triangulations of closed 3-manifolds with links

Triangulations of closed oriented 3-manifolds with links made of edges, which a homeomorphism
carries onto each other, have piecewise-linearly homeomorphic spaces, by a map carrying the one
link onto the other that induces a homeomorphism homotopic to the given one.

Route: each manifold gets a smooth structure in which its triangulation is of class `C¹` and its
link is straight; the homeomorphism is replaced by a homotopic diffeomorphism of these structures
that carries the one link onto the other; the uniqueness of `C¹` complexes carrying a straight set
then applies.

## Main results

* `Manifold3.exists_piecewiseAffine_pair`
-/

noncomputable section

open Set Filter Topology Function Module
open Geometry (SimplicialComplex)
open Canon
open scoped Manifold ContDiff

namespace Manifold3

variable {E E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ E₂} {A : Set E} {A₂ : Set E₂}

omit [FiniteDimensional ℝ E] in
/-- A complex of class `C¹` composed with a diffeomorphism is of class `C¹`. -/
theorem isC1Complex_comp_diffeomorph {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {f : E → M} (h : IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) K f)
    (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ N) K (Ψ ∘ f) := by
  refine ⟨h.finite, Ψ.injective.comp_injOn h.injOn, Ψ.continuous.comp_continuousOn h.continuousOn,
    fun φ hφ s hs x hx hxφ => ?_⟩
  obtain ⟨B, hB, hinj⟩ := h.strict _ (Manifold.chartMap_mem_maximalAtlas Ψ.symm le_rfl hφ) s hs x hx
    (by simpa [Manifold.chartMap_source] using ⟨_, hxφ, Ψ.symm_apply_apply (f x)⟩)
  exact ⟨B, by simpa [comp_def] using hB, hinj⟩

/-- Complexes of class `C¹` onto closed oriented smooth 3-manifolds, each carrying a union of cells
onto a set that is a line in a chart near each of its points, have piecewise-linearly homeomorphic
spaces when a homeomorphism carries the one set onto the other. -/
theorem exists_piecewiseAffine_of_line_charts {M N : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (oM : Manifold.Orientation (𝓡 3) M) (oN : Manifold.Orientation (𝓡 3) N) {f : E → M} {g : E₂ → N}
    (hf : IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) K f)
    (hg : IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ N) L g) (hfs : f '' K.space = univ)
    (hgs : g '' L.space = univ) (hA : IsCellUnion K A) (hA₂ : IsCellUnion L A₂)
    (hfA : ∀ p ∈ f '' A, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      ∃ D c₀ : EuclideanSpace ℝ (Fin 3), D ≠ 0 ∧
        ∀ᶠ q in 𝓝 p, q ∈ f '' A ↔ ∃ r : ℝ, φ q = c₀ + r • D)
    (hgA : ∀ p ∈ g '' A₂, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ φ.source ∧
      ∃ D c₀ : EuclideanSpace ℝ (Fin 3), D ≠ 0 ∧
        ∀ᶠ q in 𝓝 p, q ∈ g '' A₂ ↔ ∃ r : ℝ, φ q = c₀ + r • D)
    (e : M ≃ₜ N) (he : e '' (f '' A) = g '' A₂) :
    ∃ (τ : E → E₂) (τi : E₂ → E),
      IsPiecewiseAffineOn τ K.space ∧ IsPiecewiseAffineOn τi L.space ∧
        MapsTo τ K.space L.space ∧ MapsTo τi L.space K.space ∧
        LeftInvOn τi τ K.space ∧ RightInvOn τi τ L.space ∧ τ '' A = A₂ ∧
        ∃ e' : M ≃ₜ N, (e' : C(M, N)).Homotopic (e : C(M, N)) ∧
          ∀ z ∈ K.space, e' (f z) = g (τ z) := by
  have hZ : IsCompact (f '' A) :=
    (hA.isCompact hf.finite).image_of_continuousOn (hf.continuousOn.mono hA.subset)
  have hZ₂ : IsCompact (g '' A₂) :=
    (hA₂.isCompact hg.finite).image_of_continuousOn (hg.continuousOn.mono hA₂.subset)
  obtain ⟨m, LM, hLM⟩ := exists_link_of_line_charts hZ hfA
  obtain ⟨m₂, LN, hLN⟩ := exists_link_of_line_charts hZ₂ hgA
  obtain ⟨B⟩ := Knot.Link.nonempty_tube_of_compactSpace LM oM
  obtain ⟨B₂⟩ := Knot.Link.nonempty_tube_of_compactSpace LN oN
  obtain ⟨D, hD, hDh⟩ :=
    Knot.Link.exists_diffeomorph_image_carrier_homotopic B B₂ e (by rw [hLM, hLN, he])
  rw [hLM, hLN] at hD
  have hDf : (D ∘ f) '' K.space = univ := by
    rw [image_comp, hfs, image_univ, EquivLike.range_eq_univ]
  obtain ⟨τ, τi, hτ, hτi, hm, hmi, hl, hr, hτA, H, hH, hH01⟩ :=
    IsC1Complex.exists_piecewiseAffine_straight (isC1Atlas_maximalAtlas (n := 3) (M := N))
      (isC1Complex_comp_diffeomorph hf D) hg hDf hgs hA hA₂ ((image_comp D f A).trans hD) rfl
      (fun p => by
        obtain ⟨φ, hφ, O, Λ, a, h⟩ := exists_straight_charts hZ₂.isClosed hgA p
        exact ⟨φ, hφ, O, EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, inferInstance,
          Λ, a, h⟩)
  refine ⟨τ, τi, hτ, hτi, hm, hmi, hl, hr, hτA, ?_⟩
  -- the homeomorphism of the manifolds
  have hbij : BijOn f K.space univ := ⟨mapsTo_univ _ _, hf.injOn, hfs.ge⟩
  have hbijg : BijOn g L.space univ := ⟨mapsTo_univ _ _, hg.injOn, hgs.ge⟩
  set fi := fun p => invFunOn f K.space p
  have hfi : ∀ p, fi p ∈ K.space ∧ f (fi p) = p := fun p =>
    ⟨invFunOn_mem (hfs.ge (mem_univ p)), invFunOn_eq (hfs.ge (mem_univ p))⟩
  have hfic : Continuous fi := continuous_comp_invFunOn hbij
    (fun s hs => hf.continuousOn.mono (K.convexHull_subset_space hs))
    (fun C _ => hf.finite.subset fun s hs => hs.1) fun s _ => continuousOn_id
  let E' : M ≃ N :=
    { toFun := fun p => g (τ (fi p))
      invFun := fun q => f (τi (invFunOn g L.space q))
      left_inv := fun p => by
        show f (τi (invFunOn g L.space (g (τ (fi p))))) = p
        rw [hbijg.injOn.leftInvOn_invFunOn (hm (hfi p).1), hl (hfi p).1, (hfi p).2]
      right_inv := fun q => by
        have hy : invFunOn g L.space q ∈ L.space := invFunOn_mem (hgs.ge (mem_univ q))
        show g (τ (fi (f (τi (invFunOn g L.space q))))) = q
        rw [show fi (f (τi (invFunOn g L.space q))) = τi (invFunOn g L.space q) from
          hf.injOn.leftInvOn_invFunOn (hmi hy), hr hy, invFunOn_eq (hgs.ge (mem_univ q))] }
  have hcE : Continuous E' := (hg.continuousOn.comp hτ.1 hm).comp_continuous hfic fun p => (hfi p).1
  refine ⟨hcE.homeoOfEquivCompactToT2, (ContinuousMap.Homotopic.symm ⟨{
    toFun := fun x => H (x.1, fi x.2)
    continuous_toFun := hH.comp_continuous (by fun_prop) fun x => ⟨mem_univ _, (hfi x.2).1⟩
    map_zero_left := fun p => ?_
    map_one_left := fun p => (hH01 _ (hfi p).1).2 }⟩).trans hDh, fun z hz => ?_⟩
  · show H (0, fi p) = D p
    rw [(hH01 _ (hfi p).1).1, comp_apply, (hfi p).2]
  · show g (τ (fi (f z))) = g (τ z)
    rw [show fi (f z) = z from hf.injOn.leftInvOn_invFunOn hz]

/-- **Uniqueness of triangulated pairs.** Triangulations of closed oriented 3-manifolds with links
made of edges, which a homeomorphism carries onto each other, have piecewise-linearly homeomorphic
spaces, by a map carrying the one link onto the other that induces a homeomorphism homotopic to
the given one. -/
theorem exists_piecewiseAffine_pair {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [TopologicalSpace N]
    [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) 1 N] (oM : Manifold.Orientation (𝓡 3) M) (oN : Manifold.Orientation (𝓡 3) N)
    {f : E → M} {g : E₂ → N} (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hf : BijOn f K.space univ) (hg : BijOn g L.space univ) (hfc : ContinuousOn f K.space)
    (hgc : ContinuousOn g L.space) (hA : IsCellUnion K A) (hA₂ : IsCellUnion L A₂)
    (hAr : IsLocallyTwoRays A) (hA₂r : IsLocallyTwoRays A₂) (e : M ≃ₜ N)
    (he : e '' (f '' A) = g '' A₂) :
    ∃ (τ : E → E₂) (τi : E₂ → E),
      IsPiecewiseAffineOn τ K.space ∧ IsPiecewiseAffineOn τi L.space ∧
        MapsTo τ K.space L.space ∧ MapsTo τi L.space K.space ∧
        LeftInvOn τi τ K.space ∧ RightInvOn τi τ L.space ∧ τ '' A = A₂ ∧
        ∃ e' : M ≃ₜ N, (e' : C(M, N)).Homotopic (e : C(M, N)) ∧
          ∀ z ∈ K.space, e' (f z) = g (τ z) := by
  -- orientability does not see the differentiable structure
  have hoM := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := M)).1 ⟨oM⟩
  have hoN := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := N)).1 ⟨oN⟩
  obtain ⟨csM, hM, R, hR, hfR, hlM⟩ := exists_smoothStructure_straight hK hf hfc hA hAr
  obtain ⟨csN, hN, R₂, hR₂, hgR, hlN⟩ := exists_smoothStructure_straight hL hg hgc hA₂ hA₂r
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨oM'⟩ := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := M)).2 hoM
  obtain ⟨oN'⟩ := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := N)).2 hoN
  obtain ⟨τ, τi, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := exists_piecewiseAffine_of_line_charts oM' oN'
    hfR hgR (hR.space_eq.symm ▸ hf.image_eq) (hR₂.space_eq.symm ▸ hg.image_eq)
    (hA.of_isSubdivision hR) (hA₂.of_isSubdivision hR₂) hlM hlN e he
  rw [hR.space_eq] at h₁ h₃ h₄ h₅ h₈
  rw [hR₂.space_eq] at h₂ h₃ h₄ h₆
  exact ⟨τ, τi, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end Manifold3

end
