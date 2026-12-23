/-
Gleams of shadows in normed spaces of any dimension, reduced to spaces of finite dimension.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.TransportField
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.PreservedBy
import Canon.Lemmas.SimplicialComplex.ImageOrientation
import Canon.Lemmas.HandleCalculus.Collapse.Image
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Descent
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Reduction to spaces of finite dimension

A compact oriented 4-manifold in a normed space lies in the span of its vertices, onto which there
is a continuous linear projection.  So it suffices to show in spaces of finite dimension that line
fields exist with one gleam of the right parity, and that a bijection of two shadows with equal
gleams extends to a piecewise affine bijection of the manifolds with sign `1`: the latter then
gives an orientation-preserving piecewise linear homeomorphism that maps boundary onto boundary.

## Main results

* `HandleCalculus.lineField_of_finiteDimensional`: line fields and their gleams.
* `HandleCalculus.exists_plEquiv_of_finiteDimensional`: reconstruction.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation
open Canon Canon.Ends

namespace HandleCalculus

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]

/-- An orientation of an image read on the complex. -/
private theorem exists_orientation {V : Submodule ℝ E} [DecidableEq V] {π : E →L[ℝ] V}
    {W₀ : SimplicialComplex ℝ V} {W : SimplicialComplex ℝ E}
    (hπ : Function.LeftInverse π.toLinearMap V.subtype)
    (h : W₀.imageOfInjOn V.subtype hπ.injective.injOn = W) (ω : W.Orientation 4) :
    ∃ ω₀ : W₀.Orientation 4, ∀ u, ω₀.toFun u = ω.toFun (V.subtype ∘ u) := by
  subst h
  exact ⟨Orientation.ofImageOfInjOn V.subtype π.toLinearMap hπ ω, fun _ ↦ rfl⟩

/-- **An oriented 4-manifold in the span of its vertices.** -/
theorem exists_finiteDimensional_model (W : SimplicialComplex ℝ E) (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) :
    ∃ (V : Submodule ℝ E) (_ : FiniteDimensional ℝ V) (_ : DecidableEq V) (π : E →L[ℝ] V)
      (W₀ : SimplicialComplex ℝ V) (ω₀ : W₀.Orientation 4),
      W₀.faces = Finset.image π '' W.faces ∧ LeftInvOn V.subtypeL π W.space ∧
        Function.LeftInverse π V.subtypeL ∧ W₀.IsCombinatorialManifoldWithBoundary 4 ∧
          ∀ u, W.IsOrderedFace u → ω₀.toFun (π ∘ u) = ω.toFun u := by
  classical
  have hVfin : W.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hW.1.biUnion fun s _ ↦ s.finite_toSet
  let V : Submodule ℝ E := Submodule.span ℝ W.vertices
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hVfin
  have hWV : W.space ⊆ (V : Set E) := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    refine convexHull_min (fun v hv ↦ Submodule.subset_span ?_) V.convex hxs
    exact W.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) V
  have hleft : Function.LeftInverse π.toLinearMap V.subtype := fun v ↦ hπ v
  have hJ : LeftInvOn V.subtypeL π W.space := fun x hx ↦
    congrArg Subtype.val (hπ ⟨x, hWV hx⟩)
  let W₀ : SimplicialComplex ℝ V := W.imageOfInjOn π.toLinearMap hJ.injOn
  have hfaces : W₀.faces = Finset.image π '' W.faces := rfl
  obtain ⟨hfin, hback, -⟩ := transport_symm hW.1 hfaces hJ
  have heq : W₀.imageOfInjOn V.subtype hleft.injective.injOn = W :=
    SimplicialComplex.ext hback.symm
  obtain ⟨ω₀, hω₀⟩ := exists_orientation hleft heq ω
  refine ⟨V, inferInstance, inferInstance, π, W₀, ω₀, hfaces, hJ, hπ,
    Shadow.isCombinatorialManifoldWithBoundary_of_imageOfInjOn V.subtype
      V.injective_subtype hfin (heq.symm ▸ hW), fun u hu ↦ ?_⟩
  rw [hω₀]
  exact congrArg ω.toFun (funext fun i ↦ hJ (W.convexHull_subset_space hu.2
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem u (Finset.mem_univ i))))))

/-- **Line fields and gleams reduce to spaces of finite dimension.** -/
theorem lineField_of_finiteDimensional
    (h : ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [DecidableEq V] (W : SimplicialComplex ℝ V) (ω : W.Orientation 4),
      W.IsCombinatorialManifoldWithBoundary 4 → ∀ X : Set V,
      IsFlatSimpleSubpolyhedron X W.space → PolyhedronCollapses W.space X →
      ∀ x ∈ discPoints X, Nonempty (RegionLineField ω X (regionAt X x)) ∧
        ∀ L L' : RegionLineField ω X (regionAt X x),
          L.gleam = L'.gleam ∧ ∃ k : ℤ, L.gleam - (L.mobiusCount : ℝ) / 2 = k)
    (W : SimplicialComplex ℝ E) (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X) {x : E}
    (hx : x ∈ discPoints X) :
    Nonempty (RegionLineField ω X (regionAt X x)) ∧
      ∀ L L' : RegionLineField ω X (regionAt X x),
        L.gleam = L'.gleam ∧ ∃ k : ℤ, L.gleam - (L.mobiusCount : ℝ) / 2 = k := by
  obtain ⟨V, _, _, π, W₀, ω₀, hfaces, hJ, -, hW₀, hω⟩ := exists_finiteDimensional_model W ω hW
  obtain ⟨hfin, hback, hJ'⟩ := transport_symm hW.1 hfaces hJ
  obtain ⟨hXc, hXW⟩ := isCompact_and_subset hX
  have hsub : π '' X ⊆ W₀.space := space_image hfaces ▸ image_mono hXW
  have hcol : PolyhedronCollapses W₀.space (π '' X) := by
    rw [space_image hfaces]
    exact polyhedronCollapses_image (isPLEmbeddingOn_linear hW.1 hJ) subset_rfl hWX
  have hd := discPoints_image hW.1 hfaces hJ hXc hXW
  have hreg := regionAt_image hW.1 hfaces hJ hXc hXW hx.1
  obtain ⟨⟨L₀⟩, huniq⟩ := h W₀ ω₀ hW₀ (π '' X)
    (isFlatSimpleSubpolyhedron_image hW.1 hfaces hJ hX) hcol (π x)
    (hd.symm ▸ mem_image_of_mem π hx)
  have hregW : regionAt X x ⊆ X := (connectedComponentIn_subset _ _).trans fun y hy ↦ hy.1
  refine ⟨?_, fun L L' ↦ ?_⟩
  · obtain ⟨L, -⟩ := exists_lineField_image hfin hback hJ'
      (fun u hu ↦ toFun_image_symm hW.1 hfaces hJ hω hu) (hXc.image π.continuous) hsub
      ((connectedComponentIn_subset _ _).trans fun y hy ↦ hy.1) (image_image_inverse hJ hXW)
      (show V.subtypeL '' regionAt (π '' X) (π x) = regionAt X x by
        rw [hreg]; exact image_image_inverse hJ (hregW.trans hXW)) L₀
    exact ⟨L⟩
  · obtain ⟨M, hM, hMz, -⟩ := exists_lineField_image hW.1 hfaces hJ hω hXc hXW hregW rfl hreg.symm L
    obtain ⟨M', hM', -⟩ := exists_lineField_image hW.1 hfaces hJ hω hXc hXW hregW rfl hreg.symm L'
    rw [← hM, ← hM', ← hMz]
    exact huniq M M'

omit [DecidableEq E] [DecidableEq F] in
/-- A piecewise linear homeomorphism as a piecewise affine bijection with the same values. -/
theorem exists_bijOn_apply [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (e : PLEquiv K L) :
    ∃ f : E → F, IsPiecewiseAffineBijOn f K.space L.space ∧
      ∀ x : K.space, f x = e.toEquiv x := by
  classical
  let f : E → F := fun x ↦ if hx : x ∈ K.space then (e.toFun ⟨x, hx⟩ : F) else 0
  have hf : ∀ x : K.space, f x = (e.toFun x : F) := fun x ↦ dif_pos x.2
  refine ⟨f, ⟨TetrahedralGluing.isPiecewiseAffineOn_of_isPLMap e.isPLMap_toFun hf,
    fun x hx ↦ hf ⟨x, hx⟩ ▸ (e.toFun ⟨x, hx⟩).2, fun x hx y hy he ↦ ?_, fun y hy ↦
      ⟨e.invFun ⟨y, hy⟩, (e.invFun ⟨y, hy⟩).2, ?_⟩⟩, hf⟩
  · rw [hf ⟨x, hx⟩, hf ⟨y, hy⟩] at he
    exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext he))
  · rw [hf]
    exact congrArg Subtype.val (e.right_inv ⟨y, hy⟩)

/-- A complex is filled by its top simplices when its model is a manifold. -/
private theorem simplexUnion_eq_space_of_model [FiniteDimensional ℝ F]
    {W : SimplicialComplex ℝ E} {W₀ : SimplicialComplex ℝ F} {π : E →L[ℝ] F} {ι : F →L[ℝ] E}
    (hW : W.faces.Finite) (hfaces : W₀.faces = Finset.image π '' W.faces)
    (hJ : LeftInvOn ι π W.space) (hW₀ : W₀.IsCombinatorialManifoldWithBoundary 4) :
    simplexUnion W 4 = W.space := by
  obtain ⟨-, hback, hJi⟩ := transport_symm hW hfaces hJ
  refine simplexUnion_eq_space fun s hs ↦ ?_
  obtain ⟨t, ht, hst, htc⟩ :=
    exists_topFace (m := 3) hW₀ (hfaces ▸ mem_image_of_mem _ hs : s.image π ∈ W₀.faces)
  obtain ⟨k, hk, hkimg⟩ := exists_listing htc
  refine ⟨ι ∘ k, isOrderedFace_image hback hJi ⟨hk, hkimg.symm ▸ ht⟩, fun x hx ↦ ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hkimg.symm ▸ hst (Finset.mem_image_of_mem π hx) :
    π x ∈ Finset.univ.image k)
  refine ⟨i, ?_⟩
  simp only [Function.comp_apply, hi]
  exact hJ (W.convexHull_subset_space hs (subset_convexHull ℝ _ hx))

/-- **Reconstruction reduces to spaces of finite dimension.** -/
theorem exists_plEquiv_of_finiteDimensional
    (h : ∀ {V V' : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [DecidableEq V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
      [DecidableEq V'] (W : SimplicialComplex ℝ V) (ω : W.Orientation 4)
      (W' : SimplicialComplex ℝ V') (ω' : W'.Orientation 4),
      W.IsCombinatorialManifoldWithBoundary 4 → W'.IsCombinatorialManifoldWithBoundary 4 →
      ∀ (X : Set V) (X' : Set V') (f : V → V'),
      IsFlatSimpleSubpolyhedron X W.space → PolyhedronCollapses W.space X →
      IsFlatSimpleSubpolyhedron X' W'.space → PolyhedronCollapses W'.space X' →
      IsPiecewiseAffineBijOn f X X' →
      (∀ x ∈ discPoints X, ∀ (L : RegionLineField ω X (regionAt X x))
        (L' : RegionLineField ω' X' (regionAt X' (f x))), L.gleam = L'.gleam) →
      ∃ g : V → V', IsPiecewiseAffineBijOn g W.space W'.space ∧ HasSign ω ω' g W.space 1 ∧
        EqOn g f X)
    (W : SimplicialComplex ℝ E) (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X)
    (W' : SimplicialComplex ℝ F) (ω' : W'.Orientation 4) (T : SimplicialComplex ℝ E)
    (T' : SimplicialComplex ℝ F) (e : PLEquiv T T')
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4) (hT : T.space = X)
    (hT' : IsFlatSimpleSubpolyhedron T'.space W'.space)
    (hW'X : PolyhedronCollapses W'.space T'.space)
    (hgleam : ∀ (x : T.space), (x : E) ∈ discPoints X →
      ∀ (L : RegionLineField ω X (regionAt X x))
        (L' : RegionLineField ω' T'.space (regionAt T'.space (e.toEquiv x))),
        L.gleam = L'.gleam) :
    ∃ Φ : PLEquiv W W', ω.IsPreservedBy ω' Φ ∧
      (∀ (x : T.space) (hx : (x : E) ∈ W.space), (Φ.toEquiv ⟨x, hx⟩ : F) = e.toEquiv x) ∧
      ∀ w : W.space,
        (w : E) ∈ (W.boundary 4).space ↔ (Φ.toEquiv w : F) ∈ (W'.boundary 4).space := by
  subst hT
  obtain ⟨V, _, _, π, W₀, ω₀, hfaces, hJ, -, hW₀, hω⟩ := exists_finiteDimensional_model W ω hW
  obtain ⟨V', _, _, π', W₀', ω₀', hfaces', hJ', -, hW₀', hω'⟩ :=
    exists_finiteDimensional_model W' ω' hW'
  obtain ⟨hfin, hback, hJi⟩ := transport_symm hW.1 hfaces hJ
  obtain ⟨hfin', hback', hJi'⟩ := transport_symm hW'.1 hfaces' hJ'
  obtain ⟨hXc, hXW⟩ := isCompact_and_subset hX
  obtain ⟨hXc', hXW'⟩ := isCompact_and_subset hT'
  -- the two copies of the shadow and their bijection
  have hbπ : BijOn π.toLinearMap T.space (T.imageOfInjOn π.toLinearMap (hJ.injOn.mono hXW)).space := by
    rw [space_imageOfInjOn]
    exact (hJ.injOn.mono hXW).bijOn_image
  have hbπ' : BijOn π'.toLinearMap T'.space
      (T'.imageOfInjOn π'.toLinearMap (hJ'.injOn.mono hXW')).space := by
    rw [space_imageOfInjOn]
    exact (hJ'.injOn.mono hXW').bijOn_image
  let a := PLEquiv.ofLinearBijOn e.isPLMap_toFun.1
    (finite_faces_imageOfInjOn _ _ _ e.isPLMap_toFun.1) π.toLinearMap hbπ
  let b := PLEquiv.ofLinearBijOn e.isPLMap_invFun.1
    (finite_faces_imageOfInjOn _ _ _ e.isPLMap_invFun.1) π'.toLinearMap hbπ'
  obtain ⟨f, hf, hfe⟩ := exists_bijOn_apply (a.symm.trans (e.trans b))
  rw [space_imageOfInjOn, space_imageOfInjOn] at hf
  have hval : ∀ x : T.space, f (π x) = π' (e.toEquiv x) := fun x ↦ by
    refine (hfe (a.toEquiv x)).trans ?_
    show π' ((e.toEquiv (a.toEquiv.symm (a.toEquiv x)) : T'.space) : F) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨g, hg, hsign, hgf⟩ := h W₀ ω₀ W₀' ω₀' hW₀ hW₀' (π '' T.space) (π' '' T'.space) f
    (isFlatSimpleSubpolyhedron_image hW.1 hfaces hJ hX)
    (by rw [space_image hfaces]
        exact polyhedronCollapses_image (isPLEmbeddingOn_linear hW.1 hJ) subset_rfl hWX)
    (isFlatSimpleSubpolyhedron_image hW'.1 hfaces' hJ' hT')
    (by rw [space_image hfaces']
        exact polyhedronCollapses_image (isPLEmbeddingOn_linear hW'.1 hJ') subset_rfl hW'X) hf
    (fun y hy L L' ↦ by
      rw [discPoints_image hW.1 hfaces hJ hXc hXW] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hval' : f (π x) = π' (e.toEquiv ⟨x, hx.1⟩) := hval ⟨x, hx.1⟩
      obtain ⟨M, hM, -⟩ := exists_lineField_image hfin hback hJi
        (fun u hu ↦ toFun_image_symm hW.1 hfaces hJ hω hu) (hXc.image π.continuous)
        (space_image hfaces ▸ image_mono hXW)
        ((connectedComponentIn_subset _ _).trans fun z hz ↦ hz.1) (image_image_inverse hJ hXW)
        (show V.subtypeL '' regionAt (π '' T.space) (π x) = regionAt T.space x by
          rw [regionAt_image hW.1 hfaces hJ hXc hXW hx.1]
          exact image_image_inverse hJ (((connectedComponentIn_subset _ _).trans fun z hz ↦ hz.1).trans hXW)) L
      obtain ⟨M', hM', -⟩ := exists_lineField_image hfin' hback' hJi'
        (fun u hu ↦ toFun_image_symm hW'.1 hfaces' hJ' hω' hu) (hXc'.image π'.continuous)
        (space_image hfaces' ▸ image_mono hXW')
        ((connectedComponentIn_subset _ _).trans fun z hz ↦ hz.1) (image_image_inverse hJ' hXW')
        (show V'.subtypeL '' regionAt (π' '' T'.space) (f (π x)) =
            regionAt T'.space (e.toEquiv ⟨x, hx.1⟩) by
          rw [hval']
          rw [regionAt_image hW'.1 hfaces' hJ' hXc' hXW' (e.toEquiv ⟨x, hx.1⟩).2]
          exact image_image_inverse hJ'
            (((connectedComponentIn_subset _ _).trans fun z hz ↦ hz.1).trans hXW')) L'
      exact hM.symm.trans ((hgleam ⟨x, hx.1⟩ hx M M').trans hM'))
  -- the homeomorphism
  have hbW : BijOn π.toLinearMap W.space W₀.space := space_image hfaces ▸ hJ.injOn.bijOn_image
  have hbW' : BijOn V'.subtype W₀'.space W'.space :=
    space_image hback' ▸ hJi'.injOn.bijOn_image
  obtain ⟨Φ₀, hΦ₀, hΦg⟩ := exists_plEquiv_isPreservedBy hfin hfin' ω₀ ω₀'
    (simplexUnion_eq_space_of_manifold hW₀) (simplexUnion_eq_space_of_manifold hW₀') hg hsign
  let Φ : PLEquiv W W' := (PLEquiv.ofLinearBijOn hW.1 hfin π.toLinearMap hbW).trans
    (Φ₀.trans (PLEquiv.ofLinearBijOn hfin' hW'.1 V'.subtype hbW'))
  have hΦ : ∀ w : W.space, (Φ.toEquiv w : F) = V'.subtypeL (g (π w)) := fun w ↦
    congrArg V'.subtypeL (hΦg ⟨π w, hbW.mapsTo w.2⟩)
  have hgmem : ∀ w ∈ W.space, g (π w) ∈ W₀'.space := fun w hw ↦
    hg.bijOn.mapsTo (hbW.mapsTo hw)
  refine ⟨Φ, ⟨fun w ↦ ?_, fun p c c' haff hc hc' ↦ ?_⟩, fun x hx ↦ ?_, fun w ↦ ?_⟩
  · rw [simplexUnion_eq_space_of_model hW.1 hfaces hJ hW₀,
      simplexUnion_eq_space_of_model hW'.1 hfaces' hJ' hW₀']
    exact iff_of_true w.2 (Φ.toEquiv w).2
  · have h₀ : ω₀.HasSignedVolume (π ∘ fun i ↦ (p i : E)) c :=
      hasSignedVolume_image hfaces hJ hω hc
    have h₀' : ω₀'.HasSignedVolume (g ∘ π ∘ fun i ↦ (p i : E)) c' := by
      have := (hasSignedVolume_image hfaces' hJ' hω' hc')
      rwa [show (π' ∘ fun i ↦ (Φ.toEquiv (p i) : F)) = g ∘ π ∘ fun i ↦ (p i : E) from
        funext fun i ↦ by
          simp only [Function.comp_apply, hΦ]
          exact hJi' (hgmem _ (p i).2)] at this
    have hhull : convexHull ℝ (Set.range fun i ↦ (p i : E)) ⊆ W.space := by
      obtain ⟨u, M, hu, h0, h1, hp, -⟩ := hc
      refine (convexHull_min (range_subset_iff.2 fun i ↦ ?_) (convex_convexHull ℝ _)).trans
        (convexHull_subset_space' hu)
      rw [show (p i : E) = ∑ j, M i j • u j from hp i]
      exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ h0 i k) (h1 i)
        fun k _ ↦ subset_convexHull ℝ _ (mem_range_self k)
    refine one_mul (c * c') ▸ hsign _ c c' ?_ (fun v hv ↦ ?_) h₀ h₀'
    · rw [range_comp, ← ContinuousLinearMap.coe_coe, ← LinearMap.image_convexHull,
        space_image hfaces]
      exact image_mono hhull
    · have hx := hhull (combination_mem_convexHull hv _)
      have := haff v hv ⟨_, hx⟩ rfl
      simp only [hΦ] at this
      apply V'.injective_subtype
      simpa [map_sum, map_smul] using this
  · rw [hΦ]
    show V'.subtypeL (g (π x)) = _
    rw [hgf (mem_image_of_mem π x.2), hval x]
    exact hJ' (hXW' (e.toEquiv x).2)
  · have h1 := image_space_boundary_of_faces (m := 3) hfaces hJ.injOn fun s _ ↦ by
      rw [Finset.coe_image]; exact π.toLinearMap.image_convexHull _
    have h2 := image_space_boundary (m := 3) hW₀ hW₀' hg
    have h3 := image_space_boundary_of_faces (m := 3) hback' hJi'.injOn fun s _ ↦ by
      rw [Finset.coe_image]; exact V'.subtype.image_convexHull _
    have h : (fun z ↦ V'.subtypeL (g (π z))) '' (W.boundary 4).space = (W'.boundary 4).space := by
      rw [← h3, ← h2, ← h1, image_image, image_image]
    rw [← h, hΦ]
    refine ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨z, hz, he⟩ ↦ ?_⟩
    have hzW : z ∈ W.space := by
      obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz
      exact W.convexHull_subset_space hs.1 hzs
    exact hJ.injOn hzW w.2 (hg.bijOn.injOn (hbW.mapsTo hzW) (hbW.mapsTo w.2)
      (V'.injective_subtype he)) ▸ hz

end HandleCalculus
