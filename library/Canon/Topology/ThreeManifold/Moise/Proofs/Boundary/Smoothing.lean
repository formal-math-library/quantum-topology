import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Double
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas
import Canon.Topology.ThreeManifold.Moise.Proofs.Realisation
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation
import Canon.Topology.PiecewiseLinear.Smoothing

/-!
# Smoothing a triangulated 3-manifold with boundary

The double of a triangulated 3-manifold with boundary has a smooth structure from its vertex maps,
in which the manifold is a smooth domain and the triangulation is on each simplex of a subdivision
smooth with injective differential.  So every triangulation of a 3-manifold, possibly with
boundary, has a compatible smooth structure.

## Main results

* `Manifold3.VertexMaps.exists_smoothStructure_halfSpace_immersion`
* `Manifold3.exists_compatibleSmoothing`
-/

noncomputable section

open Set Filter Topology Function
open Geometry (SimplicialComplex)
open Canon
open scoped Manifold ContDiff

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]

/-- Vertex maps sided for nonnegative signs, zero at exactly the boundary points, give a smooth
structure with boundary in which the complex of the weights is smoothly immersed simplex by
simplex. -/
theorem VertexMaps.exists_smoothStructure_halfSpace_immersion [DecidableEq E]
    (hM : TopManifold.IsTopologicalManifold 3 M) {R : SimplicialComplex ℝ E} {f : E → M}
    (hcont : ∀ s ∈ R.faces, ContinuousOn f (convexHull ℝ (s : Set E))) {W : Weights M E}
    (P : VertexMaps W) {side : E → SignType} (hWf : W.faces = R.faces)
    (hWw : ∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x) (hP : P.IsSided side)
    (hside : ∀ u, 0 ≤ side u)
    (hb : ∀ p, (∀ u ∈ W.carrier p, side u = 0) ↔ p ∈ manifoldBoundary 3 M) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) M,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ M ∧
        R.IsPiecewiseSmoothImmersion (𝓡∂ 3) fun x : R.space => f x := by
  classical
  have := hM.t2Space
  obtain ⟨c₀⟩ := Weights.exists_chartedSpace_double hside hM fun p =>
    (Weights.height_eq_zero_iff_of_nonneg hside).trans (hb p)
  set Q := P.double hP hside
  obtain ⟨cX, hcX, -, hchart⟩ := Q.exists_smoothStructure Prod.snd
  clear c₀
  let := cX
  set ι := W.toDouble hside 1 (by decide)
  -- the copy of the manifold is a smooth domain
  have hdom : ∀ p, range ι ∈ 𝓝 (ι p) ∨ ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (W.Double side),
      ι p ∈ φ.source ∧ ∀ q ∈ φ.source, q ∈ range ι ↔ 0 ≤ φ q 0 := fun p => by
    rw [Weights.range_toDouble_one]
    have hp : 0 ≤ (ι p).1.2 := (Set.ext_iff.1 (Weights.range_toDouble_one hside) _).1 ⟨p, rfl⟩
    rcases hp.lt_or_eq with h | h
    · refine Or.inl (mem_of_superset (IsOpen.mem_nhds (isOpen_lt continuous_const
        (continuous_snd.comp continuous_subtype_val)) h) fun q hq => ?_)
      exact le_of_lt (show (0 : ℝ) < q.1.2 from hq)
    · obtain ⟨φ, hφ, hpφ, -, hsign⟩ := hchart (ι p)
      refine Or.inr ⟨φ, IsManifold.subset_maximalAtlas hφ, hpφ, fun q hq => ?_⟩
      have hs := hsign (P.isSided_double hP hside)
        ((Weights.height_double hside _).trans h.symm) q hq
      rw [Weights.height_double] at hs
      rw [mem_ofPred_eq, ← sign_nonneg_iff, ← hs, sign_nonneg_iff]
  obtain ⟨cs, hcs, hext⟩ :=
    exists_halfSpaceAtlas (Weights.isClosedEmbedding_toDouble hside _).isEmbedding hdom
  let := cs
  refine ⟨cs, hcs, fun s hs x hxs => ?_⟩
  -- a tetrahedron of the double over the simplex, and its weights as affine functions
  obtain ⟨t, ht, hst, htc⟩ :=
    Q.exists_tetrahedron (s := s.image (Weights.liftVertex side 1))
      ⟨s, hWf.symm ▸ hs, 1, by decide, rfl⟩
  have hlift : ∀ u : s, Weights.liftVertex side 1 (u : E) ∈ t := fun u =>
    hst (Finset.mem_image_of_mem _ u.2)
  obtain ⟨A', hA', hdir⟩ := exists_affineWeights hs
  let L : (s → ℝ) →L[ℝ] (t → ℝ) := ∑ u : s,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : s => ℝ) u).smulRight
      (Pi.single ⟨_, hlift u⟩ (1 : ℝ))
  have hL : ∀ b e, L b e = ∑ u : s, if e = (⟨_, hlift u⟩ : t) then b u else 0 := fun b e => by
    simp [L, Pi.single_apply]
  let A : E →ᴬ[ℝ] (t → ℝ) := L.toContinuousAffineMap.comp A'
  have hA : ∀ y ∈ convexHull ℝ (s : Set E),
      (W.double hside).wt t (ι (f y)) = A y ∧ ι (f y) ∈ (W.double hside).closedFace t := by
    intro y hy
    have hyR := R.convexHull_subset_space hs hy
    have hcar : W.carrier (f y) ⊆ s := fun u hu => by
      by_contra hus
      have := W.mem_carrier.1 hu
      rw [hWw u y hyR, (bary_spec hs hy).2.1 u hus] at this
      exact lt_irrefl _ this
    have hcar' := Weights.carrier_double_toDouble (W := W) hside (f y)
    refine ⟨funext fun e => ?_, ?_⟩
    · show (W.double hside).weight e (ι (f y)) = L (A' y) e
      rw [hL]
      by_cases he : ∃ u : s, e = (⟨_, hlift u⟩ : t)
      · obtain ⟨u, rfl⟩ := he
        rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _) fun u' _ hne => if_neg fun h =>
          hne (Subtype.ext (Weights.liftVertex_injective 1 (Subtype.mk.inj h)).symm), if_pos rfl,
          hA' y hy u, ← hWw u y hyR]
        exact Weights.weight_double_toDouble hside _ _
      · push Not at he
        rw [Finset.sum_eq_zero fun u _ => if_neg (he u), Weights.weight_eq_zero]
        intro hec
        rw [show (W.double hside).carrier (ι (f y)) = _ from hcar'] at hec
        obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 hec
        exact he ⟨u, hcar hu⟩ (Subtype.ext hue.symm)
    · show (W.double hside).carrier (ι (f y)) ⊆ t
      rw [show (W.double hside).carrier (ι (f y)) = _ from hcar']
      exact (Finset.image_subset_image hcar).trans hst
  -- the chart of the manifold and a chart regular on the tetrahedron
  obtain ⟨φ, hφ, h, hpφ, hh, hhinj, hφext⟩ := hext (f x)
  obtain ⟨χ, hχ, hpχ, hreg, -⟩ := hchart (ι (f x))
  obtain ⟨G, hGev, hGinj, hGe⟩ := hreg t ht htc (hA x hxs).2
  rw [(hA x hxs).1] at hGev hGinj
  have hGx : G (A x) = χ (ι (f x)) := by
    rw [← (hA x hxs).1]
    exact (hGe.self_of_nhdsWithin (hA x hxs).2).symm
  obtain ⟨B, hB, hBinj⟩ := isC1Atlas_maximalAtlas.strict_change χ
    (IsManifold.subset_maximalAtlas hχ) φ hφ _ hpχ hpφ
  set T := χ.symm.trans φ
  have hTs : χ (ι (f x)) ∈ T.source :=
    ⟨χ.map_source hpχ, show χ.symm _ ∈ φ.source by rwa [χ.left_inv hpχ]⟩
  have hT : ∀ z ∈ T.source, ContDiffAt ℝ ∞ T z := fun z hz => by
    have h := (mem_groupoid_of_pregroupoid.1 (IsManifold.compatible_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hχ) hφ)).1
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, range_id, inter_univ, preimage_id_eq, id_eq] at h
    exact h.contDiffAt (T.open_source.mem_nhds hz)
  let g : E → EuclideanSpace ℝ (Fin 3) := fun y => h (T (G (A y)))
  have hsmooth : ∀ᶠ y in 𝓝 (x : E), ContDiffAt ℝ ∞ g y := by
    have hGA : Tendsto (fun y => G (A y)) (𝓝 (x : E)) (𝓝 (χ (ι (f x)))) := by
      rw [← hGx]
      exact hGev.self_of_nhds.continuousAt.tendsto.comp A.continuous.continuousAt
    filter_upwards [A.continuous.continuousAt.eventually hGev,
      hGA.eventually (T.open_source.mem_nhds hTs)] with y hy hyT
    exact hh.contDiffAt.comp y ((hT _ hyT).comp y (hy.comp y A.contDiff.contDiffAt))
  have hnear : ∀ᶠ y in 𝓝[convexHull ℝ (s : Set E)] (x : E),
      ι (f y) ∈ χ.source ∩ φ.source ∧ χ (ι (f y)) = G (A y) := by
    have htend : Tendsto (fun y => ι (f y)) (𝓝[convexHull ℝ (s : Set E)] (x : E))
        (𝓝[(W.double hside).closedFace t] ι (f x)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Weights.continuous_toDouble hside _).continuousAt.tendsto.comp
        (hcont s hs x hxs), eventually_nhdsWithin_of_forall fun y hy => (hA y hy).2⟩
    filter_upwards [htend.eventually (nhdsWithin_le_nhds
        ((χ.open_source.inter φ.open_source).mem_nhds ⟨hpχ, hpφ⟩)),
      htend.eventually hGe, self_mem_nhdsWithin] with y h1 h2 h3
    exact ⟨h1, by rw [h2, (hA y h3).1]⟩
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
  refine ⟨g, U ∩ {y | ContDiffAt ℝ ∞ g y}, Filter.inter_mem hU hsmooth,
    fun y hy => (show ContDiffAt ℝ ∞ g y from hy.2).contDiffWithinAt, fun y hy => ?_,
    fun v hv h0 => ?_⟩
  · obtain ⟨⟨hyχ, hyφ⟩, hye⟩ := hUs ⟨hy.1.1, hy.2⟩
    obtain ⟨h1, h2⟩ := hφext (f y) hyφ
    refine ⟨h1, (h2.trans ?_).symm⟩
    show h (φ (ι (f y))) = h (φ (χ.symm (G (A y))))
    rw [← hye, χ.left_inv hyχ]
  · -- the differential is injective on the directions of the simplex
    have hderiv : HasFDerivAt g (((fderiv ℝ h (φ (ι (f x)))).comp B).comp
        ((fderiv ℝ G (A x)).comp A.contLinear)) (x : E) := by
      have hT' : HasFDerivAt T B (G (A x)) := hGx ▸ hB.hasFDerivAt
      have hh' : HasFDerivAt h (fderiv ℝ h (φ (ι (f x)))) (T (G (A x))) := by
        rw [show T (G (A x)) = φ (ι (f x)) by
          rw [hGx]
          show φ (χ.symm (χ (ι (f x)))) = _
          rw [χ.left_inv hpχ]]
        exact (hh.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hout := hh'.comp (G (A x)) hT'
      have hin := (hGev.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (x : E)
        (A.hasFDerivAt (x := (x : E)))
      have hgd := hout.comp (x : E) hin
      exact hgd
    rw [hderiv.fderiv] at h0
    have h1 : fderiv ℝ G (A x) (A.contLinear v) = 0 := by
      refine hBinj (hhinj (φ (ι (f x))) ?_)
      simpa using h0
    obtain ⟨hsum, hrep⟩ := hdir v hv
    have hval : A.contLinear v = L (A'.contLinear v) := rfl
    have hd := hGinj (A.contLinear v) ?_ h1
    · rw [← hrep]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hu := congrFun (hval ▸ hd) ⟨_, hlift u⟩
      rw [hL, Finset.sum_eq_single_of_mem u (Finset.mem_univ _) fun u' _ hne => if_neg fun h =>
          hne (Subtype.ext (Weights.liftVertex_injective 1 (Subtype.mk.inj h)).symm),
        if_pos rfl] at hu
      rw [hu, Pi.zero_apply, zero_smul]
    · rw [hval]
      simp_rw [hL]
      rw [Finset.sum_comm]
      simpa using hsum

/-- Every triangulation of a 3-manifold, possibly with boundary, has a compatible smooth
structure. -/
theorem exists_compatibleSmoothing {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (T : SpaceTriangulation M E) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) M,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ M ∧ T.IsCompatibleSmoothing (𝓡∂ 3) := by
  classical
  rcases isEmpty_or_nonempty M with hemp | hne
  · obtain ⟨cs, hcs⟩ := exists_smoothStructure_halfSpace hM
    let := cs
    have hK : ∀ s ∈ T.complex.faces, False := fun s hs => by
      obtain ⟨v, hv⟩ := T.complex.nonempty_of_mem_faces hs
      exact hemp.elim
        (T.homeo ⟨v, T.complex.convexHull_subset_space hs (subset_convexHull ℝ _ hv)⟩)
    exact ⟨cs, hcs, E, inferInstance, inferInstance, T, fun s hs => (hK s hs).elim,
      ⟨T.complex, rfl, fun s hs => (hK s hs).elim, fun s hs => (hK s hs).elim,
        fun s hs => (hK s hs).elim⟩,
      ⟨T.complex, rfl, fun s hs => (hK s hs).elim, fun s hs => (hK s hs).elim,
        fun s hs => (hK s hs).elim⟩⟩
  have := hM.t2Space
  have := hM.secondCountableTopology
  have := hM.toOther.locallyCompactSpace
  obtain ⟨f, hbij, hcont, hfin, hfx⟩ := T.exists_map
  obtain ⟨R, W, P, side, hR, hWf, hWw, hP, hside, hb⟩ :=
    exists_vertexMaps hbij hcont hfin hM.toOther.exists_chart
  have hbijR : BijOn f R.space univ := hR.1.symm ▸ hbij
  have hcontR : ∀ σ ∈ R.faces, ContinuousOn f (convexHull ℝ (σ : Set E)) := fun σ hσ => by
    obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
    exact (hcont s hs).mono hσs
  have hfinR : ∀ C : Set M, IsCompact C →
      {s ∈ R.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite :=
    fun C hC => finite_meet_of_isSubdivisionOf hR hfin hC
  -- the subdivision as a triangulation
  have hne' : Nonempty R.Polyhedron := hne.map fun p =>
    (⟨_, (hbijR.surjOn (mem_univ p)).choose_spec.1⟩ : R.space)
  let mk : E → R.Polyhedron := fun y =>
    if hy : y ∈ R.space then (⟨y, hy⟩ : R.space) else Classical.arbitrary _
  have hmk : ∀ y (hy : y ∈ R.space), mk y = (⟨y, hy⟩ : R.space) := fun y hy => dif_pos hy
  let S : SpaceTriangulation M E :=
    { complex := R
      homeo :=
        { toFun := fun y => f (Subtype.val (y : R.space))
          invFun := fun p => mk (invFunOn f R.space p)
          left_inv := fun y =>
            (congrArg mk (hbijR.injOn.leftInvOn_invFunOn (Subtype.prop (y : R.space)))).trans
              (hmk _ (Subtype.prop (y : R.space)))
          right_inv := fun p => (congrArg (fun z : R.space => f z.1)
            (hmk _ (invFunOn_mem (hbijR.surjOn (mem_univ p))))).trans
              (invFunOn_eq (hbijR.surjOn (mem_univ p)))
          continuous_toFun := continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2
            (continuousOn_iff_continuous_domRestrict.1 (hcontR _ s.2))
          continuous_invFun := continuous_comp_invFunOn hbijR hcontR hfinR fun s hs => by
            rw [continuousOn_iff_continuous_domRestrict]
            exact (continuous_iSup_rng (i := (⟨s, hs⟩ : R.faces)) continuous_coinduced_rng).congr
              fun y => (hmk _ (R.convexHull_subset_space hs y.2)).symm } }
  obtain ⟨cs, hcs, himm⟩ :=
    P.exists_smoothStructure_halfSpace_immersion hM hcontR hWf hWw hP hside hb
  let := cs
  -- the comparison with the given triangulation is the identity of the polyhedron
  set e : T.complex.space ≃ R.space := T.homeo.toEquiv.trans S.homeo.symm.toEquiv
  have hcoe : ∀ y : T.complex.space, (e y : E) = y := fun y => by
    have h : e y = ⟨y.1, hR.1.ge y.2⟩ := e.symm.injective <| by
      rw [e.symm_apply_apply]
      exact (T.homeo.symm_apply_apply y).symm.trans (congrArg T.homeo.symm (hfx y).symm)
    rw [h]
  have hcoe' : ∀ y : R.space, (e.symm y : E) = y := fun y => by
    rw [← hcoe (e.symm y), e.apply_symm_apply]
  refine ⟨cs, hcs, E, inferInstance, inferInstance, S, himm,
    ⟨R, hR.1, fun s hs => ?_, hR.2.2,
      fun s hs => ⟨s, hs, AffineMap.id ℝ E, fun y hy => ⟨hcoe _, hy⟩⟩⟩,
    ⟨R, rfl, fun s hs => ⟨s, hs, AffineMap.id ℝ E, fun y hy => ⟨rfl, hy⟩⟩,
      fun t ht => t.powerset.finite_toSet.subset fun s hs =>
        Finset.mem_powerset.2 (SimplicialComplex.subset_of_convexHull_subset hs.1 ht hs.2),
      fun s hs => ?_⟩⟩
  · obtain ⟨t, ht, hst⟩ := hR.2.1 s hs
    exact ⟨t, ht, AffineMap.id ℝ E, fun y hy => ⟨rfl, hst hy⟩⟩
  · obtain ⟨t, ht, hst⟩ := hR.2.1 s hs
    exact ⟨t, ht, AffineMap.id ℝ E, fun y hy => ⟨hcoe' _, hst hy⟩⟩

end Manifold3

end
