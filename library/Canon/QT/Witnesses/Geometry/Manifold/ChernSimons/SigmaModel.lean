import Canon.Geometry.Manifold.ChernSimons.SigmaModel

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.ChernSimons.SigmaModel

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

section Boundary

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T]

theorem infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of the target of a boundary chart is interior for the chart iff it is interior in the
half-space. -/
theorem mem_interior_target_iff (x : S) {w : 𝔼} (hw : w ∈ (extChartAt (𝓡∂ 2) x).target) :
    w ∈ interior (extChartAt (𝓡∂ 2) x).target ↔ w ∈ interior (range (𝓡∂ 2)) := by
  refine ⟨fun h => interior_mono (extChartAt_target_subset_range x) h, fun h => ?_⟩
  rw [mem_interior_iff_mem_nhds] at h ⊢
  have h' := extChartAt_target_mem_nhdsWithin_of_mem (I := 𝓡∂ 2) hw
  rwa [nhdsWithin_eq_nhds.2 h] at h'

/-- In the chart at `x`, a point `z` of the chart's source is interior iff its first coordinate
is positive. -/
theorem isInteriorPoint_iff_pos (x : S) {z : S}
    (hz : z ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    (𝓡∂ 2).IsInteriorPoint z ↔ 0 < extChartAt (𝓡∂ 2) x z 0 := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas infty_ne_zero (chart_mem_atlas _ x) hz]
  change extChartAt (𝓡∂ 2) x z ∈ interior (extChartAt (𝓡∂ 2) x).target ↔ _
  rw [mem_interior_target_iff x ((extChartAt (𝓡∂ 2) x).map_source (by simpa using hz)),
    interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem nonneg_extChartAt (x z : S) : 0 ≤ extChartAt (𝓡∂ 2) x z 0 := by
  have : extChartAt (𝓡∂ 2) x z ∈ range (𝓡∂ 2) := by
    rw [extChartAt_coe]; exact mem_range_self _
  rw [range_modelWithCornersEuclideanHalfSpace] at this
  exact this

theorem mdifferentiableAt_of_isPreserving {o : HQFT.ManifoldOrientation (𝓡∂ 2) S}
    {o' : HQFT.ManifoldOrientation (𝓡∂ 2) T} {i : S → T} (h : o.IsPreserving o' i) (x : S) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) i x ∧
      Bijective (show 𝔼 →L[ℝ] 𝔼 from mfderiv (𝓡∂ 2) (𝓡∂ 2) i x) := by
  have hx := h x
  have hdet : LinearMap.det (show 𝔼 →L[ℝ] 𝔼 from mfderiv (𝓡∂ 2) (𝓡∂ 2) i x).toLinearMap ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hx
    exact lt_irrefl _ hx
  refine ⟨?_, ?_⟩
  · by_contra hd
    apply hdet
    rw [show (show 𝔼 →L[ℝ] 𝔼 from mfderiv (𝓡∂ 2) (𝓡∂ 2) i x) = 0 from
      mfderiv_zero_of_not_mdifferentiableAt hd]
    simp
  · have hu := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    exact (Module.End.isUnit_iff _).1 hu

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ T] in
/-- Reverse boundary preservation: an open embedding with invertible derivative at `x` sends `x`
to an interior point only if `x` is interior. -/
theorem isInteriorPoint_of_image {i : S → T} (hi : IsOpenEmbedding i) (x : S)
    (hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) i x)
    (hD : Bijective (show 𝔼 →L[ℝ] 𝔼 from mfderiv (𝓡∂ 2) (𝓡∂ 2) i x))
    (hx : (𝓡∂ 2).IsInteriorPoint (i x)) : (𝓡∂ 2).IsInteriorPoint x := by
  have : Nonempty S := ⟨x⟩
  set e := hi.toOpenPartialHomeomorph i
  set D : 𝔼 →L[ℝ] 𝔼 := mfderiv (𝓡∂ 2) (𝓡∂ 2) i x
  let De : 𝔼 ≃L[ℝ] 𝔼 := (LinearEquiv.ofBijective D.toLinearMap hD).toContinuousLinearEquiv
  have hDe : (De : 𝔼 →L[ℝ] 𝔼) = D := by ext v; rfl
  set p := extChartAt (𝓡∂ 2) (i x) (i x)
  set q := extChartAt (𝓡∂ 2) x x
  let f := writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) x i
  let g : 𝔼 → 𝔼 := extChartAt (𝓡∂ 2) x ∘ e.symm ∘ (extChartAt (𝓡∂ 2) (i x)).symm
  have hp : p ∈ interior (range (𝓡∂ 2)) := hx
  have hpn : range (𝓡∂ 2) ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
  have hsymm : (extChartAt (𝓡∂ 2) (i x)).symm p = i x := extChartAt_to_inv _
  have hex : e.symm (i x) = x := hi.toOpenPartialHomeomorph_left_inv
  have hgp : g p = q := by simp only [g, comp_apply, hsymm, hex]; rfl
  have hcont1 : ContinuousAt (e.symm ∘ (extChartAt (𝓡∂ 2) (i x)).symm) p := by
    refine ContinuousAt.comp ?_ (continuousAt_extChartAt_symm _)
    rw [hsymm]
    exact e.continuousAt_symm (by simp [e])
  have hcont : ContinuousAt g p := by
    refine ContinuousAt.comp ?_ hcont1
    simp only [comp_apply, hsymm, hex]
    exact continuousAt_extChartAt x
  have hfd : HasFDerivWithinAt f (De : 𝔼 →L[ℝ] 𝔼) (range (𝓡∂ 2)) (g p) := by
    rw [hDe, hgp]
    exact hd.hasMFDerivAt.2
  have hg : Tendsto g (𝓝[univ] p) (𝓝[range (𝓡∂ 2)] (g p)) := by
    rw [nhdsWithin_univ]
    refine tendsto_nhdsWithin_iff.2 ⟨hcont, Eventually.of_forall fun y => ?_⟩
    simp only [g, comp_apply, extChartAt_coe]
    exact mem_range_self _
  have hfg : ∀ᶠ y in 𝓝[univ] p, f (g y) = y := by
    rw [nhdsWithin_univ]
    have h1 : (extChartAt (𝓡∂ 2) (i x)).target ∈ 𝓝 p := by
      rw [← nhdsWithin_eq_nhds.2 hpn]; exact extChartAt_target_mem_nhdsWithin _
    have h2 : ∀ᶠ y in 𝓝 p, (extChartAt (𝓡∂ 2) (i x)).symm y ∈ range i := by
      refine (continuousAt_extChartAt_symm (I := 𝓡∂ 2) (i x)).preimage_mem_nhds ?_
      rw [hsymm]; exact hi.isOpen_range.mem_nhds (mem_range_self x)
    have h3 : ∀ᶠ y in 𝓝 p, e.symm ((extChartAt (𝓡∂ 2) (i x)).symm y) ∈
        (extChartAt (𝓡∂ 2) x).source := by
      refine hcont1.preimage_mem_nhds ?_
      simp only [comp_apply, hsymm, hex]
      exact extChartAt_source_mem_nhds x
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    simp only [f, g, writtenInExtChartAt, comp_apply]
    rw [(extChartAt (𝓡∂ 2) x).left_inv hy3]
    have : i (e.symm ((extChartAt (𝓡∂ 2) (i x)).symm y)) = (extChartAt (𝓡∂ 2) (i x)).symm y :=
      IsOpenEmbedding.toOpenPartialHomeomorph_right_inv i hi hy2
    rw [this, (extChartAt (𝓡∂ 2) (i x)).right_inv hy1]
  have hgd := (hfd.of_local_left_inverse hg (mem_univ p) hfg)
  rw [hasFDerivWithinAt_univ] at hgd
  have hmem := hgd.differentiableAt.mem_interior_convex_of_surjective_fderiv univ_mem
    (𝓡∂ 2).convex_range (𝓡∂ 2).isClosed_range (𝓡∂ 2).nonempty_interior
    (fun y _ => by simp only [g, comp_apply, extChartAt_coe]; exact mem_range_self _)
    (by rw [hgd.fderiv]; exact De.symm.surjective)
  rw [hgp] at hmem
  exact hmem

/-- Orientation preserving open embeddings preserve interior points, in both directions. -/
theorem isInteriorPoint_iff_of_isPreserving {o : HQFT.ManifoldOrientation (𝓡∂ 2) S}
    {o' : HQFT.ManifoldOrientation (𝓡∂ 2) T} {i : S → T} (hi : IsOpenEmbedding i)
    (h : o.IsPreserving o' i) (x : S) :
    (𝓡∂ 2).IsInteriorPoint (i x) ↔ (𝓡∂ 2).IsInteriorPoint x := by
  obtain ⟨hd, hD⟩ := mdifferentiableAt_of_isPreserving h x
  exact ⟨isInteriorPoint_of_image hi x hd hD,
    fun hx => hd.isInteriorPoint_of_surjective_mfderiv hD.2 hx⟩

theorem mem_boundary_iff_of_isPreserving {o : HQFT.ManifoldOrientation (𝓡∂ 2) S}
    {o' : HQFT.ManifoldOrientation (𝓡∂ 2) T} {i : S → T} (hi : IsOpenEmbedding i)
    (h : o.IsPreserving o' i) (x : S) :
    i x ∈ (𝓡∂ 2).boundary T ↔ x ∈ (𝓡∂ 2).boundary S := by
  rw [← (𝓡∂ 2).compl_interior, ← (𝓡∂ 2).compl_interior]
  exact not_congr (isInteriorPoint_iff_of_isPreserving hi h x)

/-- Every boundary point has a preconnected neighbourhood in the boundary. -/
theorem exists_isPreconnected_nhds (x : (𝓡∂ 2).boundary S) :
    ∃ N ∈ 𝓝 x, IsPreconnected N := by
  set φ := extChartAt (𝓡∂ 2) (x : S)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) (x : S))
  let L : Set 𝔼 := Metric.ball (φ x) r ∩ {y | y 0 = 0}
  have hLt : L ⊆ φ.target := fun y hy => hsub ⟨hy.1, by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_eq hy.2.symm⟩
  have hLc : Convex ℝ L := (convex_ball _ _).inter
    ((convex_singleton (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
  have hN0 : IsPreconnected (φ.symm '' L) :=
    hLc.isPreconnected.image _ ((continuousOn_extChartAt_symm (x : S)).mono hLt)
  have hN0b : φ.symm '' L ⊆ (𝓡∂ 2).boundary S := by
    rintro _ ⟨y, hy, rfl⟩
    have hs : φ.symm y ∈ (chartAt (EuclideanHalfSpace 2) (x : S)).source := by
      rw [← extChartAt_source (I := 𝓡∂ 2)]; exact φ.map_target (hLt hy)
    rw [← (𝓡∂ 2).compl_interior]
    change ¬ (𝓡∂ 2).IsInteriorPoint _
    rw [isInteriorPoint_iff_pos (x : S) hs, φ.right_inv (hLt hy), hy.2]
    exact lt_irrefl 0
  refine ⟨Subtype.val ⁻¹' (φ.symm '' L), ?_, ?_⟩
  · have hW : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ x) r) :=
      isOpen_extChartAt_preimage' (x : S) Metric.isOpen_ball
    refine Filter.mem_of_superset ((hW.preimage continuous_subtype_val).mem_nhds
      ⟨mem_extChartAt_source (x : S), Metric.mem_ball_self hr⟩) ?_
    rintro z ⟨hz1, hz2⟩
    refine ⟨φ z, ⟨hz2, ?_⟩, φ.left_inv hz1⟩
    have hzs : (z : S) ∈ (chartAt (EuclideanHalfSpace 2) (x : S)).source := by
      rwa [← extChartAt_source (I := 𝓡∂ 2)]
    have hnot : ¬ (𝓡∂ 2).IsInteriorPoint (z : S) := fun h =>
      Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary h z.2
    rw [isInteriorPoint_iff_pos (x : S) hzs, not_lt] at hnot
    exact le_antisymm hnot (nonneg_extChartAt _ _)
  · apply IsInducing.subtypeVal.isPreconnected_image.1
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hN0b]

theorem isOpen_connectedComponent_boundary (x : (𝓡∂ 2).boundary S) :
    IsOpen (connectedComponent x) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  rw [connectedComponent_eq hy]
  obtain ⟨N, hN, hNc⟩ := exists_isPreconnected_nhds y
  exact Filter.mem_of_superset hN (hNc.subset_connectedComponent (mem_of_mem_nhds hN))

/-- A compact surface has finitely many boundary circles. -/
theorem finite_connectedComponents_boundary [CompactSpace S] :
    Finite (ConnectedComponents ((𝓡∂ 2).boundary S)) := by
  have : CompactSpace ((𝓡∂ 2).boundary S) :=
    isCompact_iff_compactSpace.1 ((𝓡∂ 2).isClosed_boundary infty_ne_zero).isCompact
  have : DiscreteTopology (ConnectedComponents ((𝓡∂ 2).boundary S)) :=
    ConnectedComponents.discreteTopology_iff.2 isOpen_connectedComponent_boundary
  exact finite_of_compact_of_discrete

/-- A homeomorphism induces a bijection of connected components. -/
def connectedComponentsEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y :=
  (h.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
    rw [show h ⁻¹' {y} = {h.symm y} by ext z; simp [h.eq_symm_apply]]
    exact isConnected_singleton).toEquiv

/-- The boundary of `S` is homeomorphic, through an orientation preserving open embedding
`i : S → T`, to the part of the boundary of `T` lying in the image of `i`. -/
def boundaryHomeomorph {o : HQFT.ManifoldOrientation (𝓡∂ 2) S}
    {o' : HQFT.ManifoldOrientation (𝓡∂ 2) T} {i : S → T} (hi : IsOpenEmbedding i)
    (h : o.IsPreserving o' i) :
    (𝓡∂ 2).boundary S ≃ₜ (Subtype.val ⁻¹' range i : Set ((𝓡∂ 2).boundary T)) :=
  IsEmbedding.toHomeomorphOfSurjective
    (f := fun z => ⟨⟨i z, (mem_boundary_iff_of_isPreserving hi h z).2 z.2⟩, mem_range_self _⟩)
    ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).of_comp_iff.1
      (hi.isEmbedding.comp IsEmbedding.subtypeVal))
    (by
      rintro ⟨⟨w, hw⟩, hz⟩
      obtain ⟨z, rfl⟩ : ∃ z, i z = w := hz
      exact ⟨⟨z, (mem_boundary_iff_of_isPreserving hi h z).1 hw⟩, rfl⟩)

end Boundary

variable (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The number of boundary circles of a surface (the number of connected components of its
boundary). -/
def boundaryCount : ℕ :=
  Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S))

variable {S}

theorem boundaryCount_eq_zero (h : (𝓡∂ 2).boundary S = ∅) : boundaryCount S = 0 := by
  have : IsEmpty ((𝓡∂ 2).boundary S) := by rw [h]; infer_instance
  have : IsEmpty (ConnectedComponents ((𝓡∂ 2).boundary S)) :=
    ⟨fun c => by obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c; exact isEmptyElim x⟩
  exact Nat.card_of_isEmpty

/-- Additivity of the number of boundary circles over oriented disjoint unions. -/
theorem boundaryCount_add [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
    [IsManifold (𝓡∂ 2) ∞ S'] [CompactSpace S']
    {S'' : Type*} [TopologicalSpace S''] [ChartedSpace (EuclideanHalfSpace 2) S'']
    [IsManifold (𝓡∂ 2) ∞ S'']
    {o : HQFT.ManifoldOrientation (𝓡∂ 2) S} {o' : HQFT.ManifoldOrientation (𝓡∂ 2) S'}
    {o'' : HQFT.ManifoldOrientation (𝓡∂ 2) S''} {i : S → S''} {i' : S' → S''}
    (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i') (hio : o.IsPreserving o'' i)
    (hio' : o'.IsPreserving o'' i') (hc : IsCompl (range i) (range i')) :
    boundaryCount S'' = boundaryCount S + boundaryCount S' := by
  let U : Bool → Set ((𝓡∂ 2).boundary S'') :=
    fun b => Subtype.val ⁻¹' cond b (range i) (range i')
  have hcl : ∀ b, IsClopen (cond b (range i) (range i')) := by
    rintro (_ | _)
    · refine ⟨?_, hi'.isOpen_range⟩
      show IsClosed (range i')
      rw [← hc.compl_eq]; exact hi.isOpen_range.isClosed_compl
    · refine ⟨?_, hi.isOpen_range⟩
      show IsClosed (range i)
      rw [← hc.symm.compl_eq]; exact hi'.isOpen_range.isClosed_compl
  have hclopen : ∀ b, IsClopen (U b) := fun b => (hcl b).preimage continuous_subtype_val
  have hdisj : Pairwise (Disjoint on U) := by
    rintro (_ | _) (_ | _) hb
    · exact absurd rfl hb
    · exact hc.disjoint.symm.preimage _
    · exact hc.disjoint.preimage _
    · exact absurd rfl hb
  have hunion : ⋃ b, U b = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    have : (z : S'') ∈ range i ∪ range i' := by
      have h : (z : S'') ∈ (⊤ : Set S'') := trivial
      rwa [← hc.sup_eq_top] at h
    rcases this with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  let e := ConnectedComponents.equivOfIsClopen hclopen hdisj hunion
  let e1 : ConnectedComponents ((𝓡∂ 2).boundary S) ≃ ConnectedComponents (U true) :=
    connectedComponentsEquiv (boundaryHomeomorph hi hio)
  let e2 : ConnectedComponents ((𝓡∂ 2).boundary S') ≃ ConnectedComponents (U false) :=
    connectedComponentsEquiv (boundaryHomeomorph hi' hio')
  have := finite_connectedComponents_boundary (S := S)
  have := finite_connectedComponents_boundary (S := S')
  have : ∀ b, Finite (ConnectedComponents (U b)) := by
    rintro (_ | _)
    · exact Finite.of_equiv _ e2
    · exact Finite.of_equiv _ e1
  rw [boundaryCount, Nat.card_congr e, Nat.card_sigma, Fintype.sum_bool, boundaryCount,
    boundaryCount, Nat.card_congr e1, Nat.card_congr e2]

universe u v

/-- The boundary-circle action `I_α(Σ, X) = (number of boundary circles of Σ) • α ∈ ℝ/ℤ`, a
topological action of strings in any target `M`. -/
def boundaryCircleAction (M : Type v) [TopologicalSpace M] (α : AddCircle (1 : ℝ)) :
    WorldsheetTopologicalAction.{u} M where
  toFun S _ _ _ _ _ _ _ := boundaryCount S • α
  homotopic := by intros; rfl
  add := by
    intro S _ _ _ _ _ o S' _ _ _ _ _ o' S'' _ _ _ _ _ o'' i i' X'' hi hi' hio hio' hc
    rw [boundaryCount_add hi hi' hio hio' hc, add_nsmul]
  eq_zero := by
    intro S _ _ _ _ _ o X Y _ _ _ _ _ oY j Xhat hS _ _ _ _ _
    rw [boundaryCount_eq_zero hS, zero_nsmul]

namespace AnnuliModel

/-- The left end `1` or `1/2` of a chart window `(a, a + 1)` on the unit circle. -/
noncomputable def torusWindow (b : Bool) : ℝ := if b then 1 / 2 else 1

/-- Chart windows start at `1/2` or later. -/
theorem half_le_torusWindow (b : Bool) : 1 / 2 ≤ torusWindow b := by
  cases b <;> norm_num [torusWindow]

/-- The window used at a point of the circle (avoiding the point `1 = 0`). -/
noncomputable def torusPick (t : UnitAddCircle) : Bool := by
  classical exact decide (t = ((1 : ℝ) : UnitAddCircle))

/-- A point of the circle avoids the end of its chosen window. -/
theorem ne_torusWindow_torusPick (t : UnitAddCircle) :
    t ≠ ((torusWindow (torusPick t) : ℝ) : UnitAddCircle) := by
  classical
  by_cases h : t = ((1 : ℝ) : UnitAddCircle)
  · have hp : torusPick t = true := by simp [torusPick, h]
    rw [hp, h, torusWindow, if_pos rfl]
    intro h'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2)
      (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)).1 h'
    norm_num at this
  · have hp : torusPick t = false := by simp [torusPick, h]
    rw [hp, torusWindow, if_neg Bool.false_ne_true]
    exact h

/-- The circle chart reads `u` as `toIcoMod 1 a u`. -/
theorem circle_symm_coe (a u : ℝ) :
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm (u : UnitAddCircle) =
      toIcoMod one_pos a u := rfl

/-- Three annuli `S¹ × [0, 1]`, indexed by `Fin 3`. -/
abbrev Annuli : Type := UnitAddCircle × (Fin 3 × Icc (0 : ℝ) 1)

/-- The sign of the end chart (`1` at `t = 0`, `-1` at `t = 1`). -/
def annSign (e : Bool) : ℝ := if e then -1 else 1

/-- The end of the annulus read by an end chart. -/
def annEnd (e : Bool) : ℝ := if e then 1 else 0

theorem annSign_mul_self (e : Bool) : annSign e * annSign e = 1 := by
  cases e <;> norm_num [annSign]

theorem annSign_mul_nonneg (e : Bool) (t : Icc (0 : ℝ) 1) :
    0 ≤ annSign e * ((t : ℝ) - annEnd e) := by
  obtain ⟨t, h0, h1⟩ := t
  cases e <;> simp [annSign, annEnd] <;> linarith

theorem annEnd_add_mem (e : Bool) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    annEnd e + annSign e * u ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [annSign, annEnd] <;> constructor <;> linarith

/-- The circle coordinate on the window `(a, a + 1)`. -/
noncomputable def circ (a : ℝ) (θ : UnitAddCircle) : ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm θ

theorem circ_mem {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    circ a θ ∈ Ioo a (a + 1) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_target (x := θ) h

theorem coe_circ {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    ((circ a θ : ℝ) : UnitAddCircle) = θ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).right_inv (x := θ) h

theorem circ_coe {a v : ℝ} (h : v ∈ Ioo a (a + 1)) : circ a (v : UnitAddCircle) = v :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).left_inv (x := v) h

theorem coe_ne_of_mem {a v : ℝ} (h : v ∈ Ioo a (a + 1)) :
    (v : UnitAddCircle) ≠ (a : UnitAddCircle) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_source (x := v) h

/-- The end chart of the annulus `k` on the circle window `w`, at the end `e`. -/
noncomputable def annulusChart (c : Bool × Fin 3 × Bool) :
    OpenPartialHomeomorph Annuli (EuclideanHalfSpace 2) where
  toFun p := ⟨WithLp.toLp 2 ![annSign c.2.2 * ((p.2.2 : ℝ) - annEnd c.2.2),
    annSign c.2.2 * circ (torusWindow c.1) p.1], by simpa using annSign_mul_nonneg c.2.2 p.2.2⟩
  invFun x := (((annSign c.2.2 * x.1 1 : ℝ) : UnitAddCircle),
    (c.2.1, projIcc 0 1 zero_le_one (annEnd c.2.2 + annSign c.2.2 * x.1 0)))
  source := {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧ p.2.1 = c.2.1 ∧
    annSign c.2.2 * ((p.2.2 : ℝ) - annEnd c.2.2) < 1}
  target := {x | x.1 0 < 1 ∧ annSign c.2.2 * x.1 1 ∈ Ioo (torusWindow c.1) (torusWindow c.1 + 1)}
  map_source' p hp := by
    refine ⟨by simpa using hp.2.2, ?_⟩
    simpa [← mul_assoc, annSign_mul_self] using circ_mem hp.1
  map_target' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    refine ⟨coe_ne_of_mem hx.2, rfl, ?_⟩
    rw [projIcc_of_mem _ (annEnd_add_mem c.2.2 h0 hx.1)]
    simpa [← mul_assoc, annSign_mul_self] using hx.1
  left_inv' p hp := by
    obtain ⟨θ, k, t⟩ := p
    obtain ⟨h1, rfl, -⟩ := hp
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simpa [← mul_assoc, annSign_mul_self] using coe_circ h1
    · have e : annEnd c.2.2 + annSign c.2.2 * (annSign c.2.2 * ((t : ℝ) - annEnd c.2.2)) = t := by
        rw [← mul_assoc, annSign_mul_self]; ring
      change projIcc 0 1 zero_le_one (annEnd c.2.2 + annSign c.2.2 *
        (annSign c.2.2 * ((t : ℝ) - annEnd c.2.2))) = t
      rw [e, projIcc_val]
  right_inv' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    apply Subtype.ext
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [projIcc_of_mem _ (annEnd_add_mem c.2.2 h0 hx.1)]
      simp only [add_sub_cancel_left, ← mul_assoc, annSign_mul_self, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [circ_coe hx.2, ← mul_assoc, annSign_mul_self, one_mul]
  open_source := by
    refine (isOpen_compl_singleton.preimage continuous_fst).inter
      (((isOpen_discrete {c.2.1}).preimage (continuous_fst.comp continuous_snd)).inter ?_)
    exact isOpen_lt (continuous_const.mul ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd)).sub continuous_const)) continuous_const
  open_target := by
    have c0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (continuous_subtype_val (p := fun x : EuclideanSpace ℝ (Fin 2) => 0 ≤ x 0))
    have c1 : Continuous fun x : EuclideanHalfSpace 2 => annSign c.2.2 * x.1 1 :=
      continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        continuous_subtype_val)
    exact (isOpen_lt c0 continuous_const).inter (isOpen_Ioo.preimage c1)
  continuousOn_toFun := by
    have hc : ContinuousOn (fun p : Annuli => circ (torusWindow c.1) p.1)
        {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧ p.2.1 = c.2.1 ∧
          annSign c.2.2 * ((p.2.2 : ℝ) - annEnd c.2.2) < 1} :=
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) _).continuousOn_invFun.comp
        continuous_fst.continuousOn fun p hp => hp.1
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => by
      fin_cases i
      · exact (continuous_const.mul ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd)).sub continuous_const)).continuousOn
      · exact continuousOn_const.mul hc)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ (continuous_const.prodMk ?_))
    · exact (AddCircle.continuous_mk' 1).comp (continuous_const.mul
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))
    · exact continuous_projIcc.comp (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)))

theorem annPick_lt_one {t : ℝ} (_h0 : 0 ≤ t) (_h1 : t ≤ 1) :
    annSign (decide (1 / 2 < t)) * (t - annEnd (decide (1 / 2 < t))) < 1 := by
  by_cases h : 1 / 2 < t
  · rw [decide_eq_true h]; simp only [annSign, annEnd, ↓reduceIte]; linarith
  · rw [decide_eq_false h]; simp only [annSign, annEnd, Bool.false_eq_true, ↓reduceIte]; linarith

theorem annPick_boundary {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ¬ 0 < annSign (decide (1 / 2 < t)) * (t - annEnd (decide (1 / 2 < t))) ↔ t = 0 ∨ t = 1 := by
  by_cases h : 1 / 2 < t
  · rw [decide_eq_true h]; simp only [annSign, annEnd, ↓reduceIte]
    constructor
    · intro h'; right; by_contra h''; exact h' (by have := lt_of_le_of_ne h1 h''; linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)
  · rw [decide_eq_false h]; simp only [annSign, annEnd, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h'; left; by_contra h''; exact h' (by have := lt_of_le_of_ne h0 (Ne.symm h''); linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)

/-- The chart used at a point of the annuli. -/
noncomputable def annPick (p : Annuli) : Bool × Fin 3 × Bool :=
  (torusPick p.1, p.2.1, decide (1 / 2 < (p.2.2 : ℝ)))

theorem mem_annulusChart_source (p : Annuli) : p ∈ (annulusChart (annPick p)).source := by
  exact ⟨ne_torusWindow_torusPick _, rfl, annPick_lt_one p.2.2.2.1 p.2.2.2.2⟩

/-- The annuli as a surface charted on the half-plane. -/
noncomputable instance : ChartedSpace (EuclideanHalfSpace 2) Annuli where
  atlas := Set.range annulusChart
  chartAt p := annulusChart (annPick p)
  mem_chart_source := mem_annulusChart_source
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- The boundary of the annuli is their two ends. -/
theorem mem_boundary_annuli (p : Annuli) :
    p ∈ (𝓡∂ 2).boundary Annuli ↔ (p.2.2 : ℝ) = 0 ∨ (p.2.2 : ℝ) = 1 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  change ¬ extChartAt (𝓡∂ 2) p p ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change ¬ 0 < annSign (decide (1 / 2 < (p.2.2 : ℝ))) *
    ((p.2.2 : ℝ) - annEnd (decide (1 / 2 < (p.2.2 : ℝ)))) ↔ _
  exact annPick_boundary p.2.2.2.1 p.2.2.2.2

/-- The transition maps of the annuli are locally `y ↦ ±y + c`. -/
theorem annulusChart_transition (i j : Bool × Fin 3 × Bool) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (𝓡∂ 2).symm ⁻¹' ((annulusChart i).symm ≫ₕ annulusChart j).source ∩
      range (𝓡∂ 2)) :
    ∃ c, ((𝓡∂ 2) ∘ ((annulusChart i).symm ≫ₕ annulusChart j) ∘ (𝓡∂ 2).symm) =ᶠ[𝓝[range (𝓡∂ 2)] x]
      fun y => (annSign j.2.2 * annSign i.2.2) • y + c := by
  obtain ⟨⟨hxt, hxs⟩, hxr⟩ := hx
  rw [range_modelWithCornersEuclideanHalfSpace] at hxr
  have hx0 : 0 ≤ x 0 := hxr
  have hx1 : max (x 0) 0 < 1 := hxt.1
  rw [max_eq_left hx0] at hx1
  have h2 : ((annSign i.2.2 * x 1 : ℝ) : UnitAddCircle) ≠ ((torusWindow j.1 : ℝ) : UnitAddCircle) :=
    hxs.1
  have e1 := eventuallyEq_toIcoDiv_nhds one_pos (torusWindow j.1)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h2)
  have c0 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (𝓝 x) (𝓝 (x 0)) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto x
  have c1 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => annSign i.2.2 * y 1) (𝓝 x)
      (𝓝 (annSign i.2.2 * x 1)) :=
    (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous).tendsto x
  refine ⟨WithLp.toLp 2 ![annSign j.2.2 * (annEnd i.2.2 - annEnd j.2.2),
    -(annSign j.2.2 * (toIcoDiv one_pos (torusWindow j.1) (annSign i.2.2 * x 1) : ℝ))], ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (c1.eventually e1),
    nhdsWithin_le_nhds (c0.eventually (gt_mem_nhds hx1))] with y hyr hy1 hy0
  have hyr' : 0 ≤ y 0 := by rw [range_modelWithCornersEuclideanHalfSpace] at hyr; exact hyr
  change (WithLp.toLp 2 ![annSign j.2.2 * ((projIcc 0 1 zero_le_one
    (annEnd i.2.2 + annSign i.2.2 * max (y 0) 0) : ℝ) - annEnd j.2.2),
    annSign j.2.2 * circ (torusWindow j.1) ((annSign i.2.2 * y 1 : ℝ) : UnitAddCircle)] :
      EuclideanSpace ℝ (Fin 2)) = _
  rw [max_eq_left hyr', projIcc_of_mem _ (annEnd_add_mem i.2.2 hyr' hy0), circ, circle_symm_coe,
    ← self_sub_toIcoDiv_zsmul, hy1]
  ext k
  fin_cases k <;> simp <;> ring

/-- The annuli are a smooth surface. -/
instance : IsManifold (𝓡∂ 2) ∞ Annuli :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    intro x hx
    obtain ⟨c, hc⟩ := annulusChart_transition i j hx
    exact (((contDiff_id.const_smul _).add contDiff_const).contDiffWithinAt.congr_of_eventuallyEq
      (hc.filter_mono (nhdsWithin_mono _ inter_subset_right)) (hc.eq_of_nhdsWithin hx.2))

/-- The change of charts of the annuli has derivative `±1`. -/
theorem tangentCoordChange_annuli {x y z : Annuli}
    (hx : z ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hy : z ∈ (chartAt (EuclideanHalfSpace 2) y).source) :
    tangentCoordChange (𝓡∂ 2) x y z =
      (annSign (annPick y).2.2 * annSign (annPick x).2.2) • ContinuousLinearMap.id ℝ _ := by
  have hp : extChartAt (𝓡∂ 2) x z ∈ (𝓡∂ 2).symm ⁻¹'
      ((chartAt (EuclideanHalfSpace 2) x).symm ≫ₕ chartAt (EuclideanHalfSpace 2) y).source ∩
        range (𝓡∂ 2) := by
    refine ⟨?_, mem_range_self _⟩
    simp only [extChartAt_coe, Function.comp_apply, ModelWithCorners.left_inv, mem_preimage,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨(chartAt _ x).map_source hx, by rw [mem_preimage, (chartAt _ x).left_inv hx]; exact hy⟩
  obtain ⟨c, hc⟩ := annulusChart_transition (annPick x) (annPick y) hp
  rw [tangentCoordChange_def]
  exact ((((hasFDerivAt_id _).const_smul _).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq
    hc (hc.eq_of_nhdsWithin hp.2)).fderivWithin ((𝓡∂ 2).uniqueDiffOn _ hp.2)

/-- The end (`false` at `t = 0`, `true` at `t = 1`) of a boundary point of the annuli. -/
noncomputable def annB (x : (𝓡∂ 2).boundary Annuli) : Bool := decide (1 / 2 < (x.1.2.2 : ℝ))

theorem annT (x : (𝓡∂ 2).boundary Annuli) : (x.1.2.2 : ℝ) = if annB x then 1 else 0 := by
  rcases (mem_boundary_annuli _).1 x.2 with h | h <;> norm_num [annB, h]

theorem continuous_annB : Continuous annB := by
  have ct : Continuous fun x : (𝓡∂ 2).boundary Annuli => (x.1.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  refine continuous_discrete_rng.2 fun b => ?_
  cases b
  · have : annB ⁻¹' {false} = {x | (x.1.2.2 : ℝ) < 1 / 2} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, annB, decide_eq_false_iff_not,
        not_lt]
      rcases (mem_boundary_annuli _).1 x.2 with h | h <;> rw [h] <;> norm_num
    rw [this]; exact isOpen_lt ct continuous_const
  · have : annB ⁻¹' {true} = {x | 1 / 2 < (x.1.2.2 : ℝ)} := by
      ext x; simp [annB]
    rw [this]; exact isOpen_lt continuous_const ct

theorem continuous_annK : Continuous fun x : (𝓡∂ 2).boundary Annuli => x.1.2.1 :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)

theorem boundary_ext {x y : (𝓡∂ 2).boundary Annuli} (h1 : x.1.1 = y.1.1) (h2 : x.1.2.1 = y.1.2.1)
    (h3 : annB x = annB y) : x = y :=
  Subtype.ext (Prod.ext h1 (Prod.ext h2 (Subtype.ext (by rw [annT x, annT y, h3]))))

/-- The point `(θ, k, b)` on the boundary of the annuli. -/
noncomputable def annPoint (θ : UnitAddCircle) (k : Fin 3) (b : Bool) : (𝓡∂ 2).boundary Annuli :=
  ⟨(θ, (k, ⟨if b then 1 else 0, by cases b <;> simp⟩)),
    (mem_boundary_annuli _).2 (by cases b <;> simp)⟩

theorem annB_annPoint (θ : UnitAddCircle) (k : Fin 3) (b : Bool) : annB (annPoint θ k b) = b := by
  cases b <;> norm_num [annB, annPoint]

instance : CompactSpace Annuli :=
  inferInstanceAs (CompactSpace (UnitAddCircle × (Fin 3 × Icc (0 : ℝ) 1)))

/-- The orientation of the three annuli in which every end chart is positive: all transition
maps are `y ↦ ±y + c`, of determinant `(±1)² = 1`. -/
def annuliOrientation : HQFT.ManifoldOrientation (𝓡∂ 2) Annuli where
  sign _ := 1
  eventually_coherent x := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x] with y hy
    rw [tangentCoordChange_annuli hy (mem_chart_source _ y)]
    have hσ : (annSign (annPick y).2.2 * annSign (annPick x).2.2) ^ 2 = 1 := by
      rw [mul_pow, sq, sq, annSign_mul_self, annSign_mul_self, one_mul]
    simp [LinearMap.det_smul, hσ]

/-- The six boundary circles `S¹ × {k} × {end}` of the three annuli. -/
theorem boundaryCount_annuli : boundaryCount Annuli = 6 := by
  let f : (𝓡∂ 2).boundary Annuli → Fin 3 × Bool := fun x => (x.1.2.1, annB x)
  have hf : Continuous f := continuous_annK.prodMk continuous_annB
  have hconn : ∀ kb, IsConnected (f ⁻¹' {kb}) := by
    rintro ⟨k, b⟩
    have hr : f ⁻¹' {(k, b)} = range fun θ : ℝ => annPoint (θ : UnitAddCircle) k b := by
      ext x
      constructor
      · intro hx
        obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.1.1
        simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, f] at hx
        exact ⟨θ, boundary_ext hθ hx.1.symm (by rw [annB_annPoint, hx.2])⟩
      · rintro ⟨θ, rfl⟩
        change ((annPoint _ k b).1.2.1, annB (annPoint _ k b)) = (k, b)
        rw [annB_annPoint]
        rfl
    rw [hr]
    refine isConnected_range ?_
    exact Continuous.subtype_mk ((AddCircle.continuous_mk' 1).prodMk continuous_const) _
  let e := ConnectedComponents.equivOfIsClopenOfIsConnected
    (fun kb => (isClopen_discrete {kb}).preimage hf)
    (fun a b hab => Disjoint.preimage f (disjoint_singleton.2 hab))
    (by ext x; simp) hconn
  rw [boundaryCount, Nat.card_congr e]
  simp

end AnnuliModel

open AnnuliModel in
/-- The boundary-circle action takes the value `6 • α` on the three annuli, whatever the map. -/
theorem boundaryCircleAction_annuli (M : Type v) [TopologicalSpace M] (α : AddCircle (1 : ℝ))
    (X : C(Annuli, M)) :
    (boundaryCircleAction.{0} M α).toFun Annuli annuliOrientation X = 6 • α := by
  change boundaryCount Annuli • α = 6 • α
  rw [boundaryCount_annuli]

/-- The quarter boundary-circle action of strings in the circle: `I(Σ, X) = b(Σ)/4 ∈ ℝ/ℤ`, with
`b(Σ)` the number of boundary circles of the worldsheet `Σ`. It is a genuine (nonzero) topological
action, see `quarterBoundaryAction_annuli_ne_zero`; like every action depending only on `∂Σ` it is
equivalent to the zero action in the sense of `WorldsheetTopologicalAction.Equiv`. -/
def quarterBoundaryAction : WorldsheetTopologicalAction.{0, 0} UnitAddCircle :=
  boundaryCircleAction UnitAddCircle ((1 / 4 : ℝ) : AddCircle (1 : ℝ))

open AnnuliModel in
/-- The quarter boundary-circle action is nonzero: on the three annuli it is `6/4 = 1/2 ≠ 0`. -/
theorem quarterBoundaryAction_annuli_ne_zero (X : C(Annuli, UnitAddCircle)) :
    quarterBoundaryAction.toFun Annuli annuliOrientation X ≠ 0 := by
  rw [quarterBoundaryAction, boundaryCircleAction_annuli, ← AddCircle.coe_nsmul]
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 : (2 * n : ℝ) = 3 := by simp at hn; linarith
  have h2 : (2 * n : ℤ) = 3 := by exact_mod_cast h1
  omega

end QT.Witnesses.Geometry.Manifold.ChernSimons.SigmaModel
