/-
The cone from the cell of a triangle and a face of it to the centre of the face.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.OpenTriangle
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.CircleAngle
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.ChainSets
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.BlockBases

/-!
# Cones from the cells of flags

In the block of a face `τ` of a triangle `σ` the segments from the cell of the two to the centre
of `τ` stay in the block.  Short pieces of them stay near `σ`, and their points over the centre of
the cell are disc points of a flat polyhedron in which `σ` is a triangle.

## Main definitions and results

* `ShadowSignature.nearSet`: the points with largest face containing a face.
* `ShadowSignature.lineMap_mem_block`, `ShadowSignature.exists_short_cone`: the segments.
* `ShadowSignature.coneApex_mem`: the disc points.
* `ShadowSignature.exists_cone_simplex`: the simplices of the cone.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet fullSet restrict mem_chainSet_iff chainSet_subset_space
  isCompact_chainSet centre_mem_iff fullSet_derived)
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {X : Set E} {σ : Finset E}

omit [DecidableEq E] in
/-- A set spanned by the faces in it is full. -/
theorem isFullIn_of_fullSet (h : fullSet K X = X) : IsFullIn K X := fun s hs _ hz =>
  ⟨Canon.GluingSpines.coe_subset_of_mem_openFace h hs hz, fun hsX =>
    h ▸ mem_biUnion (x := s) ⟨hs, hsX⟩ hz.mem_convexHull⟩

omit [DecidableEq E] in
/-- Points of segments from a convex set to a point, not further than `t`, form a convex set. -/
theorem convex_image_lineMap {A : Set E} (hA : Convex ℝ A) (v : E) {t : ℝ} (ht : t < 1) :
    Convex ℝ ((fun p : E × ℝ => AffineMap.lineMap p.1 v p.2) '' (A ×ˢ Icc 0 t)) := by
  rintro _ ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩ _ ⟨⟨a', s'⟩, ⟨ha', hs'⟩, rfl⟩ α β hα hβ hαβ
  have hS : α * s + β * s' ≤ t := by nlinarith [hs.2, hs'.2]
  have hS0 : 0 ≤ α * s + β * s' := by nlinarith [hs.1, hs'.1]
  have h1 : 0 < 1 - (α * s + β * s') := by linarith
  refine ⟨((α * (1 - s) / (1 - (α * s + β * s'))) • a +
    (β * (1 - s') / (1 - (α * s + β * s'))) • a', α * s + β * s'),
    ⟨hA ha ha' (div_nonneg (mul_nonneg hα (by linarith [hs.2])) h1.le)
      (div_nonneg (mul_nonneg hβ (by linarith [hs'.2])) h1.le) ?_, hS0, hS⟩, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq h1.ne']
    linear_combination hαβ
  · simp only [AffineMap.lineMap_apply_module, smul_add, smul_smul, ← mul_div_assoc,
      mul_div_cancel_left₀ _ h1.ne']
    match_scalars <;> ring

/-- The points with largest face containing `σ`. -/
def nearSet (K : SimplicialComplex ℝ E) (c : Finset E → E) (σ : Finset E) : Set E :=
  K.space \ chainSet K c {r | ¬σ ⊆ r}

section Near

variable (hc : IsCentreMap K c)
include hc

/-- A point is near a face when its largest face contains it. -/
theorem mem_nearSet_iff {x : E} : x ∈ nearSet K c σ ↔ x ∈ K.space ∧ σ ⊆ upFace K c x := by
  refine and_congr_right fun hx => ?_
  obtain ⟨hC, hne, hxC⟩ := chainAt_spec hc hx
  rw [mem_chainSet_iff hc hC hne hxC]
  exact ⟨fun h => by_contra fun hσ => h fun r hr hσr =>
    hσ (hσr.trans ((upFace_mem hc hx).2 r hr)), fun h hsub => hsub (upFace_mem hc hx).1 h⟩

/-- Near a face and off the polyhedron a point is beyond it. -/
theorem mem_beyondSet_of_nearSet (hfull : fullSet K X = X) (hσX : ↑σ ⊆ X) {x : E}
    (hx : x ∈ nearSet K c σ) (hxX : x ∉ X) : x ∈ beyondSet K c σ := by
  obtain ⟨hxK, hsub⟩ := (mem_nearSet_iff hc).1 hx
  exact (mem_beyondSet_iff hc).2 ⟨hxK, hsub.ssubset_of_ne fun e =>
    upFace_not_subset hc hfull hxK hxX (e ▸ hσX)⟩

/-- Near a triangle the polyhedron is the triangle. -/
theorem nearSet_inter_subset (hfull : fullSet K X = X)
    (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (hσ3 : σ.card = 3) :
    nearSet K c σ ∩ X ⊆ convexHull ℝ (σ : Set E) := by
  rintro x ⟨hx, hxX⟩
  obtain ⟨hxK, hσup⟩ := (mem_nearSet_iff hc).1 hx
  obtain ⟨hC, hne, hxC⟩ := chainAt_spec hc hxK
  have hcX : ∀ r ∈ chainAt K c x, ↑r ⊆ X := fun r hr => (centre_mem_iff hc hfull (hC.1 r hr)).1
    (((isFullIn_of_fullSet (fullSet_derived hc hfull)) _ (mem_derived.2 ⟨_, hC, hne, rfl⟩) x hxC).1
      hxX (Finset.mem_coe.2 (Finset.mem_image_of_mem c hr)))
  have hup : upFace K c x = σ := (Finset.eq_of_subset_of_card_le hσup (hσ3 ▸
    h3 _ ⟨hC.1 _ (upFace_mem hc hxK).1, hcX _ (upFace_mem hc hxK).1⟩)).symm
  refine convexHull_min ?_ (convex_convexHull ℝ _) (openFace_subset_convexHull _ hxC)
  rw [Finset.coe_image]
  rintro _ ⟨r, hr, rfl⟩
  exact convexHull_mono (Finset.coe_subset.2 (hup ▸ (upFace_mem hc hxK).2 r hr))
    (openFace_subset_convexHull r (hc r (hC.1 r hr)))

/-- A point near a face and in its simplex is an inner point. -/
theorem mem_openFace_of_nearSet (hσ : σ ∈ K.faces) {x : E} (hx : x ∈ nearSet K c σ)
    (hxσ : x ∈ convexHull ℝ (σ : Set E)) : x ∈ openFace σ := by
  obtain ⟨hxK, hσup⟩ := (mem_nearSet_iff hc).1 hx
  obtain ⟨s, hsσ, hs, hxs⟩ := exists_mem_openFace hxσ
  obtain ⟨hC, hne, hxC⟩ := chainAt_spec hc hxK
  obtain ⟨r₀, hr₀, hsub⟩ := (isSubdivision_derived hc).exists_openFace_subset
    (mem_derived.2 ⟨_, hC, hne, rfl⟩)
  obtain rfl := face_eq_of_mem_openFace hr₀ (K.down_closed hσ hsσ hs) (hsub hxC) hxs
  have h := face_subset_of_mem (hC.1 _ (upFace_mem hc hxK).1) hr₀
    (hc _ (hC.1 _ (upFace_mem hc hxK).1)) ((convexHull_subset_of_openFace_subset hsub)
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem c (upFace_mem hc hxK).1))))
  rwa [hsσ.antisymm (hσup.trans h)] at hxs

end Near

/-- The points of a cell are near its faces. -/
theorem mem_nearSet_of_cell {hc : IsCentreMap K c} (hc₁ : IsCentreMap (derived K c hc) c₁)
    {τ : Finset E} (hσ : σ ∈ K.faces) {y : E}
    (hy : y ∈ dualCell (derived K c hc) c₁ {c τ, c σ}) : y ∈ nearSet K c σ := by
  have hyK : y ∈ K.space := (isSubdivision_derived hc).space_eq ▸
    chainSet_subset_space hc₁ (dualCell_eq_chainSet.subset hy)
  exact (mem_nearSet_iff hc).2 ⟨hyK, (upFace_mem hc hyK).2 σ
    (mem_chainAt_of_dualCell hc hc₁ hσ (dualCell_anti (by simp) hy))⟩

variable {hc : IsCentreMap K c} (hc₁ : IsCentreMap (derived K c hc) c₁) {τ : Finset E}
  (hτ : τ ∈ K.faces) (hσ : σ ∈ K.faces) (hτσ : τ ⊂ σ)

include hc₁ hτ in
/-- The centre of a face is that of its centre. -/
theorem centre_apex : c₁ {c τ} = c τ := by
  simpa [openFace_singleton] using hc₁ _ (singleton_mem_derived.2 ⟨τ, hτ, rfl⟩)

include hc in
omit [DecidableEq E] in
/-- Different faces have different centres. -/
theorem centre_ne_of_ssubset (hτ : τ ∈ K.faces) (hσ : σ ∈ K.faces) (hτσ : τ ⊂ σ) : c τ ≠ c σ :=
  fun e => hτσ.ne (hc.injOn hτ hσ e)

include hτ hσ hτσ in
/-- The centres of the two make a face. -/
theorem pair_mem_derived : ({c τ, c σ} : Finset E) ∈ (derived K c hc).faces :=
  mem_derived.2 ⟨{τ, σ}, ⟨by simp [hτ, hσ], by simp [hτσ.subset]⟩, by simp, by simp⟩

include hτ hσ hτσ in
/-- A chain of faces through both centres stays one with the two centres added. -/
theorem isFaceChain_insert_pair {C : Finset (Finset E)} (hC : IsFaceChain (derived K c hc) C)
    (hCS : ↑C ⊆ {d : Finset E | {c τ, c σ} ⊆ d}) :
    IsFaceChain (derived K c hc) (insert {c τ, c σ} C) ∧
      IsFaceChain (derived K c hc) (insert {c τ} (insert {c τ, c σ} C)) := by
  have hd₀ : ({c τ} : Finset E) ∈ (derived K c hc).faces := singleton_mem_derived.2 ⟨τ, hτ, rfl⟩
  have hd₁ := pair_mem_derived (hc := hc) hτ hσ hτσ
  constructor <;> refine ⟨fun a ha => ?_, fun a ha b hb => ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    exacts [hd₁, hC.1 a ha]
  · rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
    exacts [.inl subset_rfl, .inl (hCS hb), .inr (hCS ha), hC.2 a ha b hb]
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hd₀
    · rcases Finset.mem_insert.1 ha with rfl | ha
      exacts [hd₁, hC.1 a ha]
  · simp only [Finset.mem_insert] at ha hb
    have h01 : ({c τ} : Finset E) ⊆ {c τ, c σ} := by simp
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    exacts [.inl subset_rfl, .inl h01, .inl (h01.trans (hCS hb)), .inr h01, .inl subset_rfl,
      .inl (hCS hb), .inr (h01.trans (hCS ha)), .inr (hCS ha), hC.2 a ha b hb]

include hτ hσ hτσ in
/-- The centre of the pair is in its cell. -/
theorem centre_pair_mem_cell :
    c₁ {c τ, c σ} ∈ dualCell (derived K c hc) c₁ {c τ, c σ} := by
  rw [dualCell_eq_chainSet]
  exact mem_iUnion₂.2 ⟨{{c τ, c σ}}, ⟨⟨by simpa using pair_mem_derived (hc := hc) hτ hσ hτσ,
    by simp⟩, by simp⟩, subset_convexHull ℝ _ (by simp)⟩

include hc₁ hτ hσ hτσ in
/-- Segments from the cell to the centre stay in the block. -/
theorem lineMap_mem_block {a : E} (ha : a ∈ dualCell (derived K c hc) c₁ {c τ, c σ}) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap a (c τ) s ∈ dualCell (derived K c hc) c₁ {c τ} := by
  rw [dualCell_eq_chainSet] at ha
  obtain ⟨C, ⟨hC, hCS⟩, haC⟩ := mem_iUnion₂.1 ha
  rw [dualCell_eq_chainSet]
  refine mem_iUnion₂.2 ⟨_, ⟨(isFaceChain_insert_pair hτ hσ hτσ hC hCS).2, fun d hd => ?_⟩,
    (convex_convexHull ℝ _).lineMap_mem (convexHull_mono (by
      rw [Finset.coe_image, Finset.coe_image]
      exact image_mono (by simp [Set.subset_def]; tauto)) haC)
      (subset_convexHull ℝ _ (by simp [centre_apex hc₁ hτ])) hs⟩
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hd) with rfl | hd
  · exact Finset.Subset.refl _
  rcases Finset.mem_insert.1 hd with rfl | hd
  · simp
  · exact (show ({c τ} : Finset E) ⊆ {c τ, c σ} by simp).trans (hCS (Finset.mem_coe.2 hd))

include hc₁ hτ hσ hτσ in
/-- **A short cone.**  A short piece of the cone stays near the triangle, and so does its image by
a map of the block that keeps the cell. -/
theorem exists_short_cone [FiniteDimensional ℝ E] (hK : K.faces.Finite) {H : E → E}
    (hH : ContinuousOn H (dualCell (derived K c hc) c₁ {c τ}))
    (hHB : MapsTo H (dualCell (derived K c hc) c₁ {c τ}) (dualCell (derived K c hc) c₁ {c τ}))
    (hJ : MapsTo H (dualCell (derived K c hc) c₁ {c τ, c σ})
      (dualCell (derived K c hc) c₁ {c τ, c σ})) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ a ∈ dualCell (derived K c hc) c₁ {c τ, c σ}, ∀ s ∈ Icc 0 t,
      AffineMap.lineMap a (c τ) s ∈ nearSet K c σ ∧
        H (AffineMap.lineMap a (c τ) s) ∈ nearSet K c σ := by
  set J := dualCell (derived K c hc) c₁ {c τ, c σ} with hJdef
  set f : E × ℝ → E := fun p => AffineMap.lineMap p.1 (c τ) p.2 with hfdef
  have hfc : Continuous f := by simp only [hfdef, AffineMap.lineMap_apply_module]; fun_prop
  have hJc : IsCompact J := by
    rw [hJdef, dualCell_eq_chainSet]
    exact isCompact_chainSet (finite_derived (hc := hc) hK)
  have hBK : dualCell (derived K c hc) c₁ {c τ} ⊆ K.space := fun y hy =>
    (isSubdivision_derived hc).space_eq ▸
      chainSet_subset_space hc₁ (dualCell_eq_chainSet.subset hy)
  have hfB : ∀ a ∈ J, ∀ s ∈ Icc (0 : ℝ) 1, f (a, s) ∈ dualCell (derived K c hc) c₁ {c τ} :=
    fun a ha s hs => lineMap_mem_block hc₁ hτ hσ hτσ ha hs
  have hJnear : ∀ y ∈ J, y ∈ nearSet K c σ := fun y hy => mem_nearSet_of_cell hc₁ hσ hy
  set Z := chainSet K c {r | ¬σ ⊆ r}
  have hZ : IsClosed Z := (isCompact_chainSet hK).isClosed
  set dom := J ×ˢ Icc (0 : ℝ) 1
  have hdom : IsCompact dom := hJc.prod isCompact_Icc
  have hmaps : MapsTo f dom (dualCell (derived K c hc) c₁ {c τ}) := fun q hq => hfB q.1 hq.1 q.2 hq.2
  have hbad : IsCompact ((dom ∩ f ⁻¹' Z) ∪ (dom ∩ (H ∘ f) ⁻¹' Z)) :=
    (hdom.of_isClosed_subset (hfc.continuousOn.preimage_isClosed_of_isClosed
      hdom.isClosed hZ) inter_subset_left).union
    (hdom.of_isClosed_subset ((hH.comp hfc.continuousOn
      hmaps).preimage_isClosed_of_isClosed hdom.isClosed hZ) inter_subset_left)
  have h0 : (0 : ℝ) ∉ Prod.snd '' ((dom ∩ f ⁻¹' Z) ∪ (dom ∩ (H ∘ f) ⁻¹' Z)) := by
    rintro ⟨⟨a, s⟩, hq, rfl : s = 0⟩
    have e : f (a, (0 : ℝ)) = a := by simp [hfdef]
    rcases hq with ⟨hd, h⟩ | ⟨hd, h⟩ <;> simp only [mem_preimage, Function.comp_apply, e] at h
    · exact (hJnear a hd.1).2 h
    · exact (hJnear _ (hJ hd.1)).2 h
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1
    (hbad.image continuous_snd).isClosed.isOpen_compl 0 h0
  refine ⟨min (δ / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun a ha s hs => ?_⟩
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2, min_le_right (δ / 2) (1 / 2 : ℝ)]⟩
  have hnot : (a, s) ∉ (dom ∩ f ⁻¹' Z) ∪ (dom ∩ (H ∘ f) ⁻¹' Z) := fun h => hδsub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs.1]
    linarith [hs.2, min_le_left (δ / 2) (1 / 2 : ℝ)]) ⟨_, h, rfl⟩
  exact ⟨⟨hBK (hfB a ha s hs1), fun h => hnot (.inl ⟨⟨ha, hs1⟩, h⟩)⟩,
    hBK (hHB (hfB a ha s hs1)), fun h => hnot (.inr ⟨⟨ha, hs1⟩, h⟩)⟩

include hc₁ hτ hσ hτσ in
/-- **The disc points.**  A point of the cone over the centre of the cell that is near the triangle
is a disc point of the polyhedron, and the block is a neighbourhood of it. -/
theorem coneApex_mem [FiniteDimensional ℝ E] (hK : K.faces.Finite) (hXK : X ⊆ K.space)
    (hfull : fullSet K X = X) (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (hσX : ↑σ ⊆ X)
    (hσ3 : σ.card = 3) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hp'near : AffineMap.lineMap (c₁ {c τ, c σ}) (c τ) t ∈ nearSet K c σ) :
    AffineMap.lineMap (c₁ {c τ, c σ}) (c τ) t ∈ discPoints X ∧
      nearSet K c σ ∈ 𝓝[K.space] AffineMap.lineMap (c₁ {c τ, c σ}) (c τ) t ∧
      dualCell (derived K c hc) c₁ {c τ} ∈
        𝓝[K.space] AffineMap.lineMap (c₁ {c τ, c σ}) (c τ) t := by
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hd₁ := pair_mem_derived (hc := hc) hτ hσ hτσ
  have hd₀ : ({c τ} : Finset E) ∈ (derived K c hc).faces := singleton_mem_derived.2 ⟨τ, hτ, rfl⟩
  have happ := centre_apex hc₁ hτ
  have hd01 : ({c τ} : Finset E) ≠ {c τ, c σ} := fun e => centre_ne_of_ssubset (hc := hc) hτ hσ hτσ
    ((Finset.mem_singleton.1 (e.symm.subset (show c σ ∈ ({c τ, c σ} : Finset E) by simp))).symm)
  have hK₁ : (derived K c hc).faces.Finite := finite_derived (hc := hc) hK
  have hZ : IsClosed (chainSet K c {r | ¬σ ⊆ r}) := (isCompact_chainSet hK).isClosed
  set p := c₁ {c τ, c σ}
  set p' := AffineMap.lineMap p (c τ) t
  have hσhull : convexHull ℝ (σ : Set E) ⊆ X := fun y hy =>
    hfull ▸ mem_biUnion (x := σ) ⟨hσ, hσX⟩ hy
  have hp'σ : p' ∈ convexHull ℝ (σ : Set E) := by
    have hτh : c τ ∈ convexHull ℝ (σ : Set E) :=
      convexHull_mono (Finset.coe_subset.2 hτσ.subset) (openFace_subset_convexHull τ (hc τ hτ))
    refine (convex_convexHull ℝ _).lineMap_mem (convexHull_min ?_ (convex_convexHull ℝ _)
      (openFace_subset_convexHull _ (hc₁ _ hd₁))) hτh ht01
    simp [Set.insert_subset_iff, hτh, openFace_subset_convexHull σ (hc σ hσ)]
  have hnearn : nearSet K c σ ∈ 𝓝[K.space] p' := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hZ.isOpen_compl.mem_nhds hp'near.2),
      self_mem_nhdsWithin] with y hy hyK
    exact ⟨hyK, hy⟩
  have hdisc : p' ∈ discPoints X := mem_discPoints_of_openFace (K.indep hσ) hσ3
    (mem_openFace_of_nearSet hc hσ hp'near hp'σ) hσhull (nhdsWithin_mono p' hXK hnearn)
    (nearSet_inter_subset hc hfull h3 hσ3)
  refine ⟨hdisc, hnearn, ?_⟩
  set Z₁ := chainSet (derived K c hc) c₁ {d | d ≠ {c τ}}
  have hpair : IsFaceChain (derived K c hc) {{c τ, c σ}, {c τ}} :=
    ⟨by simp [hd₀, hd₁], by simp⟩
  have hp'Z : p' ∉ Z₁ := fun h => by
    have hin : p' ∈ openFace (({{c τ, c σ}, {c τ}} : Finset (Finset E)).image c₁) := by
      have := isInnerPoint_lineMap (a := p) (b := c τ) (θ := t) (fun e => hd01
        (hc₁.injOn hd₀ hd₁ (happ.trans e.symm))) ht0 ht1
      rw [Finset.image_insert, Finset.image_singleton, happ]
      exact this
    exact (mem_chainSet_iff hc₁ hpair (Finset.insert_nonempty _ _) hin).1 h
      (show ({c τ} : Finset E) ∈ (({{c τ, c σ}, {c τ}} : Finset (Finset E)) : Set (Finset E))
        by simp) rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((isCompact_chainSet hK₁).isClosed.isOpen_compl.mem_nhds hp'Z), self_mem_nhdsWithin]
    with y hy hyK
  have hy₁ : y ∈ (derived K c hc).space := (isSubdivision_derived hc).space_eq.symm ▸ hyK
  obtain ⟨hC, hne, hyC⟩ := chainAt_spec hc₁ hy₁
  have hmem : ({c τ} : Finset E) ∈ chainAt (derived K c hc) c₁ y := by
    by_contra hn
    exact hy ((mem_chainSet_iff hc₁ hC hne hyC).2 fun d hd e => hn (e ▸ Finset.mem_coe.1 hd))
  rw [dualCell_eq_chainSet, mem_chainSet_iff hc₁ hC hne hyC]
  intro d hd
  rcases hC.2 _ hmem d (Finset.mem_coe.1 hd) with h | h
  · exact h
  · exact (Finset.subset_singleton_iff.1 h).elim
      (fun e => absurd e ((derived K c hc).nonempty_of_mem_faces (hC.1 d hd)).ne_empty)
      fun e => e ▸ Finset.Subset.refl _

include hc₁ hτ hσ hτσ in
/-- **The simplices of the cone.**  The part of a simplex of the second derived subdivision in the
cell lies, with the centre of the cell, in a convex piece of the cell whose cone to the centre of
`τ` is in one simplex. -/
theorem exists_cone_simplex {T : Finset E}
    (hT : T ∈ (derived (derived K c hc) c₁ hc₁).faces) :
    ∃ A : Set E, Convex ℝ A ∧ A ⊆ dualCell (derived K c hc) c₁ {c τ, c σ} ∧
      c₁ {c τ, c σ} ∈ A ∧
      convexHull ℝ (T : Set E) ∩ dualCell (derived K c hc) c₁ {c τ, c σ} ⊆ A ∧
      ∃ T' ∈ (derived (derived K c hc) c₁ hc₁).faces, ∀ a ∈ A, ∀ b ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap a (c τ) b ∈ convexHull ℝ (T' : Set E) := by
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hT
  set C' := C.filter (({c τ, c σ} : Finset E) ⊆ ·) with hC'def
  obtain ⟨hC₁, hC₂⟩ := isFaceChain_insert_pair hτ hσ hτσ (hC.mono (Finset.filter_subset _ _))
    fun d hd => (Finset.mem_filter.1 hd).2
  refine ⟨convexHull ℝ (((insert {c τ, c σ} C').image c₁ : Finset E) : Set E),
    convex_convexHull ℝ _, fun z hz => ?_, subset_convexHull ℝ _ (by simp), fun x hx => ?_,
    _, mem_derived.2 ⟨_, hC₂, Finset.insert_nonempty _ _, rfl⟩, fun a ha b hb => ?_⟩
  · rw [dualCell_eq_chainSet]
    refine mem_iUnion₂.2 ⟨_, ⟨hC₁, fun d hd => ?_⟩, hz⟩
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hd) with rfl | hd
    exacts [Finset.Subset.refl _, (Finset.mem_filter.1 hd).2]
  · have hxJ : x ∈ chainSet (derived K c hc) c₁ {d | {c τ, c σ} ⊆ d} :=
      dualCell_eq_chainSet.subset hx.2
    refine convexHull_mono ?_ ((isFullIn_chainSet hc₁ _).mem_convexHull_inter hT hx.1 hxJ)
    rintro _ ⟨hd', hdS⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hd')
    have hdsub := (mem_chainSet_iff hc₁ (C := {d}) ⟨by simpa using hC.1 d hd, by simp⟩
      (Finset.singleton_nonempty d) (by rw [Finset.image_singleton, openFace_singleton]; rfl)).1
      hdS (Finset.mem_coe.2 (Finset.mem_singleton_self d))
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem c₁
      (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hd, hdsub⟩)))
  · refine (convex_convexHull ℝ _).lineMap_mem (convexHull_mono ?_ ha)
      (subset_convexHull ℝ _ (by simp [centre_apex hc₁ hτ])) hb
    exact Finset.coe_subset.2 (Finset.image_subset_image (Finset.subset_insert _ _))

end ShadowSignature
