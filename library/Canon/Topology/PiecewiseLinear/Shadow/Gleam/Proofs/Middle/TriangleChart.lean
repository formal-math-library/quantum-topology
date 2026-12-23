/-
A chart of the block at a triangle of a shadow as a product of two squares.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.TriangleBlocks
import Canon.Lemmas.HandleCalculus.LineField.SideGeometry
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# The chart of a triangle block

The block at a triangle of a shadow in a 4-manifold splits as the product of the part inside and
the part around, two discs.  Parametrising these by squares with the centres at the origins gives a
chart by the 4-cube in which the shadow is the plane of the first two coordinates and the junctions
with the blocks of the proper faces lie over the rim of the square in that plane.

## Main results

* `HandleCalculus.exists_centredDisc`: a disc as a square with a given inner point at the origin.
* `HandleCalculus.chainSet_lowChains_subset_openFace`: the part inside lies in the open face.
* `HandleCalculus.exists_triangleChart`: **the chart.**
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet)
open Canon.MarkedSphere (toComplex)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A disc is parametrised by the square with any given inner point at the origin. -/
theorem exists_centredDisc {A R : Set E} (h : IsPLCell 1 A R) {y₀ : E} (hy : y₀ ∈ A)
    (hy' : y₀ ∉ R) : ∃ α : (Fin 2 → ℝ) → E, IsPiecewiseAffineBijOn α (plBall 2) A ∧
      α '' plSphere 1 = R ∧ α 0 = y₀ := by
  have hid : IsPLCell 1 (plBall 2) (plSphere 1) :=
    ⟨id, ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _, bijOn_id _⟩,
      image_id _⟩
  obtain ⟨j, hj, hjR⟩ := h
  have hsub : plSphere 1 ⊆ plBall 2 := plSphere_subset_plBall 1
  obtain ⟨h0, h0'⟩ := zero_mem_plBall_sdiff 1
  obtain ⟨α, hα, hαj, hα0⟩ := hid.exists_extend ⟨j, hj, hjR⟩ (φ := j)
    ⟨hj.isPiecewiseAffineOn.mono hsub, hjR ▸ (hj.bijOn.injOn.mono hsub).bijOn_image⟩ h0 h0' hy hy'
  exact ⟨α, hα, by rw [hαj.image_eq, hjR], hα0⟩

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {σ : Finset E} {X : Set E}

omit [FiniteDimensional ℝ E] in
/-- The part inside of the block of a face lies in its open face. -/
theorem chainSet_lowChains_subset_openFace (hσ : σ ∈ K.faces)
    (hc₁ : IsCentreMap (derived K c hc) c₁) :
    chainSet (derived K c hc) c₁ (lowChains K c σ) ⊆ openFace σ := by
  intro x hx
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
  refine (convex_openFace σ).sum_mem (fun r _ ↦ hl r) hl1 fun r hr ↦ ?_
  obtain ⟨hσr, hle⟩ := hCS hr
  have hmem : ∀ z ∈ r, ∃ a : E → ℝ, (∀ v ∈ σ, 0 ≤ a v) ∧ ∑ v ∈ σ, a v = 1 ∧
      ∑ v ∈ σ, a v • v = z ∧ (z = c σ → ∀ v ∈ σ, 0 < a v) := fun z hz ↦ by
    by_cases hzσ : z = c σ
    · obtain ⟨b, hb, hb1, hbe⟩ := hc σ hσ
      exact ⟨b, fun v hv ↦ (hb v hv).le, hb1, hbe.trans hzσ.symm, fun _ ↦ hb⟩
    · obtain ⟨D, hD, -, rfl⟩ := mem_derived.1 (hC.1 r hr)
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨a, ha, ha1, hae⟩ := Finset.mem_convexHull'.1 (convexHull_mono
        (Finset.coe_subset.2 (hle τ (hD.1 τ hτ) hz))
        (openFace_subset_convexHull τ (hc τ (hD.1 τ hτ))))
      exact ⟨a, ha, ha1, hae, fun h ↦ (hzσ h).elim⟩
  choose! a ha ha1 hae hapos using hmem
  obtain ⟨w, hw, hw1, hwe⟩ := hc₁ r (hC.1 r hr)
  refine ⟨fun v ↦ ∑ z ∈ r, w z * a z v, fun v hv ↦ Finset.sum_pos'
    (fun z hz ↦ mul_nonneg (hw z hz).le (ha z hz v hv))
    ⟨c σ, hσr, mul_pos (hw _ hσr) (hapos _ hσr rfl v hv)⟩, ?_, ?_⟩
  · rw [Finset.sum_comm, ← hw1]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [← Finset.mul_sum, ha1 z hz, mul_one]
  · rw [← hwe]
    simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [← Finset.smul_sum, hae z hz]

/-- The planar coordinates as a point of the square. -/
theorem symm_planeCoord (q : Fin 4 → ℝ) :
    toComplex.symm (LineField.planeCoord q) = ![q 0, q 1] :=
  toComplex.symm_apply_eq.2 (Complex.ext (by simp [LineField.planeCoord, toComplex])
    (by simp [LineField.planeCoord, toComplex]))

/-- The normal coordinates as a point of the square. -/
theorem symm_normalCoord (q : Fin 4 → ℝ) : toComplex.symm (normalCoord q) = ![q 2, q 3] :=
  toComplex.symm_apply_eq.2 (Complex.ext (by simp [normalCoord, toComplex])
    (by simp [normalCoord, toComplex]))

/-- The planar and the normal coordinates in the squares. -/
theorem isPiecewiseAffineBijOn_coordPair :
    IsPiecewiseAffineBijOn
      (fun q : Fin 4 → ℝ ↦
        (toComplex.symm (LineField.planeCoord q), toComplex.symm (normalCoord q)))
      (Icc (-1) 1) (plBall 2 ×ˢ plBall 2) := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]).prod
      (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 2, ContinuousLinearMap.proj 3])
  have hL : ∀ q : Fin 4 → ℝ, (toComplex.symm (LineField.planeCoord q),
      toComplex.symm (normalCoord q)) = (![q 0, q 1], ![q 2, q 3]) :=
    fun q ↦ Prod.ext (symm_planeCoord q) (symm_normalCoord q)
  refine ⟨(isPiecewiseAffineOn_continuousAffineMap L.toContinuousAffineMap _).congr fun q _ ↦ ?_,
    fun q hq ↦ ?_, fun q _ q' _ he ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [hL]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> simp [L]
  · simp only [hL]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
    exacts [abs_le.2 ⟨hq.1 0, hq.2 0⟩, abs_le.2 ⟨hq.1 1, hq.2 1⟩, abs_le.2 ⟨hq.1 2, hq.2 2⟩,
      abs_le.2 ⟨hq.1 3, hq.2 3⟩]
  · simp only [hL, Prod.mk.injEq] at he
    funext i
    fin_cases i
    exacts [congrFun he.1 0, congrFun he.1 1, congrFun he.2 0, congrFun he.2 1]
  · obtain ⟨h1, h2⟩ := hz
    refine ⟨![z.1 0, z.1 1, z.2 0, z.2 1], ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i
      exacts [(abs_le.1 (h1 0)).1, (abs_le.1 (h1 1)).1, (abs_le.1 (h2 0)).1, (abs_le.1 (h2 1)).1]
    · fin_cases i
      exacts [(abs_le.1 (h1 0)).2, (abs_le.1 (h1 1)).2, (abs_le.1 (h2 0)).2, (abs_le.1 (h2 1)).2]
    · simp only [hL]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> simp

/-- **The chart of a triangle block.**  A bijection of the cube with the block that splits as
parametrisations of the part inside and the part around with the centre at the origins; in it the
shadow is the plane of the sheet, the junctions with the proper faces lie over the rim, and the
block is a neighbourhood of the middle. -/
theorem exists_triangleChart (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3)
    (hσX : (σ : Set E) ⊆ X) :
    ∃ (g : (Fin 4 → ℝ) → E) (α β : (Fin 2 → ℝ) → E),
      IsPiecewiseAffineBijOn g (Icc (-1) 1) (dualCell (derived K c hc) c₁ {c σ}) ∧
      IsPiecewiseAffineBijOn α (plBall 2) (chainSet (derived K c hc) c₁ (lowChains K c σ)) ∧
      α 0 = c σ ∧
      α '' plSphere 1 = chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}) ∧
      IsPiecewiseAffineBijOn β (plBall 2) (chainSet (derived K c hc) c₁ (upChains K c σ)) ∧
      β 0 = c σ ∧
      β '' plSphere 1 = chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}) ∧
      (∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, splitMap σ hc₁ (g q) =
        (α (toComplex.symm (LineField.planeCoord q)), β (toComplex.symm (normalCoord q)))) ∧
      (∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ normalCoord q = 0) ∧
      (∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1,
        g q ∈ ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ} ↔
          ‖toComplex.symm (LineField.planeCoord q)‖ = 1) ∧
      (∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, ‖q‖ ≤ 1 / 2 → g '' Icc (-1) 1 ∈ 𝓝[K.space] g q) ∧
      X ∩ dualCell (derived K c hc) c₁ {c σ} = g '' {q ∈ Icc (-1) 1 | normalCoord q = 0} ∧
      X ∩ dualCell (derived K c hc) c₁ {c σ} ⊆ openFace σ := by
  have hT := finite_derived (c := c) (hc := hc) hK.1
  set B := dualCell (derived K c hc) c₁ {c σ}
  set A := chainSet (derived K c hc) c₁ (lowChains K c σ)
  set RA := chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})
  set D := chainSet (derived K c hc) c₁ (upChains K c σ)
  set RB := chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}})
  have hs : ({c σ} : Finset E) ∈ (derived K c hc).faces := singleton_mem_derived.2 ⟨σ, hσ, rfl⟩
  have hcs : c₁ {c σ} = c σ := hc₁.apply_singleton hs
  have hmemA : c σ ∈ A := by
    have h := sum_smul_mem_chainSet (T := derived K c hc) (c := c₁) (S := lowChains K c σ)
      (I := {{c σ}}) (h := fun r : Finset E ↦ r) (l := fun _ ↦ (1 : ℝ))
      ⟨by simpa using hs, by simp⟩ (by simpa using singleton_mem_lowChains hc hσ) (by simp)
      (by simp)
    simpa [hcs] using h
  have hmemD : c σ ∈ D := by
    have h := sum_smul_mem_chainSet (T := derived K c hc) (c := c₁) (S := upChains K c σ)
      (I := {{c σ}}) (h := fun r : Finset E ↦ r) (l := fun _ ↦ (1 : ℝ))
      ⟨by simpa using hs, by simp⟩ (by simpa using singleton_mem_upChains hc hσ) (by simp)
      (by simp)
    simpa [hcs] using h
  have hnA : c σ ∉ RA := hcs ▸ (isRadialBase_chainSet hc₁ hs
    (S := lowChains K c σ) fun r hr ↦ Finset.singleton_subset_iff.2 hr.1).1
  have hnD : c σ ∉ RB := hcs ▸ (isRadialBase_chainSet hc₁ hs
    (S := upChains K c σ) fun r hr ↦ Finset.singleton_subset_iff.2 hr.1).1
  obtain ⟨α, hα, hαR, hα0⟩ := exists_centredDisc (isPLCell_lowChains hK.1 hσ hσ3 hc₁) hmemA hnA
  obtain ⟨β, hβ, hβR, hβ0⟩ :=
    exists_centredDisc (isPLCell_upChains_triangle hK hX hσ hσ3 hσX hc₁) hmemD hnD
  have hS : IsPiecewiseAffineBijOn (splitMap σ hc₁) B (A ×ˢ D) :=
    isPiecewiseAffineBijOn_splitMap_dualCell hσ hK.1 hc₁
  obtain ⟨Si, hSi, hinv⟩ : ∃ Si, IsPiecewiseAffineBijOn Si (A ×ˢ D) B ∧
      InvOn Si (splitMap σ hc₁) B (A ×ˢ D) := by
    have h := hS
    simp only [B, dualCell_eq_splitChains hσ] at h ⊢
    exact exists_symm_chainSet hT hc₁ h
  set g : (Fin 4 → ℝ) → E := Si ∘ Prod.map α β ∘ fun q ↦
    (toComplex.symm (LineField.planeCoord q), toComplex.symm (normalCoord q))
  have hg : IsPiecewiseAffineBijOn g (Icc (-1) 1) B :=
    hSi.comp ((Canon.MarkedSphere.isPiecewiseAffineBijOn_prodMap hα hβ).comp
      isPiecewiseAffineBijOn_coordPair)
  have hpair : ∀ {q : Fin 4 → ℝ}, q ∈ Icc (-1 : Fin 4 → ℝ) 1 →
      toComplex.symm (LineField.planeCoord q) ∈ plBall 2 ∧
        toComplex.symm (normalCoord q) ∈ plBall 2 :=
    fun hq ↦ isPiecewiseAffineBijOn_coordPair.bijOn.mapsTo hq
  have hval : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, splitMap σ hc₁ (g q) =
      (α (toComplex.symm (LineField.planeCoord q)), β (toComplex.symm (normalCoord q))) :=
    fun q hq ↦
    hinv.2 (show Prod.map α β _ ∈ A ×ˢ D from
      ⟨hα.bijOn.mapsTo (hpair hq).1, hβ.bijOn.mapsTo (hpair hq).2⟩)
  have hXB : X ∩ B = A := inter_dualCell_eq_lowChains hfull hX.1 hc₁ hσ hσ3 hσX
  have hX' : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ normalCoord q = 0 := fun q hq ↦ by
    constructor
    · intro h
      have hA : g q ∈ A := hXB.subset ⟨h, hg.bijOn.mapsTo hq⟩
      have he := congrArg Prod.snd ((hval q hq).symm.trans (splitMap_of_lowChains hσ hA))
      have := hβ.bijOn.injOn (hpair hq).2 (zero_mem_plBall_sdiff 1).1 (he.trans hβ0.symm)
      exact toComplex.symm.injective (this.trans (map_zero _).symm)
    · intro h
      set x := α (toComplex.symm (LineField.planeCoord q))
      have hxA : x ∈ A := hα.bijOn.mapsTo (hpair hq).1
      have hxB : x ∈ B := (hXB.superset hxA).2
      have he : splitMap σ hc₁ x = splitMap σ hc₁ (g q) := by
        rw [splitMap_of_lowChains hσ hxA, hval q hq, h, map_zero, hβ0]
      exact hS.bijOn.injOn hxB (hg.bijOn.mapsTo hq) he ▸ (hXB.superset hxA).1
  have hnorm : ∀ p ∈ plBall 2, α p ∈ RA ↔ ‖p‖ = 1 := fun p hp ↦ by
    simp only [RA]
    rw [← hαR, hα.bijOn.injOn.mem_image_iff (plSphere_subset_plBall 1) hp, plSphere_eq_sphere,
      mem_sphere_zero_iff_norm]
  have hnorm' : ∀ p ∈ plBall 2, β p ∈ RB → ‖p‖ = 1 := fun p hp h ↦ by
    simp only [RB] at h
    rwa [← hβR, hβ.bijOn.injOn.mem_image_iff (plSphere_subset_plBall 1) hp, plSphere_eq_sphere,
      mem_sphere_zero_iff_norm] at h
  have hW := isPiecewiseAffineBijOn_splitMap (hc₁ := hc₁) hσ hK.1
    (SA := lowChains K c σ \ {{c σ}}) (SB := upChains K c σ) sdiff_subset subset_rfl
  refine ⟨g, α, β, hg, hα, hα0, hαR, hβ, hβ0, hβR, hval, hX', fun q hq ↦ ?_, fun q hq hq2 ↦ ?_,
    ?_, hXB.trans_subset (chainSet_lowChains_subset_openFace hσ hc₁)⟩
  · rw [← space_upperLink_lowRim hσ hc₁, ← hnorm _ (hpair hq).1]
    constructor
    · intro h
      have := (hW.bijOn.mapsTo h).1
      rwa [hval q hq] at this
    · intro h
      have hmem : splitMap σ hc₁ (g q) ∈ RA ×ˢ D := by
        rw [hval q hq]
        exact ⟨h, hβ.bijOn.mapsTo (hpair hq).2⟩
      obtain ⟨x, hx, he⟩ := hW.bijOn.surjOn hmem
      have hxB : x ∈ B := by
        simp only [B, dualCell_eq_splitChains hσ]
        exact chainSet_mono (show splitChains c σ (lowChains K c σ \ {{c σ}}) (upChains K c σ) ⊆
          splitChains c σ (lowChains K c σ) (upChains K c σ) from
            fun r hr ↦ ⟨hr.1, hr.2.1.1, hr.2.2⟩) hx
      exact hS.bijOn.injOn hxB (hg.bijOn.mapsTo hq) he ▸ hx
  · have h := biUnion_dualCell_mem_nhds (hc := hc₁) hT hs (y := g q) (hg.bijOn.mapsTo hq)
      fun hl ↦ ?_
    · rw [Finset.set_biUnion_singleton, (isSubdivision_derived hc).space_eq] at h
      rwa [hg.bijOn.image_eq]
    · have hm := (isPiecewiseAffineBijOn_splitMap_upperLink hσ hK.1 hc₁).bijOn.mapsTo hl
      rw [hval q hq] at hm
      have hle : ∀ i j : Fin 4, ‖![q i, q j]‖ ≤ ‖q‖ := fun i j ↦
        (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 fun k ↦ by
          fin_cases k <;> [exact norm_le_pi_norm q i; exact norm_le_pi_norm q j]
      rcases hm with hm | hm
      · have h1 := (hnorm _ (hpair hq).1).1 hm.1
        rw [symm_planeCoord] at h1
        linarith [hle 0 1]
      · have h1 := hnorm' _ (hpair hq).2 hm.2
        rw [symm_normalCoord] at h1
        linarith [hle 2 3]
  · refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := hg.bijOn.surjOn hx.2
      exact ⟨q, ⟨hq, (hX' q hq).1 hx.1⟩, rfl⟩
    · rintro _ ⟨q, ⟨hq, hn⟩, rfl⟩
      exact ⟨(hX' q hq).2 hn, hg.bijOn.mapsTo hq⟩

end HandleCalculus
