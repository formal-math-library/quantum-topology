/-
The turnings of the reflection of the neighbourhood of a shadow.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.LastTriangle
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Reconstruct
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.BlockTurning

/-!
# The turnings of the reflection

There is a low extension of the identity of a shadow that reverses the orientation and extends
over the blocks of all triangles but at most one in each region.  In positive product charts it
does not turn where it extends, and on a region its turnings add up to twice the gleam: at the
remaining triangle it differs from a map that extends by a twist whose turning is the difference
of the gleams for the two orientations.

## Main results

* `ShadowSignature.exists_root_hasBlockTurning`: the remaining triangle of a region.
* `ShadowSignature.exists_turningReflection`: the reflection with its turnings.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet IsVertexIso isCompact_of_isCompactPolyhedron)
open Canon.MarkedSphere (toComplex)
open HandleCalculus

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The orientation a complex induces on itself is the given one. -/
theorem inducedOrientation_self [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {m : ℕ}
    (ω : K.Orientation (m + 1)) (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2)
    (hsub : ∀ s ∈ K.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    inducedOrientation ω hKc hsub = ω := by
  ext u
  by_cases hu : K.IsOrderedFace u
  · obtain ⟨hc, -⟩ := (exists_volume_ne_zero ω hKc hsub hu).choose_spec
    have hval := hc.unique (c' := (ω.toFun u : ℝ))
      ⟨u, 1, hu, fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h],
        fun i ↦ by simp [Matrix.one_apply], fun i ↦ by simp [Matrix.one_apply], by simp⟩
    simp only [inducedOrientation, dif_pos hu, hval]
    rcases ω.toFun_eq_one_or u hu with h | h <;> simp [h]
  · simp only [inducedOrientation, dif_neg hu, ω.toFun_eq_zero u hu]

variable [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E}
  {hc : IsCentreMap K c} {X : Set E} {σ : Finset E} {H : E → E}

/-- The two coordinates as one point of the cube. -/
theorem torusPoint_eq_sheetCoord_symm (a w : ℂ) :
    torusPoint (toComplex.symm a, toComplex.symm w) = LineField.sheetCoord.symm (a, w) :=
  funext fun i ↦ by fin_cases i <;> simp [torusPoint, toComplex, LineField.sheetCoord]

variable (hK : K.IsCombinatorialManifoldWithBoundary 4) (ω : K.Orientation 4)
  (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X)
  (hc₁ : IsCentreMap (derived K c hc) c₁) (hσ : σ ∈ (restrict K X).faces) (hσ3 : σ.card = 3)
include hK hX hfull hσ hσ3

/-- Where a low extension extends it does not turn. -/
theorem exists_hasBlockTurning_zero (hext : BlockExtends hc hc c₁ c₁ X id σ H) :
    ∃ g α β, IsTriangleChart hc₁ X σ g α β ∧ ω.IsPositiveCube g ∧ HasBlockTurning g H 0 := by
  obtain ⟨g, α, β, hg, hpos⟩ := exists_positiveTriangleChart hK ω hX hfull hc₁ hσ.1 hσ3 hσ.2
  obtain ⟨H₂, hH₂, hH₂f, hH₂H⟩ := hext
  refine ⟨g, α, β, hg, hpos, hg.hasBlockTurning_zero hH₂ hH₂f hσ.1 fun x hx ↦ ?_⟩
  obtain ⟨τ, ⟨hτ, hτσ⟩, hxτ⟩ := mem_iUnion₂.1 hx
  rw [Finset.pair_comm] at hxτ
  exact hH₂H τ ⟨hτ, (Finset.coe_subset.2 hτσ.subset).trans hσ.2⟩
    (by have := Finset.card_lt_card hτσ; omega) hτσ.subset hxτ

/-- **The last triangle.**  A reversing low extension of the identity that extends over the other
triangles of a region turns at the last one, on a disc edge, twice the gleam. -/
theorem exists_root_hasBlockTurning (hH : IsLowExtension hc hc c₁ c₁ ω ω.reverse X id H)
    (hext : ∀ τ ∈ (restrict K X).faces, τ.card = 3 → τ ≠ σ → c τ ∈ regionAt X (c σ) →
      BlockExtends hc hc c₁ c₁ X id τ H)
    (hedge : ∃ e σ', e ∈ (restrict K X).faces ∧ e.card = 2 ∧ σ' ∈ (restrict K X).faces ∧
      σ'.card = 3 ∧ σ' ≠ σ ∧ e ⊆ σ ∧ e ⊆ σ' ∧
      ∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ')
    {k : ℝ} (hgl : ∀ M : RegionLineField ω X (regionAt X (c σ)), M.gleam = k) :
    ∃ g α β, IsTriangleChart hc₁ X σ g α β ∧ ω.IsPositiveCube g ∧
      HasBlockTurning g H (2 * k) := by
  classical
  obtain ⟨e, σ', he, hec, hσ', hσ'3, hne, heσ, heσ', honly⟩ := hedge
  have hKc : ∀ s ∈ K.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs
  have hiso : IsVertexIso id (restrict K X) (restrict K X) := ⟨injOn_id _, by simp⟩
  have hf : IsPiecewiseAffineBijOn id X X :=
    ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, bijOn_id _⟩
  have haff : ∀ s ∈ (restrict K X).faces,
      ∃ g : E →ᴬ[ℝ] E, EqOn id g (convexHull ℝ (s : Set E)) :=
    fun _ _ ↦ ⟨ContinuousAffineMap.id ℝ E, fun _ _ ↦ rfl⟩
  have hcc : ∀ s ∈ (restrict K X).faces, c (s.image id) = id (c s) := fun s _ ↦ by simp
  have hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁ (r.image id) = id (c₁ r) :=
    fun r _ ↦ by simp
  obtain ⟨g, α, β, hg, hpos⟩ := exists_positiveTriangleChart hK ω hX hfull hc₁ hσ.1 hσ3 hσ.2
  have heσ₀ : e ⊂ σ := heσ.ssubset_of_ne fun h ↦ by rw [h] at hec; omega
  -- the move
  obtain ⟨γ, p, ν, hγ, hp, hν, hνi, hν0⟩ := exists_rimData hK hK hX hX hiso hc₁ hc₁ hσ hσ3
  obtain ⟨R, hR, hfib, hzero, -⟩ := exists_lowMove_rimTurning_eq_zero hK hK hX hX hfull hfull hiso
    hf haff hcc hc₁ hc₁ hcent hH he hec hσ hσ3 hσ' hσ'3 hne.symm heσ heσ' honly hγ hp hν hνi hν0
    (ν₀ := ν) (by simpa using hν) (by simpa using hνi) (by simpa using hν0)
  have hRext := blockExtends_of_rimTurning_eq_zero (hH.comp_move hR hK.1 hKc hc₁) hK hK hX hX hfull
    hfull hiso hf haff hcc hc₁ hc₁ hcent hσ hσ3 hγ hp hν hνi hν0 hzero
  -- a point over an end of the edge
  obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 hec
  have hend := (lowRim_inter_vertex (hc := hc) hσ.1 hσ3 hec heσ hab hc₁).symm.subset rfl
  have hsub : chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c e ∈ r} ⊆
      chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}) :=
    chainSet_mono fun r hr ↦ ⟨hr.1, fun h ↦ heσ₀.ne (hc.injOn he.1 hσ.1
      (Finset.mem_singleton.1 ((mem_singleton_iff.1 h) ▸ hr.2)))⟩
  obtain ⟨q₀, hq₀, hq₀e⟩ := hg.low_rim.superset (hsub hend.1)
  -- the twist
  have hgT : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1,
      g q ∈ ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ} ↔
        ‖toComplex.symm (LineField.planeCoord q)‖ = 1 := fun q hq ↦
    (hg.mem_junction_iff hσ.1 hq).trans mem_plSphere_iff_norm
  have hmax : ∀ τ ∈ K.faces, σ ⊆ τ → (τ : Set E) ⊆ X → τ = σ := fun τ hτ hστ hτX ↦
    (Finset.eq_of_subset_of_card_le hστ
      (by have := card_le_three_of_subset hfull hX.1 hτ hτX; omega)).symm
  obtain ⟨w, v, -, hvc, hwv, hq⟩ := exists_torusConjugates hc₁ hσ hσ3 he.1 hec heσ₀ hg.bijOn
    hg.bijOn_low hg.bijOn_up hg.split hg.mem_iff hgT hq₀
    ⟨a, by simp [hab], hq₀e.symm ▸ hend.2⟩ hR hfib
  have hvi : ∀ p ∈ plSphere 1, InjOn (fun z ↦ (v (p, z)).2) (plBall 2) :=
      fun p hp z hz z' hz' h ↦ by
    have hx := hwv (p, z) ⟨hp, hz⟩
    have hx' := hwv (p, z') ⟨hp, hz'⟩
    have hvv : v (p, z) = v (p, z') := Prod.ext (hx.2.1.2.1.trans hx'.2.1.2.1.symm) h
    exact congrArg Prod.snd (hx.2.2.1.symm.trans ((congrArg w hvv).trans hx'.2.2.1))
  have hKK : IsSubdivision K K := ⟨rfl, fun s hs ↦ ⟨s, hs, subset_convexHull ℝ _⟩⟩
  have hopen : X ∩ dualCell (derived K c hc) c₁ {c σ} ⊆ openFace σ := fun x hx ↦
    mem_openFace_of_mem_dualCell hfull hc₁ hσ.1 hmax hx.1 hx.2
  obtain ⟨H₂, L₁, L', hH₂, hH₂f, hsign, hHv, hL⟩ := exists_gleam_sub_eq_twist hK ω hK ω.reverse hKc
    hKc hK hK hKK hKK hX hX hfull hfull hiso hf haff hcc hc₁ hc₁ hcent
    (by rw [inducedOrientation_self, inducedOrientation_self]; exact hH) hσ hσ3 hext
    (a := a) (e := e)
    (K.down_closed he.1 (by simp [hab]) (Finset.singleton_nonempty a))
    ((Finset.singleton_subset_iff.2 (heσ (by simp [hab]))).ssubset_of_ne fun h ↦ by
      simp [← h] at hσ3)
    hpos hg.bijOn hg.mem_iff hgT hopen
    (by rw [inducedOrientation_self]; exact hR) hRext hq₀ hvc (fun x hx ↦ (hwv x hx).2.1) hvi
    fun z hz ↦ (hq z hz).2
  rw [inducedOrientation_self, inducedOrientation_self] at hsign
  have hrev : HasSign ω ω H₂ (dualCell (derived K c hc) c₁ {c σ}) (-1) :=
    fun p d d' hp haff' hd hd' ↦ by
      have := hsign p d (-d') hp haff' hd (hasSignedVolume_reverse.2 (by rwa [neg_neg]))
      linarith
  -- the gleam for the other orientation
  have hL' : L'.gleam = -k := by
    have key : ∀ ω'' : K.Orientation 4, ω'' = ω →
        ∀ M : RegionLineField ω'' X (regionAt X (c σ)), M.gleam = k := by
      rintro _ rfl M
      exact hgl M
    have hrr : ω.reverse.reverse = ω := by
      ext f
      exact neg_neg (ω.toFun f)
    have h := key _ hrr L'.reversed
    rw [L'.gleam_reversed.1] at h
    linarith
  have h0 : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := LineField.mem_cube_of_norm_le (by simp)
  have hg0X : g 0 ∈ X := (hg.mem_iff 0 h0).2 (by apply Complex.ext <;> simp [normalCoord])
  have hdisc : g 0 ∈ discPoints X := connectedComponentIn_subset _ _
    (mem_regionAt_of_mem_closure hK.1 hfull hX.1 hσ hσ3 (y₀ := c σ)
      (subset_closure (mem_connectedComponentIn (centre_mem_discPoints hK.1 hfull hX.1 hc hσ hσ3)))
      (hc σ hσ.1) (hopen ⟨hg0X, hg.bijOn.bijOn.mapsTo h0⟩))
  -- the turning
  set ρ : ℂ × ℂ → ℂ := fun x ↦ toComplex (v (toComplex.symm x.1, toComplex.symm x.2)).2 with hρ
  have hn : ∀ γ : unitInterval → ℂ, Continuous γ → (∀ t, toComplex.symm (γ t) ∈ plSphere 1) →
      γ 1 = γ 0 → ∀ z : ℂ, toComplex.symm z ∈ plBall 2 → z ≠ 0 →
        Complex.logChange (fun t ↦ ρ (γ t, z)) =
          ((L'.gleam - L₁.gleam : ℝ) : ℂ) * Complex.logChange γ := by
    intro γ hγ hγs hγl z hz hz0
    set γ' : ℝ → Fin 2 → ℝ := IccExtend zero_le_one fun t ↦ toComplex.symm (γ t)
    have hγ' : ∀ t : unitInterval, γ' t = toComplex.symm (γ t) := fun t ↦
      IccExtend_val _ _ t
    have h := hL γ' ((toComplex.symm.continuous.comp hγ).Icc_extend').continuousOn
      (fun t ht ↦ by simpa [γ', IccExtend_of_mem zero_le_one _ ht] using hγs ⟨t, ht⟩)
      (by simp [γ', IccExtend_left, IccExtend_right, hγl]) (toComplex.symm z) hz
      fun e ↦ hz0 (toComplex.symm.injective (e.trans (map_zero _).symm))
    simp only [axisTurn, hγ', toComplex.apply_symm_apply] at h
    exact h
  refine ⟨g, α, β, hg, hpos, ?_⟩
  convert hg.hasBlockTurning_neg hH₂ hH₂f hK hX ω hdisc hrev (ρ := ρ)
    (toComplex.continuous.comp_continuousOn (continuous_snd.comp_continuousOn (hvc.comp
      ((toComplex.symm.continuous.comp continuous_fst).prodMk
        (toComplex.symm.continuous.comp continuous_snd)).continuousOn
      fun x hx ↦ ⟨hx.1, hx.2⟩)))
    (fun a w ha hw ↦ by
      simp only [hρ, toComplex.symm_apply_apply]
      exact (hwv (toComplex.symm a, toComplex.symm w) ⟨ha, hw⟩).2.1.1.2)
    (fun a w ha hw hw0 h ↦ hw0 (toComplex.symm.injective
      (((hwv (toComplex.symm a, toComplex.symm w) ⟨ha, hw⟩).2.1.2.2.1.1
        (toComplex.injective (h.trans (map_zero _).symm))).trans (map_zero _).symm)))
    (fun a w ha hw ↦ by
      have h := hHv _ (show (toComplex.symm a, toComplex.symm w) ∈ plSphere 1 ×ˢ plBall 2 from
        ⟨ha, hw⟩)
      rw [torusPoint_eq_sheetCoord_symm] at h
      refine h.trans (congrArg (fun q ↦ H₂ (g q)) ?_)
      rw [← torusPoint_eq_sheetCoord_symm]
      refine congrArg torusPoint (Prod.ext ?_ ?_)
      · exact (hwv (toComplex.symm a, toComplex.symm w) ⟨ha, hw⟩).2.1.2.1
      · simp [hρ])
    hn using 1
  rw [hL', hgl L₁]
  ring

omit hσ hσ3 in
/-- **The turnings of the reflection.**  If every triangle has a disc edge and the line fields of
each region have one gleam, some low extension of the identity to the opposite orientation turns
in positive product charts by numbers that add up to twice the gleam over each region. -/
theorem exists_turningReflection
    (hedge : ∀ σ ∈ (restrict K X).faces, σ.card = 3 → ∃ e σ', e ∈ (restrict K X).faces ∧
      e.card = 2 ∧ σ' ∈ (restrict K X).faces ∧ σ'.card = 3 ∧ σ' ≠ σ ∧ e ⊆ σ ∧ e ⊆ σ' ∧
      ∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ')
    (hgl : ∀ x ∈ discPoints X, ∀ L L' : RegionLineField ω X (regionAt X x),
      L.gleam = L'.gleam) :
    ∃ H, IsLowExtension hc hc c₁ c₁ ω ω.reverse X id H ∧ ∃ n : Finset E → ℝ,
      (∀ s ∈ (restrict K X).faces, s.card = 3 → ∃ g α β,
        IsTriangleChart hc₁ X s g α β ∧ ω.IsPositiveCube g ∧ HasBlockTurning g H (n s)) ∧
      ∀ s₀ ∈ (restrict K X).faces, s₀.card = 3 →
        ∀ (L : RegionLineField ω X (regionAt X (c s₀))) (S : Finset (Finset E)),
        (∀ s, s ∈ S ↔ s ∈ (restrict K X).faces ∧ s.card = 3 ∧ c s ∈ regionAt X (c s₀)) →
          ∑ s ∈ S, n s = 2 * L.gleam := by
  classical
  have hiso : IsVertexIso id (restrict K X) (restrict K X) := ⟨injOn_id _, by simp⟩
  have hf : IsPiecewiseAffineBijOn id X X :=
    ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, bijOn_id _⟩
  have haff : ∀ s ∈ (restrict K X).faces,
      ∃ g : E →ᴬ[ℝ] E, EqOn id g (convexHull ℝ (s : Set E)) :=
    fun _ _ ↦ ⟨ContinuousAffineMap.id ℝ E, fun _ _ ↦ rfl⟩
  have hcc : ∀ s ∈ (restrict K X).faces, c (s.image id) = id (c s) := fun s _ ↦ by simp
  have hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁ (r.image id) = id (c₁ r) :=
    fun r _ ↦ by simp
  obtain ⟨H₀, hH₀⟩ := exists_isLowExtension hK hK ω ω.reverse hX hX hfull hfull hiso hf haff hcc
    hc₁ hc₁ hcent
  obtain ⟨H, hH, hone⟩ := exists_forall_triangle_but_one (P := IsLowExtension hc hc c₁ c₁ ω
      ω.reverse X id) (Ext := BlockExtends hc hc c₁ c₁ X id) hK.1 hfull hX.1 hc hH₀
    fun H hH e σ σ' he hec hσ hσc hσ' hσ'c hne heσ heσ' honly ↦
      exists_blockExtends_move hK hK hX hX hfull hfull hiso hf haff hcc hc₁ hc₁ hcent hH he hec hσ
        hσc hσ' hσ'c hne heσ heσ' honly
  -- one triangle in each region, and the common gleam
  let IsRoot (D : Set E) (t : Finset E) : Prop := t ∈ (restrict K X).faces ∧ t.card = 3 ∧
    c t ∈ D ∧ ∀ τ ∈ (restrict K X).faces, τ.card = 3 → τ ≠ t → c τ ∈ D →
      BlockExtends hc hc c₁ c₁ X id τ H
  have hdisc := fun s (hs : s ∈ (restrict K X).faces) (hs3 : s.card = 3) ↦
    centre_mem_discPoints hK.1 hfull hX.1 hc hs hs3
  have hroot : ∀ s ∈ (restrict K X).faces, s.card = 3 →
      ∃ t, IsRoot (regionAt X (c s)) t := fun s hs hs3 ↦ by
    by_cases h : ∀ τ ∈ (restrict K X).faces, τ.card = 3 → τ ≠ s → c τ ∈ regionAt X (c s) →
        BlockExtends hc hc c₁ c₁ X id τ H
    · exact ⟨s, hs, hs3, mem_connectedComponentIn (hdisc s hs hs3), h⟩
    · push Not at h
      obtain ⟨t, ht, ht3, -, hts, hbad⟩ := h
      refine ⟨t, ht, ht3, hts, fun τ hτ hτ3 hne hτs ↦ hone t ht ht3 hbad τ hτ hτ3 hne ?_⟩
      unfold regionAt at hτs hts ⊢
      rw [connectedComponentIn_eq hts] at hτs
      exact hτs
  let root : Set E → Finset E := fun D ↦ if h : ∃ t, IsRoot D t then h.choose else ∅
  let gl : Set E → ℝ := fun D ↦
    if h : Nonempty (RegionLineField ω X D) then h.some.gleam else 0
  have hgl' : ∀ x ∈ discPoints X, ∀ L : RegionLineField ω X (regionAt X x),
      L.gleam = gl (regionAt X x) := fun x hx L ↦ by
    simp only [gl, dif_pos (⟨L⟩ : Nonempty (RegionLineField ω X (regionAt X x)))]
    exact hgl x hx _ _
  refine ⟨H, hH, fun s ↦ if root (regionAt X (c s)) = s then 2 * gl (regionAt X (c s)) else 0,
    fun s hs hs3 ↦ ?_, fun s₀ hs₀ hs₀3 L S hS ↦ ?_⟩
  · have hex := hroot s hs hs3
    have hspec : IsRoot (regionAt X (c s)) (root (regionAt X (c s))) := by
      simp only [root, dif_pos hex]
      exact hex.choose_spec
    simp only
    by_cases h : root (regionAt X (c s)) = s
    · rw [if_pos h]
      rw [h] at hspec
      exact exists_root_hasBlockTurning hK ω hX hfull hc₁ hs hs3 hH hspec.2.2.2
        (hedge s hs hs3) fun M ↦ hgl' _ (hdisc s hs hs3) M
    · rw [if_neg h]
      refine exists_hasBlockTurning_zero hK ω hX hfull hc₁ hs hs3 (hspec.2.2.2 s hs hs3 ?_ ?_)
      · exact fun e ↦ h e.symm
      · exact mem_connectedComponentIn (hdisc s hs hs3)
  · have hreg : ∀ s ∈ S, regionAt X (c s) = regionAt X (c s₀) := fun s hs ↦
      (connectedComponentIn_eq ((hS s).1 hs).2.2).symm
    have hex := hroot s₀ hs₀ hs₀3
    have hspec : IsRoot (regionAt X (c s₀)) (root (regionAt X (c s₀))) := by
      simp only [root, dif_pos hex]
      exact hex.choose_spec
    have hrS : root (regionAt X (c s₀)) ∈ S := (hS _).2 ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
    rw [Finset.sum_eq_single (root (regionAt X (c s₀)))
      (fun s hs hne ↦ if_neg fun e ↦ hne (by rw [← hreg s hs, e]))
      (fun h ↦ absurd hrS h), hreg _ hrS, if_pos rfl, hgl' _ (hdisc s₀ hs₀ hs₀3) L]

end ShadowSignature

end
