/-
The turnings of maps that extend over the blocks of triangles.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.RadialTwist
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.RimTurning
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ReversedGerm
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.TriangleCharts

/-!
# Turnings in product charts

A map of the rim cells of a block that extends over the block does not turn in a product chart.
If it extends after a motion of the normal squares and the extension fixes the polyhedron and
reverses the orientation, it turns against that motion.

## Main results

* `ShadowSignature.IsTriangleChart.mem_junction_iff`: the rim cells in a product chart.
* `ShadowSignature.IsTriangleChart.hasBlockTurning_zero`: maps that extend do not turn.
* `ShadowSignature.IsTriangleChart.hasBlockTurning_neg`: the turning after a motion.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open Geometry.SimplicialComplex.Orientation Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet isCompact_of_isCompactPolyhedron)
open Canon.MarkedSphere (toComplex)
open HandleCalculus HandleCalculus.LineField

namespace ShadowSignature

/-- The plane coordinate of a point given by its two coordinates. -/
theorem planeCoord_sheetCoord_symm (p : ℂ × ℂ) : LineField.planeCoord (sheetCoord.symm p) = p.1 := rfl

/-- The normal coordinate of a point given by its two coordinates. -/
theorem normalCoord_sheetCoord_symm (p : ℂ × ℂ) : normalCoord (sheetCoord.symm p) = p.2 := rfl

/-- The point with the coordinates of two points of the square lies in the cube. -/
theorem sheetCoord_symm_mem {u w : ℂ} (hu : toComplex.symm u ∈ plBall 2)
    (hw : toComplex.symm w ∈ plBall 2) : sheetCoord.symm (u, w) ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  have h0 : |u.re| ≤ 1 := by simpa [toComplex] using hu 0
  have h1 : |u.im| ≤ 1 := by simpa [toComplex] using hu 1
  have h2 : |w.re| ≤ 1 := by simpa [toComplex] using hw 0
  have h3 : |w.im| ≤ 1 := by simpa [toComplex] using hw 1
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
  exacts [(abs_le.1 h0).1, (abs_le.1 h1).1, (abs_le.1 h2).1, (abs_le.1 h3).1, (abs_le.1 h0).2,
    (abs_le.1 h1).2, (abs_le.1 h2).2, (abs_le.1 h3).2]

/-- A multiple by a number of `[0, 1]` of a point of the square lies in it. -/
theorem symm_smul_mem_plBall {u : ℂ} (hu : toComplex.symm u ∈ plBall 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : toComplex.symm (s • u) ∈ plBall 2 := fun i ↦ by
  rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs.1]
  exact mul_le_one₀ hs.2 (abs_nonneg _) (hu i)

/-- The turning of a function without zeros off the plane along a loop is that along the loop of
its normal coordinates over the centre, shrunk or not. -/
theorem logChange_sheet_eq {F : (Fin 4 → ℝ) → ℂ}
    (hF : ContinuousOn F (Icc (-1) 1 ∩ {q | normalCoord q ≠ 0}))
    (h0 : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, F q = 0 → normalCoord q = 0) {γ w : unitInterval → ℂ}
    (hγ : Continuous γ) (hw : Continuous w) (hγb : ∀ t, toComplex.symm (γ t) ∈ plBall 2)
    (hwb : ∀ t, toComplex.symm (w t) ∈ plBall 2) (hw0 : ∀ t, w t ≠ 0) (hγl : γ 1 = γ 0)
    (hwl : w 1 = w 0) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Complex.logChange (fun t ↦ F (sheetCoord.symm (γ t, w t))) =
      Complex.logChange (fun t ↦ F (sheetCoord.symm (0, s • w t))) := by
  set G : unitInterval × unitInterval → ℂ := fun p ↦
    F (sheetCoord.symm ((1 - (p.2 : ℝ)) • γ p.1, (1 - (p.2 : ℝ) * (1 - s)) • w p.1))
  have hc : ∀ u : unitInterval, 1 - (u : ℝ) * (1 - s) ∈ Ioc (0 : ℝ) 1 := fun u ↦
    ⟨by nlinarith [u.2.1, u.2.2, hs.1, hs.2], by nlinarith [u.2.1, u.2.2, hs.1, hs.2]⟩
  have hmem : ∀ p : unitInterval × unitInterval,
      sheetCoord.symm ((1 - (p.2 : ℝ)) • γ p.1, (1 - (p.2 : ℝ) * (1 - s)) • w p.1) ∈
        Icc (-1 : Fin 4 → ℝ) 1 := fun p ↦
    sheetCoord_symm_mem (symm_smul_mem_plBall (hγb _) ⟨by linarith [p.2.2.2], by linarith [p.2.2.1]⟩)
      (symm_smul_mem_plBall (hwb _) (Ioc_subset_Icc_self (hc _)))
  have hG : Continuous G := hF.comp_continuous
    (sheetCoord.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (hγ.comp continuous_fst)).prodMk
        ((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).mul
          continuous_const)).smul (hw.comp continuous_fst))))
    fun p ↦ ⟨hmem p, by
      rw [mem_ofPred_eq, normalCoord_sheetCoord_symm]
      exact smul_ne_zero (hc p.2).1.ne' (hw0 _)⟩
  have hne : ∀ p, G p ≠ 0 := fun p e ↦ by
    have h := h0 _ (hmem p) e
    rw [normalCoord_sheetCoord_symm] at h
    exact smul_ne_zero (hc p.2).1.ne' (hw0 _) h
  have key := Complex.logChange_boundary hG hne
  have hside : (fun u ↦ G (1, u)) = fun u ↦ G (0, u) := funext fun u ↦ by simp [G, hγl, hwl]
  rw [hside] at key
  have e0 : (fun t ↦ G (t, 0)) = fun t ↦ F (sheetCoord.symm (γ t, w t)) :=
    funext fun t ↦ by simp [G]
  have e1 : (fun t ↦ G (t, 1)) = fun t ↦ F (sheetCoord.symm (0, s • w t)) :=
    funext fun t ↦ by simp [G]
  rw [e0, e1] at key
  linear_combination key

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {X : Set E}
  {hc₁ : IsCentreMap (derived K c hc) c₁} {σ : Finset E} {g : (Fin 4 → ℝ) → E}
  {α β : (Fin 2 → ℝ) → E} {H H₂ : E → E}

namespace IsTriangleChart

/-- The rim cells are where the plane coordinate is on the boundary of the square. -/
theorem mem_junction_iff [FiniteDimensional ℝ E] (hg : IsTriangleChart hc₁ X σ g α β)
    (hσ : σ ∈ K.faces) {q : Fin 4 → ℝ} (hq : q ∈ Icc (-1 : Fin 4 → ℝ) 1) :
    g q ∈ ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ} ↔
      toComplex.symm (LineField.planeCoord q) ∈ plSphere 1 := by
  have hgq : g q ∈ dualCell (derived K c hc) c₁ {c σ} := hg.bijOn.bijOn.mapsTo hq
  have hpp : toComplex.symm (LineField.planeCoord q) ∈ plBall 2 := fun i ↦ by
    fin_cases i
    · simpa [toComplex, LineField.planeCoord] using abs_le.2 ⟨hq.1 0, hq.2 0⟩
    · simpa [toComplex, LineField.planeCoord] using abs_le.2 ⟨hq.1 1, hq.2 1⟩
  constructor
  · intro h
    obtain ⟨τ, ⟨hτ, hτσ⟩, hx⟩ := mem_iUnion₂.1 h
    have hne : c τ ≠ c σ := fun e ↦ hτσ.ne (hc.injOn hτ hσ e)
    have harc := chainSet_mono (c := c₁) (T := derived K c hc) (S' := lowChains K c σ \ {{c σ}})
      (fun r hr ↦ ⟨hr.1, fun e ↦ hne (Finset.mem_singleton.1 ((mem_singleton_iff.1 e) ▸ hr.2))⟩)
      (splitMap_mem_arc hc₁ hσ hτ hτσ.subset hx).1
    rw [hg.split q hq, ← hg.low_rim] at harc
    obtain ⟨p, hp, hpe⟩ := harc
    exact hg.bijOn_low.bijOn.injOn hp.1 hpp hpe ▸ hp
  · intro h
    have hrim : (splitMap σ hc₁ (g q)).1 ∈
        chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}) := by
      rw [hg.split q hq, ← hg.low_rim]
      exact mem_image_of_mem α h
    obtain ⟨τ, hτ, hτσ, harc⟩ := exists_face_of_mem_lowRim hc₁ hσ hrim
    have hup : (splitMap σ hc₁ (g q)).2 ∈ chainSet (derived K c hc) c₁ (upChains K c σ) := by
      have hb : toComplex.symm (normalCoord q) ∈ plBall 2 := fun i ↦ by
        fin_cases i
        · simpa [toComplex, normalCoord] using abs_le.2 ⟨hq.1 2, hq.2 2⟩
        · simpa [toComplex, normalCoord] using abs_le.2 ⟨hq.1 3, hq.2 3⟩
      rw [hg.split q hq]
      exact hg.bijOn_up.bijOn.mapsTo hb
    have hm := (invFunOn_mem_junction hc₁ hσ hτ hτσ.subset harc hup).1
    rw [Prod.mk.eta, invFunOn_splitMap hc₁ hσ hgq] at hm
    exact mem_iUnion₂.2 ⟨τ, ⟨hτ, hτσ⟩, hm⟩

variable (hg : IsTriangleChart hc₁ X σ g α β)
  (hH₂ : IsPiecewiseAffineBijOn H₂ (dualCell (derived K c hc) c₁ {c σ})
    (dualCell (derived K c hc) c₁ {c σ}))
  (hfix : EqOn H₂ id (X ∩ dualCell (derived K c hc) c₁ {c σ}))
include hg hH₂ hfix

/-- The normal coordinate after the map has zeros on the polyhedron alone. -/
theorem normalCoord_map_eq_zero {q : Fin 4 → ℝ} (hq : q ∈ Icc (-1 : Fin 4 → ℝ) 1)
    (h : normalCoord (Function.invFunOn g (Icc (-1) 1) (H₂ (g q))) = 0) : normalCoord q = 0 := by
  set B := dualCell (derived K c hc) c₁ {c σ}
  have hgB : g q ∈ B := hg.bijOn.bijOn.mapsTo hq
  have hm : H₂ (g q) ∈ g '' Icc (-1) 1 := hg.bijOn.bijOn.image_eq ▸ hH₂.bijOn.mapsTo hgB
  have hX : H₂ (g q) ∈ X := Function.invFunOn_eq hm ▸ (hg.mem_iff _ (Function.invFunOn_mem hm)).2 h
  have he : H₂ (g q) = g q :=
    hH₂.bijOn.injOn (hH₂.bijOn.mapsTo hgB) hgB (hfix ⟨hX, hH₂.bijOn.mapsTo hgB⟩)
  exact (hg.mem_iff q hq).1 (he ▸ hX)

omit hfix in
/-- The normal coordinate after the map is continuous on the cube. -/
theorem continuousOn_normalCoord_map :
    ContinuousOn (fun q ↦ normalCoord (Function.invFunOn g (Icc (-1) 1) (H₂ (g q))))
      (Icc (-1) 1) := by
  have hinv : ContinuousOn (Function.invFunOn g (Icc (-1 : Fin 4 → ℝ) 1)) (g '' Icc (-1) 1) :=
    Jordan.continuousOn_invFunOn isCompact_Icc hg.bijOn.isPiecewiseAffineOn.1
      hg.bijOn.bijOn.injOn
  rw [hg.bijOn.bijOn.image_eq] at hinv
  exact continuous_normalCoord.comp_continuousOn (hinv.comp (hH₂.isPiecewiseAffineOn.1.comp
    hg.bijOn.isPiecewiseAffineOn.1 hg.bijOn.bijOn.mapsTo)
    fun q hq ↦ hH₂.bijOn.mapsTo (hg.bijOn.bijOn.mapsTo hq))

/-- **No turning.**  A map that extends over the block does not turn. -/
theorem hasBlockTurning_zero [FiniteDimensional ℝ E] (hσ : σ ∈ K.faces)
    (heq : EqOn H₂ H (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ})) :
    HasBlockTurning g H 0 := by
  intro γ hγ hγs hγl z hz hz0
  set F : (Fin 4 → ℝ) → ℂ := fun q ↦
    normalCoord (Function.invFunOn g (Icc (-1) 1) (H₂ (g q)))
  have hI : ∀ t, sheetCoord.symm (γ t, z) ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun t ↦
    sheetCoord_symm_mem (hγs t).1 hz
  rw [show (fun t : unitInterval ↦ normalCoord (Function.invFunOn g (Icc (-1) 1)
      (H (g (sheetCoord.symm (γ t, z)))))) = fun t ↦ F (sheetCoord.symm (γ t, z)) from
    funext fun t ↦ by
      simp only [F]
      rw [heq ((hg.mem_junction_iff hσ (hI t)).2
        (by rw [planeCoord_sheetCoord_symm]; exact hγs t))],
    logChange_sheet_eq ((hg.continuousOn_normalCoord_map hH₂).mono inter_subset_left)
      (fun q hq h ↦ hg.normalCoord_map_eq_zero hH₂ hfix hq h) hγ continuous_const
      (fun t ↦ (hγs t).1) (fun _ ↦ hz) (fun _ ↦ hz0) hγl rfl ⟨one_pos, le_rfl⟩]
  have hne : F (sheetCoord.symm (0, (1 : ℝ) • z)) ≠ 0 := fun e ↦ by
    rw [one_smul] at e
    have := hg.normalCoord_map_eq_zero hH₂ hfix
      (sheetCoord_symm_mem (by simp [plBall]) hz) e
    exact hz0 (by rwa [normalCoord_sheetCoord_symm] at this)
  simp only [one_smul] at hne ⊢
  rw [Complex.logChange_const hne, Complex.ofReal_zero, zero_mul]

/-- **The turning after a motion.**  A map that is an extension reversing the orientation, after
a motion of the normal squares over the rim, turns against the motion. -/
theorem hasBlockTurning_neg [FiniteDimensional ℝ E] (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (ω : K.Orientation 4)
    (hdisc : g 0 ∈ discPoints X)
    (hsign : HasSign ω ω H₂ (dualCell (derived K c hc) c₁ {c σ}) (-1)) {ρ : ℂ × ℂ → ℂ}
    (hρc : ContinuousOn ρ
      {p | toComplex.symm p.1 ∈ plSphere 1 ∧ toComplex.symm p.2 ∈ plBall 2})
    (hρb : ∀ a w : ℂ, toComplex.symm a ∈ plSphere 1 → toComplex.symm w ∈ plBall 2 →
      toComplex.symm (ρ (a, w)) ∈ plBall 2)
    (hρ0 : ∀ a w : ℂ, toComplex.symm a ∈ plSphere 1 → toComplex.symm w ∈ plBall 2 → w ≠ 0 →
      ρ (a, w) ≠ 0)
    (hH : ∀ a w : ℂ, toComplex.symm a ∈ plSphere 1 → toComplex.symm w ∈ plBall 2 →
      H (g (sheetCoord.symm (a, w))) = H₂ (g (sheetCoord.symm (a, ρ (a, w))))) {n : ℝ}
    (hn : ∀ γ : unitInterval → ℂ, Continuous γ → (∀ t, toComplex.symm (γ t) ∈ plSphere 1) →
      γ 1 = γ 0 → ∀ z : ℂ, toComplex.symm z ∈ plBall 2 → z ≠ 0 →
        Complex.logChange (fun t ↦ ρ (γ t, z)) = n * Complex.logChange γ) :
    HasBlockTurning g H (-n) := by
  intro γ hγ hγs hγl z hz hz0
  set I : Set (Fin 4 → ℝ) := Icc (-1) 1
  set B := dualCell (derived K c hc) c₁ {c σ}
  set Φ : E → ℂ := fun y ↦ normalCoord (Function.invFunOn g I y)
  have hgI : g '' I = B := hg.bijOn.bijOn.image_eq
  have hBK : B ⊆ K.space :=
    (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.subset
  have h0I : (0 : Fin 4 → ℝ) ∈ I := mem_cube_of_norm_le (by simp)
  have hgc : ContinuousOn g I := hg.bijOn.isPiecewiseAffineOn.1
  have hΦg : ∀ q ∈ I, Φ (g q) = normalCoord q := fun q hq ↦
    congrArg normalCoord (hg.bijOn.bijOn.injOn.leftInvOn_invFunOn hq)
  have hΦX : ∀ y ∈ B \ X, Φ y ≠ 0 := fun y hy h ↦ by
    have hyi : y ∈ g '' I := hgI ▸ hy.1
    exact hy.2 (Function.invFunOn_eq hyi ▸ (hg.mem_iff _ (Function.invFunOn_mem hyi)).2 h)
  have hΦc : ContinuousOn Φ B := continuous_normalCoord.comp_continuousOn
    (hgI ▸ Jordan.continuousOn_invFunOn isCompact_Icc hgc hg.bijOn.bijOn.injOn)
  obtain ⟨r, hr, -, hnb⟩ := exists_radius_image_mem_nhdsWithin hX hgc hg.bijOn.bijOn.injOn
    (hgI.subset.trans hBK) hdisc.1
  have hBn : B ∈ 𝓝[K.space] g 0 := hgI ▸ hnb 0 h0I (by simpa using hr.le)
  obtain ⟨O, hO, ℓ, hℓ, hℓe⟩ := exists_log_mul_of_reversed (Φ := Φ) hK hX hdisc ω
    (isCompact_of_isCompactPolyhedron (isCompactPolyhedron_dualCell (finite_derived hK.1)))
    hBK hBn hH₂ hfix hsign hBn (hΦc.mono sdiff_subset) hΦX
  -- the loop of the motion
  set w : unitInterval → ℂ := fun t ↦ ρ (γ t, z)
  have hwc : Continuous w := hρc.comp_continuous (hγ.prodMk continuous_const) fun t ↦ ⟨hγs t, hz⟩
  have hwb : ∀ t, toComplex.symm (w t) ∈ plBall 2 := fun t ↦ hρb _ _ (hγs t) hz
  have hw0 : ∀ t, w t ≠ 0 := fun t ↦ hρ0 _ _ (hγs t) hz hz0
  have hwl : w 1 = w 0 := by simp only [w, hγl]
  -- shrunk into the neighbourhood
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhdsWithin_iff.1
    ((tendsto_nhdsWithin_iff.2 ⟨(hgc 0 h0I).tendsto,
      eventually_mem_nhdsWithin.mono fun q hq ↦ hBK (hgI ▸ mem_image_of_mem g hq)⟩) hO)
  set s := min 1 (δ / 4)
  have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by linarith), min_le_left _ _⟩
  have hsI : ∀ t, sheetCoord.symm (0, s • w t) ∈ I := fun t ↦
    sheetCoord_symm_mem (by simp [plBall]) (symm_smul_mem_plBall (hwb t) (Ioc_subset_Icc_self hs))
  have hsO : ∀ t, g (sheetCoord.symm (0, s • w t)) ∈ O := fun t ↦ by
    refine hδO ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff hδ).2 fun i ↦ ?_), hsI t⟩
    have h2 : |(w t).re| ≤ 1 := by simpa [toComplex] using hwb t 0
    have h3 : |(w t).im| ≤ 1 := by simpa [toComplex] using hwb t 1
    have hs4 : s ≤ δ / 4 := min_le_right _ _
    have hs0 := hs.1
    fin_cases i <;>
      simp [sheetCoord, abs_of_pos hs0] <;> nlinarith [abs_nonneg (w t).re,
        abs_nonneg (w t).im]
  have hyX : ∀ t, g (sheetCoord.symm (0, s • w t)) ∉ X := fun t h ↦ by
    have := (hg.mem_iff _ (hsI t)).1 h
    rw [normalCoord_sheetCoord_symm] at this
    exact smul_ne_zero hs.1.ne' (hw0 t) this
  set F : (Fin 4 → ℝ) → ℂ := fun q ↦ Φ (H₂ (g q))
  have hF : ContinuousOn F I := hg.continuousOn_normalCoord_map hH₂
  have hF0 : ∀ q ∈ I, F q = 0 → normalCoord q = 0 := fun q hq h ↦
    hg.normalCoord_map_eq_zero hH₂ hfix hq h
  have hsc : Continuous fun t ↦ sheetCoord.symm ((0 : ℂ), s • w t) :=
    sheetCoord.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_const.prodMk (hwc.const_smul s))
  have hy : Continuous fun t ↦ g (sheetCoord.symm (0, s • w t)) := hgc.comp_continuous hsc hsI
  have hprod : Complex.logChange (fun t ↦ (s • w t) * F (sheetCoord.symm (0, s • w t))) = 0 := by
    rw [Complex.logChange_eq (ℓ := fun t ↦ ℓ (g (sheetCoord.symm (0, s • w t))))
      (hℓ.comp_continuous hy fun t ↦ ⟨hsO t, hyX t⟩) fun t ↦ by
        rw [hℓe _ ⟨hsO t, hyX t⟩, hΦg _ (hsI t), normalCoord_sheetCoord_symm]]
    simp only [hwl, sub_self]
  have hsw0 : ∀ t, s • w t ≠ 0 := fun t ↦ smul_ne_zero hs.1.ne' (hw0 t)
  have hFc : Continuous fun t ↦ F (sheetCoord.symm (0, s • w t)) := hF.comp_continuous hsc hsI
  rw [Complex.logChange_mul (γ := fun t ↦ s • w t) (γ' := fun t ↦ F (sheetCoord.symm (0, s • w t)))
    (hwc.const_smul s) hsw0 hFc
    fun t e ↦ hsw0 t (by simpa [normalCoord_sheetCoord_symm] using hF0 _ (hsI t) e)] at hprod
  have hsmul : Complex.logChange (fun t ↦ s • w t) = Complex.logChange w := by
    simp only [Complex.real_smul]
    exact Complex.logChange_const_mul (by exact_mod_cast hs.1.ne') hwc hw0
  rw [hsmul, hn γ hγ hγs hγl z hz hz0] at hprod
  rw [show (fun t : unitInterval ↦ normalCoord (Function.invFunOn g I
      (H (g (sheetCoord.symm (γ t, z)))))) = fun t ↦ F (sheetCoord.symm (γ t, w t)) from
    funext fun t ↦ by simp only [F, Φ, w]; rw [hH _ _ (hγs t) hz],
    logChange_sheet_eq (hF.mono inter_subset_left) hF0 hγ hwc (fun t ↦ (hγs t).1) hwb hw0 hγl hwl hs]
  push_cast
  linear_combination hprod

end IsTriangleChart

end ShadowSignature

end
