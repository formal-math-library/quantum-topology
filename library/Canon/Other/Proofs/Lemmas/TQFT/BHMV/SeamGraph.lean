import Canon.Other.Proofs.Lemmas.Analysis.CrossingGraph
import Canon.Other.Proofs.Lemmas.Analysis.Finger
import Canon.Other.Proofs.Lemmas.Skein.Diagram.FlatShadow
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift

/-!
# Flat shadows across the axis of a strip

Where the shadow of a flat link crosses the axis of a strip transversally it is the graph of a
function of the second coordinate; conversely a flat shadow inside such a graph is transverse to
the axis.

## Main results

* `Canon.FramedLink.IsFlat.exists_graph`
* `Canon.FramedLink.IsFlat.linearIndependent_of_graph`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [I.Boundaryless]
  {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {φ : ℝ × ℝ → F}

/-- The shadow of a component, read in a strip near a point over it. -/
lemma exists_shadow_reading (hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ) (hi : Injective φ)
    (hd : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ q)) (i : Fin L.numComponents) {t₀ : ℝ}
    (ht₀ : (L.curve i t₀).1 ∈ range φ) :
    ∃ h : ℝ → ℝ × ℝ, ContDiff ℝ ∞ h ∧ (∀ᶠ t in 𝓝 t₀, φ (h t) = (L.curve i t).1) ∧
      L.shadowVelocity I Prod.fst i t₀ = mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (h t₀) (deriv h t₀) := by
  obtain ⟨hU, hinv⟩ := isOpen_range_and_contMDiffOn_invFun hs hi hd
  have hc := L.contMDiff_curve_fst i
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 (hU.preimage hc.continuous) t₀ ht₀
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ :=
    exists_evenWeight (show 0 < η / 3 by positivity) (show η / 3 < η / 2 by linarith)
  set κ : ℝ → ℝ := fun t => t₀ + (t - t₀) * χ (t - t₀) with hκdef
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.add
    ((contDiff_id.sub contDiff_const).mul (hχ.comp (contDiff_id.sub contDiff_const)))
  have hκm : ∀ t, (L.curve i (κ t)).1 ∈ range φ := fun t => by
    refine hηU (Metric.mem_ball.2 ?_)
    rw [Real.dist_eq, hκdef, add_sub_cancel_left]
    rcases le_or_gt (η / 2) |t - t₀| with h | h
    · rw [hχ0 _ h, mul_zero, abs_zero]; exact hη
    · rw [abs_mul, abs_of_nonneg (hχ01 _).1]
      exact ((mul_le_of_le_one_right (abs_nonneg _) (hχ01 _).2).trans_lt h).trans (half_lt_self hη)
  set h : ℝ → ℝ × ℝ := fun t => invFun φ (L.curve i (κ t)).1
  have hh : ContDiff ℝ ∞ h := contMDiff_iff_contDiff.1
    (hinv.comp_contMDiff (hc.comp hκ.contMDiff) hκm)
  have hev : ∀ᶠ t in 𝓝 t₀, φ (h t) = (L.curve i t).1 := by
    filter_upwards [Metric.ball_mem_nhds t₀ (show 0 < η / 3 by positivity)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    refine (invFun_eq (hκm t)).trans ?_
    rw [hκdef]
    simp only [hχ1 _ ht.le, mul_one, add_sub_cancel]
  refine ⟨h, hh, hev, ?_⟩
  show mfderiv 𝓘(ℝ) I (fun u => (L.curve i u).1) t₀ (1 : ℝ) = _
  have hev' : (φ ∘ h) =ᶠ[𝓝 t₀] fun t => (L.curve i t).1 := hev
  rw [hev'.symm.mfderiv_eq,
    mfderiv_comp t₀ (hs.mdifferentiableAt (by simp))
      (hh.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

/-- A flat shadow which near a point of the axis lies on the graph of a function of the second
coordinate is transverse to the axis there. -/
theorem IsFlat.linearIndependent_of_graph (hL : L.IsFlat)
    (hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ) (hi : Injective φ)
    (hd : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ q)) {X₀ : ℝ} {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 (X₀, (0 : ℝ)))
    (hgraph : ∀ q ∈ U, φ q ∈ L.shadow → q.1 = f q.2) {i : Fin L.numComponents} {t : ℝ}
    (ht : (L.curve i t).1 = φ (X₀, 0)) :
    LinearIndependent ℝ ![L.shadowVelocity I Prod.fst i t,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (X₀, 0) ((1, 0) : ℝ × ℝ) : E)] := by
  obtain ⟨h, hh, hev, hv⟩ := exists_shadow_reading (L := L) hs hi hd i (t₀ := t)
    ⟨_, ht.symm⟩
  have h0 : h t = (X₀, 0) := hi (hev.self_of_nhds.trans ht)
  have hf' : (fun u => (h u).1) =ᶠ[𝓝 t] fun u => f (h u).2 := by
    filter_upwards [hev, hh.continuous.continuousAt.preimage_mem_nhds (h0.symm ▸ hU)] with u hu hm
    exact hgraph _ hm (hu ▸ mem_shadow.2 ⟨i, u, rfl⟩)
  have hne : L.shadowVelocity I Prod.fst i t ≠ 0 :=
    hL.isVerticallyFramed.curveVelocity_fst_ne_zero i t
  have hD := ((hh.differentiable (by simp)) t).hasDerivAt
  have hD2 : HasDerivAt (fun u => (h u).2) (deriv h t).2 t :=
      hD.hasFDerivAt.snd.hasDerivAt.congr_deriv
    (by simp)
  have hD1 : HasDerivAt (fun u => (h u).1) (deriv h t).1 t :=
      hD.hasFDerivAt.fst.hasDerivAt.congr_deriv
    (by simp)
  have e1 : (deriv h t).1 = deriv f (h t).2 * (deriv h t).2 :=
    hD1.unique ((((hf _).hasDerivAt).comp t hD2).congr_of_eventuallyEq hf')
  rw [hv] at hne ⊢
  have h2 : (deriv h t).2 ≠ 0 := fun h2 => hne (by
    have hz : deriv h t = 0 := Prod.ext (by rw [e1, h2, mul_zero]; rfl) h2
    exact (congrArg _ hz).trans (map_zero _))
  rw [h0]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (X₀, 0)
  have hDi : Injective D := (hd (X₀, 0)).1
  have hz : a • deriv h t + b • ((1, 0) : ℝ × ℝ) = 0 := hDi (by
    rw [map_add, map_smul, map_smul, map_zero]; exact hab)
  have ha : a = 0 := by
    have := congrArg Prod.snd hz
    simpa [h2] using this
  subst ha
  exact ⟨rfl, by simpa using congrArg Prod.fst hz⟩

/-- Where the shadow of a flat link crosses the axis of a strip transversally it is, in a small
box, the graph of a smooth function of the second coordinate. -/
theorem IsFlat.exists_graph [T2Space F] (hL : L.IsFlat)
    (hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ) (hi : Injective φ)
    (hd : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ q)) {X₀ : ℝ}
    (hmem : φ (X₀, 0) ∈ L.shadow)
    (htr : ∀ i t, (L.curve i t).1 = φ (X₀, 0) → LinearIndependent ℝ
      ![L.shadowVelocity I Prod.fst i t,
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (X₀, 0) ((1, 0) : ℝ × ℝ) : E)]) :
    ∃ (ε δ : ℝ) (f : ℝ → ℝ), 0 < ε ∧ 0 < δ ∧ ContDiff ℝ ∞ f ∧ f 0 = X₀ ∧
      (∀ Y, |Y| ≤ ε → |f Y - X₀| < δ) ∧
      ∀ X Y, |X - X₀| ≤ δ → |Y| ≤ ε → (φ (X, Y) ∈ L.shadow ↔ X = f Y) := by
  obtain ⟨i, t₀, ht₀⟩ := mem_shadow.1 hmem
  obtain ⟨h, hh, hev, hv⟩ := exists_shadow_reading (L := L) hs hi hd i (t₀ := t₀)
    ⟨_, ht₀.symm⟩
  have h0 : h t₀ = (X₀, 0) := hi (hev.self_of_nhds.trans ht₀)
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (X₀, 0)
  have h2 : (deriv h t₀).2 ≠ 0 := fun h2 => by
    have hli := LinearIndependent.pair_iff.1 (htr i t₀ ht₀) 1 (-(deriv h t₀).1) (by
      rw [one_smul, hv, h0]
      show D (deriv h t₀) + -(deriv h t₀).1 • D (1, 0) = 0
      rw [neg_smul, ← map_smul, ← sub_eq_add_neg, sub_eq_zero]
      exact congrArg _ (Prod.ext (by simp) (by simp [h2])))
    exact one_ne_zero hli.1
  obtain ⟨g, W, hW, hW0, hg, hg0, hhg, hgh⟩ :=
    exists_graph_of_transverse hh (congrArg Prod.snd h0) h2
  rw [h0] at hg0
  obtain ⟨η, hη, hηev⟩ := Metric.eventually_nhds_iff.1 (hev.and hhg)
  set η' := min η (1 / 4)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  obtain ⟨w, hw, hwW⟩ := Metric.isOpen_iff.1 hW 0 hW0
  obtain ⟨f, hf, hfeq⟩ : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ Y, |Y| ≤ w / 3 → f Y = g Y := by
    obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ :=
      exists_evenWeight (show 0 < w / 3 by positivity) (show w / 3 < w / 2 by linarith)
    refine ⟨fun Y => g (Y * χ Y), contDiffOn_univ.1 (hg.comp (contDiff_id.mul hχ).contDiffOn
      fun Y _ => hwW ?_), fun Y hY => by simp [hχ1 Y hY]⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    rcases le_or_gt (w / 2) |Y| with h' | h'
    · show |Y * χ Y| < w
      rw [hχ0 _ h', mul_zero, abs_zero]; exact hw
    · show |Y * χ Y| < w
      rw [abs_mul, abs_of_nonneg (hχ01 _).1]
      exact ((mul_le_of_le_one_right (abs_nonneg _) (hχ01 _).2).trans_lt h').trans
        (half_lt_self hw)
  have hf0 : f 0 = X₀ := by rw [hfeq 0 (by simp; positivity), hg0]
  -- the rest of the shadow stays away
  set K : Set F := ⋃ j, (fun t => (L.curve j t).1) ''
    (if j = i then Icc (t₀ + η') (t₀ + 1 - η') else Icc 0 1)
  have hK : IsClosed K := (isCompact_iUnion fun j => IsCompact.image
    (by split_ifs <;> exact isCompact_Icc) (L.contMDiff_curve_fst j).continuous).isClosed
  have hper : ∀ j t (m : ℤ), L.curve j (t + m) = L.curve j t := fun j t m => by
    simpa using ((L.periodic_band_proj j).int_mul m) t
  have hcover : ∀ y ∈ L.shadow, y ∈ K ∨ ∃ t, dist t t₀ < η' ∧ (L.curve i t).1 = y := by
    intro y hy
    obtain ⟨j, t, rfl⟩ := mem_shadow.1 hy
    by_cases hj : j = i
    · subst hj
      obtain ⟨u, hu, e⟩ : ∃ u ∈ Ico (t₀ - η') (t₀ - η' + 1), L.curve j u = L.curve j t :=
        ⟨toIcoMod one_pos (t₀ - η') t, toIcoMod_mem_Ico one_pos _ _, by
          rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, mul_one, sub_eq_add_neg,
            ← Int.cast_neg, hper]⟩
      rcases lt_or_ge u (t₀ + η') with hu' | hu'
      · rcases eq_or_lt_of_le hu.1 with hu1 | hu1
        · refine .inl (mem_iUnion.2 ⟨j, t₀ + 1 - η', ?_, ?_⟩)
          · rw [if_pos rfl]
            exact ⟨by linarith [show η' ≤ 1 / 4 from min_le_right _ _], le_rfl⟩
          · show (L.curve j _).1 = _
            rw [← e, ← hu1, show t₀ + 1 - η' = t₀ - η' + ((1 : ℤ) : ℝ) by push_cast; ring, hper]
        · exact .inr ⟨u, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith, by rw [e]⟩
      · refine .inl (mem_iUnion.2 ⟨j, u, ?_, by show (L.curve j u).1 = _; rw [e]⟩)
        rw [if_pos rfl]
        exact ⟨hu', by linarith [hu.2]⟩
    · refine .inl (mem_iUnion.2 ⟨j, Int.fract t, ?_, ?_⟩)
      · rw [if_neg hj]; exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      · show (L.curve j _).1 = _
        rw [← hper j (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  have hXK : φ (X₀, 0) ∉ K := by
    rintro ⟨_, ⟨j, rfl⟩, u, hu, e⟩
    have hce : L.curve j u = L.curve i t₀ := hL.injOn_fst (L.proj_band_mem_image j u)
      (L.proj_band_mem_image i t₀) (e.trans ht₀.symm)
    obtain ⟨rfl, m, hm⟩ := L.isFramedLinkBand.injective j i u t₀ hce
    rw [if_pos rfl] at hu
    have hm1 : (-1 : ℝ) < m := by linarith [hu.2, hη']
    have hm2 : (m : ℝ) < 0 := by linarith [hu.1, hη']
    norm_cast at hm1 hm2
    omega
  obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage hs.continuous) (X₀, 0) hXK
  have hsurj : ∀ᶠ Y in 𝓝 (0 : ℝ), ∃ t ∈ Metric.ball t₀ η, h t = (g Y, Y) :=
    hgh _ (Metric.ball_mem_nhds _ hη)
  have hclose : ∀ᶠ Y in 𝓝 (0 : ℝ), |f Y - X₀| < δ / 2 := by
    have := (Metric.tendsto_nhds.1 (hf.continuous.tendsto 0)) (δ / 2) (half_pos hδ)
    simpa [Real.dist_eq, hf0] using this
  obtain ⟨ε₁, hε₁, hev₁⟩ := Metric.eventually_nhds_iff.1 (hsurj.and hclose)
  set ε := min (min (ε₁ / 2) (w / 3)) (δ / 2)
  have hε : 0 < ε := by positivity
  refine ⟨ε, δ / 2, f, hε, half_pos hδ, hf, hf0, fun Y hY => (hev₁ ?_).2, fun X Y hX hY => ?_⟩
  · rw [dist_zero_right, Real.norm_eq_abs]
    linarith [show ε ≤ ε₁ / 2 from (min_le_left _ _).trans (min_le_left _ _)]
  have hYw : |Y| ≤ w / 3 := hY.trans ((min_le_left _ _).trans (min_le_right _ _))
  constructor
  · intro hq
    rcases hcover _ hq with hK' | ⟨t, ht, e⟩
    · refine absurd hK' (hδK (Metric.mem_ball.2 ?_))
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (by linarith) (by linarith [show ε ≤ δ / 2 from min_le_right _ _])
    · obtain ⟨e1, e2⟩ := hηev (ht.trans_le (min_le_left _ _))
      have hh' : h t = (X, Y) := hi (e1.trans e)
      rw [hh'] at e2
      rw [hfeq Y hYw]
      exact e2
  · rintro rfl
    obtain ⟨⟨t, ht, e⟩, -⟩ := hev₁ (show dist Y 0 < ε₁ by
      rw [dist_zero_right, Real.norm_eq_abs]
      linarith [show ε ≤ ε₁ / 2 from (min_le_left _ _).trans (min_le_left _ _)])
    rw [hfeq Y hYw, ← e, (hηev ht).1]
    exact mem_shadow.2 ⟨i, t, rfl⟩

end Canon.FramedLink

end
