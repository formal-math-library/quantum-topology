/-
The germ of a reversing bijection at a disc point.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.DiscCharts
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.ChartSigns

/-!
# Reversing bijections at disc points

Let a PL bijection of a neighbourhood of a disc point of a flat polyhedron fix the polyhedron and
reverse the orientation.  In a positive chart it turns the normal coordinate the other way, so
the product of a function without zeros off the polyhedron with its composite by the bijection
has a logarithm near the point.

## Main results

* `ShadowSignature.exists_log_mul_of_reversed`: the logarithm.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open Geometry.SimplicialComplex.Orientation Canon Canon.Ends
open HandleCalculus HandleCalculus.LineField
open scoped ComplexConjugate

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {X S : Set E} {x : E} {H : E → E}

/-- At a disc point there is a small positive chart with the polyhedron as plane. -/
theorem exists_positive_discChart (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hx : x ∈ discPoints X) (ω : K.Orientation 4)
    (hS : S ∈ 𝓝[K.space] x) :
    ∃ g : (Fin 4 → ℝ) → E, ω.IsPositiveCube g ∧ g 0 = x ∧ g '' Icc (-1) 1 ⊆ S ∩ K.space ∧
      g '' Icc (-1) 1 ∈ 𝓝[K.space] x ∧
      ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ normalCoord q = 0 := by
  obtain ⟨g₀, hg₀, h00, hgW, hgn, hgX⟩ := exists_discChart hX hx
  have hI : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 0 :=
    pi_Icc_mem_nhds (fun _ => by simp) fun _ => by simp
  have hcont : ContinuousWithinAt g₀ (Icc (-1) 1) 0 := hg₀.continuousOn 0 (mem_of_mem_nhds hI)
  have hpre : g₀ ⁻¹' S ∈ 𝓝 (0 : Fin 4 → ℝ) := by
    refine nhdsWithin_eq_nhds.2 hI ▸ (tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩) (h00.symm ▸ hS)
    exact eventually_mem_nhdsWithin.mono fun q hq => hgW (mem_image_of_mem g₀ hq)
  obtain ⟨ρ, hρ, hρS⟩ := Metric.mem_nhds_iff.1 hpre
  set δ := min 1 (ρ / 2) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  let A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ := δ • LinearMap.id
  have hnorm : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, ‖A q‖ ≤ δ := fun q hq => by
    have hq1 : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      abs_le.2 ⟨hq.1 i, hq.2 i⟩
    simpa [A, norm_smul, abs_of_pos hδ] using mul_le_of_le_one_right hδ.le hq1
  have hA : MapsTo A (Icc (-1) 1) (Icc (-1 : Fin 4 → ℝ) 1) := fun q hq => by
    have h := (hnorm q hq).trans (min_le_left _ _)
    exact ⟨fun i => (abs_le.1 ((norm_le_pi_norm _ i).trans h)).1,
      fun i => (abs_le.1 ((norm_le_pi_norm _ i).trans h)).2⟩
  have hg₁ : IsPLEmbeddingOn (Icc (-1) 1) (g₀ ∘ A) :=
    IsPLEmbeddingOn.comp hg₀ (isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) A.toAffineMap
      fun a _ b _ e => smul_right_injective (Fin 4 → ℝ) hδ.ne' e) hA
  have himg : (g₀ ∘ A) '' Icc (-1) 1 ⊆ S ∩ K.space := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hρS (mem_ball_zero_iff.2 ((hnorm q hq).trans_lt
      ((min_le_right _ _).trans_lt (by linarith)))), hgW (mem_image_of_mem g₀ (hA hq))⟩
  have hnhds : (g₀ ∘ A) '' Icc (-1) 1 ∈ 𝓝[K.space] x := by
    have hball : closedBall (0 : Fin 4 → ℝ) δ ⊆ A '' Icc (-1) 1 := fun q hq => by
      rw [mem_closedBall_zero_iff] at hq
      refine ⟨δ⁻¹ • q, ?_, by simp [A, hδ.ne']⟩
      have h : ‖δ⁻¹ • q‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ, mul_one]
        exact hq
      exact ⟨fun i => (abs_le.1 ((norm_le_pi_norm _ i).trans h)).1,
        fun i => (abs_le.1 ((norm_le_pi_norm _ i).trans h)).2⟩
    rw [image_comp]
    refine nhdsWithin_le_of_mem hgn (h00 ▸ ?_)
    exact image_mem_nhdsWithin_image isCompact_Icc hg₀.continuousOn hg₀.1 (mem_of_mem_nhds hI)
      (mem_nhdsWithin_of_mem_nhds (mem_of_superset (closedBall_mem_nhds 0 hδ) hball))
  have hplane : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, (g₀ ∘ A) q ∈ X ↔ normalCoord q = 0 := fun q hq => by
    rw [Function.comp_apply, hgX _ (hA hq)]
    simp [A, normalCoord, Complex.ext_iff, hδ.ne']
  rcases exists_positive_cube (ω := ω) hK hg₁ (himg.trans inter_subset_right) with h | h
  · exact ⟨_, h, by simp [A, h00], himg, hnhds, hplane⟩
  · have e : (g₀ ∘ A ∘ negLastCoord) '' Icc (-1) 1 = (g₀ ∘ A) '' Icc (-1) 1 := by
      rw [← Function.comp_assoc, image_comp]
      congr 1
      exact Subset.antisymm (image_subset_iff.2 fun q hq => negLastCoord_mem hq)
        fun q hq => ⟨_, negLastCoord_mem hq, negLastCoord_negLastCoord q⟩
    refine ⟨_, h, by simp [A, h00], ?_, ?_, fun q hq => ?_⟩
    · rw [Function.comp_assoc, e]; exact himg
    · rw [Function.comp_assoc, e]; exact hnhds
    · rw [Function.comp_apply, hplane _ (negLastCoord_mem hq), normalCoord_negLastCoord,
        map_eq_zero]

/-- **The logarithm of the product.**  For a function without zeros off the polyhedron near a disc
point, the product with its composite by a reversing bijection that fixes the polyhedron has a
logarithm near the point. -/
theorem exists_log_mul_of_reversed (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hx : x ∈ discPoints X) (ω : K.Orientation 4)
    (hSc : IsCompact S) (hSK : S ⊆ K.space) (hS : S ∈ 𝓝[K.space] x)
    (hH : IsPiecewiseAffineBijOn H S S) (hfix : EqOn H id (X ∩ S))
    (hsign : HasSign ω ω H S (-1)) {Φ : E → ℂ} {O₀ : Set E} (hO₀ : O₀ ∈ 𝓝[K.space] x)
    (hΦ : ContinuousOn Φ (O₀ \ X)) (h0 : ∀ y ∈ O₀ \ X, Φ y ≠ 0) :
    ∃ O ∈ 𝓝[K.space] x, ∃ ℓ : E → ℂ, ContinuousOn ℓ (O \ X) ∧
      ∀ y ∈ O \ X, Complex.exp (ℓ y) = Φ y * Φ (H y) := by
  classical
  obtain ⟨g, hg, hg0, hgS, hgn, hgX⟩ :=
    exists_positive_discChart hK hX hx ω (inter_mem hS hO₀)
  have hgSS : g '' Icc (-1) 1 ⊆ S := fun y hy => (hgS hy).1.1
  have hgO : g '' Icc (-1) 1 ⊆ O₀ := fun y hy => (hgS hy).1.2
  have hI : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 0 :=
    pi_Icc_mem_nhds (fun _ => by simp) fun _ => by simp
  have hxS : x ∈ S := hgSS ⟨0, mem_of_mem_nhds hI, hg0⟩
  have hHx : H x = x := hfix ⟨hx.1, hxS⟩
  have hHX : ∀ y ∈ S, y ∉ X → H y ∉ X := fun y hy hyX h =>
    hyX ((hH.bijOn.injOn (hH.bijOn.mapsTo hy) hy (hfix ⟨h, hH.bijOn.mapsTo hy⟩)) ▸ h)
  -- the image chart turned over
  have hHg := (isPositiveCube_comp (ω' := ω.reverse) hK hK hg
    (fun y hy => (hgS hy).2) (S' := H '' (g '' Icc (-1) 1))
    ((image_mono hgSS).trans (hH.bijOn.image_eq.subset.trans hSK))
    ⟨hH.isPiecewiseAffineOn.mono hgSS, (hH.bijOn.injOn.mono hgSS).bijOn_image⟩
    fun p c c' hp haff hc hc' => by
      have := hsign p c (-c') (hp.trans hgSS) haff hc
        ((hasSignedVolume_reverse (ω := ω)).1 hc')
      linarith).2.negLastCoord
  have hrr : ω.reverse.reverse = ω := by
    ext f
    exact neg_neg (ω.toFun f)
  rw [hrr] at hHg
  set g' := H ∘ g ∘ negLastCoord with hg'def
  have himg' : g' '' Icc (-1) 1 = H '' (g '' Icc (-1) 1) := by
    rw [image_comp, image_comp]
    congr 2
    exact Subset.antisymm (image_subset_iff.2 fun q hq => negLastCoord_mem hq)
      fun q hq => ⟨_, negLastCoord_mem hq, negLastCoord_negLastCoord q⟩
  have hN : g' '' Icc (-1) 1 ∈ 𝓝[K.space] x := by
    have h := image_mem_nhdsWithin_image hSc hH.isPiecewiseAffineOn.1 hH.bijOn.injOn hxS
      (nhdsWithin_mono x hSK hgn)
    rw [hH.bijOn.image_eq, hHx, ← himg'] at h
    exact nhdsWithin_le_of_mem hS h
  -- the transition
  set U := interior (Icc (-1 : Fin 4 → ℝ) 1 ∩ g ⁻¹' (g' '' Icc (-1) 1))
  have hU0 : (0 : Fin 4 → ℝ) ∈ U := by
    rw [mem_interior_iff_mem_nhds]
    refine inter_mem hI (nhdsWithin_eq_nhds.2 hI ▸
      (tendsto_nhdsWithin_iff.2 ⟨hg.1.continuousOn 0 (mem_of_mem_nhds hI), ?_⟩) (hg0.symm ▸ hN))
    exact eventually_mem_nhdsWithin.mono fun q hq => (hgS (mem_image_of_mem g hq)).2
  have hplane : ∀ q ∈ U, normalCoord q = 0 →
      sheetCoord (Function.invFunOn g' (Icc (-1) 1) (g q)) =
        ((AffineMap.id ℝ ℂ) (sheetCoord q).1, 0) := by
    intro q hq hn
    have hq' := (interior_subset hq).1
    have hneg : negLastCoord q = q := by
      have h3 : q 3 = 0 := congrArg Complex.im hn
      funext i
      fin_cases i <;> simp [negLastCoord_apply, h3]
    have e : g' q = g q := by
      rw [hg'def, Function.comp_apply, Function.comp_apply, hneg]
      exact hfix ⟨(hgX q hq').2 hn, hgSS (mem_image_of_mem g hq')⟩
    rw [show Function.invFunOn g' (Icc (-1) 1) (g q) = q from
      e ▸ hHg.1.1.leftInvOn_invFunOn hq']
    exact Prod.ext rfl ((sheetCoord_snd q).trans hn)
  have hcu : Continuous fun u : ℂ => sheetCoord.symm (u, 0) :=
    sheetCoord.symm.toLinearMap.continuous_of_finiteDimensional.comp (by fun_prop)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 (hcu.isOpen_preimage U isOpen_interior) 0
    (show sheetCoord.symm ((0 : ℂ), (0 : ℂ)) ∈ U by rwa [Prod.mk_zero_zero, map_zero])
  set P := closedBall (0 : ℂ) (ρ / 2)
  obtain ⟨r, hr, l, hl, hlp⟩ := exists_normalCoord_transition hg hHg isOpen_interior
    (fun q hq => (interior_subset hq).1) (fun q hq => (interior_subset hq).2) (AffineMap.id ℝ ℂ)
    (by simp) hplane (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 (half_pos hρ))⟩
    fun u hu => hρU (closedBall_subset_ball (half_lt_self hρ) hu)
  set box := P ×ˢ (ball (0 : ℂ) r \ {0})
  have hbox : ∀ p ∈ box, sheetCoord.symm p ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
    fun p hp => (interior_subset (hlp p hp).1).1
  have hboxX : ∀ p ∈ box, g (sheetCoord.symm p) ∈ O₀ \ X := fun p hp => by
    refine ⟨hgO (mem_image_of_mem g (hbox p hp)), fun h => hp.2.2 ?_⟩
    have := (hgX _ (hbox p hp)).1 h
    rwa [← sheetCoord_snd, LinearEquiv.apply_symm_apply] at this
  obtain ⟨k, L, hL, hLp⟩ := Complex.exists_zpow_mul_exp (convex_closedBall (0 : ℂ) (ρ / 2)) hr
    (F := fun p => Φ (g (sheetCoord.symm p)))
    (hΦ.comp (hg.1.continuousOn.comp
      sheetCoord.symm.toLinearMap.continuous_of_finiteDimensional.continuousOn hbox) hboxX)
    fun p hp => h0 _ (hboxX p hp)
  -- the neighbourhood
  set G := Function.invFunOn g (Icc (-1 : Fin 4 → ℝ) 1)
  have hG : ContinuousOn G (g '' Icc (-1) 1) := hg.1.continuousOn_invFunOn isCompact_Icc
  have hsc : Continuous (sheetCoord : (Fin 4 → ℝ) → ℂ × ℂ) :=
    (sheetCoord : (Fin 4 → ℝ) ≃ₗ[ℝ] ℂ × ℂ).toLinearMap.continuous_of_finiteDimensional
  set O := {y ∈ g '' Icc (-1) 1 | H y ∈ g '' Icc (-1) 1 ∧
    sheetCoord (G y) ∈ P ×ˢ ball (0 : ℂ) r ∧ sheetCoord (G (H y)) ∈ P ×ˢ ball (0 : ℂ) r}
  have hGx : sheetCoord (G x) = 0 := by
    rw [← hg0, show G (g 0) = 0 from hg.1.1.leftInvOn_invFunOn (mem_of_mem_nhds hI), map_zero]
  have hbn : P ×ˢ ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ × ℂ) :=
    prod_mem_nhds (closedBall_mem_nhds 0 (half_pos hρ)) (ball_mem_nhds 0 hr)
  have hHt : Tendsto H (𝓝[K.space] x) (𝓝[g '' Icc (-1) 1] x) := by
    have h : Tendsto H (𝓝[S] x) (𝓝[S] x) := by
      have := (hH.isPiecewiseAffineOn.1 x hxS).tendsto_nhdsWithin hH.bijOn.mapsTo
      rwa [hHx] at this
    exact (h.mono_right (nhdsWithin_le_of_mem (nhdsWithin_mono x hSK hgn))).mono_left
      (nhdsWithin_le_of_mem hS)
  have hGt : Tendsto (fun y => sheetCoord (G y)) (𝓝[g '' Icc (-1) 1] x) (𝓝 0) := by
    have := (hsc.comp_continuousOn hG) x ⟨0, mem_of_mem_nhds hI, hg0⟩
    rwa [ContinuousWithinAt, Function.comp_apply, hGx] at this
  refine ⟨O, ?_, ?_⟩
  · filter_upwards [hgn, hHt eventually_mem_nhdsWithin,
      (hGt.mono_left (nhdsWithin_le_of_mem hgn)) hbn, (hGt.comp hHt) hbn] with y h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  have hne : ∀ y ∈ O \ X, sheetCoord (G y) ∈ box ∧ sheetCoord (G (H y)) ∈ box := by
    have key : ∀ z ∈ g '' Icc (-1 : Fin 4 → ℝ) 1, z ∉ X →
        sheetCoord (G z) ∈ P ×ˢ ball (0 : ℂ) r → sheetCoord (G z) ∈ box := fun z hz hzX hzb => by
      refine ⟨hzb.1, hzb.2, fun h => hzX ?_⟩
      rw [← Function.invFunOn_eq hz]
      exact (hgX _ (Function.invFunOn_mem hz)).2 ((sheetCoord_snd _).symm.trans h)
    rintro y ⟨⟨hy, hHy, hb, hb'⟩, hyX⟩
    exact ⟨key y hy hyX hb, key _ hHy (hHX y (hgSS hy) hyX) hb'⟩
  refine ⟨fun y => k * ((Real.log (Complex.normSq (normalCoord (G (H y)))) : ℂ) +
    conj (l (sheetCoord (G (H y))))) + L (sheetCoord (G y)) + L (sheetCoord (G (H y))),
    ?_, fun y hy => ?_⟩
  · have h₁ : ContinuousOn (fun y => sheetCoord (G y)) (O \ X) :=
      (hsc.comp_continuousOn hG).mono fun y hy => hy.1.1
    have h₂ : ContinuousOn (fun y => sheetCoord (G (H y))) (O \ X) :=
      (hsc.comp_continuousOn hG).comp (hH.isPiecewiseAffineOn.1.mono fun y hy => hgSS hy.1.1)
        fun y hy => hy.1.2.1
    refine ((continuousOn_const.mul (((Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.log (Complex.continuous_normSq.comp_continuousOn
        (continuous_snd.comp_continuousOn h₂)) fun y hy => ?_))).add
      (Complex.continuous_conj.comp_continuousOn (hl.comp h₂ fun y hy => (hne y hy).2)))).add
      (hL.comp h₁ fun y hy => (hne y hy).1)).add (hL.comp h₂ fun y hy => (hne y hy).2)
    exact fun h => (hne y hy).2.2.2 (Complex.normSq_eq_zero.1 h)
  · obtain ⟨hp, hp'⟩ := hne y hy
    obtain ⟨hy₁, hy₂, -, -⟩ := hy.1
    have e₁ : g (G y) = y := Function.invFunOn_eq hy₁
    have e₂ : g (G (H y)) = H y := Function.invFunOn_eq hy₂
    have hv : Function.invFunOn g' (Icc (-1) 1) (g (G (H y))) = negLastCoord (G y) := by
      rw [e₂, show H y = g' (negLastCoord (G y)) by
        simp [hg'def, negLastCoord_negLastCoord, e₁]]
      exact hHg.1.1.leftInvOn_invFunOn (negLastCoord_mem (Function.invFunOn_mem hy₁))
    have hconj := (hlp _ hp').2
    rw [LinearEquiv.symm_apply_apply, show ((H ∘ g) ∘ ⇑negLastCoord) = g' from rfl, hv,
      normalCoord_negLastCoord,
      if_pos (by simp), zpow_one, sheetCoord_snd] at hconj
    have hnv : normalCoord (G y) =
        conj (normalCoord (G (H y))) * Complex.exp (conj (l (sheetCoord (G (H y))))) := by
      rw [← Complex.conj_conj (normalCoord (G y)), hconj, map_mul, ← Complex.exp_conj]
    have hq : normalCoord (G (H y)) ≠ 0 := hp'.2.2
    have h₁ := hLp _ hp
    have h₂ := hLp _ hp'
    simp only [LinearEquiv.symm_apply_apply, e₁, e₂, sheetCoord_snd] at h₁ h₂
    rw [h₁, h₂, hnv, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log (Complex.normSq_pos.2 hq), Complex.normSq_eq_conj_mul_self,
      mul_zpow, mul_zpow, mul_zpow]
    ring

end ShadowSignature
