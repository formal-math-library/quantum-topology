import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxGood
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxShift
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One step to general position

A piece of a controlled curve is shifted by a generic small multiple of its weight. The bad
multiples are critical values of functions of one variable, together with finitely many single
values for the crossings of the second diagram and the ends, so they form a null set.
-/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S} {W : BoxSystem A B}
  {c : Fin B.numCurves → ℝ → S.carrier} {x : B.ends ⊕ Fin W.numInner} {l : ℤ} {a b δ : ℝ}

/-- Almost all multiples of the weight make the shifted piece good. -/
lemma BoxSystem.IsPiece.exists_null_bad (hp : W.IsPiece x l a b δ) (hc : W.IsControlled c)
    {θ₀ : ℝ} (hθ₀0 : 0 ≤ θ₀)
    (hθ₀ : ∀ θ : ℝ, |θ| ≤ θ₀ → ∀ t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc (W.box x).curve),
      ((W.box x).point c (t + l) + (θ * pieceWeight (B.isArc (W.box x).curve) a b t) • planePoint
          0 1
          ∈ (W.box x).region.coords.target) ∧
      (t ∈ Icc a b → t ∈ innerDomain (B.isArc (W.box x).curve) →
        (W.box x).point c (t + l) + (θ * pieceWeight (B.isArc (W.box x).curve) a b t) •
            planePoint 0 1
          ∈ bandRegion (W.box x).region.a (W.box x).region.b (W.box x).region.lo
            (W.box x).region.hi)) :
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ θ ∉ N, |θ| ≤ θ₀ →
      W.IsControlled ((W.box x).shiftCurves c l a b δ θ) →
      ∀ t ∈ Ioo a b ∩ paramDomain (B.isArc (W.box x).curve),
        IsGoodAt A B ((W.box x).shiftCurves c l a b δ θ) (W.box x).curve t := by
  set X := W.box x
  set f := pieceWeight (B.isArc X.curve) a b
  set T := Ioo a b ∩ innerDomain (B.isArc X.curve)
  set u := fun t => X.point c (t + l) 0
  set v := fun t => X.point c (t + l) 1
  set ψ : Fin X.numGraphs → ℝ → ℝ := fun k t => (X.strand k (u t) - v t) / f t
  set χ : S.carrier → ℝ → ℝ := fun p t => (X.region.coords p 1 - v t) / f t
  set endVal : Bool × Fin X.numGraphs → ℝ := fun q =>
    (derivWithin (X.strand q.2) (Icc X.region.a X.region.b) X.region.a *
      X.velocity c (endParam q.1 + l) 0 - X.velocity c (endParam q.1 + l) 1) /
        deriv f (endParam q.1)
  have hab : Ioo a b ⊆ Ioo (a - δ) (b + δ) :=
    Ioo_subset_Ioo (by linarith [hp.pos]) (by linarith [hp.pos])
  have hI : ∀ t ∈ Ioo a b ∩ paramDomain (B.isArc X.curve),
      t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc X.curve) := fun t ht =>
    ⟨Ioo_subset_Icc_self (hab ht.1), ht.2⟩
  have hTP : ∀ t ∈ T, t ∈ Ioo a b ∩ paramDomain (B.isArc X.curve) := fun t ht =>
    ⟨ht.1, innerDomain_subset _ ht.2⟩
  have hu : ∀ t ∈ T, u t ∈ Ioo X.region.a X.region.b := fun t ht => by
    simpa [u] using ((hθ₀ 0 (by simpa using hθ₀0) t (hI t (hTP t ht))).2
      (Ioo_subset_Icc_self ht.1) ht.2).1
  set Bad : Set ℝ := (⋃ k, ψ k '' {t ∈ T | deriv (ψ k) t = 0}) ∪
    (⋃ p ∈ A.crossingPoints, χ p '' {t ∈ T | u t = X.region.coords p 0}) ∪ range endVal
  refine ⟨Bad, ?_, fun θ hθN hθ hW t ht => ?_⟩
  · refine measure_union_null (measure_union_null (measure_iUnion_null fun k => ?_)
      ((measure_biUnion_null_iff A.finite_crossingPoints.countable).2 fun p _ => ?_))
      ((finite_range endVal).measure_zero _)
    · refine Skein.null_image_of_not_surjective volume le_rfl _ (fun t ht => ?_) fun t ht hs => ?_
      · obtain ⟨htT, -⟩ := ht
        have htu := hu t htT
        have hD : paramDomain (B.isArc X.curve) ∩ Ioo a b ∈ 𝓝 t :=
          inter_mem (mem_of_superset ((isOpen_innerDomain _).mem_nhds htT.2)
            (innerDomain_subset _)) (isOpen_Ioo.mem_nhds htT.1)
        have hd : DifferentiableAt ℝ (fun s => X.point c (s + l)) t :=
          (((X.contDiffOn_point hc.shaped (hc.source x)).comp
            (contDiff_id.add contDiff_const).contDiffOn fun s hs =>
              hp.mem_domain (hI s ⟨hs.2, hs.1⟩)).contDiffAt hD).differentiableAt (by simp)
        have hu' : DifferentiableAt ℝ u t :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp t hd
        have hv' : DifferentiableAt ℝ v t :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp t hd
        exact ((((X.isSection k).1.contDiffAt (Icc_mem_nhds htu.1 htu.2)).differentiableAt
          (by simp)).comp t hu' |>.sub hv').div
          (contDiff_pieceWeight.differentiable (by simp) t) (pieceWeight_pos htT.1 htT.2).ne'
      · obtain ⟨z, hz⟩ := hs 1
        rw [← toSpanSingleton_deriv, ht.2] at hz
        simp at hz
    · refine ((Set.Subsingleton.image ?_ _).finite.measure_zero _)
      rintro s ⟨hs, hs'⟩ s' ⟨ht, ht'⟩
      have := X.injOn_point hc.shaped (W.uniqueDiffOn_domain x) (hc.source x) (hc.velocity_ne x)
        (hp.mem_domain (hI s (hTP s hs))) (hp.mem_domain (hI s' (hTP s' ht))) (hs'.trans ht'.symm)
      linarith
  simp only [Bad, mem_union, not_or, mem_iUnion, not_exists] at hθN
  obtain ⟨⟨hψ, hχ⟩, hω⟩ := hθN
  set G := X.shiftCurves c l a b δ θ
  have htI := hI t ht
  have hsm := hW.shaped.contMDiffOn X.curve
  have hpt : G X.curve t ∈ X.region.coords.source ∧ X.region.coords (G X.curve t) =
      X.point c (t + l) + (θ * f t) • planePoint 0 1 := by
    rw [show G X.curve t = _ from hp.shiftCurves_of_mem hc (hab ht.1)]
    exact hp.shiftPiece_mem hc (fun θ h t ht => (hθ₀ θ h t ht).1) hθ htI
  have hvel := hp.velocity_shiftCurves hc (fun θ h t ht => (hθ₀ θ h t ht).1) hθ ht.2 (hab ht.1) hsm
  rcases mem_innerDomain_or_eq_endParam ht.2 with hi | ⟨he, β, rfl⟩
  · -- an inner parameter
    have hT : t ∈ T := ⟨ht.1, hi⟩
    have hf : 0 < f t := pieceWeight_pos ht.1 hi
    have hP : X.point G (t + l) = X.point c (t + l) + (θ * f t) • planePoint 0 1 := by
      rw [Box.point, hW.shaped.apply_add hp.shift]
      exact hpt.2
    have hV : X.velocity G (t + l) =
        X.velocity c (t + l) + (θ * deriv f t) • planePoint 0 1 := by
      rw [Box.velocity, hW.shaped.velocity_add hp.shift, hW.shaped.apply_add hp.shift]
      exact hvel
    have hband := (hθ₀ θ hθ t htI).2 (Ioo_subset_Icc_self ht.1) hi
    refine .of_add hW.shaped hp.shift
      (Box.isGoodAt_of_mem_carrier (innerDomain_add hp.shift hi) ?_ (fun hcr => ?_) fun k hk => ?_)
    · rw [GraphRegion.carrier_eq, hW.shaped.apply_add hp.shift]
      exact ⟨hpt.1, show X.region.coords (G X.curve t) ∈ _ by rw [hpt.2]; exact hband⟩
    · rw [hW.shaped.apply_add hp.shift] at hcr
      refine hχ _ hcr ⟨t, ⟨hT, ?_⟩, ?_⟩
      · rw [hpt.2]
        simp [u]
      · simp only [χ, v]
        rw [hpt.2, div_eq_iff hf.ne']
        simp
    · have e0 : X.point G (t + l) 0 = u t := by rw [hP]; simp [u]
      have e1 : X.point G (t + l) 1 = v t + θ * f t := by rw [hP]; simp [v]
      have f0 : X.velocity G (t + l) 0 = X.velocity c (t + l) 0 := by rw [hV]; simp
      have f1 : X.velocity G (t + l) 1 = X.velocity c (t + l) 1 + θ * deriv f t := by
        rw [hV]; simp
      rw [e0, e1] at hk
      rw [e0, f0, f1]
      intro hv
      refine hψ k ⟨t, ⟨hT, ?_⟩, ?_⟩
      · have hD : paramDomain (B.isArc X.curve) ∩ Ioo a b ∈ 𝓝 t :=
          inter_mem (mem_of_superset ((isOpen_innerDomain _).mem_nhds hi)
            (innerDomain_subset _)) (isOpen_Ioo.mem_nhds ht.1)
        have hd : HasDerivAt (fun s => X.point c (s + l)) (X.velocity c (t + l)) t := by
          have := (X.hasDerivWithinAt_point hc.shaped (hp.mem_domain htI)
            (hc.source x _ (hp.mem_domain htI))).scomp t
            ((hasDerivWithinAt_id t (paramDomain (B.isArc X.curve) ∩ Ioo a b)).add_const (l : ℝ))
            fun s hs => hp.mem_domain (hI s ⟨hs.2, hs.1⟩)
          simpa [Function.comp_def] using this.hasDerivAt hD
        have hu' : HasDerivAt u (X.velocity c (t + l) 0) t :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hd
        have hv' : HasDerivAt v (X.velocity c (t + l) 1) t :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hd
        have hk' := ((((X.isSection k).1.differentiableOn (by simp) _
          (Ioo_subset_Icc_self (hu t hT))).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds (hu t hT).1 (hu t hT).2)).comp t hu').sub hv'
        have := (hk'.fun_div ((contDiff_pieceWeight.differentiable (by simp)) t).hasDerivAt hf.ne')
        refine this.deriv.trans (div_eq_zero_iff.2 (.inl ?_))
        simp only [Pi.sub_apply, Function.comp_apply]
        rw [← hk]
        linear_combination (-(f t)) * hv
      · simp only [ψ]
        rw [← hk, div_eq_iff hf.ne']
        ring
  · -- an end
    have hl : l = 0 := hp.shift he
    subst hl
    have hI' := hp.mem _ htI
    rw [Int.cast_zero, add_zero] at hI'
    have hx := W.eq_endBox he rfl hI'
    set e : B.ends := ⟨(X.curve, β), Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
    have hXe : W.endBox e = X := by rw [show X = W.box x from rfl, hx]; rfl
    have hX : X.IsAtEnd (X.curve, β) := by
      have := W.endBox_isAtEnd e
      rw [hXe] at this
      exact this
    obtain ⟨hw, hs⟩ := hW.end_slope e
    rw [hXe] at hw hs
    have hvert : G X.curve (endParam β) = X.region.vertex :=
      (hW.end_eq _ e.2).trans hX.vertex_eq
    refine hX.isGoodAt he hvert hw hs fun k hk => ?_
    have hend : X.region.coords.differential X.region.vertex (endVelocity S (G X.curve) β) =
        (bif β then (-1 : ℝ) else 1) • (X.velocity c (endParam β + (0 : ℤ)) +
          (θ * deriv f (endParam β)) • planePoint 0 1) := by
      rw [← hvel, ← map_smul, ← hvert, he]
      rfl
    rw [hend] at hk
    apply hω
    refine ⟨(β, k), ?_⟩
    have hd : deriv f (endParam β) ≠ 0 := by
      simp only [f, he]
      exact deriv_pieceWeight_endParam ht.1
    simp only [endVal]
    rw [div_eq_iff hd]
    cases β <;> simp at hk ⊢ <;> linarith

/-- One step to general position: along a family in which a given open property holds, a piece
becomes good, and good places stay good. -/
theorem BoxSystem.IsPiece.exists_good_step (hp : W.IsPiece x l a b δ) (hc : W.IsControlled c)
    (hcar : ∀ t ∈ Icc a b ∩ innerDomain (B.isArc (W.box x).curve),
      c (W.box x).curve (t + l) ∈ (W.box x).region.carrier)
    {P : (Fin B.numCurves → ℝ → S.carrier) → Prop} (hP : B.IsOpenInFamilies P)
    (hPc : ∀ c', B.IsShapedCurves c' → P c' → W.IsControlled c') (h : P c) :
    ∃ G : ℝ → Fin B.numCurves → ℝ → S.carrier, B.IsShapedFamily G ∧ G 0 = c ∧ (∀ s, P (G s)) ∧
      (∀ s j (t : ℝ), (j = (W.box x).curve → ∀ k : ℤ, IsShift (B.isArc j) k → t + k ∉ Ioo a b) →
        G s j t = c j t) ∧
      (∀ t ∈ Ioo a b ∩ paramDomain (B.isArc (W.box x).curve),
        IsGoodAt A B (G 1) (W.box x).curve t) ∧
      ∀ j, ∀ t ∈ paramDomain (B.isArc j), IsGoodAt A B c j t → IsGoodAt A B (G 1) j t := by
  obtain ⟨θ₀, hθ₀, hb⟩ := hp.exists_bound hc hcar
  have hb1 := fun θ h t ht => (hb θ h t ht).1
  set X := W.box x
  set F := fun s => X.shiftCurves c l a b δ (θ₀ * Real.sin s)
  have hF : B.IsShapedFamily F := hp.isShapedFamily hc hb1 hθ₀.le
  have hF0 : F 0 = c := by simp only [F, Real.sin_zero, mul_zero]; exact hp.shiftCurves_zero hc
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 (hP F hF 0 (hF0 ▸ h))
  have hε' : 0 < min ε 1 / 2 := half_pos (lt_min hε one_pos)
  obtain ⟨N, hN, hgood⟩ := hp.exists_null_bad hc hθ₀.le hb
  have hsin : 0 < θ₀ * Real.sin (min ε 1 / 2) :=
    mul_pos hθ₀ (Real.sin_pos_of_pos_of_lt_pi hε' (by linarith [min_le_right ε 1, Real.two_le_pi]))
  obtain ⟨θ, hθ, hθN⟩ :=
    Skein.exists_mem_notMem_of_null volume isOpen_Ioo (nonempty_Ioo.2 hsin) hN
  obtain ⟨s₁, hs₁, hs₁θ⟩ : θ ∈ (fun s => θ₀ * Real.sin s) '' Ioo 0 (min ε 1 / 2) :=
    intermediate_value_Ioo hε'.le (continuous_const.mul Real.continuous_sin).continuousOn
      (by simpa using hθ)
  set σ := fun s : ℝ => s₁ * Real.sin (Real.pi / 2 * s)
  have hσ : ∀ s, P (F (σ s)) := fun s => hεP (by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hs₁.1]
    calc s₁ * |Real.sin (Real.pi / 2 * s)| ≤ s₁ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hs₁.1.le
      _ < ε := by linarith [hs₁.2, min_le_left ε 1])
  have hG : B.IsShapedFamily fun s => F (σ s) :=
    hF.comp (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hG1 : F (σ 1) = X.shiftCurves c l a b δ θ := by simp [F, σ, hs₁θ]
  have hW : W.IsControlled (X.shiftCurves c l a b δ θ) :=
    hG1 ▸ hPc _ (hG.isShapedCurves 1) (hσ 1)
  have hθle : |θ| ≤ θ₀ := by
    rw [abs_of_pos hθ.1]
    exact hθ.2.le.trans (mul_le_of_le_one_right hθ₀.le (Real.sin_le_one _))
  refine ⟨fun s => F (σ s), hG, by simp [σ, hF0], hσ, fun s j t hjt => ?_, ?_, ?_⟩
  · exact hp.shiftCurves_apply_eq hc fun hj k hk hm => absurd hm (hjt hj k hk)
  · simp only [hG1]
    exact hgood θ hθN hθle hW
  intro j t ht hgt
  simp only [hG1]
  by_cases hin : j = X.curve ∧ ∃ k : ℤ, IsShift (B.isArc j) k ∧ t + k ∈ Ioo a b
  · obtain ⟨rfl, k, hk, hm⟩ := hin
    exact .of_add hW.shaped hk (hgood θ hθN hθle hW _ ⟨hm, add_mem_paramDomain hk ht⟩)
  push Not at hin
  refine hgt.congr (hp.shiftCurves_apply_eq hc fun hj k hk hm => absurd hm (hin hj k hk)) ?_
  by_cases hj : j = X.curve
  swap
  · rw [show X.shiftCurves c l a b δ θ j = c j from Function.update_of_ne hj ..]
  subst hj
  rcases offPiece_or_exists (B.isArc X.curve) (a - δ) (b + δ) t with ho | ⟨k, hk, hm⟩
  · exact hp.velocity_shiftCurves_of_offPiece hc ho
  have hkP := add_mem_paramDomain hk ht
  have hkI : t + k ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc X.curve) :=
    ⟨Ioo_subset_Icc_self hm, hkP⟩
  obtain ⟨h0, h1⟩ := pieceWeight_eq_zero (isArc := B.isArc X.curve) (hin rfl k hk)
  have hv := hp.velocity_shiftCurves hc hb1 hθle hkP hm (hW.shaped.contMDiffOn X.curve)
  rw [h1, mul_zero, zero_smul, add_zero, hp.shiftCurves_of_mem hc hm,
    Box.shiftPiece_of_eq_zero _ (by rw [h0, mul_zero]), Box.velocity,
    hc.shaped.apply_add hp.shift, hc.shaped.velocity_add hp.shift] at hv
  rw [← hW.shaped.velocity_add hk, ← hc.shaped.velocity_add hk]
  refine X.region.coords.injective_differential ?_ hv
  rw [← hc.shaped.apply_add hp.shift]
  exact hc.source x _ (hp.mem_domain hkI)

end Canon.MarkedSurface.CurveDiagram

end
