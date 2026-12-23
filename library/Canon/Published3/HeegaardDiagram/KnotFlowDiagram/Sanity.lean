/-
Tests for the Heegaard diagrams of Morse functions that are compatible with a knot.
-/
import Canon.Export.Invariant.FlowDiagram
import Canon.Lemmas.Links2.Morse.Increase
import Canon.Lemmas.Links3.HeegaardDiagram.PolarKnot
import Canon.Published2.Morse.GradientLike.Sanity
import Canon.Published3.HeegaardDiagram.KnotFlowDiagram
import Canon.Published3.HeegaardDiagram.MorseDiagram.Sanity

/-!
# Tests for Heegaard diagrams from Morse functions compatible with a knot

* The height of the three-sphere cuts out on the equator the diagram of genus zero of a great circle
  through the poles, and none of a great circle on the equator.
* The circles are those of the Heegaard diagram of the flow, `Export.IsDiagramOfFlow`.
* The circles and the base points lie on the level of the function. The knot passes through the
  minimum and the maximum, and it has infinitely many points.
-/

namespace Published3.KnotFlowDiagramSanity

open Published3.Dynamics FloerAnalysis HeegaardDiagram Links.PolarFlow Manifold Set Filter
open scoped Manifold Topology ContDiff

/-- **The unknot**: the height of the sphere cuts out the diagram of genus zero of the great circle
through the poles and `(± 1, 0, 0, 0)`. -/
theorem isKnotFlowDiagram_polar (α β : Fin 0 → Circle → S3) :
    IsKnotFlowDiagram height (SphereVectorField.field V)
      {x | (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 2 = 0} α β
      (point 1 0 (by norm_num)) (point (-1) 0 (by norm_num)) := by
  have hs : ∀ i : Fin 2, (![1, -1] i : ℝ) ^ 2 = 1 := fun i => by fin_cases i <;> norm_num
  have hext : ∀ {x y : S3}, (∀ i : Fin 4, (x : EuclideanSpace ℝ (Fin 4)) i =
      (y : EuclideanSpace ℝ (Fin 4)) i) → x = y := fun h => Subtype.ext (PiLp.ext h)
  obtain ⟨h0, h1, h2, h3⟩ := setOf_isCriticalPoint_height
  refine ⟨isHeegaardFlow_height, ⟨(Equiv.equivOfIsEmpty _ _).trans (Equiv.setCongr h1.symm),
      (Equiv.equivOfIsEmpty _ _).trans (Equiv.setCongr h2.symm), fun i => i.elim0⟩,
    ⟨_, _, ⋃ i, range (curve _ (hs i)), h0.superset rfl, h3.superset rfl, ?_,
      Equiv.refl _, fun i => curve _ (hs i), rfl, fun i => ⟨isMIntegralCurve_curve _,
        fun _ => trivial, tendsto_curve_atBot _, tendsto_curve_atTop _⟩⟩, ?_, ?_⟩
  · ext x
    have h := Manifold.sum_sq_of_mem_sphere_fin_four x
    simp only [range_curve, mem_union, mem_insert_iff, mem_singleton_iff, mem_iUnion, mem_ofPred_eq,
      Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, h2] at h
      rcases lt_trichotomy ((x : EuclideanSpace ℝ (Fin 4)) 0) 0 with h0 | h0 | h0
      · exact Or.inr (Or.inr ⟨by linarith, h1, h2⟩)
      · rw [h0] at h
        have h3 : ((x : EuclideanSpace ℝ (Fin 4)) 3 + 1) *
            ((x : EuclideanSpace ℝ (Fin 4)) 3 - 1) = 0 := by
          linarith
        refine Or.inl ((mul_eq_zero.1 h3).imp (fun h4 => hext fun i => ?_)
            fun h4 => hext fun i => ?_) <;>
          fin_cases i <;> simp [point, h0, h1, h2] <;> linarith
      · exact Or.inr (Or.inl ⟨by linarith, h1, h2⟩)
    · rintro ((rfl | rfl) | h1 | h1)
      exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h1.2, h1.2]
  · intro h
    have h0 : (1 : ℝ) = -1 := congrArg (fun x : S3 => (x : EuclideanSpace ℝ (Fin 4)) 0) h
    norm_num at h0
  · ext x
    have h := Manifold.sum_sq_of_mem_sphere_fin_four x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, height_eq_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [h1, h2, h3] at h
      have h4 : ((x : EuclideanSpace ℝ (Fin 4)) 0 - 1) *
          ((x : EuclideanSpace ℝ (Fin 4)) 0 + 1) = 0 := by
        linarith
      refine (mul_eq_zero.1 h4).imp (fun h5 => hext fun i => ?_) fun h5 => hext fun i => ?_ <;>
        fin_cases i <;> simp [point, h1, h2, h3] <;> linarith
    · rintro (rfl | rfl) <;> exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- **A non-example**: a great circle on the equator misses the poles, so the height cuts out no
diagram of it. -/
theorem not_isKnotFlowDiagram_equator {g : ℕ} (α β : Fin g → Circle → S3) (w z : S3) :
    ¬ IsKnotFlowDiagram height (SphereVectorField.field V)
      {x | (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} α β w z :=
  fun h => by
  obtain ⟨p, _, X, hp, -, hX, -⟩ := h.compatible
  rw [show p = point 0 (-1) (by norm_num) from setOf_isCriticalPoint_height.1.subset hp] at hX
  have h1 : (-1 : ℝ) = 0 := (hX.superset (Or.inl (Or.inl rfl))).2
  norm_num at h1

/-- **A non-example**: half of the great circle, a single trajectory between the poles. -/
theorem not_isKnotFlowDiagram_half {g : ℕ} (α β : Fin g → Circle → S3) (w z : S3) :
    ¬ IsKnotFlowDiagram height (SphereVectorField.field V)
      ({point 0 (-1) (by norm_num), point 0 1 (by norm_num)} ∪ range (curve 1 (by norm_num))) α β w
      z := fun h => by
  obtain ⟨h1, h2⟩ := h.inter_eq
  have key : ∀ x ∈ ({w, z} : Set S3), x = curve 1 (by norm_num) 0 := fun x hx => by
    obtain ⟨(rfl | rfl) | ⟨t, rfl⟩, h3⟩ := h2.superset hx
    · exact absurd h3 height_pole_ne.1
    · exact absurd h3 height_pole_ne.2
    · rw [(height_curve_eq_iff _).1 h3]
  exact h1 ((key w (Or.inl rfl)).trans (key z (Or.inr rfl)).symm)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {g : ℕ} {f : M → ℝ}
  {v : ∀ x : M, TangentSpace (𝓡 3) x} {K : Set M} {α β : Fin g → Circle → M} {w z : M}

/-- The circles and the base points lie on the level of the function. -/
theorem subset_level (h : IsKnotFlowDiagram f v K α β w z) :
    (∀ i u, f (α i u) = 3 / 2 ∧ f (β i u) = 3 / 2) ∧ f w = 3 / 2 ∧ f z = 3 / 2 := by
  obtain ⟨a, b, hab⟩ := h.circles
  exact ⟨fun i u => ⟨((hab i).1.subset (mem_range_self u)).1,
    ((hab i).2.subset (mem_range_self u)).1⟩, (h.inter_eq.2.superset (Or.inl rfl)).2,
    (h.inter_eq.2.superset (Or.inr rfl)).2⟩

/-- The knot passes through the minimum and the maximum. -/
theorem exists_mem_knot (h : IsKnotFlowDiagram f v K α β w z) :
    (∃ x ∈ K, f x = 0) ∧ ∃ x ∈ K, f x = 3 := by
  obtain ⟨p, q, X, hp, hq, rfl, -⟩ := h.compatible
  exact ⟨⟨p, Or.inl (Or.inl rfl), by rw [h.isSelfIndexing.apply_eq p hp.1, hp.2, Nat.cast_zero]⟩,
    q, Or.inl (Or.inr rfl), by rw [h.isSelfIndexing.apply_eq q hq.1, hq.2, Nat.cast_ofNat]⟩

/-- The knot has infinitely many points. -/
theorem infinite_knot (h : IsKnotFlowDiagram f v K α β w z) : K.Infinite := by
  obtain ⟨p, q, X, hp, hq, rfl, σ, c, rfl, hc⟩ := h.compatible
  obtain ⟨h1, -, h2, h3⟩ := hc 0
  refine ((isPreconnected_range h1.continuous).infinite_of_nontrivial
    (not_subsingleton_iff.1 fun hs => ?_)).mono
      (subset_union_of_subset_right (subset_iUnion (fun i => range (c i)) 0) _)
  have hx : ∀ t, c 0 t = c 0 0 := fun t => hs (mem_range_self t) (mem_range_self 0)
  have h4 : p = q := (tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun t => (hx t).symm)).trans
    (tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (hx t).symm) h3)
  exact absurd (hq.2.symm.trans (h4 ▸ hp.2)) (by norm_num)

/-- **The Heegaard diagram of the flow**: the circles are those of `Export.IsDiagramOfFlow`. -/
theorem isDiagramOfFlow (h : IsKnotFlowDiagram f v K α β w z) :
    Export.IsDiagramOfFlow {x | f x ≤ 3 / 2} {x | 3 / 2 ≤ f x} α β := by
  obtain ⟨a, b, hab⟩ := h.circles
  have hv := h.isGradientLike.contMDiff_field
  obtain ⟨p, hp, hpu⟩ := h.existsUnique 0 (by simp)
  obtain ⟨q, hq, hqu⟩ := h.existsUnique 3 (by simp)
  have key : ∀ {x : M} {k : ℕ}, IsCriticalPoint (𝓡 3) f x → morseIndexB (𝓡 3) f x = k →
      Export.IsDiagramOfFlow.HasMorseZero f v x k := fun {x k} hx hk => by
    have := hasMorseZero_of_isPseudoGradient
      (Published2.Morse.GradientLikeSanity.isGradientLike_iff_isPseudoGradient.1 h.isGradientLike)
      hx (by rw [h.isSelfIndexing.apply_eq x hx, hk]) hk
    simpa only [inv_smul_smul₀ (two_ne_zero' ℝ)] using this
  refine ⟨inferInstance, inferInstance, f, v, p, q, fun i => a i, fun j => b j,
    ⟨h.isSelfIndexing.contMDiff, hv, Subtype.val_injective.comp a.injective,
      Subtype.val_injective.comp b.injective, key hp.1 hp.2, fun i => key (a i).2.1 (a i).2.2,
      fun j => key (b j).2.1 (b j).2.2, key hq.1 hq.2, fun x hx => h.isGradientLike.pos x ?_⟩,
    rfl, rfl, fun i => ?_, fun j => ?_⟩
  · intro hc
    have hk := (morseIndex_le_finrank (I := 𝓡 3) f x).trans_eq finrank_euclideanSpace_fin
    refine hx ?_
    interval_cases hi : morseIndexB (𝓡 3) f x
    exacts [Or.inl (Or.inl (hpu x ⟨hc, hi⟩)), Or.inl (Or.inr ⟨a.symm ⟨x, hc, hi⟩, by simp⟩),
      Or.inr (Or.inr ⟨b.symm ⟨x, hc, hi⟩, by simp⟩), Or.inr (Or.inl (hqu x ⟨hc, hi⟩))]
  · rw [(hab i).1]
    exact Set.ext fun x => and_congr_right fun _ => MorseDiagramSanity.mem_unstableSet_iff hv
  · rw [(hab j).2]
    exact Set.ext fun x => and_congr_right fun _ => MorseDiagramSanity.mem_stableSet_iff hv

/-- A trajectory meets the level `3 / 2` once at most. -/
theorem eq_zero_of_level (h : Published2.Morse.IsHeegaardFlow f v) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ v) (h0 : f (γ 0) = 3 / 2) {t : ℝ} (ht : f (γ t) = 3 / 2) : t = 0 := by
  have hm : Monotone fun t => f (γ t) := monotoneOn_univ.1
    (h.isGradientLike.monotoneOn convex_univ (hγ.isMIntegralCurveOn _))
  by_contra hne
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a < b ∧ f (γ a) = 3 / 2 ∧ f (γ b) = 3 / 2 := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    exacts [⟨t, 0, h1, ht, h0⟩, ⟨0, t, h1, h0, ht⟩]
  obtain ⟨s, hs⟩ := exists_between hab
  have hc : (fun r => f (γ r)) =ᶠ[𝓝 s] fun _ => 3 / 2 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact le_antisymm (hb ▸ hm hr.2.le) (ha ▸ hm hr.1.le)
  have hd := (h.isGradientLike.hasDerivWithinAt (hγ.isMIntegralCurveOn univ)
    (mem_univ s)).hasDerivAt univ_mem
  have hcrit : IsCriticalPoint (𝓡 3) f (γ s) := by_contra fun hn =>
    (h.isGradientLike.pos _ hn).ne' (hd.unique ((hasDerivAt_const s _).congr_of_eventuallyEq hc))
  have h2 := (h.isSelfIndexing.apply_eq _ hcrit).symm.trans hc.self_of_nhds
  have h3 : ((2 * morseIndexB (𝓡 3) f (γ s) : ℕ) : ℝ) = (3 : ℕ) := by
    push_cast
    linarith
  have h4 := Nat.cast_injective h3
  omega

/-- **Two base points make a knot**: if a Morse function has the diagram `α`, `β` with each of two
base points, then it is compatible with a knot through them. -/
theorem exists_isKnotFlowDiagram {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hw : IsMorseDiagram f X g 1 α β fun _ => w) (hz : IsMorseDiagram f X g 1 α β fun _ => z)
    (hwz : w ≠ z) : ∃ K, IsKnotFlowDiagram f ((2 : ℝ)⁻¹ • X) K α β w z := by
  have h2 : (0 : ℝ) < 2⁻¹ := by norm_num
  have hu : ∀ k ∈ ({0, 3} : Set ℕ),
      ∃! p, IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k := by
    rintro k (rfl | rfl)
    · obtain ⟨p, hp⟩ := ncard_eq_one.1 hw.ncard_zero
      exact ⟨p, hp.superset rfl, fun q hq => hp.subset hq⟩
    · obtain ⟨p, hp⟩ := ncard_eq_one.1 hw.ncard_three
      exact ⟨p, hp.superset rfl, fun q hq => hp.subset hq⟩
  have hf : Published2.Morse.IsHeegaardFlow f ((2 : ℝ)⁻¹ • X) := by
    refine ⟨⟨hw.isPseudoGradient.isMorseFunction.contMDiff,
      hw.isPseudoGradient.isMorseFunction.nondegenerate, hw.eq_morseIndex⟩,
      Published2.Morse.GradientLikeSanity.isGradientLike_iff_isPseudoGradient.2 ?_, hu⟩
    simpa only [Pi.smul_apply, smul_inv_smul₀ (two_ne_zero' ℝ)] using hw.isPseudoGradient
  have key : ∀ {x : M}, IsMorseDiagram f X g 1 α β (fun _ => x) → ∃ p q, ∃ γ : ℝ → M,
      (IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 0) ∧
      (IsCriticalPoint (𝓡 3) f q ∧ morseIndexB (𝓡 3) f q = 3) ∧ f x = 3 / 2 ∧ γ 0 = x ∧
      IsMIntegralCurve γ ((2 : ℝ)⁻¹ • X) ∧ Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) :=
    fun {x} hx => by
    obtain ⟨p, q, hp, hq, h3, h4⟩ := MorseDiagramSanity.exists_mem_connectingSet hx 0
    rw [← MorseDiagramSanity.unstableSet_smul h2] at h3
    rw [← MorseDiagramSanity.stableSet_smul h2] at h4
    obtain ⟨γ, h5, h6, -, h7⟩ := h3
    obtain ⟨δ, h8, h9, -, h10⟩ := h4
    obtain ⟨⟨h11, h12⟩, -⟩ := hx.isPointed.basepoint_mem 0
    refine ⟨p, q, _, hp, hq, le_antisymm h11 h12, ?_,
      isMIntegralCurve_glue h5 h8 (h6.trans h9.symm), h7.congr' ?_, h10.congr' ?_⟩
    · simpa using h6
    · filter_upwards [eventually_le_atBot 0] with t ht
      exact (if_pos ht).symm
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact (if_neg (not_le.2 ht)).symm
  obtain ⟨p, q, γ, hp, hq, hw0, rfl, h3, h4, h5⟩ := key hw
  obtain ⟨p', q', δ, hp', hq', hz0, rfl, h3', h4', h5'⟩ := key hz
  obtain rfl := (hu 0 (by simp)).unique hp hp'
  obtain rfl := (hu 3 (by simp)).unique hq hq'
  obtain ⟨a, ha⟩ := hw.lower
  obtain ⟨b, hb⟩ := hw.upper
  refine ⟨{p, q} ∪ ⋃ i, range (![γ, δ] i), hf, ⟨a, b, fun i => ⟨?_, ?_⟩⟩,
    ⟨p, q, _, hp, hq, rfl, Equiv.refl _, _, rfl, fun i => ?_⟩, hwz, ?_⟩
  · rw [MorseDiagramSanity.unstableSet_smul h2]
    exact ha i
  · rw [MorseDiagramSanity.stableSet_smul h2]
    exact hb i
  · fin_cases i
    exacts [⟨h3, fun _ => trivial, h4, h5⟩, ⟨h3', fun _ => trivial, h4', h5'⟩]
  · ext x
    simp only [mem_inter_iff, mem_union, mem_iUnion, Fin.exists_fin_two, mem_insert_iff,
      mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one, mem_ofPred_eq]
    constructor
    · rintro ⟨(rfl | rfl) | ⟨t, rfl⟩ | ⟨t, rfl⟩, hx⟩
      · rw [hw.eq_morseIndex _ hp.1, hp.2] at hx
        norm_num at hx
      · rw [hw.eq_morseIndex _ hq.1, hq.2] at hx
        norm_num at hx
      · exact Or.inl (by rw [eq_zero_of_level hf h3 hw0 hx])
      · exact Or.inr (by rw [eq_zero_of_level hf h3' hz0 hx])
    · rintro (rfl | rfl)
      exacts [⟨Or.inr (Or.inl ⟨0, rfl⟩), hw0⟩, ⟨Or.inr (Or.inr ⟨0, rfl⟩), hz0⟩]

end Published3.KnotFlowDiagramSanity
