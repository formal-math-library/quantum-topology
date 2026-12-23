import Canon.Other.Proofs.Lemmas.Manifold.DiscColumn
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegularLevels

/-!
# A regular level next to the disc of an unknot

A closed ribbon graph in space that keeps off a shell around the horizontal unit circle has,
after an isotopy off the shell that shrinks its coupons, a small level near zero that meets no
coupon and meets the strands transversally. A change of the height supported in the layer of the
shell shifts that level to zero.

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.exists_regularDiscLevel`
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A closed graph off the shell of squared radii from `a` to `b` over the levels up to `η` has,
after an isotopy off the shell, a small regular level near zero, which a change of the height
fixed outside the layer shifts to zero. -/
theorem ClosedEmbeddedRibbonGraph.exists_regularDiscLevel
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))) {a b η : ℝ}
    (hη : 0 < η)
    (hT : ∀ x ∈ T.1.image, |x 2| ≤ η → x 0 ^ 2 + x 1 ^ 2 ≤ b → x 0 ^ 2 + x 1 ^ 2 < a) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
      (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x)) (t : ℝ) (g : ℝ → ℝ),
      IsIsotopicToIdIn (𝓡 3)
        {x | |x 2| ≤ η ∧ a ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ b}ᶜ h ∧ |t| ≤ η / 4 ∧
      (∀ x ∈ (T.1.map hs hi hm).image, |x 2| ≤ η → x 0 ^ 2 + x 1 ^ 2 ≤ b →
        x 0 ^ 2 + x 1 ^ 2 < a) ∧
      (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, (T.1.map hs hi hm).coupon c p 2 ≠ t) ∧
      (∀ (e : (T.1.map hs hi hm).Strand), ∀ x ∈ (T.1.map hs hi hm).domain e,
        (T.1.map hs hi hm).curve e x 2 = t → x ∈ interior ((T.1.map hs hi hm).domain e) ∧
          deriv (fun y => (T.1.map hs hi hm).curve e y 2) x ≠ 0) ∧
      ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧ (∀ z, η ≤ |z| → g z = z) ∧
      ∀ z, |z| ≤ η / 2 → g z = z - t := by
  have hz : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2 := by fun_prop
  have hr : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 := by fun_prop
  set F : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | |x 2| ≤ η ∧ a ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ b}
  have hF : IsClosed F := (isClosed_le hz.abs continuous_const).inter
    ((isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const))
  have hTF : T.1.image ⊆ Fᶜ := fun x hx hxF =>
    (hT x hx hxF.1 hxF.2.2).not_ge hxF.2.1
  -- a small interval of levels free of the centres of the coupons
  obtain ⟨ε, hε, hshift⟩ := exists_smoothLevelShift hη
  set e₀ := min ε (η / 4)
  have he₀ : 0 < e₀ := lt_min hε (by positivity)
  set q : ℝ × ℝ := (1 / 2, 1 / 2)
  obtain ⟨a', b', hab, ha', hb', hcentre⟩ : ∃ a' b' : ℝ, a' < b' ∧ -e₀ ≤ a' ∧ b' ≤ e₀ ∧
      ∀ c, T.1.coupon c q 2 ∉ Icc a' b' := by
    obtain ⟨s, hs, hsc⟩ := (Set.Infinite.sdiff (Ioo_infinite (show -e₀ < e₀ by linarith))
      (finite_range fun c => T.1.coupon c q 2)).nonempty
    obtain ⟨r, hr0, hrs⟩ := Metric.isOpen_iff.1
      (isOpen_Ioo.inter (finite_range fun c => T.1.coupon c q 2).isClosed.isOpen_compl) s
      ⟨hs, hsc⟩
    have hball : ∀ y, |y - s| ≤ r / 2 → y ∈ Ioo (-e₀) e₀ ∩ (range fun c => T.1.coupon c q 2)ᶜ :=
      fun y hy => hrs (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
    refine ⟨s - r / 2, s + r / 2, by linarith, (hball _ ?_).1.1.le, (hball _ ?_).1.2.le,
      fun c hc => (hball _ (abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩)).2 ⟨c, rfl⟩⟩
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr0)]
    · rw [add_sub_cancel_left, abs_of_pos (half_pos hr0)]
  -- shrink the coupons
  obtain ⟨μ, hμ, hμ1, hsmall⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      T.1.coupon c (q + μ • (p - q)) 2 ∉ Icc a' b' := by
    have hev : ∀ c, ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
        T.1.coupon c (q + μ • (p - q)) 2 ∉ Icc a' b' := fun c => by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun p _ => ?_
      have hc : Continuous fun z : ℝ × (ℝ × ℝ) => T.1.coupon c (q + z.1 • (z.2 - q)) 2 :=
        (hz.comp (T.1.smooth_coupon c).continuous).comp (by fun_prop)
      exact hc.continuousAt.preimage_mem_nhds
        (isClosed_Icc.isOpen_compl.mem_nhds (by simpa using hcentre c))
    obtain ⟨r, hr0, hre⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
    refine ⟨min (r / 2) 1, by positivity, min_le_right _ _, fun c => hre ?_ c⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨h, hh, hhc⟩ := Skein.exists_shrink_coupons T.1 hF.isOpen_compl
    (fun c => (subset_iUnion (fun c => T.1.coupon c '' Icc (0 : ℝ × ℝ) 1) c).trans
      (subset_union_right.trans hTF)) hμ hμ1
  obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
  have hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x) := fun x => by
    rw [← hφ]; exact (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  set S := T.1.map hh.contMDiff hh.bijective.injective hm
  have hcoupon : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.coupon c p 2 ∉ Icc a' b' := fun c p hp => by
    show h (T.1.coupon c p) 2 ∉ _
    rw [hhc c p hp]
    exact hsmall c p hp
  -- a regular value
  set f : S.Strand → ℝ → ℝ := fun s y => S.curve s y 2
  have hd : ∀ s, ∀ x ∈ interior (S.domain s), DifferentiableAt ℝ (f s) x := fun s x hx =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt).comp x
      (mdifferentiableAt_iff_differentiableAt.1
        ((S.contMDiffAt_curve hx).mdifferentiableAt (by simp)))
  obtain ⟨t, ht, htZ⟩ : ∃ t ∈ Ioo a' b',
      t ∉ ⋃ s, f s '' {x ∈ interior (S.domain s) | deriv (f s) x = 0} := by
    by_contra! hall
    have hle := measure_mono (μ := volume) (fun t ht => hall t ht : Ioo a' b' ⊆ _)
    rw [volume_iUnion_critical_eq_zero hd, Real.volume_Ioo, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hle
    linarith
  have hte : |t| ≤ e₀ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨g, hg, hgd, hgout, hgin⟩ := hshift t (hte.trans (min_le_left _ _))
  refine ⟨h, hh.contMDiff, hh.bijective.injective, hm, t, g, hh,
    hte.trans (min_le_right _ _), fun x hx hxz hxb => ?_,
    fun c p hp hpt => hcoupon c p hp ?_, fun s x hx hxt => ?_, hg, hgd, hgout, hgin⟩
  · rw [EmbeddedRibbonGraph.image_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_contra hlt
    exact hh.mapsTo (hTF hy) ⟨hxz, not_lt.1 hlt, hxb⟩
  · rw [hpt]; exact Ioo_subset_Icc_self ht
  have hint : x ∈ interior (S.domain s) := by
    rcases s with i | i
    · simp [EmbeddedRibbonGraph.domain]
    · rw [show S.domain (.inr i) = Icc 0 1 from rfl, interior_Icc]
      rcases hx.1.eq_or_lt with h0 | h0
      · obtain ⟨c, p, hp, hcp⟩ := S.exists_coupon_of_end T.2 i (.inl h0.symm)
        exact absurd hxt fun hl => hcoupon c p hp (by
          rw [← hcp, hl]; exact Ioo_subset_Icc_self ht)
      rcases hx.2.eq_or_lt with h1 | h1
      · obtain ⟨c, p, hp, hcp⟩ := S.exists_coupon_of_end T.2 i (.inr h1)
        exact absurd hxt fun hl => hcoupon c p hp (by
          rw [← hcp, hl]; exact Ioo_subset_Icc_self ht)
      exact ⟨h0, h1⟩
  exact ⟨hint, fun h0 => htZ (mem_iUnion.2 ⟨s, x, ⟨hint, h0⟩, hxt⟩)⟩

end Canon
