import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SlabLevels
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.CouponShrink
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion

/-!
# Regular levels of the slabs for a ribbon graph

After its coupons are shrunk a ribbon graph misses some middle level of every slab with all its
coupons and meets it only transversally with its strands.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M)

/-- The core of a closed strand, or of an arc away from its ends, is smooth. -/
lemma contMDiffAt_curve {e : T.Strand} {x : ℝ} (hx : x ∈ interior (T.domain e)) :
    ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (T.curve e) x := by
  rcases e with i | i
  · exact (T.isFramedLinkBand.contMDiff_proj i) x
  · exact ((Bundle.contMDiff_proj (IB := 𝓡 3) (TangentSpace (𝓡 3) : M → Type _)).comp_contMDiffOn
      (T.smooth_edge i)).contMDiffAt (mem_interior_iff_mem_nhds.1 hx)

/-- An end of an arc of a closed graph lies on a coupon. -/
lemma exists_coupon_of_end (hT : T.numEnds = 0) (i : Fin T.numEdges) {x : ℝ}
    (hx : x = 0 ∨ x = 1) :
    ∃ c, ∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.curve (.inr i) x = T.coupon c p := by
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, x = ((b : ℕ) : ℝ) :=
    hx.elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
  rcases he : T.endpoint (i, b) with ⟨c, p⟩ | e
  · refine ⟨c, _, ?_, (T.attached i b c p he).2.2.1⟩
    rcases p with j | j
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ (T.label c).bottom.length + 1 := by
        have : ((j : ℕ) : ℝ) ≤ (T.label c).bottom.length := by exact_mod_cast j.2.le
        linarith
      exact ⟨⟨by simp [CouponLabel.portPoint]; positivity, by simp [CouponLabel.portPoint]⟩,
        by simp [CouponLabel.portPoint]; exact (div_le_one (by positivity)).2 h1,
        by simp [CouponLabel.portPoint]⟩
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ (T.label c).top.length + 1 := by
        have : ((j : ℕ) : ℝ) ≤ (T.label c).top.length := by exact_mod_cast j.2.le
        linarith
      exact ⟨⟨by simp [CouponLabel.portPoint]; positivity, by simp [CouponLabel.portPoint]⟩,
        by simp [CouponLabel.portPoint]; exact (div_le_one (by positivity)).2 h1,
        by simp [CouponLabel.portPoint]⟩
  · exact (Fin.elim0 (Fin.cast hT e))

end EmbeddedRibbonGraph

namespace Skein.GraphModel

variable (Γ : GraphModel o)

/-- The slices of the slabs at the levels `t` miss the coupons of the graph and meet its strands
only transversally. -/
def IsRegularLevels (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) (t : Γ.Edge → ℝ) : Prop :=
  ∀ e, |t e| < 1 / 4 ∧ (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∉ Γ.levelSlice e (t e)) ∧
    ∀ (a : T.Strand) (x : ℝ), x ∈ T.domain a → T.curve a x ∈ Γ.levelSlice e (t e) →
      x ∈ interior (T.domain a) ∧ deriv (fun s => Γ.slabLevel e (T.curve a s)) x ≠ 0

/-- After an isotopy that shrinks its coupons, inside an open set containing them, a closed graph
has regular levels in all slabs. -/
theorem exists_regularLevels [T2Space M] [CompactSpace M]
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M) {U : Set M} (hU : IsOpen U)
    (hTU : ∀ c, T.1.coupon c '' Icc (0 : ℝ × ℝ) 1 ⊆ U) :
    ∃ (h : M → M) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
      (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x)) (t : Γ.Edge → ℝ),
      IsIsotopicToIdIn (𝓡 3) U h ∧ Γ.IsRegularLevels (T.1.map hs hi hm) t := by
  set q : ℝ × ℝ := (1 / 2, 1 / 2)
  -- levels that avoid the centres
  have hfree : ∀ e, ∃ a b : ℝ, a < b ∧ -(1 / 4) ≤ a ∧ b ≤ 1 / 4 ∧
      ∀ c, Γ.slabLevel e (T.1.coupon c q) ∉ Icc a b := by
    intro e
    obtain ⟨s, hs, hsc⟩ := (Set.Infinite.sdiff
      (Ioo_infinite (show (-(1 / 4) : ℝ) < 1 / 4 by norm_num))
      (finite_range fun c => Γ.slabLevel e (T.1.coupon c q))).nonempty
    have hopen : IsOpen (range fun c => Γ.slabLevel e (T.1.coupon c q))ᶜ :=
      (finite_range _).isClosed.isOpen_compl
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.inter hopen) s ⟨hs, hsc⟩
    refine ⟨s - r / 2, s + r / 2, by linarith, ?_, ?_, fun c hc => ?_⟩
    · exact ((hrs (show s - r / 2 ∈ Metric.ball s r by
        rw [Real.ball_eq_Ioo]; constructor <;> linarith)).1.1).le
    · exact ((hrs (show s + r / 2 ∈ Metric.ball s r by
        rw [Real.ball_eq_Ioo]; constructor <;> linarith)).1.2).le
    · exact (hrs (show Γ.slabLevel e (T.1.coupon c q) ∈ Metric.ball s r by
        rw [Real.ball_eq_Ioo]; constructor <;> linarith [hc.1, hc.2])).2 ⟨c, rfl⟩
  choose a b hab ha hb hcentre using hfree
  -- a small factor
  obtain ⟨μ, hμ, hμ1, hsmall⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ ∀ e c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      Γ.slabLevel e (T.1.coupon c (q + μ • (p - q))) ∉ Icc (a e) (b e) := by
    have hev : ∀ e c, ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
        Γ.slabLevel e (T.1.coupon c (q + μ • (p - q))) ∉ Icc (a e) (b e) := fun e c => by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun p _ => ?_
      have hc : Continuous fun z : ℝ × (ℝ × ℝ) =>
          Γ.slabLevel e (T.1.coupon c (q + z.1 • (z.2 - q))) :=
        ((Γ.contMDiff_slabLevel e).continuous.comp (T.1.smooth_coupon c).continuous).comp
          (by fun_prop)
      exact hc.continuousAt.preimage_mem_nhds
        (isClosed_Icc.isOpen_compl.mem_nhds (by simpa using hcentre e c))
    obtain ⟨r, hr, hre⟩ := Metric.eventually_nhds_iff.1
      (eventually_all.2 fun e => eventually_all.2 (hev e))
    refine ⟨min (r / 2) 1, by positivity, min_le_right _ _, fun e c => hre ?_ e c⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨h, hh, hhc⟩ := exists_shrink_coupons T.1 hU hTU hμ hμ1
  obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
  have hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x) := fun x => by
    rw [← hφ]; exact (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  set S := T.1.map hh.contMDiff hh.bijective.injective hm
  have hcoupon : ∀ e c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Γ.slabLevel e (S.coupon c p) ∉ Icc (a e) (b e) :=
    fun e c p hp => by
      show Γ.slabLevel e (h (T.1.coupon c p)) ∉ _
      rw [hhc c p hp]
      exact hsmall e c p hp
  -- regular values
  have hnull : ∀ e, ∃ t ∈ Ioo (a e) (b e), ∀ (s : S.Strand), ∀ x ∈ interior (S.domain s),
      Γ.slabLevel e (S.curve s x) = t → deriv (fun y => Γ.slabLevel e (S.curve s y)) x ≠ 0 := by
    intro e
    set f : S.Strand → ℝ → ℝ := fun s y => Γ.slabLevel e (S.curve s y)
    have hd : ∀ s, ∀ x ∈ interior (S.domain s), DifferentiableAt ℝ (f s) x := fun s x hx =>
      mdifferentiableAt_iff_differentiableAt.1 ((((Γ.contMDiff_slabLevel e) _).comp x
        (S.contMDiffAt_curve hx)).mdifferentiableAt (by simp))
    obtain ⟨t, ht, htZ⟩ : ∃ t ∈ Ioo (a e) (b e),
        t ∉ ⋃ s, f s '' {x ∈ interior (S.domain s) | deriv (f s) x = 0} := by
      by_contra! hall
      have hle := measure_mono (μ := volume) (fun t ht => hall t ht : Ioo (a e) (b e) ⊆ _)
      rw [volume_iUnion_critical_eq_zero hd, Real.volume_Ioo, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at hle
      linarith [hab e]
    exact ⟨t, ht, fun s x hx hxt h0 => htZ (mem_iUnion.2 ⟨s, x, ⟨hx, h0⟩, hxt⟩)⟩
  choose t ht hreg using hnull
  refine ⟨h, hh.contMDiff, hh.bijective.injective, hm, t, hh, fun e => ?_⟩
  have h4 : |t e| < 1 / 4 := abs_lt.2 ⟨by linarith [(ht e).1, ha e], by linarith [(ht e).2, hb e]⟩
  have hlev : ∀ {y : M}, y ∈ Γ.levelSlice e (t e) → Γ.slabLevel e y = t e := fun hy =>
    Γ.slabLevel_of_mem_levelSlice (h4.le.trans (by norm_num)) hy
  refine ⟨h4, fun c p hp hmem => hcoupon e c p hp ?_, fun s x hx hmem => ?_⟩
  · rw [hlev hmem]; exact Ioo_subset_Icc_self (ht e)
  have hint : x ∈ interior (S.domain s) := by
    rcases s with i | i
    · simp [EmbeddedRibbonGraph.domain]
    · rw [show S.domain (.inr i) = Icc 0 1 from rfl, interior_Icc]
      rcases hx.1.eq_or_lt with h0 | h0
      · obtain ⟨c, p, hp, hcp⟩ := S.exists_coupon_of_end T.2 i (.inl h0.symm)
        exact absurd (hlev hmem) fun hl => hcoupon e c p hp (by
          rw [← hcp, hl]; exact Ioo_subset_Icc_self (ht e))
      rcases hx.2.eq_or_lt with h1 | h1
      · obtain ⟨c, p, hp, hcp⟩ := S.exists_coupon_of_end T.2 i (.inr h1)
        exact absurd (hlev hmem) fun hl => hcoupon e c p hp (by
          rw [← hcp, hl]; exact Ioo_subset_Icc_self (ht e))
      exact ⟨h0, h1⟩
  exact ⟨hint, hreg e s x hint (hlev hmem)⟩

end Skein.GraphModel

end Canon
