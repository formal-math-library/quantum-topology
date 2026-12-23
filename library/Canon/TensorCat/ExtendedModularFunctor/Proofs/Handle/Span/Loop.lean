/-
The loop through the two halves of a reversed handle followed by a handle.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.GluingMaps
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.CompositeMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.TopPoints
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The loop of a reversed handle followed by a handle

Let a handle space read backwards be followed by the same handle space.  The arcs of the two
halves close to a loop.  Its coordinates `(z, h)` have the period four in `h`: the heights
between `0` and `2` are the arc of the second half from the foot `a` to the foot `b`, those
between `2` and `4` the arc of the first half back to `a`.

## Main definitions

* `BordismPresentation.ModularFunctor.loopLine X a b q j₁ j₂`: the coordinates about the loop.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.regular_loopLine`.
* `BordismPresentation.ModularFunctor.IsHandleMap.loopLine_eq_iff`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Metric Set Filter Function Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ}

/-- The coordinates about the loop, of period four in the height. -/
def loopLine (X : SmoothModel S) {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
    {Z : BordismB Y.surface Y.surface} (a b : S.index) (q : X.surface.carrier × ℝ → B.carrier)
    (j₁ : (BordismB.reverse B).carrier → Z.carrier) (j₂ : B.carrier → Z.carrier) (p : ℂ × ℝ) :
    Z.carrier :=
  if toIcoMod (zero_lt_four (α := ℝ)) 0 p.2 ≤ 2 then
    j₂ (arcMap X a b q (p.1, toIcoMod (zero_lt_four (α := ℝ)) 0 p.2))
  else j₁ (arcMap X a b q (p.1, 4 - toIcoMod (zero_lt_four (α := ℝ)) 0 p.2))

/-- The loop has the period four. -/
theorem loopLine_add_period (z : ℂ) (h : ℝ) (n : ℤ) :
    loopLine X a b q j₁ j₂ (z, h + n * 4) = loopLine X a b q j₁ j₂ (z, h) := by
  have e : toIcoMod (zero_lt_four (α := ℝ)) 0 (h + n * 4) = toIcoMod (zero_lt_four (α := ℝ)) 0 h :=
    by rw [← toIcoMod_add_zsmul (zero_lt_four (α := ℝ)) 0 h n, zsmul_eq_mul]
  simp only [loopLine, e]

/-- The second half of the loop. -/
theorem loopLine_of_mem_second (z : ℂ) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 2) :
    loopLine X a b q j₁ j₂ (z, h) = j₂ (arcMap X a b q (z, h)) := by
  have e : toIcoMod (zero_lt_four (α := ℝ)) 0 h = h :=
    (toIcoMod_eq_self _).2 ⟨hh.1, by linarith [hh.2]⟩
  simp only [loopLine, e, if_pos hh.2]

/-- The arcs read at the two feet are the bottom of the space. -/
theorem IsHandleMap.arcMap_zero (hq : IsHandleMap G X Y B q r) (z : ℂ) :
    arcMap X a b q (z, 0) = B.inEnd (X.disc a z) := by
  simp [arcMap, hq.bottom]

/-- The second foot. -/
theorem IsHandleMap.arcMap_two (hq : IsHandleMap G X Y B q r) (z : ℂ) :
    arcMap X a b q (z, 2) = B.inEnd (X.disc b (seamReflection z)) := by
  simp [arcMap, hq.bottom, show ¬ (2 : ℝ) ≤ 1 by norm_num]

/-- The two halves meet along the bottom of the handle space. -/
theorem apply_inEnd_eq (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (x : X.surface.carrier) :
    j₁ (B.inEnd x) = j₂ (B.inEnd x) :=
  (hg.eq_iff _ _).2 ⟨x, rfl, rfl⟩

variable (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q r)

include hg hq

/-- The first half of the loop. -/
theorem IsHandleMap.loopLine_of_mem_first (z : ℂ) {h : ℝ} (hh : h ∈ Icc (2 : ℝ) 4) :
    loopLine X a b q j₁ j₂ (z, h) = j₁ (arcMap X a b q (z, 4 - h)) := by
  rcases hh.2.lt_or_eq with h4 | rfl
  · have e : toIcoMod (zero_lt_four (α := ℝ)) 0 h = h :=
      (toIcoMod_eq_self _).2 ⟨by linarith [hh.1], by linarith⟩
    rcases hh.1.lt_or_eq with h2 | rfl
    · simp only [loopLine, e, if_neg (not_le.2 h2)]
    · simp only [loopLine, e, le_refl, if_true]
      rw [show (4 : ℝ) - 2 = 2 by norm_num]
      exact ((congrArg j₂ (hq.arcMap_two z)).trans (apply_inEnd_eq hg _).symm).trans
        (congrArg j₁ (hq.arcMap_two z).symm)
  · have e : toIcoMod (zero_lt_four (α := ℝ)) 0 (4 : ℝ) = 0 := by
      simpa using toIcoMod_apply_right (zero_lt_four (α := ℝ)) 0
    simp only [loopLine, e, if_pos (show (0 : ℝ) ≤ 2 by norm_num), sub_self]
    exact ((congrArg j₂ (hq.arcMap_zero z)).trans (apply_inEnd_eq hg _).symm).trans
      (congrArg j₁ (hq.arcMap_zero z).symm)

omit hg in
/-- Between its feet the arc misses the bottom. -/
theorem IsHandleMap.arcMap_notMem_inEnd {p : ℂ × ℝ} (hu : p.2 ∈ Ioo (0 : ℝ) 2) :
    arcMap X a b q p ∉ range B.inEnd := by
  rw [arcMap]
  split_ifs with h
  · exact hq.notMem_range_inEnd (p := (X.disc a p.1, p.2)) ⟨hu.1, h⟩
  · exact hq.notMem_range_inEnd (p := (X.disc b (seamReflection p.1), 2 - p.2))
      ⟨by linarith [hu.2], by linarith [not_le.1 h]⟩

/-- Near the foot `a` the loop runs along the bicollar. -/
theorem IsHandleMap.loopLine_near_zero :
    ∃ δ > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) r, ∀ h ∈ Ioo (-δ) δ,
      loopLine X a b q j₁ j₂ (z, h) = bicollar (BordismB.reverse B) B j₁ j₂ (h, X.disc a z) := by
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  refine ⟨min δ 1, lt_min hδ one_pos, fun z hz h hh => ?_⟩
  have h1 := min_le_left δ 1
  have h2 := min_le_right δ 1
  rcases lt_or_ge h 0 with hn | hn
  · rw [← loopLine_add_period z h 1, hq.loopLine_of_mem_first hg z
      ⟨by push_cast; linarith [hh.1], by push_cast; linarith⟩,
      IsGluing.bicollar_of_nonpos hn.le]
    push_cast
    rw [show (4 : ℝ) - (h + 1 * 4) = -h by ring]
    refine congrArg j₁ ?_
    show (arcMap X a b q (z, -h) : B.carrier) = B.inCollar (halfLineMk (-h), X.disc a z)
    rw [arcMap, if_pos (by linarith [hh.1] : -h ≤ 1),
      hin a z hz (-h) ⟨by linarith, by linarith [hh.1]⟩]
  · rw [loopLine_of_mem_second z ⟨hn, by linarith [hh.2]⟩, hg.bicollar_of_nonneg hn,
      arcMap, if_pos (by linarith [hh.2] : h ≤ 1), hin a z hz h ⟨hn, by linarith [hh.2]⟩]

/-- Near the foot `b` the loop runs along the bicollar downwards. -/
theorem IsHandleMap.loopLine_near_two :
    ∃ δ > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) r, ∀ h ∈ Ioo (2 - δ) (2 + δ),
      loopLine X a b q j₁ j₂ (z, h) =
        bicollar (BordismB.reverse B) B j₁ j₂ (2 - h, X.disc b (seamReflection z)) := by
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  refine ⟨min δ 1, lt_min hδ one_pos, fun z hz h hh => ?_⟩
  have h1 := min_le_left δ 1
  have h2 := min_le_right δ 1
  have hz' : seamReflection z ∈ ball (0 : ℂ) r := by simpa [norm_seamReflection] using hz
  rcases le_or_gt h 2 with hn | hn
  · rw [loopLine_of_mem_second z ⟨by linarith [hh.1], hn⟩,
      hg.bicollar_of_nonneg (by linarith), arcMap, if_neg (by linarith [hh.1] : ¬ h ≤ 1),
      hin b _ hz' (2 - h) ⟨by linarith, by linarith [hh.1]⟩]
  · rw [hq.loopLine_of_mem_first hg z ⟨hn.le, by linarith [hh.2]⟩,
      IsGluing.bicollar_of_nonpos (by linarith)]
    refine congrArg j₁ ?_
    show (arcMap X a b q (z, 4 - h) : B.carrier) =
      B.inCollar (halfLineMk (-(2 - h)), X.disc b (seamReflection z))
    rw [arcMap, if_neg (by linarith [hh.2] : ¬ 4 - h ≤ 1),
      show (2 : ℝ) - (4 - h) = -(2 - h) by ring,
      hin b _ hz' (-(2 - h)) ⟨by linarith, by linarith [hh.2]⟩]

/-- The coordinates about the loop are regular at the feet and between. -/
theorem IsHandleMap.regular_loopLine {p : ℂ × ℝ} (hp : p.1 ∈ ball (0 : ℂ) r) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (loopLine X a b q j₁ j₂) p := by
  suffices key : ∀ z ∈ ball (0 : ℂ) r, ∀ h ∈ Ico (0 : ℝ) 4,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (loopLine X a b q j₁ j₂) (z, h) by
    obtain ⟨z, h⟩ := p
    obtain ⟨n, h', hh', rfl⟩ : ∃ (n : ℤ) (h' : ℝ), h' ∈ Ico (0 : ℝ) 4 ∧ h = h' + n * 4 :=
      ⟨toIcoDiv (zero_lt_four (α := ℝ)) 0 h, toIcoMod (zero_lt_four (α := ℝ)) 0 h,
        by simpa using toIcoMod_mem_Ico (zero_lt_four (α := ℝ)) 0 h,
        by rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        ((liftDiffeo (-(n * 4 : ℝ))).isLocalDiffeomorph (z, h' + n * 4))
        (g := loopLine X a b q j₁ j₂) ?_) ?_
    · show IsLocalDiffeomorphAt _ _ _ _ (z, h' + n * 4 + -(n * 4 : ℝ))
      rw [add_neg_cancel_right]
      exact key z hp h' hh'
    · exact Eventually.of_forall fun w => by
        show loopLine X a b q j₁ j₂ (w.1, w.2 + -(n * 4 : ℝ)) = _
        rw [← loopLine_add_period w.1 _ n, neg_add_cancel_right]
  intro z hz h hh
  have hz2 : z ∈ ball (0 : ℂ) (1 / 2) := ball_subset_ball hq.radius_le hz
  have hdisc : ∀ (i : S.index) (w : ℂ) (t : ℝ), w ∈ ball (0 : ℂ) (1 / 2) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℂ × ℝ => (p.2, X.disc i p.1)) (w, t) := fun i w t hw =>
    IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × X.surface.carrier)
      (g := Prod.map id (X.disc i))
      (({ toFun := fun p => (p.2, p.1)
          invFun := fun p => (p.2, p.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          contMDiff_toFun := (contDiff_snd.contMDiff).prodMk contDiff_fst.contMDiff
          contMDiff_invFun := contMDiff_snd.prodMk_space contMDiff_fst } :
        (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ)).isLocalDiffeomorph _)
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap (X.smooth i w hw))
  rcases hh.1.lt_or_eq with h0 | rfl
  swap
  · obtain ⟨δ, hδ, e⟩ := hq.loopLine_near_zero hg
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (hdisc a z 0 hz2)
        (g := bicollar (BordismB.reverse B) B j₁ j₂) (hg.isLocalDiffeomorphAt_bicollar _)) ?_
    filter_upwards [(isOpen_ball.prod (isOpen_Ioo (a := -δ) (b := δ))).mem_nhds
      (show (z, (0 : ℝ)) ∈ _ from ⟨hz, neg_lt_zero.2 hδ, hδ⟩)] with w hw
    exact (e w.1 hw.1 w.2 hw.2).symm
  rcases lt_trichotomy h 2 with h2 | rfl | h2
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (hq.regular_arc (z, h) ⟨hz, h0, h2⟩)
        (hg.isLocalDiffeomorphAt_right _ fun hm => ?_)) ?_
    · obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
      exact hq.arcMap_notMem_inEnd (p := (z, h)) ⟨h0, h2⟩ ⟨y, hy.symm⟩
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (show (0 : ℝ) < (z, h).2 from h0) h2)] with w hw
      exact (loopLine_of_mem_second w.1 hw).symm
  · obtain ⟨δ, hδ, e⟩ := hq.loopLine_near_two hg
    have hb : seamReflection z ∈ ball (0 : ℂ) (1 / 2) := by simpa [norm_seamReflection] using hz2
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℂ × ℝ => (p.2, X.disc b p.1)) (arcTurn (z, 2)) := by
      show IsLocalDiffeomorphAt _ _ _ _ (seamReflection z, 2 - 2)
      exact hdisc b _ _ hb
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × X.surface.carrier)
          (arcTurn.isLocalDiffeomorph (z, 2)) h1)
        (g := bicollar (BordismB.reverse B) B j₁ j₂) ?_) ?_
    · show IsLocalDiffeomorphAt _ _ _ _ (2 - 2, X.disc b (seamReflection z))
      rw [sub_self]
      exact hg.isLocalDiffeomorphAt_bicollar _
    · filter_upwards [(isOpen_ball.prod (isOpen_Ioo (a := 2 - δ) (b := 2 + δ))).mem_nhds
        (show (z, (2 : ℝ)) ∈ _ from ⟨hz, by linarith, by linarith⟩)] with w hw
      exact (e w.1 hw.1 w.2 hw.2).symm
  · have hu : (4 : ℝ) - h ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hh.2], by linarith⟩
    let d : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
      { toFun := fun p => (p.1, 4 - p.2)
        invFun := fun p => (p.1, 4 - p.2)
        left_inv := fun p => Prod.ext rfl (sub_sub_cancel 4 p.2)
        right_inv := fun p => Prod.ext rfl (sub_sub_cancel 4 p.2)
        contMDiff_toFun := by
          rw [contMDiff_iff_contDiff]
          exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
        contMDiff_invFun := by
          rw [contMDiff_iff_contDiff]
          exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd) }
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (d.isLocalDiffeomorph (z, h))
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (hq.regular_arc (z, 4 - h) ⟨hz, hu⟩)
          (hg.isLocalDiffeomorphAt_left _ fun hm => ?_))) ?_
    · obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
      exact hq.arcMap_notMem_inEnd (p := (z, 4 - h)) hu ⟨y, hy.symm⟩
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (show (2 : ℝ) < (z, h).2 from h2) hh.2)] with w hw
      exact (hq.loopLine_of_mem_first hg w.1 hw).symm

omit hg in
/-- The arc with its feet is embedded. -/
theorem IsHandleMap.injOn_arcMap_closed :
    InjOn (arcMap X a b q) (ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 2) := by
  rintro ⟨z, u⟩ ⟨hz, hu⟩ ⟨z', u'⟩ ⟨hz', hu'⟩ e
  have hc : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → w ∈ closedBall (0 : ℂ) 1 := fun hw =>
    ball_subset_closedBall hw
  have hr : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → seamReflection w ∈ closedBall (0 : ℂ) 1 := fun hw =>
    hc (by simpa [norm_seamReflection] using hw)
  have hinj : ∀ v w : ℂ, seamReflection v = seamReflection w → v = w := fun v w h =>
    (starRingEnd ℂ).injective (neg_injective h)
  simp only [arcMap] at e
  split_ifs at e with h h' h'
  · rcases (hq.eq_iff _ ⟨trivial, hu.1, h⟩ _ ⟨trivial, hu'.1, h'⟩).1 e with e | ⟨-, -, e | e⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext ((X.disc_eq_iff (hc hz) (hc hz')).1 e₁).2 e₂
    · obtain ⟨w, hw, -, e₂⟩ := e
      exact absurd ((X.disc_eq_iff (hc hz') (by simpa [norm_seamReflection] using hw)).1 e₂).1 G.ne
    · obtain ⟨w, hw, -, e₂⟩ := e
      exact absurd ((X.disc_eq_iff (hc hz) (by simpa [norm_seamReflection] using hw)).1 e₂).1 G.ne
  · rcases (hq.eq_iff _ ⟨trivial, hu.1, h⟩ _
      ⟨trivial, by linarith [hu'.2], by linarith [not_le.1 h']⟩).1 e with e | ⟨-, ht, -⟩
    · exact absurd ((X.disc_eq_iff (hc hz) (hr hz')).1 (Prod.ext_iff.1 e).1).1 G.ne
    · exact absurd (show (2 : ℝ) - u' = 1 from ht) (by linarith [not_le.1 h'])
  · rcases (hq.eq_iff _ ⟨trivial, by linarith [hu.2], by linarith [not_le.1 h]⟩ _
      ⟨trivial, hu'.1, h'⟩).1 e with e | ⟨ht, -, -⟩
    · exact absurd ((X.disc_eq_iff (hr hz) (hc hz')).1 (Prod.ext_iff.1 e).1).1.symm G.ne
    · exact absurd (show (2 : ℝ) - u = 1 from ht) (by linarith [not_le.1 h])
  · rcases (hq.eq_iff _ ⟨trivial, by linarith [hu.2], by linarith [not_le.1 h]⟩ _
      ⟨trivial, by linarith [hu'.2], by linarith [not_le.1 h']⟩).1 e with e | ⟨ht, -, -⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (hinj _ _ ((X.disc_eq_iff (hr hz) (hr hz')).1 e₁).2)
        (show u = u' by linarith [show (2 : ℝ) - u = 2 - u' from e₂])
    · exact absurd (show (2 : ℝ) - u = 1 from ht) (by linarith [not_le.1 h])

/-- The loop is embedded: coordinates with one point differ by periods. -/
theorem IsHandleMap.loopLine_eq_iff {z z' : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz' : z' ∈ ball (0 : ℂ) 1)
    {h h' : ℝ} : loopLine X a b q j₁ j₂ (z, h) = loopLine X a b q j₁ j₂ (z', h') ↔
      z = z' ∧ ∃ n : ℤ, h = h' + n * 4 := by
  refine ⟨fun e => ?_, ?_⟩
  swap
  · rintro ⟨rfl, n, rfl⟩
    exact loopLine_add_period z h' n
  have hred : ∀ (w : ℂ) (s : ℝ), ∃ (n : ℤ) (s' : ℝ), s' ∈ Ico (0 : ℝ) 4 ∧ s = s' + n * 4 :=
    fun w s => ⟨toIcoDiv (zero_lt_four (α := ℝ)) 0 s, toIcoMod (zero_lt_four (α := ℝ)) 0 s,
      by simpa using toIcoMod_mem_Ico (zero_lt_four (α := ℝ)) 0 s,
      by rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
  obtain ⟨n, s, hs, rfl⟩ := hred z h
  obtain ⟨n', s', hs', rfl⟩ := hred z' h'
  rw [loopLine_add_period, loopLine_add_period] at e
  suffices z = z' ∧ s = s' by
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, n - n', by push_cast; ring⟩
  have mixed : ∀ {w w' : ℂ}, w ∈ ball (0 : ℂ) 1 → w' ∈ ball (0 : ℂ) 1 → ∀ {u u' : ℝ},
      u ∈ Icc (0 : ℝ) 2 → u' ∈ Ioo (2 : ℝ) 4 →
        loopLine X a b q j₁ j₂ (w, u) ≠ loopLine X a b q j₁ j₂ (w', u') := by
    intro w w' _ _ u u' hu hu' e
    rw [loopLine_of_mem_second w hu, hq.loopLine_of_mem_first hg w' ⟨hu'.1.le, hu'.2.le⟩]
      at e
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 e.symm
    exact hq.arcMap_notMem_inEnd (p := (w', 4 - u')) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
      ⟨y, hy.symm⟩
  rcases le_or_gt s 2 with hs2 | hs2 <;> rcases le_or_gt s' 2 with hs2' | hs2'
  · rw [loopLine_of_mem_second z ⟨hs.1, hs2⟩, loopLine_of_mem_second z' ⟨hs'.1, hs2'⟩]
      at e
    exact Prod.ext_iff.1 (hq.injOn_arcMap_closed ⟨hz, hs.1, hs2⟩ ⟨hz', hs'.1, hs2'⟩
      (hg.injective_right e))
  · exact absurd e (mixed hz hz' ⟨hs.1, hs2⟩ ⟨hs2', hs'.2⟩)
  · exact absurd e.symm (mixed hz' hz ⟨hs'.1, hs2'⟩ ⟨hs2, hs.2⟩)
  · rw [hq.loopLine_of_mem_first hg z ⟨hs2.le, hs.2.le⟩,
      hq.loopLine_of_mem_first hg z' ⟨hs2'.le, hs'.2.le⟩] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hq.injOn_arcMap_closed
      (x₁ := (z, 4 - s)) ⟨hz, by linarith [hs.2], by linarith⟩
      (x₂ := (z', 4 - s')) ⟨hz', by linarith [hs'.2], by linarith⟩ (hg.injective_left e))
    exact ⟨e₁, show s = s' by linarith [show (4 : ℝ) - s = 4 - s' from e₂]⟩

end BordismPresentation.ModularFunctor

end
