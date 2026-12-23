import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelEnds
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ThinFrame

/-!
# Frames of thin slabs around an extremum

Pushing an extremum off its value by the bump of its box leaves a regular level which the window
does not meet, so the thin slab is the window and, apart from it, the product of the end on the
side from which the extremum was pushed. So any diffeomorphism of these ends matches two frames.

## Main results

* `CriticalBox.exists_frame_min`, `CriticalBox.exists_frame_max`: the frames;
* `ThinFrame.matches_of_noOverlap`: two such frames are matched by every diffeomorphism.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

variable {X Y L : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ} {r σ τ : ℝ}
  {X' Y' L' : ClosedOrientedManifold 1} {W' : Bordism X' Y'} {f' : W'.carrier → ℝ}

/-- A frame whose product is the whole one-manifold and does not meet the window. -/
def ThinFrame.NoOverlap {B : CriticalBox W f r σ τ} {η : ℝ} (F : ThinFrame B L η) : Prop :=
  F.inner = ∅ ∧ ∀ p ∈ F.dom, F.toFun p ∉ B.chart '' slabWindow r

/-- Frames without overlap are matched by every diffeomorphism preserving orientation. -/
theorem ThinFrame.matches_of_noOverlap {B : CriticalBox W f r σ τ} {B' : CriticalBox W' f' r σ τ}
    {η : ℝ} {F : ThinFrame B L η} {F' : ThinFrame B' L' η} (h : F.NoOverlap) (h' : F'.NoOverlap)
    {s : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier}
    (hs : IsOrientationPreserving L.orientation L'.orientation s) : Matches F F' s where
  preserves := hs
  mem_inner_iff l := by simp [h.1, h'.1]
  compat q hq p hp := by
    refine iff_of_false (fun he => h.2 p hp ⟨q, hq, he.symm⟩) fun he => h'.2 _ ?_ ⟨q, hq, he.symm⟩
    exact ⟨by simp [h'.1], hp.2⟩

/-- Thinner slabs still have no overlap. -/
theorem ThinFrame.NoOverlap.restrict {B : CriticalBox W f r σ τ} {η η' : ℝ} {F : ThinFrame B L η}
    (h : F.NoOverlap) (hη : η' ≤ η) : (F.restrict hη).NoOverlap :=
  ⟨h.1, fun p hp => h.2 p ⟨hp.1, Ioo_subset_Ioo (neg_le_neg hη) hη hp.2⟩⟩

namespace CriticalBox

variable (B : CriticalBox W f r σ τ)

/-- The bump vanishes off the window. -/
theorem bump_eq_zero_of_notMem_window {w : W.carrier} (hw : w ∉ B.chart '' slabWindow r) :
    B.bump w = 0 := by
  by_cases hc : w ∈ B.chart '' Metric.ball 0 r
  · obtain ⟨q, hq, rfl⟩ := hc
    rw [B.bump_chart hq]
    refine boxBump_eq_zero B.radius_pos ?_
    by_contra! hcon
    have ha := B.radius_pos
    refine hw ⟨q, ⟨?_, ?_⟩, rfl⟩
    · nlinarith [hcon.1, sq_abs q.1, abs_nonneg q.1]
    · nlinarith [hcon.2, sq_abs q.2, abs_nonneg q.2]
  · exact B.bump_eq_zero fun h => hc (B.core_subset h)

/-- A level product of a pushed function around the old critical value, with values which the
pushed function does not take in the window, is a frame without overlap. -/
theorem exists_frame_of_levelProduct {δ η a b : ℝ} (P : LevelProduct W (B.perturb δ) L a b)
    (hab : Ioo (f B.centre - η) (f B.centre + η) ⊆ Ioo a b)
    (hwin : ∀ q ∈ slabWindow r, η ≤ |signedSquares σ τ q + δ * boxBump (r / 10) q|) :
    ∃ F : ThinFrame B L η, F.NoOverlap := by
  set c := f B.centre
  have hout : ∀ w, |B.perturb δ w - c| < η → w ∉ B.chart '' slabWindow r := by
    rintro w hw ⟨q, hq, rfl⟩
    rw [B.perturb_chart δ (slabWindow_subset B.pos hq), add_assoc, add_sub_cancel_left] at hw
    exact hw.not_ge (hwin q hq)
  have hfg : ∀ w, w ∉ B.chart '' slabWindow r → B.perturb δ w = f w := fun w hw => by
    rw [perturb, B.bump_eq_zero_of_notMem_window hw, mul_zero, add_zero]
  set T : L.carrier × ℝ → L.carrier × ℝ := Prod.map id (c + ·)
  have hT : ∀ p ∈ (∅ : Set L.carrier)ᶜ ×ˢ Ioo (-η) η, T p ∈ (univ : Set L.carrier) ×ˢ Ioo a b :=
    fun p hp => ⟨trivial, hab ⟨by simp [T]; linarith [hp.2.1], by simp [T, hp.2.2]⟩⟩
  have hTl : ∀ p, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ T p :=
    fun p => ((Diffeomorph.refl (𝓡 1) L.carrier ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorphAt_line (g := fun u => c + u)
        (contDiff_const.add contDiff_id) (fun r => by simp) _)
  have hval : ∀ p ∈ (∅ : Set L.carrier)ᶜ ×ˢ Ioo (-η) η,
      B.perturb δ (P.toFun (T p)) = c + p.2 := fun p hp => P.apply_toFun _ (hT p hp)
  have hnot : ∀ p ∈ (∅ : Set L.carrier)ᶜ ×ˢ Ioo (-η) η,
      P.toFun (T p) ∉ B.chart '' slabWindow r := fun p hp => hout _ (by
    rw [hval p hp, add_sub_cancel_left, abs_lt]
    exact hp.2)
  refine ⟨{
    inner := ∅
    isClosed_inner := isClosed_empty
    toFun := P.toFun ∘ T
    apply_toFun := fun p hp => ((hfg _ (hnot p hp)).symm.trans (hval p hp) :)
    injOn := fun p hp q hq h => by
      have h' := P.bijOn.injOn (hT p hp) (hT q hq) h
      exact Prod.ext (congrArg Prod.fst h' :) (add_left_cancel (congrArg Prod.snd h' :))
    isLocalDiffeomorphOn := fun p =>
      (hTl p.1).comp _ _ (P.isLocalDiffeomorphOn ⟨_, hT p.1 p.2⟩)
    preserves := fun p hp => PreservesOrientationAt.comp (P.preservesOrientation _ (hT p hp))
      ((preservesOrientationAt_id (o := L.orientation) p.1).prodMap
        (preservesOrientationAt_line_of_deriv_pos (g := fun u => c + u) (by simp))
        mdifferentiableAt_id
        ((differentiableAt_id.const_add c).mdifferentiableAt))
      ((P.isLocalDiffeomorphOn ⟨_, hT p hp⟩).mdifferentiableAt (by simp))
      ((hTl p).mdifferentiableAt (by simp))
    cover := fun w hw => ?_ }, rfl, hnot⟩
  refine or_iff_not_imp_left.2 fun hwin' => ?_
  rw [abs_lt] at hw
  obtain ⟨⟨l, t⟩, ht, he⟩ := P.bijOn.surjOn (show w ∈ B.perturb δ ⁻¹' Ioo a b by
    rw [mem_preimage, hfg w hwin']
    exact hab ⟨by linarith, by linarith⟩)
  have hte : t = f w := by
    rw [← hfg w hwin', ← he]
    exact (P.apply_toFun _ ht).symm
  exact ⟨(l, t - c), ⟨by simp, by constructor <;> linarith⟩, by simp [T, he]⟩

include B in
/-- The squares with a bump of height `e` added are bounded below away from zero. -/
theorem le_pushed_squares {q : ℝ × ℝ} {e η : ℝ} (he : 0 ≤ e)
    (h₁ : η ≤ e) (h₂ : η ≤ (r / 10) ^ 2) :
    η ≤ q.1 ^ 2 + q.2 ^ 2 + e * boxBump (r / 10) q := by
  have hb := (boxBump_mem (a := r / 10) q).1
  by_cases hsmall : q ∈ Metric.ball (0 : ℝ × ℝ) (r / 10)
  · rw [boxBump_eq_one B.radius_pos hsmall]
    nlinarith
  · rw [mem_square_iff, not_and_or, not_lt, not_lt] at hsmall
    rcases hsmall with h | h
    · nlinarith [pow_le_pow_left₀ B.radius_pos.le h 2, sq_abs q.1]
    · nlinarith [pow_le_pow_left₀ B.radius_pos.le h 2, sq_abs q.2]

/-- At a minimum a thin slab is the window and, apart from it, a product of the incoming end. -/
theorem exists_frame_min (B : CriticalBox W f r 1 1) :
    ∃ η > 0, ∃ F : ThinFrame B X η, F.NoOverlap := by
  obtain ⟨ρ, hρ, hev⟩ := Metric.eventually_nhds_iff.1 B.eventually_isStandardMorse_perturb
  set e := min (ρ / 2) (r ^ 2) with he_def
  have hr := B.pos
  have he : 0 < e := lt_min (by linarith) (by positivity)
  have he₂ : e ≤ r ^ 2 := min_le_right _ _
  obtain ⟨hg, hcrit⟩ := hev (y := e) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos he]; linarith [min_le_left (ρ / 2) (r ^ 2)])
  obtain ⟨m₁, m₂⟩ := B.margin
  obtain ⟨P, -⟩ := exists_levelProduct_inCollar hg (b := f B.centre + e / 2)
    ⟨by nlinarith, by nlinarith⟩ fun z hz => by
      rw [(hcrit z).1 hz, B.perturb_centre]; linarith
  set η := min (e / 2) ((r / 10) ^ 2) with hη_def
  have hη₁ : η ≤ e / 2 := min_le_left _ _
  have hη₂ : η ≤ (r / 10) ^ 2 := min_le_right _ _
  refine ⟨η, lt_min (by linarith) (by positivity),
    B.exists_frame_of_levelProduct P (fun t ht => ⟨?_, by linarith [ht.2]⟩) fun q _ => ?_⟩
  · nlinarith [ht.1]
  · refine le_trans ?_ (le_abs_self _)
    rw [signedSquares, one_mul, one_mul]
    exact B.le_pushed_squares (q := q) he.le (by linarith) hη₂

/-- At a maximum a thin slab is the window and, apart from it, a product of the outgoing end. -/
theorem exists_frame_max (B : CriticalBox W f r (-1) (-1)) :
    ∃ η > 0, ∃ F : ThinFrame B Y η, F.NoOverlap := by
  obtain ⟨ρ, hρ, hev⟩ := Metric.eventually_nhds_iff.1 B.eventually_isStandardMorse_perturb
  set e := min (ρ / 2) (r ^ 2) with he_def
  have hr := B.pos
  have he : 0 < e := lt_min (by linarith) (by positivity)
  have he₂ : e ≤ r ^ 2 := min_le_right _ _
  obtain ⟨hg, hcrit⟩ := hev (y := -e) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos he]; linarith [min_le_left (ρ / 2) (r ^ 2)])
  obtain ⟨m₁, m₂⟩ := B.margin
  obtain ⟨P, -⟩ := exists_levelProduct_outCollar hg (b := f B.centre - e / 2)
    ⟨by nlinarith, by nlinarith⟩ fun z hz => by
      rw [(hcrit z).1 hz, B.perturb_centre]; linarith
  set η := min (e / 2) ((r / 10) ^ 2) with hη_def
  have hη₁ : η ≤ e / 2 := min_le_left _ _
  have hη₂ : η ≤ (r / 10) ^ 2 := min_le_right _ _
  refine ⟨η, lt_min (by linarith) (by positivity),
    B.exists_frame_of_levelProduct P (fun t ht => ⟨by linarith [ht.1], ?_⟩) fun q _ => ?_⟩
  · nlinarith [ht.2]
  · refine le_trans ?_ (neg_le_abs _)
    rw [signedSquares]
    linarith [B.le_pushed_squares (q := q) he.le (by linarith : η ≤ e) hη₂]

end CriticalBox

end Canon.TQFT
