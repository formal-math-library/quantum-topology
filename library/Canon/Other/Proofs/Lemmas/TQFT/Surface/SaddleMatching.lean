import Canon.Other.Proofs.Lemmas.TQFT.Surface.SaddleFrameBasic

/-!
# Matching frames of two saddles

Two frames of saddles over one-manifolds with as many circles, whose arcs lie on one circle in
both or on two circles in both, are matched by a diffeomorphism of the one-manifolds carrying the
arcs onto each other.

## Main results

* `SaddleFrame.exists_matches`: the diffeomorphism matching two frames.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

variable {X Y L X' Y' L' : ClosedOrientedManifold 1} {W : Bordism X Y} {W' : Bordism X' Y'}
  {f : W.carrier → ℝ} {f' : W'.carrier → ℝ} {r η : ℝ}

/-- Frames of saddles with as many circles and with arcs on one circle in both or on two circles
in both are matched. -/
theorem SaddleFrame.exists_matches {B : CriticalBox W f r 1 (-1)}
    {B' : CriticalBox W' f' r 1 (-1)} (F : SaddleFrame B L η) (F' : SaddleFrame B' L' η)
    (hL : componentCount L.carrier = componentCount L'.carrier)
    (hiff : ConnectedComponents.mk (F.arc 1 0) = ConnectedComponents.mk (F.arc (-1) 0) ↔
      ConnectedComponents.mk (F'.arc 1 0) = ConnectedComponents.mk (F'.arc (-1) 0)) :
    ∃ s, ThinFrame.Matches F.toThinFrame F'.toThinFrame s := by
  have ha := B.radius_pos
  obtain ⟨s, hs, hsarc⟩ := exists_diffeomorph_segments hL (b := 7 / 2 * (r / 10)) (by linarith)
    (by linarith) (F.isSegment 1 (.inl rfl)) (F.isSegment (-1) (.inr rfl)) F.disjoint
    (F'.isSegment 1 (.inl rfl)) (F'.isSegment (-1) (.inr rfl)) F'.disjoint hiff
  have hse : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ u, |u| ≤ 7 / 2 * (r / 10) →
      s (F.arc e u) = F'.arc e u := fun e he u hu => by
    rcases he with rfl | rfl
    exacts [(hsarc u (abs_le.1 hu)).1, (hsarc u (abs_le.1 hu)).2]
  have himage : s '' F.inner = F'.inner := by
    have himg : ∀ e : ℝ, e = 1 ∨ e = -1 →
        s '' (F.arc e '' Icc (-(2 * (r / 10))) (2 * (r / 10))) =
          F'.arc e '' Icc (-(2 * (r / 10))) (2 * (r / 10)) := fun e he => by
      rw [image_image]
      exact image_congr fun u hu => hse e he u ((abs_le.2 hu).trans (by linarith))
    rw [F.inner_eq, F'.inner_eq, image_union, himg 1 (.inl rfl), himg (-1) (.inr rfl)]
  have hmem : ∀ l, s l ∈ F'.inner ↔ l ∈ F.inner := fun l => by
    rw [← himage]
    exact s.injective.mem_set_image
  have hmid : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ u, F.arc e u ∉ F.inner → 2 * (r / 10) < |u| :=
    fun e he u hu => by
      by_contra! hle
      refine hu ?_
      rw [F.inner_eq]
      rcases he with rfl | rfl
      exacts [.inl ⟨u, abs_le.1 hle, rfl⟩, .inr ⟨u, abs_le.1 hle, rfl⟩]
  refine ⟨s, hs, hmem, fun q hq p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨l, t⟩ := p
    obtain ⟨e, u, he, hu, hl, rfl⟩ := F.mem_window q hq (l, t) hp h
    obtain rfl : l = F.arc e u := hl
    rw [hse e he u (by linarith)]
    exact F'.toFun_arc e he u (hmid e he u hp.1) (by linarith) t hp.2
  · obtain ⟨l, t⟩ := p
    obtain ⟨e, u, he, hu, hl, rfl⟩ :=
      F'.mem_window q hq (s l, t) ⟨fun hc => hp.1 ((hmem l).1 hc), hp.2⟩ h
    obtain rfl : l = F.arc e u := s.injective (hl.trans (hse e he u (by linarith)).symm)
    exact F.toFun_arc e he u (hmid e he u hp.1) (by linarith) t hp.2

end Canon.TQFT
