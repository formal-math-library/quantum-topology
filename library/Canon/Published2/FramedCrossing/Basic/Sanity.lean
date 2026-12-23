import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingSmoothings
import Canon.Lemmas.Skein.CrossingChange
import Canon.Lemmas.Skein.HopfCrossingChange
import Canon.Lemmas.Skein.OrientedBall
import Canon.Published2.FramedCrossing.Basic
import Canon.Skein.FramedSkeinModule

/-!
# Tests for the crossings of framed links

* The crossings and smoothings are those of the skein triples of the Kauffman bracket skein module,
  and with a crossing change those of the quadruples of the Kauffman polynomial skein module.
* A crossing change of oriented framed links is one of the unoriented links; the Hopf link, in which
  one component passes over the other, gives an example.
* The two bands of a crossing are determined by the ball. The change of a crossing is symmetric,
  exchanges the two bands, never gives back the same bands and is determined on the annuli.
* The smoothings of a crossing of two different bands are framed links with one component less.
-/

namespace Published2.FramedCrossingTests

open Set Skein FramedCrossing
open scoped Manifold ContDiff

section Sets

variable {M : Type*} {φ : EuclideanSpace ℝ (Fin 3) → M}

private theorem comp_quarterTurn_mem {x : M} :
    x ∈ (φ ∘ quarterTurn) '' standardBall ↔ x ∈ φ '' standardBall := by
  rw [image_comp_quarterTurn_standardBall]

private theorem smoothing_inter (s : Bool) (L : Set M) :
    smoothing φ s L ∩ φ '' standardBall =
      φ '' ((if s then inftySmoothing else zeroSmoothing) ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨⟨-, h⟩ | h, h'⟩
    · exact absurd h' h
    · exact h
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Or.inr ⟨p, hp, rfl⟩, p, hp.2, rfl⟩

/-- A smoothing changes the link only inside the ball. -/
theorem smoothing_sdiff (s : Bool) (L : Set M) :
    smoothing φ s L \ φ '' standardBall = L \ φ '' standardBall :=
  sdiff_union_sdiff_self (image_mono inter_subset_right) L

/-- The smoothing does not depend on the part of the link inside the ball. -/
theorem smoothing_smoothing (s s' : Bool) (L : Set M) :
    smoothing φ s (smoothing φ s' L) = smoothing φ s L := by
  rw [smoothing, smoothing_sdiff, smoothing]

end Sets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ} {b b' : Fin n → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i j : Fin n}

/-- Three framed links form a skein triple if and only if the first has a crossing of which the two
others are the smoothings. -/
theorem isSkeinTriple_iff (Lp L0 Li : FramedLink I M) :
    IsSkeinTriple o Lp L0 Li ↔ ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (n : ℕ)
      (b : Fin n → ℝ × ℝ → M) (i j : Fin n), IsCrossing o b φ i j ∧ (Lp : Set M) = bandSet b ∧
        (L0 : Set M) = smoothing φ false Lp ∧ (Li : Set M) = smoothing φ true Lp := by
  constructor
  · rintro ⟨φ, hφ, ⟨n, b, hb, hL, ⟨i, hi⟩, j, hj⟩, hp, h0, hi', h0', hi''⟩
    refine ⟨φ, n, b, i, j, ⟨hb, hφ, hL ▸ hp, ⟨0, hi⟩, ⟨0, hj⟩⟩, hL, ?_, ?_⟩
    · rw [smoothing, h0', if_neg (by simp), ← h0, sdiff_union_inter]
    · rw [smoothing, hi'', if_pos rfl, ← hi', sdiff_union_inter]
  · rintro ⟨φ, n, b, i, j, ⟨hb, hφ, hp, ⟨_, hi⟩, ⟨_, hj⟩⟩, hL, h0, hi'⟩
    refine ⟨φ, hφ, ⟨n, b, hb, hL, ⟨i, hi⟩, j, hj⟩, hL ▸ hp, ?_, ?_, ?_, ?_⟩
    · rw [h0, smoothing_inter]
      simp
    · rw [hi', smoothing_inter]
      simp
    · rw [h0, smoothing_sdiff]
    · rw [hi', smoothing_sdiff]

/-- In the ball of a crossing the link is the two bands of the standard crossing. -/
private theorem exists_of_mem_ball (h : IsCrossing o b φ i j) {k : Fin n} {s t : ℝ} (ht : |t| ≤ 1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) (hk : b k (s, t) = φ p) :
    (k = i ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ v ∈ Icc (-1 : ℝ) 1, p = overStrip (x, v)) ∨
      (k = j ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ v ∈ Icc (-1 : ℝ) 1, p = underStrip (x, v)) := by
  obtain ⟨hb, hφ, hc, ⟨_, t₁, c₁, e₁, -, he₁, h₁⟩, ⟨_, t₂, c₂, e₂, -, he₂, h₂⟩⟩ := h
  have hin : φ p ∈ bandSet b ∩ φ '' standardBall := ⟨⟨k, s, t, ht, hk⟩, p, hp, rfl⟩
  rw [hc] at hin
  obtain ⟨q, hq, hqp⟩ := hin
  obtain rfl := hφ.2.2 hq.2 hp hqp
  rw [crossingTangle_inter_standardBall] at hq
  have habs : ∀ {e v : ℝ}, |e| = 1 → v ∈ Icc (-1 : ℝ) 1 → |e * v| ≤ 1 := fun he hv => by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hv
  rcases hq with ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ | ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
  · rw [← h₁ x hx v hv] at hk
    exact Or.inl ⟨(hb.2.2.2.1 _ _ _ _ _ _ ht (habs he₁ hv) hk).1, x, hx, v, hv, rfl⟩
  · rw [← h₂ x hx v hv] at hk
    exact Or.inr ⟨(hb.2.2.2.1 _ _ _ _ _ _ ht (habs he₂ hv) hk).1, x, hx, v, hv, rfl⟩

/-- The ball determines which band passes over which. -/
theorem unique_of_isCrossing {i' j' : Fin n} (h : IsCrossing o b φ i j)
    (h' : IsCrossing o b φ i' j') : i = i' ∧ j = j' := by
  obtain ⟨hb, -, -, ⟨_, t₁, c₁, e₁, -, -, h₁⟩, ⟨_, t₂, c₂, e₂, -, -, h₂⟩⟩ := h
  obtain ⟨-, -, -, ⟨_, t₁', c₁', e₁', -, -, h₁'⟩, ⟨_, t₂', c₂', e₂', -, -, h₂'⟩⟩ := h'
  have h3 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have h4 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  exact ⟨(hb.2.2.2.1 _ _ _ _ _ _ (by simp) (by simp)
      ((h₁ 0 h3 0 h4).trans (h₁' 0 h3 0 h4).symm)).1,
    (hb.2.2.2.1 _ _ _ _ _ _ (by simp) (by simp)
      ((h₂ 0 h3 0 h4).trans (h₂' 0 h3 0 h4).symm)).1⟩

/-- A crossing change of oriented framed links, from a positive to a negative crossing, is one of
the framed links without their orientations. -/
theorem isCrossingChange_of_oriented (h : Skein.IsCrossingChange o b b') :
    FramedCrossing.IsCrossingChange o b b' := by
  obtain ⟨φ, hφ, hb, hb', ⟨i, t₁, c₁, e₁, hc₁, he₁, h₁⟩, ⟨j, t₂, c₂, e₂, hc₂, he₂, h₂⟩, hset,
    hoff⟩ := h
  have hk : KCF.IsCrossing o φ b i j t₁ c₁ e₁ t₂ c₂ e₂ :=
    ⟨hφ, hb, hc₁.ne', hc₂.ne', he₁, he₂, fun x hx s hs => (h₁ x hx s hs).1,
      fun x hx s hs => (h₂ x hx s hs).1, hset⟩
  refine ⟨φ, i, j, ⟨hb, hφ, hset, ⟨0, t₁, c₁, e₁, hc₁.ne', he₁, fun x hx s hs =>
    (h₁ x hx s hs).1⟩, ⟨0, t₂, c₂, e₂, hc₂.ne', he₂, fun x hx s hs => (h₂ x hx s hs).1⟩⟩, hb',
    fun k s t ht => ⟨hoff k s t ht, fun p hp h => ?_⟩⟩
  rcases hk.exists_of_mem_ball ht ⟨p, hp, h.symm⟩ with
    ⟨rfl, x, hx, v, hv, m, rfl, rfl⟩ | ⟨rfl, x, hx, v, hv, m, rfl, rfl⟩
  · rw [hb.apply_add_int, (h₁ x hx v hv).1] at h
    rw [hb'.apply_add_int, (h₁ x hx v hv).2, ← hφ.2.2 (overStrip_mem_standardBall ⟨hx, hv⟩) hp h]
    rfl
  · rw [hb.apply_add_int, (h₂ x hx v hv).1] at h
    rw [hb'.apply_add_int, (h₂ x hx v hv).2, ← hφ.2.2 (underStrip_mem_standardBall ⟨hx, hv⟩) hp h]
    congr 1
    ext m
    fin_cases m <;> simp [oppositeOverStrip, underStrip, Knot.mirrorMap_apply]

/-- In the Hopf link of a meridian and an equator of a torus the meridian, which is the first band,
passes over the equator. -/
theorem isCrossing_hopf : ∃ φ, IsCrossing (Manifold.Orientation.euclidean 3) HopfTriple.plusBands
    φ 0 1 := by
  have hI : ∀ t ∈ Icc (-3 : ℝ) 3, |t| ≤ 5 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨TorusChart.torusChart, HopfTriple.isBandFamily_plusBands,
    ⟨HopfTriple.contMDiff_torusChart, HopfTriple.preserves_torusChart, HopfTriple.injOn_torusChart⟩,
    HopfTriple.bandSet_plusBands_inter,
    ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, fun t ht s _ => ?_⟩,
    ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, fun t ht s _ => ?_⟩⟩
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring]
    exact HopfTriple.plusBands_zero_apply (hI t ht) s
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring]
    exact HopfTriple.plusBands_one_apply (hI t ht) s

/-- A crossing change turns this Hopf link into the one in which the meridian passes under the
equator. -/
theorem isCrossingChange_hopf : FramedCrossing.IsCrossingChange (Manifold.Orientation.euclidean 3)
    HopfTriple.plusBands ![HopfTriple.minusBands 1, HopfTriple.minusBands 0] :=
  isCrossingChange_of_oriented HopfTriple.exists_orientedBall_plusBands_minusBands

/-- A crossing change never gives back the same bands. -/
theorem not_isCrossingChange_self : ¬ FramedCrossing.IsCrossingChange o b b := by
  rintro ⟨φ, i, j, ⟨-, hφ, -, ⟨_, t₁, c₁, e₁, -, -, h₁⟩, -⟩, -, h⟩
  have h3 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have h4 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp := overStrip_mem_standardBall (p := (0, 0)) ⟨h3, h4⟩
  have h5 := (h i (t₁ + c₁ * 0) (e₁ * 0) (by simp)).2 _ hp (h₁ 0 h3 0 h4)
  have h6 := hφ.2.2 hp (fun k => ?_) ((h₁ 0 h3 0 h4).symm.trans h5)
  · have h7 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h6
    simp [Knot.mirrorMap_apply, hill_zero] at h7
    norm_num at h7
  · fin_cases k <;> simp [Knot.mirrorMap_apply, overStrip, hill_zero]

private theorem mirrorMap_mem {p : EuclideanSpace ℝ (Fin 3)} :
    Knot.mirrorMap p ∈ standardBall ↔ p ∈ standardBall := by
  simp [standardBall, Fin.forall_fin_succ, Knot.mirrorMap_apply]

private theorem mirrorMap_mirrorMap (p : EuclideanSpace ℝ (Fin 3)) :
    Knot.mirrorMap (Knot.mirrorMap p) = p := by
  ext k
  fin_cases k <;> simp [Knot.mirrorMap_apply]

/-- The quarter turn about the vertical axis carries the standard crossing to its mirror image. -/
private theorem quarterTurn_mem {p : EuclideanSpace ℝ (Fin 3)} :
    Knot.mirrorMap (quarterTurn p) ∈ crossingTangle ↔ p ∈ crossingTangle := by
  have h : ∀ x : ℝ, hill (-x) = hill x := fun x => by simp [hill]
  simp only [crossingTangle, mem_union, mem_ofPred_eq, quarterTurn_apply, Knot.mirrorMap_apply]
  simp [h, neg_eq_iff_eq_neg, or_comm]

/-- **A crossing change exchanges the heights of the two bands**: in the ball turned by a quarter
turn the lower band has become the upper one. -/
theorem isCrossing_swap (h : IsCrossing o b φ i j) (hb' : IsBandFamily I b')
    (hc : ∀ k s t, |t| ≤ 1 → (b k (s, t) ∉ φ '' standardBall → b' k (s, t) = b k (s, t)) ∧
      ∀ p ∈ standardBall, b k (s, t) = φ p → b' k (s, t) = φ (Knot.mirrorMap p)) :
    IsCrossing o b' (φ ∘ quarterTurn) j i := by
  obtain ⟨hb, hφ, hset, ⟨_, t₁, c₁, e₁, hc₁, he₁, h₁⟩, ⟨_, t₂, c₂, e₂, hc₂, he₂, h₂⟩⟩ := h
  have habs : ∀ {e v : ℝ}, |e| = 1 → v ∈ Icc (-1 : ℝ) 1 → |e * v| ≤ 1 := fun he hv => by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hv
  refine ⟨hb', hφ.comp_quarterTurn, ?_, ?_, ?_⟩
  · ext x
    rw [mem_inter_iff, comp_quarterTurn_mem]
    constructor
    · rintro ⟨⟨k, s, t, ht, rfl⟩, q, hq, hqk⟩
      by_cases hk : b k (s, t) ∈ φ '' standardBall
      · obtain ⟨p, hp, hpk⟩ := hk
        have h3 : φ p ∈ bandSet b ∩ φ '' standardBall := ⟨⟨k, s, t, ht, hpk.symm⟩, p, hp, rfl⟩
        rw [hset] at h3
        obtain ⟨p', hp', hpp⟩ := h3
        obtain rfl := hφ.2.2 hp'.2 hp hpp
        refine ⟨quarterTurn.symm (Knot.mirrorMap p'), ⟨?_, ?_⟩, ?_⟩
        · rw [← quarterTurn_mem, quarterTurn.apply_symm_apply, mirrorMap_mirrorMap]
          exact hp'.1
        · have h4 := mirrorMap_mem.2 hp
          rw [← image_quarterTurn_standardBall] at h4
          obtain ⟨q', hq', h4⟩ := h4
          rwa [← h4, quarterTurn.symm_apply_apply]
        · rw [Function.comp_apply, quarterTurn.apply_symm_apply]
          exact ((hc k s t ht).2 p' hp hpk.symm).symm
      · exact absurd ⟨q, hq, hqk.trans ((hc k s t ht).1 hk)⟩ hk
    · rintro ⟨q, ⟨hq, hqB⟩, rfl⟩
      have h3 := quarterTurn_mem_standardBall hqB
      have h4 : φ (Knot.mirrorMap (quarterTurn q)) ∈ bandSet b ∩ φ '' standardBall := by
        rw [hset]
        exact ⟨_, ⟨quarterTurn_mem.2 hq, mirrorMap_mem.2 h3⟩, rfl⟩
      obtain ⟨⟨k, s, t, ht, hk⟩, -⟩ := h4
      refine ⟨⟨k, s, t, ht, ?_⟩, _, h3, rfl⟩
      rw [(hc k s t ht).2 _ (mirrorMap_mem.2 h3) hk, mirrorMap_mirrorMap, Function.comp_apply]
  · refine IsCrossStrip.of_eq_flip (φ := φ) (σ := fun q => Knot.mirrorMap (underStrip q))
      ⟨0, t₂, c₂, e₂, hc₂, he₂, fun x hx s hs => ?_⟩ fun t s => congrArg φ ?_
    · exact (hc _ _ _ (habs he₂ hs)).2 _ (underStrip_mem_standardBall ⟨hx, hs⟩) (h₂ x hx s hs)
    · ext k
      fin_cases k <;> simp [quarterTurn_apply, Knot.mirrorMap_apply, overStrip, underStrip, neg_div]
  · refine IsCrossStrip.of_eq_reverse (φ := φ) (σ := fun q => Knot.mirrorMap (overStrip q))
      ⟨0, t₁, c₁, e₁, hc₁, he₁, fun x hx s hs => ?_⟩ fun t s => congrArg φ ?_
    · exact (hc _ _ _ (habs he₁ hs)).2 _ (overStrip_mem_standardBall ⟨hx, hs⟩) (h₁ x hx s hs)
    · ext k
      fin_cases k <;> simp [quarterTurn_apply, Knot.mirrorMap_apply, overStrip, underStrip, hill]

/-- The change of a crossing is symmetric. -/
theorem isCrossingChange_symm (h : FramedCrossing.IsCrossingChange o b b') :
    FramedCrossing.IsCrossingChange o b' b := by
  obtain ⟨φ, i, j, h, hb', hc⟩ := h
  have hφ := h.2.1.2.2
  refine ⟨φ ∘ quarterTurn, j, i, isCrossing_swap h hb' hc, h.1, fun k s t ht => ?_⟩
  rw [comp_quarterTurn_mem]
  by_cases hk : b k (s, t) ∈ φ '' standardBall
  · obtain ⟨p, hp, hpk⟩ := hk
    have h1 := (hc k s t ht).2 p hp hpk.symm
    refine ⟨fun h2 => absurd ⟨_, mirrorMap_mem.2 hp, h1.symm⟩ h2, fun q hq hqk => ?_⟩
    have h2 := hφ (mirrorMap_mem.2 hp) (quarterTurn_mem_standardBall hq) (h1.symm.trans hqk)
    rw [← hpk, Function.comp_apply, ← mirrorMap_mirrorMap p, h2]
    congr 1
    ext k
    fin_cases k <;> simp [quarterTurn_apply, Knot.mirrorMap_apply]
  · have h1 := (hc k s t ht).1 hk
    exact ⟨fun _ => h1.symm, fun q hq hqk => absurd ⟨_, quarterTurn_mem_standardBall hq,
      hqk.symm.trans h1⟩ hk⟩

/-- **The quadruples of the Kauffman polynomial**: the two links of a crossing change and the two
smoothings of the crossing form a quadruple `(L₊, L₋, L₀, L∞)`. -/
theorem isKauffmanQuadruple (h : FramedCrossing.IsCrossingChange o b b') :
    ∃ φ i j, IsCrossing o b φ i j ∧ ∀ Lp Lm L0 Li : FramedLink I M, (Lp : Set M) = bandSet b →
      (Lm : Set M) = bandSet b' → (L0 : Set M) = smoothing φ false (bandSet b) →
      (Li : Set M) = smoothing φ true (bandSet b) → IsKauffmanQuadruple o Lp Lm L0 Li := by
  obtain ⟨φ, i, j, h, hb', hc⟩ := h
  have hq : quarterTurn '' crossingTangle = oppositeCrossingTangle := by
    rw [image_quarterTurn]
    ext p
    have h : ∀ x : ℝ, hill (-x) = hill x := fun x => by simp [hill]
    simp [crossingTangle, oppositeCrossingTangle, h, or_comm]
  have hout : bandSet b \ φ '' standardBall = bandSet b' \ φ '' standardBall := by
    ext x
    constructor
    · rintro ⟨⟨k, s, t, ht, rfl⟩, hx⟩
      exact ⟨⟨k, s, t, ht, (hc k s t ht).1 hx⟩, hx⟩
    · rintro ⟨⟨k, s, t, ht, rfl⟩, hx⟩
      by_cases hk : b k (s, t) ∈ φ '' standardBall
      · obtain ⟨p, hp, hpk⟩ := hk
        exact absurd ⟨_, mirrorMap_mem.2 hp, ((hc k s t ht).2 p hp hpk.symm).symm⟩ hx
      · exact ⟨⟨k, s, t, ht, ((hc k s t ht).1 hk).symm⟩, hx⟩
  have hset := (isCrossing_swap h hb' hc).2.2.1
  rw [image_comp_quarterTurn_standardBall, image_comp_quarterTurn, hq] at hset
  have habs : ∀ {e v : ℝ}, |e| = 1 → v ∈ Icc (-1 : ℝ) 1 → |e * v| ≤ 1 := fun he hv => by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hv
  refine ⟨φ, i, j, h, fun Lp Lm L0 Li hLp hLm hL0 hLi => ?_⟩
  obtain ⟨hb, hφ, hP, ⟨_, t₁, c₁, e₁, hc₁, he₁, h₁⟩, ⟨_, t₂, c₂, e₂, hc₂, he₂, h₂⟩⟩ := h
  refine ⟨φ, hφ, ⟨n, b, hb, hLp, ⟨i, t₁, c₁, e₁, hc₁, he₁, h₁⟩, j, t₂, c₂, e₂, hc₂, he₂, h₂⟩,
    ⟨n, b', hb', hLm, ⟨j, t₂, c₂, e₂, hc₂, he₂, fun x hx s hs => ?_⟩,
      i, t₁, c₁, e₁, hc₁, he₁, fun x hx s hs => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hc _ _ _ (habs he₂ hs)).2 _ (underStrip_mem_standardBall ⟨hx, hs⟩) (h₂ x hx s hs)]
    congr 1
    ext k
    fin_cases k <;> simp [Knot.mirrorMap_apply, underStrip, oppositeOverStrip]
  · rw [(hc _ _ _ (habs he₁ hs)).2 _ (overStrip_mem_standardBall ⟨hx, hs⟩) (h₁ x hx s hs)]
    rfl
  · rw [hLp, hP]
  · rw [hLm, hset]
  · rw [hL0, smoothing_inter]
    simp
  · rw [hLi, smoothing_inter]
    simp
  · rw [hLp, hLm, hout]
  · rw [hLp, hL0, smoothing_sdiff]
  · rw [hLp, hLi, smoothing_sdiff]

omit [IsManifold I ∞ M] in
/-- A lengthwise piece of the band `b i` is a strip of this band. -/
private theorem exists_isStripPiece {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamily I b)
    (hφ : InjOn φ standardBall) (hσ : Function.Injective σ)
    (hσB : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ p ∈ standardBall)
    (h : IsCrossStrip (fun _ : Fin 1 => b i) φ σ) :
    ∃ a a' ε : ℝ, IsStripPiece b φ σ i a a' ε := by
  obtain ⟨_, t, c, e, hc, he, h⟩ := h
  obtain ⟨k, a, a', ε, hk⟩ :=
    IsCrossStrip.exists_isStripPiece hb hφ hσ hσB ⟨i, t, c, e, hc, he, h⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := by norm_num
  have h1 : φ (σ (0, 0)) ∈ strip b k a a' := hk.2.2.2.1 ▸ mem_image_of_mem _ (mem_image_of_mem _ h0)
  obtain ⟨⟨s, v⟩, ⟨-, hv⟩, h2⟩ := h1
  obtain rfl : k = i := (hb.2.2.2.1 k i s v _ _ (abs_le.2 hv) (by simp)
    (h2.trans (h 0 h0.1 0 h0.2).symm)).1
  exact ⟨a, a', ε, hk⟩

/-- The smoothings of a crossing of two different bands are framed links with one component less. -/
theorem exists_framedLink_smoothing [T2Space M] [FiniteDimensional ℝ E] (h : IsCrossing o b φ i j)
    (hij : i ≠ j) (s : Bool) :
    ∃ L : FramedLink I M, (L : Set M) = smoothing φ s (bandSet b) ∧ L.numComponentsB + 1 = n := by
  obtain ⟨hb, hφ, hc, h₁, h₂⟩ := h
  have hex : ∃ L : FramedLink I M, (L : Set M) = smoothing φ s (bandSet b) := by
    obtain ⟨_, t₁, c₁, e₁, hc₁, he₁, h₁⟩ := h₁
    obtain ⟨_, t₂, c₂, e₂, hc₂, he₂, h₂⟩ := h₂
    obtain ⟨L0, Li, h3⟩ := KCF.IsCrossing.exists_isSkeinTripleAt
      (⟨hφ, hb, hc₁, hc₂, he₁, he₂, h₁, h₂, hc⟩ : KCF.IsCrossing o φ b i j t₁ c₁ e₁ t₂ c₂ e₂)
      fun h => absurd h hij
    cases s
    · refine ⟨L0, ?_⟩
      rw [smoothing, if_neg (by simp), ← h3.inter_zero, show bandSet b \ _ = _ from h3.diff_zero,
        sdiff_union_inter]
    · refine ⟨Li, ?_⟩
      rw [smoothing, if_pos rfl, ← h3.inter_infty, show bandSet b \ _ = _ from h3.diff_infty,
        sdiff_union_inter]
  obtain ⟨L, hL⟩ := hex
  obtain ⟨a₁, a₁', ε₁, ho⟩ := exists_isStripPiece hb hφ.2.2 overStrip_injective
    (fun p hp => overStrip_mem_standardBall hp) h₁
  obtain ⟨a₂, a₂', ε₂, hu⟩ := exists_isStripPiece hb hφ.2.2 underStrip_injective
    (fun p hp => underStrip_mem_standardBall hp) h₂
  refine ⟨L, hL, ?_⟩
  rw [FramedLink.numComponentsB]
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hin := smoothing_inter (φ := φ) s (bandSet b)
  have hout := (smoothing_sdiff (φ := φ) s (bandSet b)).symm
  rw [← hL] at hin hout
  cases s
  · rw [if_neg (by simp), zeroSmoothing_inter_standardBall, image_union] at hin
    exact card_connectedComponents_smoothing_of_ne hb hφ.1.continuous hc ho hu hij h1' h1
      (by rw [neg_neg]; exact hin) hout
  · rw [if_pos rfl, inftySmoothing_inter_standardBall, image_union] at hin
    exact card_connectedComponents_smoothing_of_ne hb hφ.1.continuous hc ho hu hij h1 h1 hin hout

end Published2.FramedCrossingTests
