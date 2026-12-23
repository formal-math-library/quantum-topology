import Canon.Lemmas.Homfly.FramedSkein.Reversal
import Canon.Lemmas.Skein.CrossingChange
import Canon.Lemmas.Skein.HopfCrossingChange
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.RibbonSurgery.FlipStates
import Canon.Published2.SkeinCrossing
import Canon.Skein.FramedSkeinModule

/-!
# Tests of positive crossings of framed oriented links

* If the two strands of a positive crossing exchange their heights, the two links form a pair
  `L₊`, `L₋` of the framed skein module. The links `L₊` of these pairs have a positive crossing in
  this sense, after some bands have been turned over, if the two strands belong to different bands.
* The crossing stays positive if all bands are run backwards.
* If only the lower band is run backwards, or turned over, the crossing is not in this position in
  the same ball.
* An example is a Hopf link, a meridian that passes over an equator of a torus.
-/

namespace Published2.SkeinCrossing.Sanity

open Set Skein FramedCrossing
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ} {b b' : Fin n → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i j : Fin n}

/-- **The pairs `L₊`, `L₋`**: if the two strands of a positive crossing exchange their heights, the
two links differ by the change of a positive into a negative crossing. -/
theorem isCrossingChange (h : IsPositiveCrossing o b φ i j) (hb' : IsBandFamily I b')
    (hc : ∀ k s t, |t| ≤ 1 → (b k (s, t) ∉ φ '' standardBall → b' k (s, t) = b k (s, t)) ∧
      ∀ p ∈ standardBall, b k (s, t) = φ p → b' k (s, t) = φ (Knot.mirrorMap p)) :
    Skein.IsCrossingChange o b b' := by
  obtain ⟨⟨hb, hφ, hset, -, -⟩, ⟨t₁, c₁, hc₁, h₁⟩, t₂, c₂, hc₂, h₂⟩ := h
  refine ⟨φ, hφ, hb, hb', ⟨i, t₁, c₁, 1, hc₁, abs_one, fun t ht s hs => ?_⟩,
    ⟨j, t₂, c₂, -1, hc₂, by simp, fun t ht s hs => ?_⟩, hset, fun k s t ht => (hc k s t ht).1⟩
  · rw [one_mul]
    exact ⟨h₁ t ht s hs, (hc i _ s (abs_le.2 hs)).2 _ (overStrip_mem_standardBall ⟨ht, hs⟩)
      (h₁ t ht s hs)⟩
  · rw [neg_one_mul]
    refine ⟨h₂ t ht s hs, ((hc j _ (-s) (by rw [abs_neg]; exact abs_le.2 hs)).2 _
      (underStrip_mem_standardBall ⟨ht, hs⟩) (h₂ t ht s hs)).trans (congrArg φ ?_)⟩
    ext m
    fin_cases m <;> simp [Knot.mirrorMap_apply, underStrip, oppositeOverStrip]

/-- **Only the sides**: in every pair `L₊`, `L₋` the link `L₊` has a crossing, and if its strands
belong to different bands, it is a positive one as soon as some bands are turned over. -/
theorem exists_isPositiveCrossing (h : Skein.IsCrossingChange o b b') :
    ∃ φ i j, IsCrossing o b φ i j ∧ (i ≠ j → ∃ ε : Fin n → ℝ, (∀ k, ε k = 1 ∨ ε k = -1) ∧
      IsPositiveCrossing o (fun k p => b k (p.1, ε k * p.2)) φ i j) := by
  obtain ⟨φ, hφ, hb, -, ⟨i, t₁, c₁, e₁, hc₁, he₁, h₁⟩, ⟨j, t₂, c₂, e₂, hc₂, he₂, h₂⟩, hset, -⟩ := h
  have hs : ∀ {e : ℝ}, |e| = 1 → e = 1 ∨ e = -1 := fun he => eq_or_eq_neg_of_abs_eq he
  refine ⟨φ, i, j, ⟨hb, hφ, hset, ⟨0, t₁, c₁, e₁, hc₁.ne', he₁, fun t ht s hs => (h₁ t ht s hs).1⟩,
    ⟨0, t₂, c₂, e₂, hc₂.ne', he₂, fun t ht s hs => (h₂ t ht s hs).1⟩⟩, fun hij => ?_⟩
  have hε : ∀ k, (if k = i then e₁ else -e₂) = 1 ∨ (if k = i then e₁ else -e₂) = -1 := fun k => by
    split_ifs
    · exact hs he₁
    · exact hs ((abs_neg e₂).trans he₂)
  have hi : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * t, (if i = i then e₁ else -e₂) * s) = φ (overStrip (t, s)) :=
    fun t ht s hs => by rw [if_pos rfl, (h₁ t ht s hs).1]
  have hj : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b j (t₂ + c₂ * t, (if j = i then e₁ else -e₂) * -s) = φ (underStrip (t, s)) :=
    fun t ht s hs => by rw [if_neg hij.symm, neg_mul_neg, (h₂ t ht s hs).1]
  refine ⟨_, hε, ⟨hb.comp_sign hε, hφ, by rwa [bandSet_comp_sign b hε],
    ⟨0, t₁, c₁, 1, hc₁.ne', abs_one, fun t ht s hs => ?_⟩,
    ⟨0, t₂, c₂, -1, hc₂.ne', by simp, fun t ht s hs => ?_⟩⟩, ⟨t₁, c₁, hc₁, hi⟩, t₂, c₂, hc₂, hj⟩
  · exact (congrArg (fun x => b i (t₁ + c₁ * t, _ * x)) (one_mul s)).trans (hi t ht s hs)
  · exact (congrArg (fun x => b j (t₂ + c₂ * t, _ * x)) (neg_one_mul s)).trans (hj t ht s hs)

/-- **Reversal**: if all bands are run backwards, with the same side up, the crossing is still
positive. In the picture this is a half turn. -/
theorem isPositiveCrossing_reverse (h : IsPositiveCrossing o b φ i j) :
    IsPositiveCrossing o (fun k p => b k (-p.1, -p.2)) (φ ∘ quarterTurn ∘ quarterTurn) i j := by
  obtain ⟨⟨hb, hφ, hset, -, -⟩, ⟨t₁, c₁, hc₁, h₁⟩, t₂, c₂, hc₂, h₂⟩ := h
  have hn : ∀ {a x : ℝ}, x ∈ Icc (-a) a → -x ∈ Icc (-a) a := fun h =>
    ⟨neg_le_neg h.2, neg_le.1 h.1⟩
  have hi : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b i (-(-t₁ + c₁ * t), -s) =
      (φ ∘ quarterTurn ∘ quarterTurn) (overStrip (t, s)) := fun t ht s hs => by
    rw [show -(-t₁ + c₁ * t) = t₁ + c₁ * -t by ring, h₁ _ (hn ht) _ (hn hs)]
    refine congrArg φ ?_
    ext m
    fin_cases m <;> simp [quarterTurn_apply, overStrip, hill, neg_div]
  have hj : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b j (-(-t₂ + c₂ * t), - -s) =
      (φ ∘ quarterTurn ∘ quarterTurn) (underStrip (t, s)) := fun t ht s hs => by
    rw [show -(-t₂ + c₂ * t) = t₂ + c₂ * -t by ring, h₂ _ (hn ht) _ (hn hs)]
    refine congrArg φ ?_
    ext m
    fin_cases m <;> simp [quarterTurn_apply, underStrip, hill, neg_div]
  have hq : quarterTurn '' (quarterTurn '' crossingTangle) = crossingTangle := by
    rw [image_quarterTurn, image_quarterTurn]
    ext p
    have h : ∀ x : ℝ, hill (-x) = hill x := fun x => by simp [hill]
    simp [crossingTangle, h]
  refine ⟨⟨?_, hφ.comp_quarterTurn.comp_quarterTurn, ?_,
    ⟨0, -t₁, c₁, 1, hc₁.ne', abs_one, fun t ht s hs => ?_⟩,
    ⟨0, -t₂, c₂, -1, hc₂.ne', by simp, fun t ht s hs => ?_⟩⟩,
    ⟨-t₁, c₁, hc₁, hi⟩, -t₂, c₂, hc₂, hj⟩
  · simpa only [neg_one_mul] using hb.comp_reverse.comp_sign (ε := fun _ => -1) fun _ => Or.inr rfl
  · rw [← Function.comp_assoc, image_comp_quarterTurn_standardBall,
      image_comp_quarterTurn_standardBall, image_comp_quarterTurn, image_comp_quarterTurn, hq,
      ← hset]
    congr 1
    ext x
    exact ⟨fun ⟨k, s, t, ht, h⟩ => ⟨k, -s, -t, by rwa [abs_neg], h⟩,
      fun ⟨k, s, t, ht, h⟩ => ⟨k, -s, -t, by rwa [abs_neg], by simpa using h⟩⟩
  · rw [one_mul]
    exact hi t ht s hs
  · rw [neg_one_mul]
    exact hj t ht s hs

/-- The ball determines the side of the lower band: turned over, it is not in this position. -/
theorem not_isPositiveCrossing_turn (h : IsPositiveCrossing o b φ i j)
    (h' : b' j = fun p => b j (p.1, -p.2)) : ¬ IsPositiveCrossing o b' φ i j := by
  obtain ⟨⟨hb, -⟩, -, t₂, c₂, -, h₂⟩ := h
  rintro ⟨-, -, t, c, -, h₃⟩
  have h0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h4 := h₃ 0 h0 1 h1
  rw [h'] at h4
  have h5 := (hb.2.2.2.1 _ _ _ _ _ _ (by simp) (by simp) (h4.trans (h₂ 0 h0 1 h1).symm)).2.1
  norm_num at h5

/-- The ball determines the direction of the lower strand: run backwards, it is not in this
position. -/
theorem not_isPositiveCrossing_reverse (h : IsPositiveCrossing o b φ i j)
    (h' : b' j = fun p => b j (-p.1, p.2)) : ¬ IsPositiveCrossing o b' φ i j := by
  obtain ⟨⟨hb, -⟩, -, t₂, c₂, hc₂, h₂⟩ := h
  rintro ⟨-, -, t, c, hc, h₃⟩
  have h1 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h4 : ∀ x ∈ Icc (-3 : ℝ) 3, ∃ m : ℤ, t₂ + t + (c₂ + c) * x = m := fun x hx => by
    have h5 := h₃ x hx 0 h1
    rw [h'] at h5
    obtain ⟨m, hm⟩ := (hb.2.2.2.1 _ _ _ _ _ _ (by simp) (by simp)
      (h5.trans (h₂ x hx 0 h1).symm)).2.2
    exact ⟨m, by linarith⟩
  have hd : 0 < c₂ + c := add_pos hc₂ hc
  obtain ⟨m, hm⟩ := h4 0 (by norm_num)
  have hx : 0 < min 3 (1 / (2 * (c₂ + c))) := lt_min (by norm_num) (by positivity)
  obtain ⟨k, hk⟩ := h4 _ ⟨by linarith, min_le_left _ _⟩
  have h6 : (c₂ + c) * min 3 (1 / (2 * (c₂ + c))) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le).trans (by field_simp; rfl)
  have h7 := mul_pos hd hx
  have h8 : ((k - m : ℤ) : ℝ) = (c₂ + c) * min 3 (1 / (2 * (c₂ + c))) := by
    push_cast
    linarith
  rw [← h8] at h6 h7
  have h9 : (0 : ℤ) < k - m := by exact_mod_cast h7
  have h10 : (1 : ℝ) ≤ ((k - m : ℤ) : ℝ) := by exact_mod_cast h9
  linarith

/-- **An example**: in the Hopf link of a meridian and an equator of a torus, with the band of the
equator turned over, the meridian passes over the equator in a positive crossing. -/
theorem isPositiveCrossing_hopf : IsPositiveCrossing (Manifold.Orientation.euclidean 3)
    (fun k p => HopfTriple.plusBands k (p.1, ![1, -1] k * p.2)) TorusChart.torusChart 0 1 := by
  have hI : ∀ t ∈ Icc (-3 : ℝ) 3, |t| ≤ 5 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hε : ∀ k : Fin 2, (![1, -1] k : ℝ) = 1 ∨ (![1, -1] k : ℝ) = -1 := by
    simp [Fin.forall_fin_two]
  have h₀ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      HopfTriple.plusBands 0 (0 + 1 / 10 * t, ![1, -1] 0 * s) =
        TorusChart.torusChart (overStrip (t, s)) := fun t ht s _ => by
    rw [zero_add, show 1 / 10 * t = t / 10 by ring]
    exact Eq.trans (by simp) (HopfTriple.plusBands_zero_apply (hI t ht) s)
  have h₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      HopfTriple.plusBands 1 (0 + 1 / 10 * t, ![1, -1] 1 * -s) =
        TorusChart.torusChart (underStrip (t, s)) := fun t ht s _ => by
    rw [zero_add, show 1 / 10 * t = t / 10 by ring]
    exact Eq.trans (by simp) (HopfTriple.plusBands_one_apply (hI t ht) s)
  refine ⟨⟨HopfTriple.isBandFamily_plusBands.comp_sign hε,
    ⟨HopfTriple.contMDiff_torusChart, HopfTriple.preserves_torusChart, HopfTriple.injOn_torusChart⟩,
    ?_, ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, fun t ht s hs => ?_⟩,
    ⟨0, 0, 1 / 10, -1, by norm_num, by simp, fun t ht s hs => ?_⟩⟩,
    ⟨0, 1 / 10, by norm_num, h₀⟩, 0, 1 / 10, by norm_num, h₁⟩
  · exact (congrArg (· ∩ _) (bandSet_comp_sign HopfTriple.plusBands hε)).trans
      HopfTriple.bandSet_plusBands_inter
  · rw [one_mul]
    exact h₀ t ht s hs
  · rw [neg_one_mul]
    exact h₁ t ht s hs

/-- With the other side of the equator up, the crossing of the same link is not in this position. -/
theorem not_isPositiveCrossing_hopf : ¬ IsPositiveCrossing (Manifold.Orientation.euclidean 3)
    HopfTriple.plusBands TorusChart.torusChart 0 1 :=
  not_isPositiveCrossing_turn isPositiveCrossing_hopf (funext fun p => by simp)

end Published2.SkeinCrossing.Sanity
