import Canon.TangleGeneral.Generation.Proofs.Arc.Basic

/-!
# The points of arcs with one extremum

The parameter of the points of an arc is proper over compact parts of the boxes, as the height
reaches the edge only at infinity.

## Main definitions

* `TangleGeneral.Generation.Arc.carrier`: the points.

## Main results

* `TangleGeneral.Generation.Arc.isCompact_preimage`: the parameter is proper.
-/

open HigherBord HigherTangle Set Function
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation.Arc

variable {k l : ℕ} {K : Fin (k + 1) → ℕ} {c : ∀ i, Fin (K i)} {up : Bool} (A : Arc K c up l)

/-- The points of an arc. -/
def carrier : Set (Total 0 (k + 1) l) :=
  {x | ∃ v, A.coord x.2.2 v = x.2.1}

/-- The parameters over a compact part of the boxes form a compact set. -/
theorem isCompact_preimage {Q : Set ((Fin (k + 1) → ℝ) × ExtSimplex l)} (hQ : IsCompact Q)
    (hbox : Q ⊆ boxFamily A.I) :
    IsCompact {p : ExtSimplex l × ℝ | (A.coord p.1 p.2, p.1) ∈ Q} := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  have hs : ∀ {f : ExtSimplex l → ℝ}, ExtSimplex.IsSmooth f → Continuous f := fun hf =>
    (isSmoothCurves_of_isSmooth hf).continuous.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ExtSimplex l => (0 : ℝ)))
  have hc : Continuous A.centre := by
    have hg : Continuous fun p : (ℝ × ℝ) × ℝ => gapPoint p.1.1 p.1.2 p.2 := by
      unfold gapPoint
      exact ((continuous_fst.fst.add continuous_fst.snd).div_const 2).add
        (((continuous_fst.snd.sub continuous_fst.fst).div_const 2).mul
          (continuous_squash.comp continuous_snd))
    exact hg.comp (((hs ((A.I _).smooth_b _)).prodMk (hs ((A.I _).smooth_a _))).prodMk
      (hs A.smooth_height))
  have he : Continuous A.edge := by
    unfold edge
    split
    exacts [hs ((A.I _).smooth_b _), hs ((A.I _).smooth_a _)]
  set ratio : (Fin (k + 1) → ℝ) × ExtSimplex l → ℝ := fun q =>
    (q.1 (Fin.last k) - A.centre q.2) / (A.edge q.2 - A.centre q.2)
  have hratio : ContinuousOn ratio Q :=
    ((((continuous_apply (Fin.last k)).comp continuous_fst).sub (hc.comp continuous_snd)).div
      ((he.comp continuous_snd).sub (hc.comp continuous_snd)) fun q =>
        sub_ne_zero.2 (A.edge_ne_centre q.2)).continuousOn
  obtain ⟨q₀, hq₀, hmax⟩ := hQ.exists_isMaxOn hne hratio
  have hlt : ratio q₀ < 1 := by
    obtain ⟨h₁, h₂⟩ := hbox hq₀ (Fin.last k)
    have hm := A.gap_subset_span (Fin.last k) q₀.2 (Ioo_subset_Icc_self (A.centre_mem q₀.2))
    simp only [ratio]
    unfold edge
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [div_lt_one_of_neg (sub_neg.2 hm.1)]
      linarith
    · rw [div_lt_one (sub_pos.2 hm.2)]
      linarith
  refine ((hQ.image continuous_snd).prod
    (isCompact_Icc (a := -√(ratio q₀ / (1 - ratio q₀))) (b := √(ratio q₀ / (1 - ratio q₀))))
    ).of_isClosed_subset (hQ.isClosed.preimage (A.smooth_coord.continuous.prodMk continuous_fst))
    fun p hp => ⟨⟨(A.coord p.1 p.2, p.1), hp, rfl⟩, abs_le.1 ?_⟩
  have hle : profile p.2 ≤ ratio q₀ := by
    refine le_of_eq_of_le ?_ (hmax hp)
    simp only [ratio, A.coord_last, add_sub_cancel_left]
    rw [mul_div_cancel_left₀ _ (sub_ne_zero.2 (A.edge_ne_centre _))]
  refine Real.abs_le_sqrt ((le_div_iff₀ (by linarith)).2 ?_)
  rw [profile, div_le_iff₀ (by positivity)] at hle
  linarith

end TangleGeneral.Generation.Arc
