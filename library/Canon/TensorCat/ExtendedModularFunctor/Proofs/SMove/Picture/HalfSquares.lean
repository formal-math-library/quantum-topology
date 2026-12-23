/-
The squares of the picture of the S-move as data of the slabs.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Coupons
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabData
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabLegs

/-!
# The squares as data of the slabs

The squares of the coupons of the balls have the properties of the square of `IsHalfData`, those
of the columns the properties of the square of `IsArcPiece`, and the ribbons end on their bases.

## Main results

* `BordismPresentation.ModularFunctor.firstPlaque_square`, `lastPlaque_square`,
  `slabLeg_attached`, `strictMono_holePlace`, `holePlace_mem`: for the two halves.
* `BordismPresentation.ModularFunctor.capPlaque_square`, `cupPlaque_square`,
  `capPlaque_attached`, `cupPlaque_attached`, `slabLeg_attached_middle`: for the two arcs.
-/

open Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

theorem strictMono_holePlace : StrictMono fun k : Fin 3 => holePlace k := fun i j h => by
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd h (by decide)
      | norm_num [holePlace, wordPlacement, wordPos]

theorem holePlace_mem (k : Fin 3) : holePlace k ∈ Ioo (0 : ℝ) 1 := by
  fin_cases k <;> norm_num [holePlace, wordPlacement, wordPos]

/-- **The coupon of the first ball has the properties of the square of a lower half.** -/
theorem firstPlaque_square {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (firstPlaque q).1 = 1 / 2 ∧ (firstPlaque q).2.2 = (firstPlaque (0, q.2)).2.2 ∧
      0 < (fderiv ℝ firstPlaque q (0, 1)).2.2 ∧ 0 < (fderiv ℝ firstPlaque q (1, 0)).2.1 ∧
      (firstPlaque q).2.1 ∈ Ioo (0 : ℝ) 1 ∧ ((firstPlaque q).2.2 ∈ Ioo (0 : ℝ) 1 ∧
        0 < outward true * (arcParam (lowCut true) (highCut true) (!true) -
          (firstPlaque q).2.2)) := by
  obtain ⟨h1, h2⟩ := (plaque_mem hq).1
  obtain ⟨-, h3, -, -, h4⟩ := firstPlaque_slopes hq
  refine ⟨?_, ?_, h4, h3, h1, ⟨h2.1, by linarith [h2.2]⟩, ?_⟩
  · rw [(firstPlaque_eq ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1]
  · rw [(firstPlaque_eq ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1,
      (firstPlaque_eq (q := (0, q.2)) ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1]
  · simp [outward, arcParam, lowCut]
    linarith [h2.2]

/-- **The coupon of the second ball has the properties of the square of an upper half.** -/
theorem lastPlaque_square {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (lastPlaque q).1 = 1 / 2 ∧ (lastPlaque q).2.2 = (lastPlaque (0, q.2)).2.2 ∧
      0 < (fderiv ℝ lastPlaque q (0, 1)).2.2 ∧ 0 < (fderiv ℝ lastPlaque q (1, 0)).2.1 ∧
      (lastPlaque q).2.1 ∈ Ioo (0 : ℝ) 1 ∧ ((lastPlaque q).2.2 ∈ Ioo (0 : ℝ) 1 ∧
        0 < outward false * (arcParam (lowCut false) (highCut false) (!false) -
          (lastPlaque q).2.2)) := by
  obtain ⟨h1, h2⟩ := (plaque_mem hq).2.1
  obtain ⟨-, h3, -, -, h4⟩ := lastPlaque_slopes hq
  refine ⟨?_, ?_, h4, h3, h1, ⟨by linarith [h2.1], h2.2⟩, ?_⟩
  · rw [(lastPlaque_eq ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1]
  · rw [(lastPlaque_eq ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1,
      (lastPlaque_eq (q := (0, q.2)) ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1]
  · simp [outward, arcParam, highCut]
    linarith [h2.1]

/-- **The legs end on the coupons of the balls at the places of the holes.** -/
theorem slabLeg_attached (k : ℕ) :
    slabLeg k (7 / 12) = firstPlaque (holePlace k, level true) ∧
      slabColeg k (1 / 3) = lastPlaque (holePlace k, level false) := by
  refine ⟨?_, ?_⟩
  · rw [slabLeg, slabCoord_hopfLeg_base k (by norm_num)]
    norm_num [level]
  · rw [slabColeg, slabCoord_hopfColeg_base k (by norm_num)]
    norm_num [level]

/-- **The square fields of the piece of the cap.** -/
theorem capPlaque_square :
    (∀ q ∈ unitSquare, (capPlaque q).1 = 1 / 2) ∧
    (∀ q ∈ unitSquare, 0 < (fderiv ℝ capPlaque q (1, 0)).2.1 ∧
      0 ≤ outward false * (fderiv ℝ capPlaque q (0, 1)).2.1 ∧
      outward false * (fderiv ℝ capPlaque q (1, 0)).2.2 ≤ 0) ∧
    (∃ V, IsOpen V ∧ unitSquare ⊆ V ∧ ContDiffOn ℝ ∞ capPlaque V) ∧
    InjOn capPlaque unitSquare ∧
    (∀ q ∈ unitSquare, Function.Injective (fderiv ℝ capPlaque q)) ∧
    (∀ q ∈ unitSquare, 0 < (fderiv ℝ capPlaque q (0, 1)).2.2) ∧
    ∀ q ∈ unitSquare, (capPlaque q).2.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧
      (capPlaque q).2.2 ∈ Ioo (lowCut false) (highCut false) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_,
    ⟨Ioo (-(1 / 2) : ℝ) (3 / 2) ×ˢ Ioo (-1 : ℝ) 2, isOpen_Ioo.prod isOpen_Ioo, fun q hq => ?_,
      fun q hq => (capPlaque_eq (Ioo_subset_Icc_self hq.1)
        (Ioo_subset_Icc_self hq.2)).2.2.contDiffWithinAt⟩,
    injOn_capPlaque, fun q hq => (plaque_immersion hq).2.2.1,
    fun q hq => (capPlaque_slopes hq).2.2.2.2.2, fun q hq => ?_⟩
  · rw [(capPlaque_eq (column_range_of_mem hq).1 (column_range_of_mem hq).2).1]
  · obtain ⟨-, h1, h2, -, h3, -⟩ := capPlaque_slopes hq
    simp only [outward, Bool.false_eq_true, if_false]
    exact ⟨h1, by linarith, by linarith⟩
  · exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  · simpa [lowCut, highCut] using (plaque_mem hq).2.2.1

/-- **The square fields of the piece of the cup.** -/
theorem cupPlaque_square :
    (∀ q ∈ unitSquare, (cupPlaque q).1 = 1 / 2) ∧
    (∀ q ∈ unitSquare, 0 < (fderiv ℝ cupPlaque q (1, 0)).2.1 ∧
      0 ≤ outward true * (fderiv ℝ cupPlaque q (0, 1)).2.1 ∧
      outward true * (fderiv ℝ cupPlaque q (1, 0)).2.2 ≤ 0) ∧
    (∃ V, IsOpen V ∧ unitSquare ⊆ V ∧ ContDiffOn ℝ ∞ cupPlaque V) ∧
    InjOn cupPlaque unitSquare ∧
    (∀ q ∈ unitSquare, Function.Injective (fderiv ℝ cupPlaque q)) ∧
    (∀ q ∈ unitSquare, 0 < (fderiv ℝ cupPlaque q (0, 1)).2.2) ∧
    ∀ q ∈ unitSquare, (cupPlaque q).2.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧
      (cupPlaque q).2.2 ∈ Ioo (lowCut true) (highCut true) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_,
    ⟨Ioo (-(1 / 2) : ℝ) (3 / 2) ×ˢ Ioo (-1 : ℝ) 2, isOpen_Ioo.prod isOpen_Ioo, fun q hq => ?_,
      fun q hq => (cupPlaque_eq (Ioo_subset_Icc_self hq.1)
        (Ioo_subset_Icc_self hq.2)).2.2.contDiffWithinAt⟩,
    injOn_cupPlaque, fun q hq => (plaque_immersion hq).2.2.2,
    fun q hq => (cupPlaque_slopes hq).2.2.2.2.2, fun q hq => ?_⟩
  · rw [(cupPlaque_eq (column_range_of_mem hq).1 (column_range_of_mem hq).2).1]
  · obtain ⟨-, h1, h2, -, h3, -⟩ := cupPlaque_slopes hq
    simp only [outward, if_true]
    exact ⟨h1, by linarith, by linarith⟩
  · exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  · simpa [lowCut, highCut] using (plaque_mem hq).2.2.2

/-- A ribbon which near its end runs along the middle column of a bent square is attached to the
base where it ends. -/
theorem attached_of_middle {Q : ℝ × ℝ → ℝ × ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {ν : ℝ × ℝ × ℝ}
    {top e : Bool} {k l t : ℝ} (hγ : ∀ᶠ s in 𝓝 t, γ s = Q (1 / 2, k * s + l))
    (hl : k * t + l = level e) (hQ : DifferentiableAt ℝ Q (1 / 2, level e))
    (hk : 0 < -outward (!top) * k * outward e)
    (hx : (fderiv ℝ Q (1 / 2, level e) (1, 0)).1 = 0)
    (hy : (fderiv ℝ Q (1 / 2, level e) (0, 1)).1 = 0)
    (hdet : 0 < (fderiv ℝ Q (1 / 2, level e) (1, 0)).2.1 *
        (fderiv ℝ Q (1 / 2, level e) (0, 1)).2.2 -
      (fderiv ℝ Q (1 / 2, level e) (1, 0)).2.2 * (fderiv ℝ Q (1 / 2, level e) (0, 1)).2.1)
    (hν : 0 < ν.1) : ∃ x ∈ Ioo (0 : ℝ) 1, Q (x, level e) = γ t ∧
      (∃ α : ℝ, ∃ β > 0, -outward (!top) • deriv γ t =
        α • fderiv ℝ Q (x, level e) (1, 0) + (β * outward e) • fderiv ℝ Q (x, level e) (0, 1)) ∧
      0 < det3 (fderiv ℝ Q (x, level e) (1, 0)) (fderiv ℝ Q (x, level e) (0, 1)) ν := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by rw [hγ.self_of_nhds, hl],
    ⟨0, -outward (!top) * k * outward e, hk, ?_⟩, ?_⟩
  · have hd : HasDerivAt γ (k • fderiv ℝ Q (1 / 2, level e) (0, 1)) t := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hγ
      have hline : HasDerivAt (fun s : ℝ => k * s + l) k t := by
        simpa using ((hasDerivAt_id t).const_mul k).add_const l
      exact HasDerivAt.scomp t (g₁ := fun b => Q (1 / 2, b))
        (by rw [hl]; exact (hasDerivAt_lines (q := (1 / 2, level e)) hQ).2) hline
    rw [hd.deriv, zero_smul, zero_add, smul_smul, mul_assoc (-outward (!top) * k),
      outward_mul_self, mul_one]
  · have := mul_pos hν hdet
    simp only [det3, hx, hy]
    linarith

theorem middle_base_mem (e : Bool) : ((1 / 2 : ℝ), level e) ∈ unitSquare :=
  middle_mem_unitSquare (level_mem_Icc e)

/-- **The ribbons end on the bases of the coupon of the cup.** -/
theorem cupPlaque_attached (i : Fin 2) {ν : ℝ × ℝ × ℝ} (hν : 0 < ν.1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, cupPlaque (x, level (arcBase 0 i)) =
        slabColeg (![1, 2] i) (![-(13 / 12), -(5 / 6)] i) ∧
      (∃ α : ℝ, ∃ β > 0,
        -outward (!true) • deriv (slabColeg (![1, 2] i)) (![-(13 / 12), -(5 / 6)] i) =
          α • fderiv ℝ cupPlaque (x, level (arcBase 0 i)) (1, 0) +
            (β * outward (arcBase 0 i)) •
              fderiv ℝ cupPlaque (x, level (arcBase 0 i)) (0, 1)) ∧
      0 < det3 (fderiv ℝ cupPlaque (x, level (arcBase 0 i)) (1, 0))
        (fderiv ℝ cupPlaque (x, level (arcBase 0 i)) (0, 1)) ν := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cupPlaque_slopes (middle_base_mem (arcBase 0 i))
  have hdet := sub_pos.2 ((mul_neg_of_neg_of_pos h3 h5).trans (mul_pos h2 h6))
  have hQ := (contDiffAt_cupPlaque (middle_base_mem (arcBase 0 i))).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  fin_cases i
  · refine attached_of_middle (k := -12) (l := -13) ?_ (by norm_num [level, arcBase]) hQ
      (by norm_num [outward, arcBase]) h1 h4 hdet hν
    filter_upwards [Iio_mem_nhds (show (-(13 / 12) : ℝ) < -(3 / 16) by norm_num)] with s hs
    rw [show (![1, 2] : Fin 2 → ℕ) ((fun j => j) ⟨0, by norm_num⟩) = 1 from rfl,
      slabColeg, slabCoord_hopfColeg_one hs]
    ring_nf
  · refine attached_of_middle (k := 12) (l := 11) ?_ (by norm_num [level, arcBase]) hQ
      (by norm_num [outward, arcBase]) h1 h4 hdet hν
    filter_upwards [Iio_mem_nhds (show (-(5 / 6) : ℝ) < -(3 / 16) by norm_num)] with s hs
    rw [show (![1, 2] : Fin 2 → ℕ) ((fun j => j) ⟨1, by norm_num⟩) = 2 from rfl,
      slabColeg, slabCoord_hopfColeg_two hs]

/-- **The ribbons end on the bases of the coupon of the cap.** -/
theorem capPlaque_attached (i : Fin 2) {ν : ℝ × ℝ × ℝ} (hν : 0 < ν.1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, capPlaque (x, level (arcBase 1 i)) =
        slabLeg (![1, 2] i) (![25 / 12, 11 / 6] i) ∧
      (∃ α : ℝ, ∃ β > 0,
        -outward (!false) • deriv (slabLeg (![1, 2] i)) (![25 / 12, 11 / 6] i) =
          α • fderiv ℝ capPlaque (x, level (arcBase 1 i)) (1, 0) +
            (β * outward (arcBase 1 i)) •
              fderiv ℝ capPlaque (x, level (arcBase 1 i)) (0, 1)) ∧
      0 < det3 (fderiv ℝ capPlaque (x, level (arcBase 1 i)) (1, 0))
        (fderiv ℝ capPlaque (x, level (arcBase 1 i)) (0, 1)) ν := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := capPlaque_slopes (middle_base_mem (arcBase 1 i))
  have hdet := sub_pos.2 ((mul_neg_of_pos_of_neg h3 h5).trans (mul_pos h2 h6))
  have hQ := (contDiffAt_capPlaque (middle_base_mem (arcBase 1 i))).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  fin_cases i
  · refine attached_of_middle (k := -12) (l := 26) ?_ (by norm_num [level, arcBase]) hQ
      (by norm_num [outward, arcBase]) h1 h4 hdet hν
    filter_upwards [Ioi_mem_nhds (show (19 / 16 : ℝ) < 25 / 12 by norm_num)] with s hs
    rw [show (![1, 2] : Fin 2 → ℕ) ((fun j => j) ⟨0, by norm_num⟩) = 1 from rfl,
      slabLeg, slabCoord_hopfLeg_one hs]
    ring_nf
  · refine attached_of_middle (k := 12) (l := -22) ?_ (by norm_num [level, arcBase]) hQ
      (by norm_num [outward, arcBase]) h1 h4 hdet hν
    filter_upwards [Ioi_mem_nhds (show (19 / 16 : ℝ) < 11 / 6 by norm_num)] with s hs
    rw [show (![1, 2] : Fin 2 → ℕ) ((fun j => j) ⟨1, by norm_num⟩) = 2 from rfl,
      slabLeg, slabCoord_hopfLeg_two hs]
    ring_nf

/-- **The ends of the ribbons of the two pieces on the middle columns.** -/
theorem slabLeg_attached_middle :
    (slabColeg 1 (-(13 / 12)) = cupPlaque (1 / 2, level (!true)) ∧
      slabColeg 2 (-(5 / 6)) = cupPlaque (1 / 2, level true)) ∧
    slabLeg 1 (25 / 12) = capPlaque (1 / 2, level (!false)) ∧
      slabLeg 2 (11 / 6) = capPlaque (1 / 2, level false) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [slabColeg, slabCoord_hopfColeg_one (by norm_num)]
    norm_num [level]
  · rw [slabColeg, slabCoord_hopfColeg_two (by norm_num)]
    norm_num [level]
  · rw [slabLeg, slabCoord_hopfLeg_one (by norm_num)]
    norm_num [level]
  · rw [slabLeg, slabCoord_hopfLeg_two (by norm_num)]
    norm_num [level]

end BordismPresentation.ModularFunctor

end
