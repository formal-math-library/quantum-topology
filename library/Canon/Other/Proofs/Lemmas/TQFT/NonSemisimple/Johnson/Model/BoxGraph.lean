import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Crossing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Disc

/-!
# The model graph in a box across the top sheet

A box across the top sheet meets the model graph only in the legs through the points, along lines
over the middle axis. When the box is centred so that the tracks sit at whole steps from its middle,
these lines are over `-1/2`, `0` and `1/2`. The box is below all charts round legs.

## Main results

* `Canon.JohnsonModel.boxMap_mem_graph_iff`, `Canon.JohnsonModel.eq_of_boxMap_mem_graph`
* `Canon.JohnsonModel.disjoint_range_boxMap_discChart`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open StandardSurface (Space holeAbscissa)

universe u v

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (C : Colouring l κ) (B : Boxes C Coupon) {mid w : ℝ}

lemma boxSpan_zero : boxSpan 0 = 0 := by simp [boxSpan]

lemma boxHeight_mem (t : ℝ) : 3 / 10 + boxRise t ∈ Ioo (1 / 10 : ℝ) (1 / 2) :=
  ⟨by linarith [(boxRise_mem t).1], by linarith [(boxRise_mem t).2]⟩

lemma lift_boxHeight_mem (t : ℝ) :
    0 < Layout.lift (3 / 10 + boxRise t) ∧ Layout.lift (3 / 10 + boxRise t) < Layout.depth := by
  obtain ⟨h1, h2⟩ := boxHeight_mem t
  have a := (lift_lt_lift_iff (s := 1 / 10) (by norm_num) ⟨h1.le, h2.le⟩).2 h1
  have b := (lift_lt_lift_iff (t := 1 / 2) ⟨h1.le, h2.le⟩ (by norm_num)).2 h2
  rw [Layout.lift_of_le le_rfl] at a
  rw [Layout.lift_of_ge le_rfl] at b
  exact ⟨a, b⟩

/-- A box meets the graph only in the legs through points, over the middle axis. -/
theorem boxMap_mem_graph_iff (hw : 0 < w) (y : Space) :
    boxMap mid w y ∈ (graph C B).1.image ↔
      ∃ j : Fin l.points, y 2 = 0 ∧ l.pointTrack j = mid + 3 / 2 * w * boxSpan (y 1) := by
  obtain ⟨-, hb1, hb2⟩ := boxMap_mem (mid := mid) hw y
  obtain ⟨hz0, hz1⟩ := lift_boxHeight_mem (y 0)
  have hp0 : boxMap mid w y 0 = mid + 3 / 2 * w * boxSpan (y 1) := by simp [boxMap]
  have hp1 : boxMap mid w y 1 = 3 / 10 + boxRise (y 0) + boxRise (y 2) := by simp [boxMap]
  have hp2 : boxMap mid w y 2 = Layout.lift (3 / 10 + boxRise (y 0)) := by simp [boxMap]
  constructor
  · intro h
    simp only [EmbeddedRibbonGraph.image, mem_union, mem_iUnion, mem_image] at h
    rcases h with ⟨e | e, t, ht, he⟩ | ⟨c, q, hq, he⟩
    · change ring l e t = boxMap mid w y at he
      have h1 := (abs_le.1 (ring_one_mem l e t)).1
      rw [he] at h1
      linarith [Layout.three_le_holeAbscissa (e : Fin l.genus).1]
    · change arcCore C (arcOf C B e) t = boxMap mid w y at he
      rcases arc_cases (arcOf C B e) with ⟨i, m, hi⟩ | ⟨j, hj⟩
      · obtain ⟨X, h', hX, -⟩ := arcPath_spot hi (arcCore_mem C _ ht)
        have h2 := congrArg (fun q => q 2) (hX.symm.trans he)
        rw [place_two] at h2
        cases m <;> simp only [cond_false, cond_true, hp2] at h2 <;> linarith
      · obtain ⟨X, h', z, hX, htop, hc⟩ := arcPath_point j (arcCore_mem C (arcOf C B e) ht)
        have he' : (!₂[X, h', z] : Space) = boxMap mid w y :=
          ((show arcPath l (arcOf C B e) _ = _ from hj ▸ hX).symm.trans he)
        have h0 : X = boxMap mid w y 0 := by simpa using congrArg (fun q => q 0) he'
        have h1 : h' = boxMap mid w y 1 := by simpa using congrArg (fun q => q 1) he'
        have h2 : z = boxMap mid w y 2 := by simpa using congrArg (fun q => q 2) he'
        rcases hc with ⟨-, hXl, hzl⟩ | ⟨-, -, hzd⟩ | ⟨-, hzd, -⟩
        · refine ⟨j, ?_, ?_⟩
          · have hl : Layout.lift (boxMap mid w y 1) = Layout.lift (3 / 10 + boxRise (y 0)) := by
              rw [← h1, ← hzl, h2, hp2]
            have hm := boxHeight_mem (y 0)
            have he1 : boxMap mid w y 1 = 3 / 10 + boxRise (y 0) := by
              have hd : boxMap mid w y 1 ∈ Icc (1 / 10 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
              rcases lt_trichotomy (boxMap mid w y 1) (3 / 10 + boxRise (y 0)) with e' | e' | e'
              · exact absurd hl ((lift_lt_lift_iff hd ⟨hm.1.le, hm.2.le⟩).2 e').ne
              · exact e'
              · exact absurd hl ((lift_lt_lift_iff ⟨hm.1.le, hm.2.le⟩ hd).2 e').ne'
            refine strictMono_boxRise.injective ?_
            rw [hp1] at he1
            have : boxRise 0 = 0 := by simp [boxRise]
            linarith
          · rw [← hp0, ← h0, hXl, h1, l.pointLeg_of_ge (by linarith)]
        · linarith
        · linarith
    · change couponSquare l c q = boxMap mid w y at he
      rcases couponSquare_mem (l := l) c hq with ⟨-, -, z⟩ | ⟨-, -, z⟩ | ⟨-, -, z⟩ | ⟨-, -, z⟩ <;>
        rw [he, hp2] at z <;> linarith
  · rintro ⟨j, hy, hj⟩
    obtain ⟨t, ht, he, -⟩ := exists_riseTime (l := l) j (boxHeight_mem (y 0))
    refine .inl (mem_iUnion.2 ⟨.inr (Fintype.equivFin (Arc l) (.inr (.inr j))),
      bif (arcEnd C (.inr (.inr j))).2 then t else 1 - t,
      arcCore_mem C _ (Ioo_subset_Icc_self ht), ?_⟩)
    show arcCore C ((Fintype.equivFin (Arc l)).symm (Fintype.equivFin (Arc l) _)) _ = _
    rw [Equiv.symm_apply_apply, boxMap_axis mid w y hy, ← hj, ← he]
    unfold arcCore
    cases (arcEnd C (.inr (.inr j))).2 <;> simp

/-- With tracks at whole steps from the middle the lines are over `-1/2`, `0` and `1/2`. -/
theorem eq_of_boxMap_mem_graph (hw : 0 < w)
    (hgap : ∀ j < l.points, ∃ n : ℤ, l.pointTrack j = mid + n * w) {y : Space}
    (h : boxMap mid w y ∈ (graph C B).1.image) :
    y 2 = 0 ∧ (y 1 = -(1 / 2) ∨ y 1 = 0 ∨ y 1 = 1 / 2) := by
  obtain ⟨j, hy, hj⟩ := (boxMap_mem_graph_iff C B hw y).1 h
  refine ⟨hy, ?_⟩
  obtain ⟨n, hn⟩ := hgap j j.2
  have hs : 3 / 2 * boxSpan (y 1) = n :=
    mul_left_cancel₀ hw.ne' (by linarith [hn.symm.trans hj])
  obtain ⟨s1, s2⟩ := boxSpan_mem (y 1)
  have n1 : n < 2 := by exact_mod_cast show (n : ℝ) < 2 by linarith
  have n2 : -2 < n := by exact_mod_cast show (-2 : ℝ) < n by linarith
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · refine .inl (strictMono_boxSpan.injective ?_)
    rw [boxSpan_neg, boxSpan_half]
    push_cast at hs
    linarith
  · refine .inr (.inl (strictMono_boxSpan.injective ?_))
    rw [boxSpan_zero]
    push_cast at hs
    linarith
  · refine .inr (.inr (strictMono_boxSpan.injective ?_))
    rw [boxSpan_half]
    push_cast at hs
    linarith

/-- A box is below all charts round legs. -/
theorem disjoint_range_boxMap_discChart (hw : 0 < w) (g k : ℕ) (s : Bool) :
    Disjoint (range (boxMap mid w)) (range (discChart g k s)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, rfl⟩ ⟨p, hp⟩
  have h1 : discAbscissa k s (discShrink g p 2) = boxMap mid w y 1 := by
    simpa [discChart, discPlace] using congrArg (fun q => q 1) hp
  linarith [(boxMap_mem (mid := mid) hw y).2.2,
    (abs_lt.1 (abs_discAbscissa k s (discShrink g p 2))).1, Layout.three_le_holeAbscissa k]

end Canon.JohnsonModel

end
