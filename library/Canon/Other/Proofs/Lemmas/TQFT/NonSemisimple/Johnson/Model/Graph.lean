import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Ports

/-!
# The model graph

The pieces of the model meet as those of a ribbon graph without free ends.

## Main definitions

* `Canon.JohnsonModel.graph`: the model graph, a closed ribbon graph in space.

## Main results

* `Canon.JohnsonModel.isValid_pieces`, `Canon.JohnsonModel.isAttached_pieces`
* `Canon.JohnsonModel.arcPath_inj`: the arcs are embedded and apart.
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

universe u v

open StandardSurface (holeAbscissa)
open Skein.RibbonExamples (flatCoupon_apply)

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

lemma contDiff_arcPath : ∀ e : Arc l, ContDiff ℝ ∞ (arcPath l e)
  | .inl (i, m) => contDiff_arch (contDiff_leg_place i.1.2 false m)
    (contDiff_leg_place i.1.2 true m)
  | .inr (.inl (s, m)) => (contDiff_leg_place l.pair_lt s m).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))
  | .inr (.inr j) => contDiff_arch
      (RibbonGraphExamples.contDiff_vec (l.contDiff_pointLeg j) contDiff_id Layout.contDiff_lift)
      (contDiff_place l (l.contDiff_pointLeg j) contDiff_id true)

/-- Every run keeps moving in the plane of the drawing. -/
lemma deriv_arcPath_planar (e : Arc l) (t : ℝ) :
    deriv (arcPath l e) t 0 ≠ 0 ∨ deriv (arcPath l e) t 1 ≠ 0 := by
  refine or_iff_not_imp_right.2 fun h1 => ?_
  have h1 := not_not.1 h1
  rcases e with ⟨⟨i, hne⟩, m⟩ | ⟨s, m⟩ | j
  · simp only [arcPath] at h1 ⊢
    refine deriv_arch_planar_ne_zero (contDiff_leg_place i.2 false m)
      (contDiff_leg_place i.2 true m)
      (by norm_num) ?_ (fun h => place_one l m _ h) (fun h => place_one l m _ h) ?_ h1
    · split_ifs with h
      · linarith [(Layout.lowerTop_mem m).2, (Layout.loopTop_mem i m).1,
          Layout.three_le_holeAbscissa i]
      · linarith [(l.upperTop_mem m).2, (Layout.loopTop_mem i m).1,
          Layout.holeAbscissa_add_three_le (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne))]
    · have hlt := l.leftLeg_lt_rightLeg i.2 (h := Layout.loopTop i m)
      simp only [place_zero]
      cases m <;> simp [Layout.leg, hlt.ne]
  · exfalso
    have hd : HasDerivAt (fun t => arcPath l (.inr (.inl (s, m))) t 1)
        (l.upperBottom m - Layout.lowerTop m) t := by
      simpa [arcPath] using
        ((hasDerivAt_id t).const_mul (l.upperBottom m - Layout.lowerTop m)).const_add
          (Layout.lowerTop m)
    have := hd.unique ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_arcPath _).differentiable (by simp) t).hasDerivAt)
    simp only [PiLp.proj_apply, h1] at this
    linarith [(Layout.lowerTop_mem m).2, (l.upperBottom_mem m).1,
      Layout.three_le_holeAbscissa l.pair]
  · simp only [arcPath] at h1 ⊢
    refine deriv_arch_planar_ne_zero
      (RibbonGraphExamples.contDiff_vec (l.contDiff_pointLeg j) contDiff_id Layout.contDiff_lift)
      (contDiff_place l (l.contDiff_pointLeg j) contDiff_id true) (by positivity) ?_
      (fun h => by simp) (fun h => by simp) ?_ h1
    · linarith [(Layout.pointTop_mem (l := l) j.2).1, (Layout.lowerTop_mem true).2]
    · show l.pointLeg j (l.pointTop j) ≠ 2 * l.centre - l.pointLeg j (l.pointTop j)
      linarith [l.pointLeg_lt_centre j.2 (h := l.pointTop j)]

/-- Where an arc of a hole is. -/
lemma arcPath_spot {e : Arc l} {i : Fin l.genus} {m : Bool}
    (he : (∃ hne, e = .inl (⟨i, hne⟩, m)) ∨ i.1 = l.pair ∧ ∃ s, e = .inr (.inl (s, m))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ X h, arcPath l e t = place l m X h ∧ l.IsSpot i m X h := by
  rcases he with ⟨hne, rfl⟩ | ⟨hi, s, rfl⟩
  · exact arcPath_loop hne m ht
  · obtain ⟨h1, h2⟩ := arcPath_rise (l := l) s m ht
    exact ⟨_, _, h1, hi ▸ h2⟩

/-- An arc belongs to a hole or goes through a point. -/
lemma arc_cases (e : Arc l) :
    (∃ (i : Fin l.genus) (m : Bool),
      (∃ hne, e = .inl (⟨i, hne⟩, m)) ∨ i.1 = l.pair ∧ ∃ s, e = .inr (.inl (s, m))) ∨
    ∃ j, e = .inr (.inr j) := by
  rcases e with ⟨⟨i, hne⟩, m⟩ | ⟨s, m⟩ | j
  · exact .inl ⟨i, m, .inl ⟨hne, rfl⟩⟩
  · exact .inl ⟨⟨l.pair, l.pair_lt⟩, m, .inr ⟨rfl, s, rfl⟩⟩
  · exact .inr ⟨j, rfl⟩

/-- The arcs are embedded and apart. -/
theorem arcPath_inj {e e' : Arc l} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : arcPath l e t = arcPath l e' t') : e = e' ∧ t = t' := by
  rcases arc_cases e with ⟨i, m, he⟩ | ⟨j, rfl⟩ <;>
    rcases arc_cases e' with ⟨i', m', he'⟩ | ⟨j', rfl⟩
  · obtain ⟨X, y, hX, sX⟩ := arcPath_spot he ht
    obtain ⟨X', y', hX', sX'⟩ := arcPath_spot he' ht'
    obtain ⟨rfl, rfl, rfl⟩ := place_inj l (hX.symm.trans (h.trans hX'))
    obtain rfl : i = i' := by
      rcases lt_trichotomy i.1 i'.1 with hlt | heq | hlt
      · exact absurd (sX.abscissa_lt sX' hlt i'.2) (lt_irrefl _)
      · exact Fin.ext heq
      · exact absurd (sX'.abscissa_lt sX hlt i.2) (lt_irrefl _)
    rcases he with ⟨hne, rfl⟩ | ⟨hi, s, rfl⟩ <;> rcases he' with ⟨hne', rfl⟩ | ⟨hi', s', rfl⟩
    · refine ⟨rfl, arch_injective (by norm_num) ?_ (fun _ => place_one l m _ _)
        (fun _ => place_one l m _ _) ?_ h⟩
      · split_ifs with hlt
        · linarith [(Layout.lowerTop_mem m).2, (Layout.loopTop_mem i m).1,
            Layout.three_le_holeAbscissa i]
        · linarith [(l.upperTop_mem m).2, (Layout.loopTop_mem i m).1,
            Layout.holeAbscissa_add_three_le (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))]
      · have hlt : ∀ y, l.leftLeg i y ≠ l.rightLeg i y :=
          fun y => (l.leftLeg_lt_rightLeg i.2).ne
        cases m <;> simp [place_zero, Layout.leg, hlt]
    · exact absurd hi' hne
    · exact absurd hi hne'
    · obtain ⟨hP, -⟩ := arcPath_rise (l := l) s m ht
      obtain ⟨hP', -⟩ := arcPath_rise (l := l) s' m ht'
      obtain ⟨-, hX0, hy⟩ := place_inj l (hP.symm.trans (h.trans hP'))
      have hpos : 0 < l.upperBottom m - Layout.lowerTop m := by
        linarith [(Layout.lowerTop_mem m).2, (l.upperBottom_mem m).1,
          Layout.three_le_holeAbscissa l.pair]
      have htt : t = t' := mul_left_cancel₀ hpos.ne' (add_left_cancel hy)
      subst htt
      refine ⟨?_, rfl⟩
      have hlt := l.leftLeg_lt_rightLeg l.pair_lt
        (h := Layout.lowerTop m + (l.upperBottom m - Layout.lowerTop m) * t)
      cases s <;> cases s' <;> first
        | rfl
        | exact absurd hX0 hlt.ne
        | exact absurd hX0 hlt.ne'
  · obtain ⟨X, y, hX, sX⟩ := arcPath_spot he ht
    obtain ⟨X', y', z', hX', sX'⟩ := arcPath_point j' ht'
    have he0 := hX.symm.trans (h.trans hX')
    obtain rfl : y = y' := by simpa using congrArg (fun q => q 1) he0
    exact absurd he0 (sX'.ne_place j'.2 sX)
  · obtain ⟨X, y, z, hX, sX⟩ := arcPath_point j ht
    obtain ⟨X', y', hX', sX'⟩ := arcPath_spot he' ht'
    have he0 := hX'.symm.trans (h.symm.trans hX)
    obtain rfl : y' = y := by simpa using congrArg (fun q => q 1) he0
    exact absurd he0 (sX.ne_place j.2 sX')
  · obtain ⟨X, y, z, hX, sX⟩ := arcPath_point j ht
    obtain ⟨X', y', z', hX', sX'⟩ := arcPath_point j' ht'
    have he0 := hX.symm.trans (h.trans hX')
    obtain rfl : y = y' := by simpa using congrArg (fun q => q 1) he0
    obtain rfl : z = z' := by simpa using congrArg (fun q => q 2) he0
    obtain rfl : X = X' := by simpa using congrArg (fun q => q 0) he0
    obtain rfl : j = j' := by
      rcases lt_trichotomy j.1 j'.1 with hlt | heq | hlt
      · exact absurd rfl (sX.ne sX' hlt j'.2)
      · exact Fin.ext heq
      · exact absurd rfl (sX'.ne sX hlt j.2)
    simp only [arcPath] at h
    refine ⟨rfl, arch_injective (by positivity) ?_ (fun _ => by simp) (fun _ => by simp) ?_ h⟩
    · linarith [(Layout.pointTop_mem (l := l) j.2).1, (Layout.lowerTop_mem true).2]
    · show ¬ l.pointLeg j _ = 2 * l.centre - l.pointLeg j _
      intro hc
      linarith [l.pointLeg_lt_centre j.2 (h := archHeight (l.pointTop j) (Layout.lowerTop false)
        (Layout.lowerTop true) t)]

variable (C : Colouring l κ) (B : Boxes C Coupon)

lemma contDiff_arcCore (e : Arc l) : ContDiff ℝ ∞ (arcCore C e) := by
  unfold arcCore
  cases (arcEnd C e).2
  · exact (contDiff_arcPath e).comp (contDiff_const.sub contDiff_id)
  · exact (contDiff_arcPath e).comp contDiff_id

/-- The velocity of an arc along its direction. -/
lemma deriv_arcCore (e : Arc l) (t : ℝ) : deriv (arcCore C e) t =
    bif (arcEnd C e).2 then deriv (arcPath l e) t else -deriv (arcPath l e) (1 - t) := by
  unfold arcCore
  cases (arcEnd C e).2
  · exact deriv_comp_const_sub (f := arcPath l e) 1 t
  · rfl

/-- The arc of an edge of the pieces. -/
abbrev arcOf (i : Fin (pieces C B).numEdges) : Arc l := (Fintype.equivFin (Arc l)).symm i

lemma arcCore_mem (e : Arc l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (bif (arcEnd C e).2 then t else 1 - t) ∈ Icc (0 : ℝ) 1 := by
  cases (arcEnd C e).2
  · exact ⟨by simp only [cond_false]; linarith [ht.2], by simp only [cond_false]; linarith [ht.1]⟩
  · exact ht

lemma arcCore_mem_Ioo (e : Arc l) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (bif (arcEnd C e).2 then t else 1 - t) ∈ Ioo (0 : ℝ) 1 := by
  cases (arcEnd C e).2
  · exact ⟨by simp only [cond_false]; linarith [ht.2], by simp only [cond_false]; linarith [ht.1]⟩
  · exact ht

/-- Before its end the falling leg through a point is above the lower coupon of the mirror. -/
lemma falling_ne_lowerTop (j : Fin l.points) {t X h z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : archHeight (l.pointTop j) (Layout.lowerTop false) (Layout.lowerTop true) t = h)
    (hXr : X = 2 * l.centre - l.pointLeg j h) (hb : h ≤ Layout.lowerTop true)
    (hX : arcPath l (.inr (.inr j)) t = !₂[X, h, z]) : False := by
  set f : ℝ → EuclideanSpace ℝ (Fin 3) := fun h => !₂[l.pointLeg j h, h, Layout.lift h]
  set f' : ℝ → EuclideanSpace ℝ (Fin 3) := fun h => place l true (l.pointLeg j h) h
  set w := 1 / (4 * ((l.points : ℝ) + 1))
  have hw : 0 < w := by positivity
  have hw2 : w ^ 2 ≤ 1 / 16 := Layout.pointSpot_sq_le
  set H := l.pointTop j
  have hH := (Layout.pointTop_mem (l := l) j.2).1
  have hlt : Layout.lowerTop true < H := by linarith [(Layout.lowerTop_mem true).2]
  set p := archParam H (Layout.lowerTop false) (Layout.lowerTop true) t
  have hp1 : p < √(H - Layout.lowerTop true) := by
    simpa [archParam_one] using strictMono_archParam (a := Layout.lowerTop false) hlt ht.2
  rcases le_or_gt 0 p with hp | hp
  · have : p ^ 2 < H - Layout.lowerTop true := (Real.lt_sqrt hp).1 hp1
    have : H - p ^ 2 = h := hy
    linarith
  rcases le_or_gt p (-w) with hp' | hp'
  · have e : arcPath l (.inr (.inr j)) t 0 = l.pointLeg j h := by
      show arch f f' w _ _ _ t 0 = _
      rw [arch, changeover_of_le hw hp']
      show (1 - 0) * l.pointLeg j _ + 0 * _ = _
      rw [hy]
      ring
    rw [hX] at e
    simp [hXr] at e
    linarith [l.pointLeg_lt_centre j.2 (h := h)]
  · have h1 : p ^ 2 < w ^ 2 := by nlinarith
    have : H - p ^ 2 = h := hy
    linarith [(Layout.lowerTop_mem true).2]

/-- Inside its run an arc of the pieces meets no coupon. -/
lemma arcPath_notMem_coupon (e : Arc l) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (c : Fin 4) :
    arcPath l e t ∉ couponSquare l c '' Icc (0 : ℝ × ℝ) 1 := by
  rintro ⟨p, hp, hpe⟩
  have hq := couponSquare_mem (l := l) c hp
  rw [hpe] at hq
  have hd := Layout.depth_pos
  have hc3 := Layout.three_le_holeAbscissa l.pair
  have hb := fun m => (l.upperBottom_mem m).1
  have hu := fun m => (l.upperTop_mem m).2
  rcases e with ⟨⟨i, hne⟩, m⟩ | ⟨s, m⟩ | j
  · obtain ⟨X, h, hX, sX⟩ := arcPath_loop hne m (Ioo_subset_Icc_self ht)
    have hy : h = arcPath l (.inl (⟨i, hne⟩, m)) t 1 := by rw [hX, place_one]
    have hlo : (if i.1 < l.pair then Layout.lowerTop m else l.upperTop m) < h := by
      set a := if i.1 < l.pair then Layout.lowerTop m else l.upperTop m
      have haH : a < Layout.loopTop i m := by
        simp only [a]
        split_ifs with hlt
        · linarith [(Layout.lowerTop_mem m).2, (Layout.loopTop_mem i m).1,
            Layout.three_le_holeAbscissa i]
        · linarith [(l.upperTop_mem m).2, (Layout.loopTop_mem i m).1,
            Layout.holeAbscissa_add_three_le (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))]
      rw [hy]
      refine lt_of_lt_of_eq ?_ (arch_apply_one (fun _ => place_one l m _ _)
        fun _ => place_one l m _ _).symm
      simpa only [min_self] using lt_archHeight (a := a) haH ht
    simp only [hX, place_one, place_two] at hq
    rcases sX.span with ⟨hi, h1, h2⟩ | ⟨hi, -⟩ | ⟨hi, h1, h2⟩
    · rw [if_pos hi] at hlo
      have := Layout.holeAbscissa_add_three_le hi
      have := (Layout.loopTop_mem i m).2
      cases m <;>
        rcases hq with ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩ <;>
        simp at z <;> linarith [hb false, hb true]
    · exact hne hi
    · rw [if_neg hi.not_gt] at hlo
      have := (Layout.lowerTop_mem m).2
      have := (l.upperTop_mem m).1
      cases m <;>
        rcases hq with ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩ <;>
        simp at z <;> linarith
  · obtain ⟨hP, -⟩ := arcPath_rise (l := l) s m (Ioo_subset_Icc_self ht)
    rw [hP] at hq
    simp only [place_one, place_two] at hq
    have hpos : 0 < l.upperBottom m - Layout.lowerTop m := by
      linarith [(Layout.lowerTop_mem m).2, hb m]
    have h1 := mul_pos hpos ht.1
    have h2 := mul_lt_mul_of_pos_left ht.2 hpos
    cases m <;>
      rcases hq with ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩ <;>
      simp at z <;> linarith
  · obtain ⟨hH1, hH2⟩ := Layout.pointTop_mem (l := l) j.2
    obtain ⟨X, h, z, hX, htop, sX⟩ := arcPath_point j (Ioo_subset_Icc_self ht)
    have hy : archHeight (l.pointTop j) (Layout.lowerTop false) (Layout.lowerTop true) t = h := by
      have h1 := congrArg (fun q => q 1) hX
      simp only [arcPath] at h1
      rw [arch_apply_one (fun _ => by simp) (fun _ => by simp)] at h1
      simpa using h1
    have hlo := lt_archHeight (a := Layout.lowerTop false) (b := Layout.lowerTop true)
      (show Layout.lowerTop true < l.pointTop j by linarith [(Layout.lowerTop_mem true).2]) ht
    rw [hy] at hlo
    simp [hX] at hq
    have hlt : Layout.lowerTop false < h :=
      lt_of_le_of_lt (le_min le_rfl (by norm_num [Layout.lowerTop])) hlo
    rcases hq with ⟨-, ⟨a, b⟩, zc⟩ | ⟨-, ⟨a, b⟩, zc⟩ | ⟨-, ⟨a, b⟩, zc⟩ | ⟨-, ⟨a, b⟩, zc⟩
    · linarith
    · rcases sX with ⟨-, -, hz⟩ | ⟨-, hXr, -⟩ | ⟨hclose, -, -⟩
      · rw [Layout.lift_of_le (by linarith [(Layout.lowerTop_mem true).2])] at hz
        linarith
      · exact falling_ne_lowerTop j ht (X := X) hy hXr b hX
      · linarith [Layout.pointSpot_sq_le (l := l), (Layout.lowerTop_mem true).2]
    · linarith [hb false]
    · linarith [hb true]

/-- A circle meets no arc. -/
lemma ring_ne_arcPath (i : Fin l.genus) (s : ℝ) (e : Arc l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ring l i s ≠ arcPath l e t := by
  intro h
  obtain ⟨hlo, hhi⟩ := abs_le.1 (ring_one_mem l i s)
  rcases arc_cases e with ⟨j, m, he⟩ | ⟨j, rfl⟩
  · obtain ⟨X, y, hX, sX⟩ := arcPath_spot he ht
    rw [hX] at h
    have hz : ring l i s 2 = bif m then Layout.depth else 0 := by rw [h, place_two]
    have hy : ring l i s 1 = y := by rw [h, place_one]
    have hx : ring l i s 0 = bif m then 2 * l.centre - X else X := by rw [h, place_zero]
    obtain ⟨hX0, hX1⟩ := ring_zero_mem l i s
    obtain ⟨hXl, hXr⟩ := abs_lt.1 sX.abs_lt_centre
    have hgap := sX.gap i i.2 (abs_le.2 ⟨by linarith, by linarith⟩)
    have hd := Layout.depth_pos
    rcases ring_cases l i s (by rw [hz]; cases m <;> simp [abs_of_pos hd, Layout.depth_lt_two.le])
      with hc | hc <;> cases m <;> simp at hx
    · rcases hgap with hg | hg <;> linarith
    · linarith
    · linarith
    · rcases hgap with hg | hg <;> linarith
  · obtain ⟨X, y, z, hX, htop, -⟩ := arcPath_point j ht
    have hy : ring l i s 1 = y := by rw [h, hX]; simp
    linarith [(Layout.pointTop_mem (l := l) j.2).2, Layout.three_le_holeAbscissa i.1]

/-- A circle meets no coupon. -/
lemma ring_notMem_coupon (i : Fin l.genus) (s : ℝ) (c : Fin 4) :
    ring l i s ∉ couponSquare l c '' Icc (0 : ℝ × ℝ) 1 := by
  rintro ⟨p, hp, h⟩
  obtain ⟨hlo, hhi⟩ := abs_le.1 (ring_one_mem l i s)
  have hq := couponSquare_mem (l := l) c hp
  rw [h] at hq
  have := Layout.three_le_holeAbscissa i.1
  have := Layout.three_le_holeAbscissa l.pair
  have hu := fun m => (l.upperTop_mem m).2
  have hb := fun m => (l.upperBottom_mem m).1
  have hl := fun m => (Layout.lowerTop_mem m).2
  rcases le_or_gt i.1 l.pair with hip | hip
  · have hc : holeAbscissa i.1 ≤ holeAbscissa l.pair := by
      have : ((i.1 : ℕ) : ℝ) ≤ l.pair := by exact_mod_cast hip
      simp only [StandardSurface.holeAbscissa]
      linarith
    rcases hq with ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ <;>
      linarith [hl false, hl true, hb false, hb true]
  · have hc := Layout.holeAbscissa_add_three_le hip
    rcases hq with ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ <;>
      linarith [hl false, hl true, hu false, hu true]

/-- Every end of an edge is at a place of a coupon. -/
theorem isAttached_pieces (q) : (pieces C B).IsAttached q := by
  obtain ⟨i, b⟩ := q
  obtain ⟨x, hx⟩ := exists_port_eq C B (arcOf C B i)
    (bif (arcEnd C (arcOf C B i)).2 then decide (b = 1) else !decide (b = 1))
  refine ⟨x, Eq.trans ?_ hx⟩
  show arcCore C (arcOf C B i) ((b : ℕ) : ℝ) = _
  unfold arcCore
  cases (arcEnd C (arcOf C B i)).2 <;> fin_cases b <;> simp [runEnd]

/-- The pieces of the model meet as those of a ribbon graph. -/
theorem isValid_pieces : (pieces C B).IsValid where
  isFramedLinkBand := isFramedLinkBand_ring l
  smooth_edge i := (contMDiff_leftBand (contDiff_arcCore C _)).contMDiffOn
  independent_edge i t ht := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (leftBand (arcCore C (arcOf C B i)) u).proj)
        (Icc 0 1) t (1 : ℝ), leftField (deriv (arcCore C (arcOf C B i)) t)]
    rw [velocityWithin_leftBand (contDiff_arcCore C _) ht]
    refine linearIndependent_leftField ?_
    rw [deriv_arcCore]
    cases (arcEnd C (arcOf C B i)).2
    · simpa using deriv_arcPath_planar (arcOf C B i) (1 - t)
    · exact deriv_arcPath_planar (arcOf C B i) t
  smooth_coupon c := by
    fin_cases c <;> exact (Skein.RibbonExamples.contDiff_flatCoupon _ _ _).contMDiff
  immersed_coupon c p _ := by
    fin_cases c <;>
      exact Skein.RibbonExamples.injective_differential_flatCoupon _ (by norm_num) (by norm_num) p
  injOn_edge x hx y hy h := by
    obtain ⟨he, ht⟩ := arcPath_inj (arcCore_mem C (arcOf C B x.1) hx)
      (arcCore_mem C (arcOf C B y.1) hy) h
    refine Prod.ext ((Fintype.equivFin (Arc l)).symm.injective he) ?_
    rw [show arcOf C B y.1 = arcOf C B x.1 from he.symm] at ht
    cases h2 : (arcEnd C (arcOf C B x.1)).2 <;> simpa [h2] using ht
  injOn_coupon x hx y hy h := by
    obtain ⟨hc, hp⟩ := couponSquare_inj hx hy h
    exact Prod.ext hc hp
  loop_ne_edge i j s t ht := ring_ne_arcPath i s (arcOf C B j) (arcCore_mem C _ ht)
  loop_notMem_coupon i s c := ring_notMem_coupon i s c
  edge_notMem_coupon i t ht c :=
    arcPath_notMem_coupon (arcOf C B i) (arcCore_mem_Ioo C _ ht) c
  free_notMem q hq := absurd (isAttached_pieces C B q) hq
  port_used x := by
    obtain ⟨e, τ, h, -⟩ := exists_isPortOf C B x
    refine ⟨(Fintype.equivFin (Arc l) e,
      if (bif (arcEnd C e).2 then τ else !τ) then 1 else 0), Eq.trans ?_ h⟩
    show arcCore C _ _ = _
    rw [Equiv.symm_apply_apply]
    unfold arcCore
    cases (arcEnd C e).2 <;> cases τ <;> simp [runEnd]
  attached i b c p h := by
    obtain ⟨e, τ, hpos, hend, r, hr, hd⟩ := exists_isPortOf C B ⟨c, p⟩
    have hmem : runEnd τ ∈ Icc (0 : ℝ) 1 := by cases τ <;> simp [runEnd]
    obtain ⟨he, hτ⟩ := arcPath_inj (arcCore_mem C (arcOf C B i) (arcEnd_mem_Icc b)) hmem
      (h.trans hpos.symm)
    subst he
    obtain ⟨rx, hh, hrx, hhh, hdv, hdf⟩ : ∃ rx hh : ℝ, 0 < rx ∧ 0 < hh ∧
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((pieces C B).coupon c)
          (((pieces C B).label c).portPoint p) (0, 1) : EuclideanSpace ℝ (Fin 3)) = hh • upVector ∧
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((pieces C B).coupon c)
          (((pieces C B).label c).portPoint p) (1, 0) : EuclideanSpace ℝ (Fin 3)) =
            rx • EuclideanSpace.single 0 1 := by
      obtain ⟨o, rx, hh, hrx, hhh, he⟩ : ∃ o rx hh, 0 < rx ∧ 0 < hh ∧
          (pieces C B).coupon c = Skein.flatCoupon o rx hh := by
        fin_cases c
        · exact ⟨_, 5 / 2, 1 / 10, by norm_num, by norm_num, rfl⟩
        · exact ⟨_, 5 / 2, 1 / 10, by norm_num, by norm_num, rfl⟩
        · exact ⟨_, 7 / 10, 3 / 100, by norm_num, by norm_num, rfl⟩
        · exact ⟨_, 7 / 10, 3 / 100, by norm_num, by norm_num, rfl⟩
      refine ⟨rx, hh, hrx, hhh, ?_, ?_⟩ <;> rw [he] <;>
        exact (Skein.RibbonExamples.differential_flatCoupon o rx hh _ _).trans (by simp)
    set v := deriv (arcCore C (arcOf C B i)) ((b : ℕ) : ℝ) with hv
    set k := bif (arcEnd C (arcOf C B i)).2 then r else -r with hk
    have hv' : v = k • upVector := by
      rw [hv, deriv_arcCore, hk]
      cases hdir : (arcEnd C (arcOf C B i)).2 <;> rw [hdir] at hτ <;>
        simp only [cond_false, cond_true] at hτ ⊢ <;> rw [hτ, hd]
      simp
    refine ⟨?_, ?_, k / hh, -k / rx, ?_, ?_, ?_, ?_⟩
    · show (arcEnd C (arcOf C B i)).1 = _
      rw [hend]
      cases τ <;> rcases p with p | p <;> simp [TangleEnd.flip]
    · have hflip : ((pieces C B).label c).portEnd p =
          bif τ == (p.elim (fun _ => false) fun _ => true) then (arcEnd C (arcOf C B i)).flip
            else arcEnd C (arcOf C B i) := hend
      have hb : decide (b = 1) = bif (arcEnd C (arcOf C B i)).2 then τ else !τ := by
        cases hdir : (arcEnd C (arcOf C B i)).2 <;> rw [hdir] at hτ <;> fin_cases b <;>
          cases τ <;> simp [runEnd] at hτ ⊢
      rw [hb]
      rcases p with p | p <;>
        simp only [CouponLabel.arrives, CouponLabel.portEnd, Sum.elim_inl,
          Sum.elim_inr] at hflip ⊢ <;>
        rw [hflip] <;> generalize arcEnd C (arcOf C B i) = a <;> obtain ⟨_, _ | _⟩ := a <;>
        cases τ <;> simp [TangleEnd.flip]
    · have hflip : ((pieces C B).label c).portEnd p =
          bif τ == (p.elim (fun _ => false) fun _ => true) then (arcEnd C (arcOf C B i)).flip
            else arcEnd C (arcOf C B i) := hend
      rw [hflip, hk]
      cases hrev : (τ == (p.elim (fun _ => false) fun _ => true)) <;> rw [hrev] at hr <;>
        simp only [cond_false, cond_true] at hr ⊢ <;>
        generalize arcEnd C (arcOf C B i) = a <;> obtain ⟨_, _ | _⟩ := a <;>
        simp [TangleEnd.flip, div_neg_iff, hhh, hr, hhh.not_gt]
    · have hk0 : k ≠ 0 := by
        have hr0 : r ≠ 0 := by
          cases hrev : (τ == (p.elim (fun _ => false) fun _ => true)) <;> rw [hrev] at hr
          · exact ne_of_gt hr
          · exact ne_of_lt hr
        rw [hk]; cases (arcEnd C (arcOf C B i)).2 <;> simpa using hr0
      have := div_pos (mul_self_pos.2 hk0) (mul_pos hhh hrx)
      have e : k / hh * (-k / rx) = -(k * k / (hh * rx)) := by ring
      linarith
    · show (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (leftBand (arcCore C (arcOf C B i)) u).proj)
        (Icc 0 1) _ (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = _
      rw [velocityWithin_leftBand (contDiff_arcCore C _) (arcEnd_mem_Icc b), hdv, smul_smul,
        div_mul_cancel₀ _ hhh.ne']
      exact hv'
    · show leftField v = _
      rw [hdf, smul_smul, div_mul_cancel₀ _ hrx.ne', hv']
      ext n
      fin_cases n <;> simp [leftField]

/-- The model graph in space. -/
def graph : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (isValid_pieces C B).toClosed (isAttached_pieces C B)

end Canon.JohnsonModel

end
