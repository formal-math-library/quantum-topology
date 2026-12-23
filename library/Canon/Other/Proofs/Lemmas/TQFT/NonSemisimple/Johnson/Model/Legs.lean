import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Graph

/-!
# The legs in the model graph

Away from the tops of the loops the arcs of the holes are their legs, and the legs are in the graph.

## Main definitions

* `Canon.JohnsonModel.legArc`, `Canon.JohnsonModel.LegRises`: the arcs along the legs.

## Main results

* `Canon.JohnsonModel.loop_leg_of_near`, `Canon.JohnsonModel.exists_legRun`,
  `Canon.JohnsonModel.leg_mem_image`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

universe u v

open StandardSurface (holeAbscissa)

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (C : Colouring l κ) (B : Boxes C Coupon)

/-- Near the middle of a hole the arcs of the holes are on their legs. -/
lemma loop_leg_of_near {i : Fin l.genus} (hne : i.1 ≠ l.pair) (m : Bool) {t : ℝ}
    {k : ℕ} {X y : ℝ} (hy : |y - holeAbscissa k| < 1 / 2)
    (hX : arcPath l (.inl (⟨i, hne⟩, m)) t = place l m X y) :
    X = l.leftLeg i y ∨ X = l.rightLeg i y := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  rcases arch_eq_or_lt (f := fun h => place l m (l.leg i.1 false h) h)
    (f' := fun h => place l m (l.leg i.1 true h) h) (H := Layout.loopTop i m)
    (a := if i.1 < l.pair then Layout.lowerTop m else l.upperTop m)
    (b := if i.1 < l.pair then Layout.lowerTop m else l.upperTop m) (t := t)
    (show (0 : ℝ) < 1 / 10 by norm_num) with he | he | he
  · obtain ⟨-, hXe, hye⟩ := place_inj l (hX.symm.trans he)
    exact .inl (hye.symm ▸ hXe)
  · obtain ⟨-, hXe, hye⟩ := place_inj l (hX.symm.trans he)
    exact .inr (hye.symm ▸ hXe)
  · exfalso
    have hh := congrArg (fun q => q 1) hX
    simp only [arcPath, place_one] at hh
    rw [arch_apply_one (fun _ => place_one l m _ _) fun _ => place_one l m _ _] at hh
    rw [hh] at he
    have := (Layout.loopTop_mem i m).1
    have hle : y ≤ Layout.loopTop i m := hh ▸ archHeight_le
    have := (Layout.loopTop_mem i m).2
    rcases lt_trichotomy i.1 k with h' | h' | h'
    · linarith [Layout.holeAbscissa_add_three_le h']
    · rw [← h'] at h1 h2; linarith
    · linarith [Layout.holeAbscissa_add_three_le h']

/-- The arc along a leg of the spine or of the mirror. -/
def legArc (i : Fin l.genus) (s m : Bool) : Arc l :=
  if h : i.1 = l.pair then .inr (.inl (s, m)) else .inl (⟨i, h⟩, m)

/-- A leg is run upwards along the path of its arc: off the pair that is so for left legs only. -/
def LegRises (i : Fin l.genus) (s : Bool) : Prop := i.1 = l.pair ∨ s = false

instance (i : Fin l.genus) (s : Bool) : Decidable (LegRises i s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The colour of the arc along a leg is that of the leg. -/
lemma arcEnd_legArc_fst (i : Fin l.genus) (s m : Bool) :
    (arcEnd C (legArc i s m)).1 = (C.legEnd i s).1 := by
  by_cases hip : i.1 = l.pair
  · obtain rfl : i = ⟨l.pair, l.pair_lt⟩ := Fin.ext hip
    cases m <;> simp [legArc, arcEnd, TangleEnd.flip]
  · cases m <;> cases s <;> simp [legArc, arcEnd, Colouring.legEnd, hip, TangleEnd.flip]

/-- At the heights of its span, short of the top of its loop, the arc along a leg is the leg, and
its parameter grows with the height exactly if the leg is run upwards. -/
theorem exists_legRun (i : Fin l.genus) (s : Bool) (m : Bool) :
    ∃ τ : ℝ → ℝ, (if LegRises i s then StrictMonoOn τ {y | l.InSpan i m y}
        else StrictAntiOn τ {y | l.InSpan i m y}) ∧
      Continuous τ ∧ ∀ y, l.InSpan i m y → (i.1 ≠ l.pair → y ≤ Layout.loopTop i m - 1 / 100) →
        τ y ∈ Icc (0 : ℝ) 1 ∧ arcPath l (legArc i s m) (τ y) = place l m (l.leg i s y) y := by
  rcases eq_or_ne i.1 l.pair with hip | hip
  · set d := l.upperBottom m - Layout.lowerTop m
    have hd : 0 < d := by
      linarith [(Layout.lowerTop_mem m).2, (l.upperBottom_mem m).1,
        Layout.three_le_holeAbscissa l.pair]
    simp only [legArc, LegRises, hip, true_or, if_true]
    refine ⟨fun y => (y - Layout.lowerTop m) / d, fun x _ y _ hxy =>
      div_lt_div_of_pos_right (by linarith) hd, by fun_prop, fun y hs _ => ?_⟩
    · obtain ⟨h1, h2⟩ : Layout.lowerTop m ≤ y ∧ y ≤ l.upperBottom m := by
        rcases hs with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · omega
        · exact h
        · omega
      refine ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
      show place l m (l.leg l.pair s _) _ = _
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  · set a := if i.1 < l.pair then Layout.lowerTop m else l.upperTop m with ha
    set H := Layout.loopTop i m
    have hmem : ∀ y, l.InSpan i m y → a ≤ y ∧ y ≤ H := fun y hs => by
      rcases hs with ⟨h, hy⟩ | ⟨h, -⟩ | ⟨h, hy⟩
      · simpa [ha, h] using hy
      · exact absurd h hip
      · simpa [ha, h.not_gt] using hy
    have haH : a < H := by
      simp only [a]
      split_ifs with h
      · linarith [(Layout.lowerTop_mem m).2, (Layout.loopTop_mem i m).1,
          Layout.three_le_holeAbscissa i]
      · linarith [(l.upperTop_mem m).2, (Layout.loopTop_mem i m).1,
          Layout.holeAbscissa_add_three_le (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hip))]
    set r := √(H - a)
    have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
    simp only [legArc, LegRises, hip, false_or]
    refine ⟨fun y => (r + cond s (√(H - y)) (-√(H - y))) / (2 * r),
      ?_, ?_, fun y hs htop => ?_⟩
    · have hlt : ∀ x ∈ {y | l.InSpan i m y}, ∀ y ∈ {y | l.InSpan i m y}, x < y →
          √(H - y) < √(H - x) := fun x _ y hy hxy =>
        Real.sqrt_lt_sqrt (by linarith [(hmem y hy).2]) (by linarith)
      cases s
      · simp only [if_true]
        exact fun x hx y hy hxy =>
          div_lt_div_of_pos_right (by
          simp only [cond_false]; linarith [hlt x hx y hy hxy]) (by linarith)
      · simp only [Bool.true_eq_false, if_false]
        exact fun x hx y hy hxy =>
          div_lt_div_of_pos_right (by
          simp only [cond_true]; linarith [hlt x hx y hy hxy]) (by linarith)
    · cases s <;> simp only [cond_false, cond_true] <;> fun_prop
    · obtain ⟨hay, -⟩ := hmem y hs
      set p := √(H - y)
      have hp : 1 / 10 ≤ p := Real.le_sqrt_of_sq_le (by norm_num; linarith [htop hip])
      have hpr : p ≤ r := Real.sqrt_le_sqrt (by linarith)
      set t := (r + cond s p (-p)) / (2 * r)
      have hpar : archParam H a a t = cond s p (-p) := by
        show (t - 1) * r + t * r = _
        simp only [t]
        field_simp
        ring
      have hh : archHeight H a a t = y := by
        rw [archHeight, hpar]
        cases s <;> simp [p, Real.sq_sqrt (show 0 ≤ H - y by linarith [(hmem y hs).2])]
      refine ⟨⟨div_nonneg ?_ (by linarith), (div_le_one (by linarith)).2 ?_⟩, ?_⟩
      · cases s <;> simp only [cond_false, cond_true] <;> linarith
      · cases s <;> simp only [cond_false, cond_true] <;> linarith
      show arch _ _ (1 / 10) H a a t = _
      rw [arch, hpar, hh]
      cases s
      · simp only [cond_false,
          changeover_of_le (show (0 : ℝ) < 1 / 10 by norm_num) (neg_le_neg hp)]
        simp
      · simp only [cond_true, changeover_of_ge (show (0 : ℝ) < 1 / 10 by norm_num) hp]
        simp

/-- A leg is in the graph at every height of its span, short of the top of its loop. -/
lemma leg_mem_image (i : Fin l.genus) (s : Bool) {m : Bool} {y : ℝ} (hs : l.InSpan i m y)
    (htop : i.1 ≠ l.pair → y ≤ Layout.loopTop i m - 1 / 100) :
    place l m (l.leg i s y) y ∈ (graph C B).1.image := by
  obtain ⟨τ, -, -, hτ⟩ := exists_legRun i s m
  set e := legArc i s m
  obtain ⟨ht, he⟩ := hτ y hs htop
  refine .inl (mem_iUnion.2 ⟨.inr (Fintype.equivFin (Arc l) e),
    bif (arcEnd C e).2 then τ y else 1 - τ y, arcCore_mem C e ht, ?_⟩)
  show arcCore C ((Fintype.equivFin (Arc l)).symm (Fintype.equivFin (Arc l) e)) _ = _
  rw [Equiv.symm_apply_apply, ← he]
  unfold arcCore
  cases (arcEnd C e).2 <;> simp

end Canon.JohnsonModel

end
