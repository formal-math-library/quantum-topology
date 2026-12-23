import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClusterPaths
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnCluster
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Event
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ExtremumFlip

/-!
# Extrema with their legs numbered the other way

The legs of an extremum may be numbered either way if its end is replaced by the opposite one: a
word of one cluster gives one of the other. So a drawn extremum with the first leg on the right
has the padded slice of the opposite end as a word.

## Main definitions

* `Canon.Skein.RibbonLevel.Cluster.swapMinimum`, `Canon.Skein.RibbonLevel.Cluster.swapMaximum`:
  the legs numbered the other way.

## Main results

* `Canon.Skein.RibbonLevel.Cluster.IsWord.exists_of_swapMinimum`,
  `Canon.Skein.RibbonLevel.Cluster.IsWord.exists_of_swapMaximum`: such numbering keeps the words.
* `Canon.Skein.RibbonLevel.Cluster.IsDrawn.exists_isWord_minimum_flip`,
  `Canon.Skein.RibbonLevel.Cluster.IsDrawn.exists_isWord_maximum_flip`: drawn extrema from right
  to left.
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  {a b : TangleEnd κ}

/-- The legs of a turning may be taken in either order. -/
theorem IsTurn.symm {p q : (ℝ × ℝ) × (ℝ × ℝ)} (h : IsTurn p q) : IsTurn q p := by
  obtain ⟨hne, hdet, hor⟩ := h
  have hneg : ∀ v, planeDet (p.1 - q.1) v = -planeDet (q.1 - p.1) v := fun v => by
    simp only [planeDet, Prod.fst_sub, Prod.snd_sub]
    ring
  refine ⟨hne.symm, by rw [hneg, hneg, hdet], hor.imp (fun h => ?_) fun h => ?_⟩
  · rw [hneg, ← hdet]
    exact neg_ne_zero.2 h
  · rwa [mul_comm q.2.1, mul_comm q.2.2]

namespace Cluster

/-- A minimum with its legs numbered the other way. -/
def swapMinimum (C : Cluster (Event.minimum (Coupon := Coupon) a) ι) (b : TangleEnd κ) :
    Cluster (Event.minimum (Coupon := Coupon) b) ι :=
  (C.others, C.centre, C.below, ![C.above ⟨1, Nat.one_lt_two⟩, C.above ⟨0, Nat.two_pos⟩])

/-- A maximum with its legs numbered the other way. -/
def swapMaximum (C : Cluster (Event.maximum (Coupon := Coupon) a) ι) (b : TangleEnd κ) :
    Cluster (Event.maximum (Coupon := Coupon) b) ι :=
  (C.others, C.centre, ![C.below ⟨1, Nat.one_lt_two⟩, C.below ⟨0, Nat.two_pos⟩], C.above)

/-- The other numbering keeps validity of a minimum. -/
theorem IsValid.swapMinimum {C : Cluster (Event.minimum (Coupon := Coupon) a) ι} (h : C.IsValid) :
    (C.swapMinimum b).IsValid :=
  ⟨h.isLevel_others, h.ne_centre, fun _ j => j.elim0,
    fun i => Fin.forall_fin_two.2 ⟨h.near_above i _, h.near_above i _⟩, IsTurn.symm h.shaped⟩

/-- The other numbering keeps validity of a maximum. -/
theorem IsValid.swapMaximum {C : Cluster (Event.maximum (Coupon := Coupon) a) ι} (h : C.IsValid) :
    (C.swapMaximum b).IsValid :=
  ⟨h.isLevel_others, h.ne_centre,
    fun i => Fin.forall_fin_two.2 ⟨h.near_below i _, h.near_below i _⟩, fun _ j => j.elim0,
    IsTurn.symm h.shaped⟩

/-- Numbering the legs twice the other way changes nothing. -/
theorem swapMinimum_swapMinimum (C : Cluster (Event.minimum (Coupon := Coupon) a) ι) :
    (C.swapMinimum b).swapMinimum a = C :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))))

/-- Numbering the legs twice the other way changes nothing. -/
theorem swapMaximum_swapMaximum (C : Cluster (Event.maximum (Coupon := Coupon) a) ι) :
    (C.swapMaximum b).swapMaximum a = C :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl))

end Cluster

section Legs

/-- Legs on the axis, the first on the right, drawn towards places opposite to each other. -/
private def shiftedLegs (a : TangleEnd κ) (x y s : ℝ) : Level (Fin 2) :=
  ![((x + s * ((x - y) / 2 - x), 0), drawnFrame a),
    ((y + s * ((x - y) / 2 - x), 0), drawnFrame a.flip)]

private theorem isTurn_shiftedLegs {x y : ℝ} (h : y < x) (s : ℝ) :
    IsTurn (shiftedLegs a x y s 0) (shiftedLegs a x y s 1) := by
  refine ⟨fun e => h.ne (add_right_cancel (congrArg Prod.fst e)).symm,
    by simp [shiftedLegs, planeDet, drawnFrame], .inr ?_⟩
  cases ha : a.2 <;> simp [shiftedLegs, drawnFrame, TangleEnd.flip, ha]

private theorem continuous_shiftedLegs (a : TangleEnd κ) (x y : ℝ) :
    Continuous (shiftedLegs a x y) :=
  continuous_pi <| Fin.forall_fin_two.2 <| by
    constructor <;> simp only [shiftedLegs, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

private theorem continuous_halfTurnedLegs (a : TangleEnd κ) (r : ℝ) :
    Continuous (halfTurnedLegs a r) :=
  continuous_pi <| Fin.forall_fin_two.2 <| by
    constructor <;>
      simp only [halfTurnedLegs, turningLegs, polar, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      fun_prop

private theorem continuous_placed (c : ℝ × ℝ) : Continuous (placed (ι' := Fin 2) c) := by
  unfold placed
  fun_prop

private theorem shiftedLegs_one (a : TangleEnd κ) (x y : ℝ) :
    shiftedLegs a x y 1 = halfTurnedLegs a ((x - y) / 2) π := by
  funext j
  fin_cases j
  · simp [shiftedLegs, halfTurnedLegs, turningLegs, polar_drawnAngle]
    simp [polar]
  · simp only [shiftedLegs, halfTurnedLegs, turningLegs]
    rw [← polar_drawnAngle a.flip]
    simp [polar]
    ring

private theorem norm_shiftedLegs_lt {x y g s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : 4 * |x| < g)
    (hy : 4 * |y| < g) (j : Fin 2) : 4 * ‖(shiftedLegs a x y s j).1‖ < g := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 (show |x| < g / 4 by linarith)
  obtain ⟨hy₁, hy₂⟩ := abs_lt.1 (show |y| < g / 4 by linarith)
  have h : |(shiftedLegs a x y s j).1.1| < g / 4 := by
    fin_cases j <;> simp [shiftedLegs, abs_lt] <;> constructor <;> nlinarith [hs.1, hs.2]
  have h₂ : (shiftedLegs a x y s j).1.2 = 0 := by fin_cases j <;> simp [shiftedLegs]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, h₂, abs_zero,
    max_eq_left (abs_nonneg _)]
  linarith

variable [Fintype ι] {e : ι → TangleEnd κ} {o : Level ι} {c : ℝ × ℝ} {x y : ℝ}

private theorem wordIsotopic_shiftedLegs (ho : IsLevel o) (hside : ∀ i, frameArg (e i) (o i).2 ≠ π)
    (hgap : ∀ i, ‖(o i).1 - c‖ = |(o i).1.1 - c.1|)
    (hne : ∀ i, (o i).1 ≠ c)
    (hxy : y < x) (hn : ∀ i, 4 * |x| < ‖(o i).1 - c‖ ∧ 4 * |y| < ‖(o i).1 - c‖)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hmap : MapsTo φ (Icc 0 1) (Icc 0 1)) :
    WordIsotopic (Coupon := Coupon)
      ((leftPart o c.1).map e ++ ([a.flip, a] ++ (rightPart o c.1).map e))
      ((leftPart o c.1).map e ++ ([a.flip, a] ++ (rightPart o c.1).map e))
      (levelWord (Sum.elim e (pairEnds a))
        (fun t => Sum.elim o (placed c (shiftedLegs a x y (φ t)))) 0 1) [] := by
  have hnx : ∀ i, (o i).1.1 ≠ c.1 := fun i h => by
    have := hgap i
    rw [h, sub_self, abs_zero, norm_eq_zero, sub_eq_zero] at this
    exact hne i this
  have hlegs : ∀ s, IsLevel (shiftedLegs a x y s) := fun s => by
    refine ⟨fun i j e' => ?_, fun j => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [shiftedLegs, hxy.ne, hxy.ne']
    · fin_cases j <;> exact drawnFrame_ne_zero _
  have hlev : ∀ t ∈ Icc (0 : ℝ) 1,
      IsLevel (Sum.elim o (placed c (shiftedLegs a x y (φ t)))) := fun t ht =>
    isLevel_placed ho (hlegs _) fun i => norm_shiftedLegs_lt (hmap ht) (hn i).1 (hn i).2
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, listing (Sum.elim o (placed c (shiftedLegs a x y (φ t)))) =
      (leftPart o c.1).map .inl ++ ([.inr 1, .inr 0] ++ (rightPart o c.1).map .inl) := by
    intro t ht
    rw [listing_sumElim (hlev t ht) (isBeside_of_lt hnx fun i j => ?_),
      listing_eq (placed c (shiftedLegs a x y (φ t))) (hlev t ht).inr (l := [1, 0]) (by simp)
        (fun i => by fin_cases i <;> simp)
        (by simp [leftOf, placed, shiftedLegs]; exact .inl hxy)]
    · simp
    · have h := norm_shiftedLegs_lt (a := a) (hmap ht) (hn i).1 (hn i).2 j
      have h' := norm_fst_le (shiftedLegs a x y (φ t) j).1
      simp only [placed, Prod.fst_add, add_sub_cancel_left, ← hgap i, ← Real.norm_eq_abs]
      linarith [norm_nonneg ((o i).1 - c)]
  have hc : ContinuousOn (fun t => Sum.elim o (placed c (shiftedLegs a x y (φ t)))) (Icc 0 1) :=
    continuousOn_sumElim continuousOn_const
      ((continuous_placed c).comp ((continuous_shiftedLegs a x y).comp hφ)).continuousOn
  have hw := isLevelWord_levelWord (Coupon := Coupon) (e := Sum.elim e (pairEnds a))
    zero_le_one hc hlev
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  refine (hw.wordIsotopic_nil hc
    (fun t ht => (hl t ht).trans (hl 0 h0).symm) ?_).cast
    (by simp [levelEnds, hl 0 h0, Function.comp_def])
    (by simp [levelEnds, hl 1 h1, Function.comp_def])
  rintro (i | j) t -
  · exact hside i
  · fin_cases j <;> exact frameArg_drawnFrame_ne_pi _

private theorem wordIsotopic_halfTurnedLegs (ho : IsLevel o) {r : ℝ} (hr : 0 < r)
    (hn : ∀ i, 4 * r < ‖(o i).1 - c‖) (hgap : ∀ i, ‖(o i).1 - c‖ = |(o i).1.1 - c.1|)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    WordIsotopic (Coupon := Coupon)
      ((leftPart o c.1).map e ++
        (levelEnds (pairEnds a) (placed c (halfTurnedLegs a r (φ 0))) ++
          (rightPart o c.1).map e))
      ((leftPart o c.1).map e ++
        (levelEnds (pairEnds a) (placed c (halfTurnedLegs a r (φ 1))) ++
          (rightPart o c.1).map e))
      (levelWord (Sum.elim e (pairEnds a))
        (fun t => Sum.elim o (placed c (halfTurnedLegs a r (φ t)))) 0 1)
      ((levelWord (pairEnds a) (fun t => placed c (halfTurnedLegs a r (φ t))) 0 1).map
        (Slice.whisker · ((leftPart o c.1).map e) ((rightPart o c.1).map e))) := by
  refine wordIsotopic_levelWord_sumElim (o := o) (x₀ := c.1)
    (γ := fun t => placed c (halfTurnedLegs a r (φ t))) zero_le_one
    ((continuous_placed c).comp ((continuous_halfTurnedLegs a r).comp hφ)).continuousOn
    (fun t _ => isLevel_placed ho (isLevel_turningLegs hr one_pos one_pos _ _ _) fun i j => ?_)
    fun t _ => isBeside_of_lt (fun i h => ?_) fun i j => ?_
  · exact (mul_le_mul_of_nonneg_left (norm_turningLegs_le _ _ _ _ _ _ j) zero_le_four).trans_lt
      (by rw [abs_of_pos hr]; exact hn i)
  · have := hn i
    rw [hgap, h, sub_self, abs_zero] at this
    linarith
  · simp only [placed, Prod.fst_add, add_sub_cancel_left, ← hgap i, ← Real.norm_eq_abs]
    exact ((norm_fst_le _).trans ((norm_turningLegs_le _ _ _ _ _ _ j).trans
      (abs_of_pos hr).le)).trans_lt (by linarith [hn i])

/-- The ends of the legs before and after a half turn. -/
private theorem levelEnds_halfTurnedLegs (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    levelEnds (pairEnds a) (placed c (halfTurnedLegs a r 0)) = [a, a.flip] ∧
      levelEnds (pairEnds a) (placed c (halfTurnedLegs a r π)) = [a.flip, a] := by
  have hpl : ∀ φ, IsLevel (placed c (halfTurnedLegs a r φ)) := fun φ =>
    have h : IsLevel (halfTurnedLegs a r φ) := isLevel_turningLegs hr one_pos one_pos _ _ _
    ⟨fun _ _ e' => h.1 (add_left_cancel e'), h.2⟩
  constructor
  · rw [levelEnds, listing_eq_finRange (hpl _)]
    · simp [List.finRange_succ]
    · refine Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_one.2 ?_)
      simp [placed, halfTurnedLegs, turningLegs, polar]
      linarith
  · rw [levelEnds, listing_eq _ (hpl _) (l := [1, 0]) (by simp)
      (fun i => by fin_cases i <;> simp)
      (by simp [leftOf, placed, halfTurnedLegs, turningLegs, polar]; exact .inl (by linarith))]
    rfl

omit [Fintype ι] in
/-- Two legs near their point lie near it in `x`. -/
private theorem legs_near {o : Level ι} {c : ℝ × ℝ} {p q : ℝ × ℝ}
    (hp : ∀ i, 4 * ‖p‖ < ‖(o i).1 - c‖) (hq : ∀ i, 4 * ‖q‖ < ‖(o i).1 - c‖) :
    (∀ i, 4 * |p.1| < ‖(o i).1 - c‖ ∧ 4 * |q.1| < ‖(o i).1 - c‖) ∧
      ∀ i, 4 * ((p.1 - q.1) / 2) < ‖(o i).1 - c‖ := by
  have h₁ : |p.1| ≤ ‖p‖ := norm_fst_le p
  have h₂ : |q.1| ≤ ‖q‖ := norm_fst_le q
  exact ⟨fun i => ⟨by linarith [hp i], by linarith [hq i]⟩,
    fun i => by linarith [hp i, hq i, le_abs_self p.1, neg_abs_le q.1]⟩

end Legs

namespace Cluster

variable [Fintype ι] {e : ι → TangleEnd κ}

omit [Fintype ι] in
private theorem IsStandard.norm_sub {g : Event κ Coupon} {C : Cluster g ι} (h : C.IsStandard e)
    (i : ι) : ‖(C.others i).1 - C.centre‖ = |(C.others i).1.1 - C.centre.1| := by
  simp [Prod.norm_def, (h.others_axis i).1, h.centre_axis]

omit [Fintype ι] in
private theorem IsStandard.frameArg_others {g : Event κ Coupon} {C : Cluster g ι}
    (h : C.IsStandard e) (i : ι) : frameArg (e i) (C.others i).2 ≠ π := by
  rw [(h.others_axis i).2]
  exact frameArg_drawnFrame_ne_pi _

/-- The exchange of two legs among other points. -/
private abbrev legSwap : ι ⊕ Fin 2 ≃ ι ⊕ Fin 2 := Equiv.sumCongr (Equiv.refl ι) (Equiv.swap 0 1)

omit [Fintype ι] in
private theorem aboveLevel_swapMinimum (C : Cluster (Event.minimum (Coupon := Coupon) b) ι) :
    (C.swapMinimum a).aboveLevel = fun i => C.aboveLevel (legSwap i) := by
  funext i
  rcases i with i | j
  · rfl
  · revert j
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

omit [Fintype ι] in
private theorem aboveEnd_swapMinimum (a : TangleEnd κ) :
    aboveEnd e (Event.minimum (Coupon := Coupon) a) =
      fun i => aboveEnd e (Event.minimum (Coupon := Coupon) a.flip) (legSwap i) := by
  funext i
  rcases i with i | j
  · rfl
  · revert j
    exact Fin.forall_fin_two.2 ⟨(TangleEnd.flip_flip a).symm, rfl⟩

/-- The ends above do not depend on the numbering of the legs. -/
private theorem levelEnds_swapMinimum {C : Cluster (Event.minimum (Coupon := Coupon) a.flip) ι}
    (h : C.IsValid) : levelEnds (aboveEnd e (Event.minimum (Coupon := Coupon) a))
      (C.swapMinimum a).aboveLevel = levelEnds (aboveEnd e _) C.aboveLevel := by
  rw [aboveLevel_swapMinimum, aboveEnd_swapMinimum]
  exact levelEnds_comp _ legSwap h.isLevel_aboveLevel

omit [Fintype ι] in
private theorem belowLevel_swapMaximum (C : Cluster (Event.maximum (Coupon := Coupon) b) ι) :
    (C.swapMaximum a).belowLevel = fun i => C.belowLevel (legSwap i) := by
  funext i
  rcases i with i | j
  · rfl
  · revert j
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

omit [Fintype ι] in
private theorem belowEnd_swapMaximum (a : TangleEnd κ) :
    belowEnd e (Event.maximum (Coupon := Coupon) a) =
      fun i => belowEnd e (Event.maximum (Coupon := Coupon) a.flip) (legSwap i) := by
  funext i
  rcases i with i | j
  · rfl
  · revert j
    exact Fin.forall_fin_two.2 ⟨(TangleEnd.flip_flip a).symm, rfl⟩

/-- The ends below do not depend on the numbering of the legs. -/
private theorem levelEnds_swapMaximum {C : Cluster (Event.maximum (Coupon := Coupon) a.flip) ι}
    (h : C.IsValid) : levelEnds (belowEnd e (Event.maximum (Coupon := Coupon) a))
      (C.swapMaximum a).belowLevel = levelEnds (belowEnd e _) C.belowLevel := by
  rw [belowLevel_swapMaximum, belowEnd_swapMaximum]
  exact levelEnds_comp _ legSwap h.isLevel_belowLevel

private theorem exists_isWord_swapMinimum_standard
    {D : Cluster (Event.minimum (Coupon := Coupon) a.flip) ι} (h : D.IsStandard e) :
    ∃ w, (D.swapMinimum a).IsWord e w ∧
      WordIsotopic (levelEnds (belowEnd e _) (D.swapMinimum a).belowLevel)
        (levelEnds (aboveEnd e _) (D.swapMinimum a).aboveLevel) w (D.paddedWord e) := by
  set x := (D.above ⟨1, Nat.one_lt_two⟩).1.1
  set y := (D.above ⟨0, Nat.two_pos⟩).1.1
  set r := (x - y) / 2
  have hxy : y < x := h.strictMono_above (show (⟨0, Nat.two_pos⟩ :
    Fin (Event.minimum (Coupon := Coupon) a.flip).tgt.length) < ⟨1, Nat.one_lt_two⟩ from
      Nat.one_pos)
  have hr : 0 < r := by simp only [r]; linarith
  obtain ⟨hn, hnr⟩ := legs_near (fun i => h.near_above i ⟨1, Nat.one_lt_two⟩)
    fun i => h.near_above i ⟨0, Nat.two_pos⟩
  let η₁ : ℝ → Cluster (Event.minimum (Coupon := Coupon) a) ι :=
    fun s => (D.others, D.centre, D.below, shiftedLegs a x y s)
  let η₂ : ℝ → Cluster (Event.minimum (Coupon := Coupon) a) ι :=
    fun s => (D.others, D.centre, D.below, halfTurnedLegs a r (π * (1 - s)))
  have hv₁ : ∀ s ∈ Icc (0 : ℝ) 1, (η₁ s).IsValid := fun s hs =>
    ⟨h.isLevel_others, h.ne_centre, fun _ j => j.elim0,
      fun i j => norm_shiftedLegs_lt hs (hn i).1 (hn i).2 j, isTurn_shiftedLegs hxy s⟩
  have hv₂ : ∀ s, (η₂ s).IsValid := fun s =>
    ⟨h.isLevel_others, h.ne_centre, fun _ j => j.elim0,
      fun i j => (mul_le_mul_of_nonneg_left ((norm_turningLegs_le _ _ _ _ _ _ j).trans
        (abs_of_pos hr).le) zero_le_four).trans_lt (hnr i), isTurn_halfTurnedLegs a hr _⟩
  have hc₁ : Continuous η₁ := continuous_const.prodMk (continuous_const.prodMk
    (continuous_const.prodMk (continuous_shiftedLegs a x y)))
  have hc₂ : Continuous η₂ := continuous_const.prodMk (continuous_const.prodMk
    (continuous_const.prodMk ((continuous_halfTurnedLegs a r).comp (by fun_prop))))
  have hend : (η₂ 1).IsStandard e := by
    refine ⟨hv₂ 1, h.others_axis, h.centre_axis, fun j => j.elim0, ?_, fun j => j.elim0,
      Fin.strictMono_iff_lt_succ.2 ?_⟩
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
        simp [η₂, above, halfTurnedLegs, turningLegs, polar_zero, polar_drawnAngle, Event.tgt]
    · refine Fin.forall_fin_one.2 ?_
      simp [η₂, above, halfTurnedLegs, turningLegs, polar_zero]
      exact hr
  have h01 : η₁ 1 = η₂ 0 := by
    simp only [η₁, η₂, sub_zero, mul_one, shiftedLegs_one, r]
  obtain ⟨v, hv, hvi⟩ := IsWord.exists_of_path hc₁.continuousOn hv₁ (e := e)
    (w := _) (h01 ▸ (⟨η₂, hc₂.continuousOn, fun s _ => hv₂ s, rfl, hend, rfl⟩ :
      (η₂ 0).IsWord e _))
  have h10 : η₁ 0 = D.swapMinimum a := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))) <;>
      simp [η₁, swapMinimum, shiftedLegs, x, y] <;>
      exact Prod.ext (Prod.ext rfl (h.above_axis _).1.symm)
        ((h.above_axis _).2.trans (by simp [Event.tgt])).symm
  rw [h10] at hv hvi
  refine ⟨v, hv, hvi.trans ?_⟩
  have hB₀ : WordIsotopic (Coupon := Coupon) (D.leftEnds e ++ [] ++ D.rightEnds e)
      (D.leftEnds e ++ [] ++ D.rightEnds e)
      (levelWord (belowEnd e (Event.minimum (Coupon := Coupon) a))
        (fun _ => D.belowLevel) 0 1) [] :=
    (wordIsotopic_nil_of_const (isLevelWord_levelWord (zero_le_one' ℝ) continuousOn_const
      fun _ _ => h.toIsValid.isLevel_belowLevel) h.toIsValid.isLevel_belowLevel
      fun _ _ => rfl).cast h.levelEnds_belowLevel h.levelEnds_belowLevel
  have hS := wordIsotopic_shiftedLegs (Coupon := Coupon) (a := a) h.isLevel_others
    h.frameArg_others h.norm_sub h.ne_centre hxy hn (φ := fun s => 1 - s) (by fun_prop)
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hH := wordIsotopic_halfTurnedLegs (Coupon := Coupon) (e := e) (a := a) h.isLevel_others hr
    hnr h.norm_sub (c := D.centre) (φ := fun s => π * s) (by fun_prop)
  have hF := (wordIsotopic_cup_halfTurnedLegs (Coupon := Coupon) D.centre a hr).whisker
    (D.leftEnds e) (D.rightEnds e)
  have eE : aboveEnd e (Event.minimum (Coupon := Coupon) a) = Sum.elim e (pairEnds a) :=
    congrArg (Sum.elim e) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have e₂ : (fun s => (η₂ (1 - s)).aboveLevel) =
      fun t => Sum.elim D.others (placed D.centre (halfTurnedLegs a r (π * t))) :=
    funext fun s => by
      show Sum.elim D.others (placed D.centre (halfTurnedLegs a r (π * (1 - (1 - s))))) = _
      rw [sub_sub_cancel]
  simp only [mul_zero, mul_one, (levelEnds_halfTurnedLegs (a := a) D.centre hr).1,
    (levelEnds_halfTurnedLegs (a := a) D.centre hr).2] at hH
  have eL : (leftPart D.others D.centre.1).map e = D.leftEnds e := rfl
  have eR : (rightPart D.others D.centre.1).map e = D.rightEnds e := rfl
  rw [eL, eR] at hH hS
  have hcup : IsPath (Coupon := Coupon) (D.leftEnds e ++ D.rightEnds e)
      [⟨D.leftEnds e, .cup a, D.rightEnds e⟩]
      (D.leftEnds e ++ ([a, a.flip] ++ D.rightEnds e)) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append] at hF hB₀
  have k₂ := (hH.appendLeft hcup).trans hF
  have k := hB₀.append ((hB₀.append k₂).append hS)
  have hw₂ : (η₂ 1).paddedWord e = [⟨D.leftEnds e, .cup a, D.rightEnds e⟩] := by
    rw [paddedWord, show (η₂ 1).leftEnds e = D.leftEnds e from rfl,
      show (η₂ 1).rightEnds e = D.rightEnds e from rfl]
    simp [Event.drawnWord, Slice.whisker]
  have eS : levelEnds (aboveEnd e _) (D.swapMinimum a).aboveLevel =
      D.leftEnds e ++ [a.flip, a] ++ D.rightEnds e := by
    rw [levelEnds_swapMinimum h.toIsValid, h.levelEnds_aboveLevel]
    simp [Event.tgt]
  refine WordIsotopic.cast (s := D.leftEnds e ++ [] ++ D.rightEnds e)
    (t := D.leftEnds e ++ [a.flip, a] ++ D.rightEnds e) ?_ h.levelEnds_belowLevel.symm eS.symm
  erw [e₂, hw₂, eE]
  simp only [paddedWord, Event.drawnWord, List.map_cons, List.map_nil, Slice.whisker,
    List.append_nil, List.nil_append, List.append_assoc] at k ⊢
  exact k

/-- A word of a minimum with its legs numbered the other way gives a word of the minimum. -/
theorem IsWord.exists_of_swapMinimum {C : Cluster (Event.minimum (Coupon := Coupon) a) ι}
    {w : List (Slice κ Coupon)} (hw : (C.swapMinimum a.flip).IsWord e w) :
    ∃ w', C.IsWord e w' ∧ WordIsotopic (levelEnds (belowEnd e _) C.belowLevel)
      (levelEnds (aboveEnd e _) C.aboveLevel) w' w := by
  obtain ⟨γ, hγ, hv, h0, hstd, rfl⟩ := hw
  have hc : Continuous fun D : Cluster (Event.minimum (Coupon := Coupon) a.flip) ι =>
      D.swapMinimum a := by
    have hs : Continuous fun D : Cluster (Event.minimum (Coupon := Coupon) a.flip) ι => D.above :=
      (continuous_snd.comp continuous_snd).comp continuous_snd
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (((continuous_fst.comp continuous_snd).comp continuous_snd).prodMk
        (continuous_pi (Fin.forall_fin_two.2 ⟨(continuous_apply
          (⟨1, Nat.one_lt_two⟩ : Fin (Event.minimum (Coupon := Coupon) a.flip).tgt.length)).comp hs,
          (continuous_apply
          (⟨0, Nat.two_pos⟩ : Fin (Event.minimum (Coupon := Coupon) a.flip).tgt.length)).comp
            hs⟩))))
  have hγ' : ContinuousOn (fun s => (γ s).swapMinimum a) (Icc 0 1) := hc.comp_continuousOn hγ
  have hC : (γ 0).swapMinimum a = C := by rw [h0, swapMinimum_swapMinimum]
  obtain ⟨v, hv₁, hvi⟩ := exists_isWord_swapMinimum_standard hstd
  obtain ⟨w', hw', hi⟩ := IsWord.exists_of_path hγ' (fun s hs => (hv s hs).swapMinimum) hv₁
  simp only [hC] at hw' hi
  refine ⟨w', hw', hi.trans ?_⟩
  have hm : MapsTo (fun s => (1 : ℝ) - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hb := (isPath_levelWord (Coupon := Coupon) (e := belowEnd e (Event.minimum a))
    zero_le_one (continuous_belowLevel.comp_continuousOn hγ')
    fun s hs => (hv s hs).swapMinimum.isLevel_belowLevel)
  have ha := isPath_levelWord (Coupon := Coupon) (e := aboveEnd e (Event.minimum a))
    zero_le_one ((continuous_aboveLevel.comp_continuousOn hγ').comp (by fun_prop) hm)
    fun s hs => (hv _ (hm hs)).swapMinimum.isLevel_aboveLevel
  have hcont : ContinuousOn (fun s => (γ (1 - s)).aboveLevel) (Icc 0 1) :=
    (continuous_aboveLevel.comp_continuousOn hγ).comp (by fun_prop) hm
  have hr := wordIsotopic_levelWord_relabel (Coupon := Coupon)
    (aboveEnd e (Event.minimum (Coupon := Coupon) a.flip)) legSwap zero_le_one hcont
    fun s hs => (hv _ (hm hs)).isLevel_aboveLevel
  simp only [Function.comp_apply, sub_zero, sub_self, hC] at hb ha hr
  rw [h0] at hr
  have e₃ : (fun s => ((γ (1 - s)).swapMinimum a).aboveLevel) =
      fun s i => (γ (1 - s)).aboveLevel (legSwap i) := funext fun s => aboveLevel_swapMinimum _
  have heC : levelEnds (aboveEnd e _) C.aboveLevel =
      levelEnds (aboveEnd e _) (C.swapMinimum a.flip).aboveLevel := by
    have := levelEnds_swapMinimum (e := e) (h0 ▸ hv 0 (left_mem_Icc.2 zero_le_one) :
      (C.swapMinimum a.flip).IsValid)
    rwa [swapMinimum_swapMinimum] at this
  rw [← levelEnds_swapMinimum hstd.toIsValid, ← heC] at hr
  refine ((hvi.appendLeft hb).appendRight ha).trans ?_
  have hp := hb.append hstd.isPath_paddedWord
  rw [← levelEnds_swapMinimum hstd.toIsValid] at hp
  simp only [Function.comp_def]
  erw [e₃, aboveEnd_swapMinimum] at *
  exact hr.appendLeft hp

/-- A drawn minimum with its first leg on the right has the padded minimum of the opposite end as
a word. -/
theorem IsDrawn.exists_isWord_minimum_flip
    {C : Cluster (Event.minimum (Coupon := Coupon) a) ι} (hC : C.IsDrawn e)
    (h : (C.above ⟨1, Nat.one_lt_two⟩).1.1 < (C.above ⟨0, Nat.two_pos⟩).1.1) :
    ∃ w, C.IsWord e w ∧ WordIsotopic (levelEnds (belowEnd e _) C.belowLevel)
      (levelEnds (aboveEnd e _) C.aboveLevel) w
      [⟨C.leftEnds e, .cup a.flip, C.rightEnds e⟩] := by
  have hd : (C.swapMinimum a.flip).IsDrawn e :=
    ⟨hC.toIsValid.swapMinimum, hC.others_left, hC.others_x, fun _ j => j.elim0,
      fun i => Fin.forall_fin_two.2 ⟨hC.above_x i _, hC.above_x i _⟩, hC.centre_x,
      fun j => j.elim0, Fin.forall_fin_two.2 ⟨hC.above_left ⟨1, Nat.one_lt_two⟩,
        show bif a.flip.flip.2 then (C.above ⟨0, Nat.two_pos⟩).2.1 < 0
          else 0 < (C.above ⟨0, Nat.two_pos⟩).2.1 by
          rw [TangleEnd.flip_flip]; exact hC.above_left ⟨0, Nat.two_pos⟩⟩⟩
  obtain ⟨w, hw, hi⟩ := hd.exists_isWord (fun j => j.elim0)
    (Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_one.2 h))
  obtain ⟨w', hw', hi'⟩ := hw.exists_of_swapMinimum
  have heC := levelEnds_swapMinimum (e := e) hd.toIsValid
  rw [swapMinimum_swapMinimum] at heC
  rw [← heC] at hi
  refine ⟨w', hw', (hi'.trans hi).trans ?_⟩
  have hp := hi.isPath_right
  simp only [paddedWord, Event.drawnWord, List.map_cons, List.map_nil, Slice.whisker,
    List.append_nil, List.nil_append] at hp ⊢
  exact .refl hp

private theorem exists_isWord_swapMaximum_standard
    {D : Cluster (Event.maximum (Coupon := Coupon) a.flip) ι} (h : D.IsStandard e) :
    ∃ w, (D.swapMaximum a).IsWord e w ∧
      WordIsotopic (levelEnds (belowEnd e _) (D.swapMaximum a).belowLevel)
        (levelEnds (aboveEnd e _) (D.swapMaximum a).aboveLevel) w (D.paddedWord e) := by
  set x := (D.below ⟨1, Nat.one_lt_two⟩).1.1
  set y := (D.below ⟨0, Nat.two_pos⟩).1.1
  set r := (x - y) / 2
  have hxy : y < x := h.strictMono_below (show (⟨0, Nat.two_pos⟩ :
    Fin (Event.maximum (Coupon := Coupon) a.flip).src.length) < ⟨1, Nat.one_lt_two⟩ from
      Nat.one_pos)
  have hr : 0 < r := by simp only [r]; linarith
  obtain ⟨hn, hnr⟩ := legs_near (fun i => h.near_below i ⟨1, Nat.one_lt_two⟩)
    fun i => h.near_below i ⟨0, Nat.two_pos⟩
  let η₁ : ℝ → Cluster (Event.maximum (Coupon := Coupon) a) ι :=
    fun s => (D.others, D.centre, shiftedLegs a x y s, D.above)
  let η₂ : ℝ → Cluster (Event.maximum (Coupon := Coupon) a) ι :=
    fun s => (D.others, D.centre, halfTurnedLegs a r (π * (1 - s)), D.above)
  have hv₁ : ∀ s ∈ Icc (0 : ℝ) 1, (η₁ s).IsValid := fun s hs =>
    ⟨h.isLevel_others, h.ne_centre, fun i j => norm_shiftedLegs_lt hs (hn i).1 (hn i).2 j,
      fun _ j => j.elim0, isTurn_shiftedLegs hxy s⟩
  have hv₂ : ∀ s, (η₂ s).IsValid := fun s =>
    ⟨h.isLevel_others, h.ne_centre,
      fun i j => (mul_le_mul_of_nonneg_left ((norm_turningLegs_le _ _ _ _ _ _ j).trans
        (abs_of_pos hr).le) zero_le_four).trans_lt (hnr i), fun _ j => j.elim0,
      isTurn_halfTurnedLegs a hr _⟩
  have hc₁ : Continuous η₁ := continuous_const.prodMk (continuous_const.prodMk
    ((continuous_shiftedLegs a x y).prodMk continuous_const))
  have hc₂ : Continuous η₂ := continuous_const.prodMk (continuous_const.prodMk
    (((continuous_halfTurnedLegs a r).comp (by fun_prop)).prodMk continuous_const))
  have hend : (η₂ 1).IsStandard e := by
    refine ⟨hv₂ 1, h.others_axis, h.centre_axis, ?_, fun j => j.elim0,
      Fin.strictMono_iff_lt_succ.2 ?_, fun j => j.elim0⟩
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
        simp [η₂, below, halfTurnedLegs, turningLegs, polar_zero, polar_drawnAngle, Event.src]
    · refine Fin.forall_fin_one.2 ?_
      simp [η₂, below, halfTurnedLegs, turningLegs, polar_zero]
      exact hr
  have h01 : η₁ 1 = η₂ 0 := by
    simp only [η₁, η₂, sub_zero, mul_one, shiftedLegs_one, r]
  obtain ⟨v, hv, hvi⟩ := IsWord.exists_of_path hc₁.continuousOn hv₁ (e := e)
    (w := _) (h01 ▸ (⟨η₂, hc₂.continuousOn, fun s _ => hv₂ s, rfl, hend, rfl⟩ :
      (η₂ 0).IsWord e _))
  have h10 : η₁ 0 = D.swapMaximum a := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) rfl)) <;>
      simp [η₁, swapMaximum, shiftedLegs, x, y] <;>
      exact Prod.ext (Prod.ext rfl (h.below_axis _).1.symm)
        ((h.below_axis _).2.trans (by simp [Event.src])).symm
  rw [h10] at hv hvi
  refine ⟨v, hv, hvi.trans ?_⟩
  have hB₀ : WordIsotopic (Coupon := Coupon) (D.leftEnds e ++ [] ++ D.rightEnds e)
      (D.leftEnds e ++ [] ++ D.rightEnds e)
      (levelWord (aboveEnd e (Event.maximum (Coupon := Coupon) a))
        (fun _ => D.aboveLevel) 0 1) [] :=
    (wordIsotopic_nil_of_const (isLevelWord_levelWord (zero_le_one' ℝ) continuousOn_const
      fun _ _ => h.toIsValid.isLevel_aboveLevel) h.toIsValid.isLevel_aboveLevel
      fun _ _ => rfl).cast h.levelEnds_aboveLevel h.levelEnds_aboveLevel
  have hS := wordIsotopic_shiftedLegs (Coupon := Coupon) (a := a) h.isLevel_others
    h.frameArg_others h.norm_sub h.ne_centre hxy hn (φ := fun s => s) (by fun_prop)
    fun s hs => hs
  have hH := wordIsotopic_halfTurnedLegs (Coupon := Coupon) (e := e) (a := a) h.isLevel_others hr
    hnr h.norm_sub (c := D.centre) (φ := fun s => π * (1 - s)) (by fun_prop)
  have hF := (wordIsotopic_halfTurnedLegs_cap (Coupon := Coupon) D.centre a hr).whisker
    (D.leftEnds e) (D.rightEnds e)
  have eE : belowEnd e (Event.maximum (Coupon := Coupon) a) = Sum.elim e (pairEnds a) :=
    congrArg (Sum.elim e) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  simp only [sub_zero, sub_self, mul_zero, mul_one,
    (levelEnds_halfTurnedLegs (a := a) D.centre hr).1,
    (levelEnds_halfTurnedLegs (a := a) D.centre hr).2] at hH
  have eL : (leftPart D.others D.centre.1).map e = D.leftEnds e := rfl
  have eR : (rightPart D.others D.centre.1).map e = D.rightEnds e := rfl
  rw [eL, eR] at hH hS
  have hcap : IsPath (Coupon := Coupon) (D.leftEnds e ++ ([a, a.flip] ++ D.rightEnds e))
      [⟨D.leftEnds e, .cap a, D.rightEnds e⟩] (D.leftEnds e ++ D.rightEnds e) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  simp only [List.map_cons, List.map_append, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append] at hF hB₀
  have k₂ := (hH.appendRight hcap).trans hF
  have k := hS.append ((k₂.append hB₀).append hB₀)
  have hw₂ : (η₂ 1).paddedWord e = [⟨D.leftEnds e, .cap a, D.rightEnds e⟩] := by
    rw [paddedWord, show (η₂ 1).leftEnds e = D.leftEnds e from rfl,
      show (η₂ 1).rightEnds e = D.rightEnds e from rfl]
    simp [Event.drawnWord, Slice.whisker]
  have eS : levelEnds (belowEnd e _) (D.swapMaximum a).belowLevel =
      D.leftEnds e ++ [a.flip, a] ++ D.rightEnds e := by
    rw [levelEnds_swapMaximum h.toIsValid, h.levelEnds_belowLevel]
    simp [Event.src]
  refine WordIsotopic.cast (s := D.leftEnds e ++ [a.flip, a] ++ D.rightEnds e)
    (t := D.leftEnds e ++ [] ++ D.rightEnds e) ?_ eS.symm h.levelEnds_aboveLevel.symm
  erw [hw₂, eE]
  simp only [paddedWord, Event.drawnWord, List.map_cons, List.map_nil, Slice.whisker,
    List.append_nil, List.nil_append, List.append_assoc] at k ⊢
  exact k

/-- A word of a maximum with its legs numbered the other way gives a word of the maximum. -/
theorem IsWord.exists_of_swapMaximum {C : Cluster (Event.maximum (Coupon := Coupon) a) ι}
    {w : List (Slice κ Coupon)} (hw : (C.swapMaximum a.flip).IsWord e w) :
    ∃ w', C.IsWord e w' ∧ WordIsotopic (levelEnds (belowEnd e _) C.belowLevel)
      (levelEnds (aboveEnd e _) C.aboveLevel) w' w := by
  obtain ⟨γ, hγ, hv, h0, hstd, rfl⟩ := hw
  have hc : Continuous fun D : Cluster (Event.maximum (Coupon := Coupon) a.flip) ι =>
      D.swapMaximum a := by
    have hs : Continuous fun D : Cluster (Event.maximum (Coupon := Coupon) a.flip) ι => D.below :=
      (continuous_fst.comp continuous_snd).comp continuous_snd
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_pi (Fin.forall_fin_two.2 ⟨(continuous_apply
          (⟨1, Nat.one_lt_two⟩ : Fin (Event.maximum (Coupon := Coupon) a.flip).src.length)).comp hs,
          (continuous_apply
          (⟨0, Nat.two_pos⟩ : Fin (Event.maximum (Coupon := Coupon) a.flip).src.length)).comp
            hs⟩)).prodMk ((continuous_snd.comp continuous_snd).comp continuous_snd)))
  have hγ' : ContinuousOn (fun s => (γ s).swapMaximum a) (Icc 0 1) := hc.comp_continuousOn hγ
  have hC : (γ 0).swapMaximum a = C := by rw [h0, swapMaximum_swapMaximum]
  obtain ⟨v, hv₁, hvi⟩ := exists_isWord_swapMaximum_standard hstd
  obtain ⟨w', hw', hi⟩ := IsWord.exists_of_path hγ' (fun s hs => (hv s hs).swapMaximum) hv₁
  simp only [hC] at hw' hi
  refine ⟨w', hw', hi.trans ?_⟩
  have hm : MapsTo (fun s => (1 : ℝ) - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hb := isPath_levelWord (Coupon := Coupon) (e := belowEnd e (Event.maximum a))
    zero_le_one (continuous_belowLevel.comp_continuousOn hγ')
    fun s hs => (hv s hs).swapMaximum.isLevel_belowLevel
  have ha := isPath_levelWord (Coupon := Coupon) (e := aboveEnd e (Event.maximum a))
    zero_le_one ((continuous_aboveLevel.comp_continuousOn hγ').comp (by fun_prop) hm)
    fun s hs => (hv _ (hm hs)).swapMaximum.isLevel_aboveLevel
  have hr := wordIsotopic_levelWord_relabel (Coupon := Coupon)
    (belowEnd e (Event.maximum (Coupon := Coupon) a.flip)) legSwap zero_le_one
    (continuous_belowLevel.comp_continuousOn hγ) fun s hs => (hv s hs).isLevel_belowLevel
  simp only [Function.comp_apply, sub_zero, sub_self, hC] at hb ha hr
  rw [h0] at hr
  have e₃ : (fun s => ((γ s).swapMaximum a).belowLevel) =
      fun s i => (γ s).belowLevel (legSwap i) := funext fun s => belowLevel_swapMaximum _
  have heC : levelEnds (belowEnd e _) C.belowLevel =
      levelEnds (belowEnd e _) (C.swapMaximum a.flip).belowLevel := by
    have := levelEnds_swapMaximum (e := e) (h0 ▸ hv 0 (left_mem_Icc.2 zero_le_one) :
      (C.swapMaximum a.flip).IsValid)
    rwa [swapMaximum_swapMaximum] at this
  rw [← levelEnds_swapMaximum hstd.toIsValid, ← heC] at hr
  refine ((hvi.appendLeft hb).appendRight ha).trans ?_
  have hp := hstd.isPath_paddedWord
  rw [← levelEnds_swapMaximum hstd.toIsValid] at hp
  simp only [Function.comp_def] at *
  erw [e₃, belowEnd_swapMaximum] at *
  exact (hr.appendRight hp).appendRight ha

/-- A drawn maximum with its first leg on the right has the padded maximum of the opposite end as
a word. -/
theorem IsDrawn.exists_isWord_maximum_flip
    {C : Cluster (Event.maximum (Coupon := Coupon) a) ι} (hC : C.IsDrawn e)
    (h : (C.below ⟨1, Nat.one_lt_two⟩).1.1 < (C.below ⟨0, Nat.two_pos⟩).1.1) :
    ∃ w, C.IsWord e w ∧ WordIsotopic (levelEnds (belowEnd e _) C.belowLevel)
      (levelEnds (aboveEnd e _) C.aboveLevel) w
      [⟨C.leftEnds e, .cap a.flip, C.rightEnds e⟩] := by
  have hd : (C.swapMaximum a.flip).IsDrawn e :=
    ⟨hC.toIsValid.swapMaximum, hC.others_left, hC.others_x,
      fun i => Fin.forall_fin_two.2 ⟨hC.below_x i _, hC.below_x i _⟩, fun _ j => j.elim0,
      hC.centre_x, Fin.forall_fin_two.2 ⟨hC.below_left ⟨1, Nat.one_lt_two⟩,
        show bif a.flip.flip.2 then (C.below ⟨0, Nat.two_pos⟩).2.1 < 0
          else 0 < (C.below ⟨0, Nat.two_pos⟩).2.1 by
          rw [TangleEnd.flip_flip]; exact hC.below_left ⟨0, Nat.two_pos⟩⟩, fun j => j.elim0⟩
  obtain ⟨w, hw, hi⟩ := hd.exists_isWord (Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_one.2 h))
    (fun j => j.elim0)
  obtain ⟨w', hw', hi'⟩ := hw.exists_of_swapMaximum
  have heC := levelEnds_swapMaximum (e := e) hd.toIsValid
  rw [swapMaximum_swapMaximum] at heC
  rw [← heC] at hi
  refine ⟨w', hw', (hi'.trans hi).trans ?_⟩
  have hp := hi.isPath_right
  simp only [paddedWord, Event.drawnWord, List.map_cons, List.map_nil, Slice.whisker,
    List.append_nil, List.nil_append] at hp ⊢
  exact .refl hp

end Cluster

end Canon.Skein.RibbonLevel

end
