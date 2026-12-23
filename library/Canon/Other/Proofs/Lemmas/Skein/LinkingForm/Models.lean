import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels

/-!
# Zones around the centres of the local models

The smoothings leave a horizontal square about the centre, and the crossing leaves this square
with the upper strand added, along the two axes only.
-/

noncomputable section

open Set

namespace Canon.Skein.LinkingForm

/-- The horizontal square about the centre with corners on the axes. -/
def square : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 0| + |p 1| ≤ 3 / 4 ∧ p 2 = 0}

/-- The slab over the square up to the height of the upper strand. -/
def slab : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| + |p 1| ≤ 3 / 4 ∧ p 2 ∈ Icc (0 : ℝ) (1 / 16)}

/-- The square with the part of the upper strand over it. -/
def crossingZone : Set (EuclideanSpace ℝ (Fin 3)) :=
  square ∪ {p | p 1 = 0 ∧ p 2 = bend (p 0 ^ 2) ∧ |p 0| ≤ 3 / 4}

/-- An open window around the zones. -/
def innerWindow : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| + |p 1| < 7 / 8 ∧ |p 2| < 1 / 2}

/-- The parts of the two horizontal axes in the cube outside the square. -/
def axesOutside : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ ((p 1 = 0 ∧ 3 / 4 < |p 0| ∧ |p 0| < 1) ∨
    (p 0 = 0 ∧ 3 / 4 < |p 1| ∧ |p 1| < 1))}

lemma convex_square : Convex ℝ square := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, by simp [hp.2, hq.2]⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 := abs_add_le (a * p 0) (b * q 0)
  have h1 := abs_add_le (a * p 1) (b * q 1)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1
  nlinarith [mul_le_mul_of_nonneg_left hp.1 ha, mul_le_mul_of_nonneg_left hq.1 hb]

lemma convex_slab : Convex ℝ slab := by
  intro p hp q hq a b ha hb hab
  simp only [slab, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc]
  have h0 := abs_add_le (a * p 0) (b * q 0)
  have h1 := abs_add_le (a * p 1) (b * q 1)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hp.1 ha, mul_le_mul_of_nonneg_left hq.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hp.2.1 ha, mul_le_mul_of_nonneg_left hq.2.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hp.2.2 ha, mul_le_mul_of_nonneg_left hq.2.2 hb]

lemma square_subset_slab : square ⊆ slab := fun _ h => ⟨h.1, by simp [h.2]⟩

lemma square_subset_crossingZone : square ⊆ crossingZone := subset_union_left

lemma crossingZone_subset_slab : crossingZone ⊆ slab := by
  rintro p (h | ⟨h1, h2, h0⟩)
  · exact square_subset_slab h
  · exact ⟨by simpa [h1] using h0, h2 ▸ ⟨bend_nonneg _, bend_le _⟩⟩

lemma slab_subset_innerWindow : slab ⊆ innerWindow := fun p h =>
  ⟨by linarith [h.1], by rw [abs_of_nonneg h.2.1]; linarith [h.2.2]⟩

lemma innerWindow_subset_modelBox : innerWindow ⊆ modelBox := fun p h => by
  rw [show p = modelPoint (p 0) (p 1) (p 2) from eq_modelPoint_iff.2 ⟨rfl, rfl, rfl⟩,
    modelPoint_mem_modelBox]
  exact ⟨by linarith [h.1, abs_nonneg (p 1)], by linarith [h.1, abs_nonneg (p 0)],
    by linarith [h.2]⟩

lemma isOpen_innerWindow : IsOpen innerWindow :=
  (isOpen_lt (show Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0| + |p 1| by fun_prop)
    continuous_const).inter
    (isOpen_lt (show Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 by fun_prop).abs continuous_const)

lemma isCompact_slab : IsCompact slab := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le (show Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0| + |p 1| by fun_prop)
      continuous_const).inter (isClosed_Icc.preimage
        (show Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 by fun_prop)))
    ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset
      fun p hp => ?_)
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  have := abs_nonneg (p 0)
  have := abs_nonneg (p 1)
  rw [abs_of_nonneg hp.2.1]
  nlinarith [hp.1, hp.2.1, hp.2.2]

lemma isClosed_square : IsClosed square :=
  (isClosed_le (show Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0| + |p 1| by fun_prop)
    continuous_const).inter
    (isClosed_eq (show Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 by fun_prop) continuous_const)

lemma isCompact_square : IsCompact square :=
  isCompact_slab.of_isClosed_subset isClosed_square square_subset_slab

lemma isCompact_crossingZone : IsCompact crossingZone :=
  isCompact_slab.of_isClosed_subset (isClosed_square.union
    ((isClosed_eq (show Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 by fun_prop)
      continuous_const).inter
      ((isClosed_eq (show Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 by fun_prop)
        (show Continuous fun p : EuclideanSpace ℝ (Fin 3) => bend (p 0 ^ 2) by fun_prop)).inter
        (isClosed_le (show Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0| by fun_prop)
          continuous_const))))
    crossingZone_subset_slab

lemma axesOutside_subset_modelBox : axesOutside ⊆ modelBox := fun p h => by
  rw [show p = modelPoint (p 0) (p 1) (p 2) from eq_modelPoint_iff.2 ⟨rfl, rfl, rfl⟩,
    modelPoint_mem_modelBox, h.1]
  rcases h.2 with ⟨h1, -, h0⟩ | ⟨h0, -, h1⟩ <;> simp_all

lemma disjoint_axesOutside_slab : Disjoint axesOutside slab := by
  rw [Set.disjoint_left]
  rintro p ⟨-, ⟨h1, h, -⟩ | ⟨h0, h, -⟩⟩ hp
  · linarith [hp.1, abs_nonneg (p 1)]
  · linarith [hp.1, abs_nonneg (p 0)]

lemma abs_add_abs_le_of_sq {x y : ℝ} (h₁ : (x + y) ^ 2 ≤ 9 / 16) (h₂ : (x - y) ^ 2 ≤ 9 / 16) :
    |x| + |y| ≤ 3 / 4 := by
  have a₁ := abs_le.1 (abs_le_of_sq_le_sq (a := x + y) (b := (3 / 4 : ℝ)) (by linarith)
    (by norm_num))
  have a₂ := abs_le.1 (abs_le_of_sq_le_sq (a := x - y) (b := (3 / 4 : ℝ)) (by linarith)
    (by norm_num))
  rcases abs_choice x with hx | hx <;> rcases abs_choice y with hy | hy <;> rw [hx, hy] <;>
    linarith

/-- On the A-smoothing either the coordinates are small or one of them is zero. -/
lemma smoothingModelA_cases {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ smoothingModelA) :
    |p 0| + |p 1| ≤ 3 / 4 ∨ p 0 = 0 ∨ p 1 = 0 := by
  obtain ⟨h, -⟩ := hp
  rcases lt_or_ge ((p 0 + p 1) ^ 2) (1 / 4) with hw | hw
  · refine .inl (abs_add_abs_le_of_sq ?_ ?_)
    · nlinarith
    · nlinarith [bend_le ((p 0 + p 1) ^ 2)]
  · rw [bend_eq_zero hw, neg_zero] at h
    exact .inr (mul_eq_zero.1 h)

lemma mem_smoothingModelA_of_mem_axes {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ axesOutside) :
    p ∈ smoothingModelA := by
  obtain ⟨h2, ⟨h1, h, -⟩ | ⟨h0, h, -⟩⟩ := hp
  · refine ⟨?_, h2⟩
    rw [h1, add_zero, bend_eq_zero (by nlinarith [sq_abs (p 0)])]
    simp
  · refine ⟨?_, h2⟩
    rw [h0, zero_add, bend_eq_zero (by nlinarith [sq_abs (p 1)])]
    simp

lemma smoothingModelA_diff (Q : Set (EuclideanSpace ℝ (Fin 3))) (hQ : square ⊆ Q)
    (hQ' : Q ⊆ slab) : (smoothingModelA ∩ modelBox) \ Q = axesOutside := by
  ext p
  constructor
  · rintro ⟨⟨hp, hbox⟩, hpQ⟩
    have hl : 3 / 4 < |p 0| + |p 1| := not_le.1 fun h => hpQ (hQ ⟨h, hp.2⟩)
    rcases smoothingModelA_cases hp with h | h | h
    · linarith
    · exact ⟨hp.2, .inr ⟨h, by simpa [h] using hl, hbox 1⟩⟩
    · exact ⟨hp.2, .inl ⟨h, by simpa [h] using hl, hbox 0⟩⟩
  · exact fun hp => ⟨⟨mem_smoothingModelA_of_mem_axes hp, axesOutside_subset_modelBox hp⟩,
      fun h => disjoint_axesOutside_slab.notMem_of_mem_left hp (hQ' h)⟩

lemma smoothingModelB_diff (Q : Set (EuclideanSpace ℝ (Fin 3))) (hQ : square ⊆ Q)
    (hQ' : Q ⊆ slab) : (smoothingModelB ∩ modelBox) \ Q = axesOutside := by
  ext p
  have hiff : p ∈ smoothingModelB ↔ flipSecond p ∈ smoothingModelA := by
    simp only [smoothingModelA, smoothingModelB, flipSecond, mem_ofPred_eq, ContinuousMap.coe_mk,
      modelPoint_zero, modelPoint_one, modelPoint_two, ← sub_eq_add_neg, mul_neg, neg_inj]
  constructor
  · rintro ⟨⟨hp, hbox⟩, hpQ⟩
    have hl : 3 / 4 < |p 0| + |p 1| := not_le.1 fun h => hpQ (hQ ⟨h, hp.2⟩)
    rcases smoothingModelA_cases (hiff.1 hp) with h | h | h
    · simp [flipSecond] at h; linarith
    · simp [flipSecond] at h; exact ⟨hp.2, .inr ⟨h, by simpa [h] using hl, hbox 1⟩⟩
    · simp [flipSecond] at h; exact ⟨hp.2, .inl ⟨h, by simpa [h] using hl, hbox 0⟩⟩
  · intro hp
    refine ⟨⟨hiff.2 (mem_smoothingModelA_of_mem_axes ?_), axesOutside_subset_modelBox hp⟩,
      fun h => disjoint_axesOutside_slab.notMem_of_mem_left hp (hQ' h)⟩
    obtain ⟨h2, h⟩ := hp
    exact ⟨by simpa [flipSecond] using h2, by simpa [flipSecond] using h⟩

lemma crossingModel_diff : (crossingModel ∩ modelBox) \ crossingZone = axesOutside := by
  ext p
  constructor
  · rintro ⟨⟨hp, hbox⟩, hpQ⟩
    rcases hp with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · have hl : 3 / 4 < |p 0| := not_le.1 fun h => hpQ (.inr ⟨h1, h2, h⟩)
      exact ⟨by rw [h2, bend_eq_zero (by nlinarith [sq_abs (p 0)])], .inl ⟨h1, hl, hbox 0⟩⟩
    · have hl : 3 / 4 < |p 1| := not_le.1 fun h => hpQ (.inl ⟨by simpa [h0] using h, h2⟩)
      exact ⟨h2, .inr ⟨h0, hl, hbox 1⟩⟩
  · intro hp
    refine ⟨⟨?_, axesOutside_subset_modelBox hp⟩,
      fun h => disjoint_axesOutside_slab.notMem_of_mem_left hp (crossingZone_subset_slab h)⟩
    obtain ⟨h2, ⟨h1, h, -⟩ | ⟨h0, -, -⟩⟩ := hp
    · exact .inl ⟨h1, by rw [h2, bend_eq_zero (by nlinarith [sq_abs (p 0)])]⟩
    · exact .inr ⟨h0, h2⟩

lemma abs_add_abs_smoothingArc {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : ℝ) :
    |smoothingArc σ u 0| + |smoothingArc σ u 1| = smoothingWidth (2 * u - 1) := by
  set w := 2 * u - 1
  have hw : |w| ≤ smoothingWidth w := by
    rw [← abs_of_pos (smoothingWidth_pos w)]
    refine sq_le_sq.1 ?_
    rw [sq_smoothingWidth]
    linarith [bend_nonneg (w ^ 2)]
  obtain ⟨h₁, h₂⟩ := abs_le.1 hw
  show |(w + σ * smoothingWidth w) / 2| + |(w - σ * smoothingWidth w) / 2| = _
  rcases hσ with rfl | rfl
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring

lemma smoothingWidth_le_iff {w : ℝ} : smoothingWidth w ≤ 3 / 4 ↔ |w| ≤ 3 / 4 := by
  rcases lt_or_ge (w ^ 2) (1 / 4) with h | h
  · refine iff_of_true ?_ (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
    nlinarith [sq_smoothingWidth w, bend_le (w ^ 2), smoothingWidth_pos w]
  · rw [show smoothingWidth w = |w| by
      rw [smoothingWidth, bend_eq_zero h, mul_zero, add_zero, Real.sqrt_sq_eq_abs]]

/-- A local model as two arcs, each crossing a zone along one interval and straight outside it. -/
structure IsZoneModel (Q S : Set (EuclideanSpace ℝ (Fin 3)))
    (α β : C(ℝ, EuclideanSpace ℝ (Fin 3))) : Prop where
  zone : square ⊆ Q ∧ Q ⊆ slab ∧ IsCompact Q
  inter_modelBox : S ∩ modelBox = α '' Ioo 0 1 ∪ β '' Ioo 0 1
  diff : (S ∩ modelBox) \ Q = axesOutside
  injOn_left : InjOn α (Icc 0 1)
  injOn_right : InjOn β (Icc 0 1)
  apply_ne : ∀ u v, α u ≠ β v
  mem_left : ∀ u, α u ∈ Q ↔ u ∈ Icc (1 / 8 : ℝ) (7 / 8)
  mem_right : ∀ u, β u ∈ Q ↔ u ∈ Icc (1 / 8 : ℝ) (7 / 8)

lemma abs_two_mul_sub_one_le_iff {u : ℝ} :
    |2 * u - 1| ≤ 3 / 4 ↔ u ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
  rw [abs_le, mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem isZoneModel_crossing : IsZoneModel crossingZone crossingModel overArc underArc where
  zone := ⟨square_subset_crossingZone, crossingZone_subset_slab, isCompact_crossingZone⟩
  inter_modelBox := crossingModel_inter_modelBox
  diff := crossingModel_diff
  injOn_left u _ v _ e := by have := congrArg (· 0) e; simp [overArc] at this; linarith
  injOn_right u _ v _ e := by have := congrArg (· 1) e; simp [underArc] at this; linarith
  apply_ne u v e := by
    have h0 := congrArg (· 0) e; have h2 := congrArg (· 2) e
    simp [overArc, underArc] at h0 h2
    exact absurd h2 (by rw [h0]; exact (bend_pos (by norm_num)).ne')
  mem_left u := by
    rw [← abs_two_mul_sub_one_le_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, -, h⟩) <;> simpa [overArc] using h
    · exact fun h => .inr ⟨rfl, rfl, h⟩
  mem_right u := by
    rw [← abs_two_mul_sub_one_le_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨h1, -, -⟩)
      · simpa [underArc] using h
      · simp [underArc] at h1; simp [h1]; norm_num
    · exact fun h => .inl ⟨by simpa [underArc] using h, rfl⟩

lemma smoothingArc_mem_iff {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : square ⊆ Q) (hQ' : Q ⊆ slab)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : ℝ) :
    (smoothingArc σ u ∈ Q ↔ u ∈ Icc (1 / 8 : ℝ) (7 / 8)) ∧
      (flipSecond (smoothingArc σ u) ∈ Q ↔ u ∈ Icc (1 / 8 : ℝ) (7 / 8)) := by
  rw [← abs_two_mul_sub_one_le_iff, ← smoothingWidth_le_iff, ← abs_add_abs_smoothingArc hσ u]
  refine ⟨⟨fun h => (hQ' h).1, fun h => hQ ⟨h, rfl⟩⟩, fun h => ?_, fun h => hQ ⟨?_, rfl⟩⟩
  · simpa [flipSecond] using (hQ' h).1
  · simpa [flipSecond] using h

theorem isZoneModel_smoothingA {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : square ⊆ Q)
    (hQ' : Q ⊆ slab) (hc : IsCompact Q) :
    IsZoneModel Q smoothingModelA (smoothingArc (-1)) (smoothingArc 1) where
  zone := ⟨hQ, hQ', hc⟩
  inter_modelBox := smoothingModelA_inter_modelBox
  diff := smoothingModelA_diff Q hQ hQ'
  injOn_left := (injective_smoothingArc _).injOn
  injOn_right := (injective_smoothingArc _).injOn
  apply_ne := smoothingArc_ne
  mem_left u := (smoothingArc_mem_iff hQ hQ' (.inr rfl) u).1
  mem_right u := (smoothingArc_mem_iff hQ hQ' (.inl rfl) u).1

theorem isZoneModel_smoothingB {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : square ⊆ Q)
    (hQ' : Q ⊆ slab) (hc : IsCompact Q) :
    IsZoneModel Q smoothingModelB (flipSecond.comp (smoothingArc (-1)))
      (flipSecond.comp (smoothingArc 1)) where
  zone := ⟨hQ, hQ', hc⟩
  inter_modelBox := smoothingModelB_inter_modelBox
  diff := smoothingModelB_diff Q hQ hQ'
  injOn_left := (injective_flipSecond.comp (injective_smoothingArc _)).injOn
  injOn_right := (injective_flipSecond.comp (injective_smoothingArc _)).injOn
  apply_ne u v e := smoothingArc_ne u v (injective_flipSecond e)
  mem_left u := (smoothingArc_mem_iff hQ hQ' (.inr rfl) u).2
  mem_right u := (smoothingArc_mem_iff hQ hQ' (.inl rfl) u).2

end Canon.Skein.LinkingForm

end
