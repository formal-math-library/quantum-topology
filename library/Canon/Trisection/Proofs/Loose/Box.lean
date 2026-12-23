/-
One curve changed in a box, seen by the markings of a loose system.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Box
import Canon.Trisection.Proofs.Loose.Chart

/-!
# Boxes on a surface

A box is a chart, on a rectangle of which one curve passes from one vertical side to the other and
meets at most two lines of the other colours: the horizontal axis and, with a corner, the vertical
one.  Changing the curve inside the rectangle, with the same ends, keeps the marking up to moves.

## Main definitions and results

* `HandleCalculus.Box`, `HandleCalculus.Box.IsClear`, `HandleCalculus.Box.IsPass`.
* `HandleCalculus.Box.related`: the change keeps the marking up to moves.
-/

open Set Function Module Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- The factor `1` or `-1` as the colours of the roles follow one another cyclically or not. -/
def cyclicSign (e : Fin 3 ≃ Fin 3) : ℤˣ :=
  if e 1 = e 0 + 1 then 1 else -1

/-- The colours after a role are those of the two other roles, in the cyclic order or not. -/
theorem symm_add_one (e : Fin 3 ≃ Fin 3) (k : Fin 3) :
    (e 1 = e 0 + 1 → e.symm (e k + 1) = k + 1 ∧ e.symm (e k + 2) = k + 2) ∧
      (e 1 ≠ e 0 + 1 → e.symm (e k + 1) = k + 2 ∧ e.symm (e k + 2) = k + 1) := by
  simp only [Equiv.symm_apply_eq]
  have h01 := e.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h12 := e.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have h20 := e.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
  fin_cases k <;> simp <;> revert h01 h12 h20 <;> generalize e 0 = a, e 1 = b, e 2 = c <;>
    revert a b c <;> decide

variable {I : Type*} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

variable (F) in
/-- The data of a box: a chart, the three curves by role, the interval of the moving curve, the
horizontal extent from `first` to `last`, the parameters of the two lines at the origin and the
heights of the moving curve at the ends. -/
structure Box (col : I → Fin 3) where
  /-- The colour of each role. -/
  colour : Fin 3 ≃ Fin 3
  /-- The three curves. -/
  line : Fin 3 → I
  /-- There is a corner. -/
  corner : Bool
  /-- The chart. -/
  chart : ℝ × ℝ → F
  /-- The moving curve enters. -/
  left : ℝ
  /-- The moving curve leaves. -/
  right : ℝ
  /-- The abscissa of the entry. -/
  first : ℝ
  /-- The abscissa of the exit. -/
  last : ℝ
  /-- The parameter of the horizontal line at the origin. -/
  base : ℝ
  /-- The parameter of the vertical line at the origin. -/
  base' : ℝ
  /-- Half the height. -/
  height : ℝ
  /-- The height of the entry. -/
  low : ℝ
  /-- The height of the exit. -/
  high : ℝ
  /-- The curves have the colours of their roles. -/
  col_line : ∀ k, (k = 2 → corner = true) → col (line k) = colour k
  /-- The moving curve spends time in the box. -/
  left_lt_right : left < right
  /-- It does so within one period. -/
  right_lt : right < left + 1
  /-- The box has a width. -/
  first_ne_last : first ≠ last
  /-- It is narrower than the horizontal line is long. -/
  width_le : max first last - min first last ≤ 1
  /-- It has a height. -/
  height_pos : 0 < height
  /-- It is lower than the vertical line is long. -/
  height_le : height ≤ 1 / 2
  /-- A corner is inside. -/
  corner_mem : corner = true → (0 : ℝ) ∈ Ioo (min first last) (max first last)
  /-- The entry is off the horizontal axis. -/
  low_ne : low ≠ 0
  /-- The exit is off the horizontal axis. -/
  high_ne : high ≠ 0

namespace Box

variable {col : I → Fin 3} (B : Box F col)

/-- The rectangle of the box in the chart. -/
def domain : Set (ℝ × ℝ) :=
  Ioo (min B.first B.last) (max B.first B.last) ×ˢ Ioo (-B.height) B.height

/-- The part of the surface in the box. -/
def region : Set F :=
  B.chart '' B.domain

/-- The start of the box on the curve of each role. -/
def lo : Fin 3 → ℝ :=
  ![B.left, B.base + min B.first B.last, B.base' - B.height]

/-- The end of the box on the curve of each role. -/
def hi : Fin 3 → ℝ :=
  ![B.right, B.base + max B.first B.last, B.base' + B.height]

/-- The period used on each curve: it starts where the box does. -/
def start [DecidableEq I] (i : I) : ℝ :=
  if i = B.line 0 then B.lo 0 else if i = B.line 1 then B.lo 1 else
    if i = B.line 2 then B.lo 2 else 0

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
theorem lo_lt_hi (k : Fin 3) : B.lo k < B.hi k := by
  have := min_lt_max.2 B.first_ne_last
  have := B.height_pos
  have := B.left_lt_right
  fin_cases k <;> show ![_, _, _] _ < ![_, _, _] _ <;>
    simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val] <;> linarith

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The box lies in the period from its start. -/
theorem hi_le (k : Fin 3) : B.hi k ≤ B.lo k + 1 := by
  have := B.width_le
  have := B.height_le
  have := B.right_lt
  fin_cases k <;> simp [lo, hi] <;> linarith

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
theorem line_injective {k k' : Fin 3} (hk : k = 2 → B.corner = true)
    (hk' : k' = 2 → B.corner = true) (h : B.line k = B.line k') : k = k' :=
  B.colour.injective (by rw [← B.col_line k hk, ← B.col_line k' hk', h])

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
theorem start_line [DecidableEq I] {k : Fin 3} (hk : k = 2 → B.corner = true) :
    B.start (B.line k) = B.lo k := by
  unfold start
  split_ifs with h0 h1 h2
  · rw [B.line_injective hk (by simp) h0]
  · rw [B.line_injective hk (by simp) h1]
  · fin_cases k
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl
  · fin_cases k
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact absurd rfl h2

/-- The chart is one on the rectangle. -/
structure IsChart : Prop where
  /-- It is injective. -/
  injOn : InjOn B.chart B.domain
  /-- It is smooth. -/
  smooth : ∀ q ∈ B.domain, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ B.chart q
  /-- Its differential is bijective. -/
  bijective : ∀ q ∈ B.domain, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.chart q)

/-- The other curves of `γ` meet the box only in the lines. -/
structure IsClear (γ : I → SimpleClosedCurve (𝓡 2) F) : Prop where
  /-- The horizontal axis is the horizontal line. -/
  chart_axis : ∀ u ∈ Ioo (min B.first B.last) (max B.first B.last),
    B.chart (u, 0) = γ (B.line 1) (B.base + u)
  /-- The vertical axis is the vertical line. -/
  chart_vertical : B.corner = true → ∀ v ∈ Ioo (-B.height) B.height,
    B.chart (0, v) = γ (B.line 2) (B.base' + v)
  /-- Of the first colour only the moving curve enters. -/
  eq_moving : ∀ q ∈ B.domain, ∀ j, col j = B.colour 0 → B.chart q ∈ (γ j).range → j = B.line 0
  /-- Of the second colour only the horizontal line enters. -/
  eq_horizontal : ∀ q ∈ B.domain, ∀ j, col j = B.colour 1 → B.chart q ∈ (γ j).range →
    j = B.line 1 ∧ q.2 = 0
  /-- Of the third colour only the vertical line enters. -/
  eq_vertical : ∀ q ∈ B.domain, ∀ j, col j = B.colour 2 → B.chart q ∈ (γ j).range →
    B.corner = true ∧ j = B.line 2 ∧ q.1 = 0

/-- The curve `g` passes the box once, monotonically in the horizontal direction. -/
def IsPass (g : SimpleClosedCurve (𝓡 2) F) : Prop :=
  (∀ t ∈ Icc B.right (B.left + 1), g t ∉ B.region) ∧
    ∃ U W : ℝ → ℝ, ContinuousOn U (Icc B.left B.right) ∧ ContinuousOn W (Icc B.left B.right) ∧
      U B.left = B.first ∧ U B.right = B.last ∧ W B.left = B.low ∧ W B.right = B.high ∧
      ∀ t ∈ Ioo B.left B.right, g t = B.chart (U t, W t) ∧ W t ∈ Ioo (-B.height) B.height ∧
        DifferentiableAt ℝ U t ∧ DifferentiableAt ℝ W t ∧ 0 < (B.last - B.first) * deriv U t

variable [IsManifold (𝓡 2) ∞ F] {B} {γ γ' : I → SimpleClosedCurve (𝓡 2) F}

omit [IsManifold (𝓡 2) ∞ F] in
/-- A curve takes one value once in a period. -/
theorem eq_of_mem_Ico {g : SimpleClosedCurve (𝓡 2) F} {a s t : ℝ} (hs : s ∈ Ico a (a + 1))
    (ht : t ∈ Ico a (a + 1)) (h : g s = g t) : s = t := by
  obtain ⟨n, hn⟩ := g.injective_mod s t h
  have h1 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith [hs.1, ht.2]
  have h2 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hs.2, ht.1]
  have : n = 0 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
  rw [hn, this, Int.cast_zero, add_zero]

/-- The direction of the moving curve along the horizontal axis. -/
def direction (B : Box F col) : ℤˣ :=
  if B.first < B.last then 1 else -1

/-- The side of the entry. -/
def entrySide (B : Box F col) : ℤˣ :=
  if 0 < B.low then 1 else -1

omit [IsManifold (𝓡 2) ∞ F] in
/-- A pass in the coordinates of the box. -/
theorem IsPass.exists_coordinates {g : SimpleClosedCurve (𝓡 2) F} (h : B.IsPass g) :
    ∃ U W : ℝ → ℝ, ContinuousOn U (Icc B.left B.right) ∧ ContinuousOn W (Icc B.left B.right) ∧
      W B.left = B.low ∧ W B.right = B.high ∧
      StrictMonoOn (fun t => Marking.Site.toReal B.direction * U t) (Icc B.left B.right) ∧
      (∀ u ∈ Ioo (min B.first B.last) (max B.first B.last),
        ∃ t ∈ Ioo B.left B.right, U t = u) ∧
      ∀ t ∈ Ioo B.left B.right, g t = B.chart (U t, W t) ∧ (U t, W t) ∈ B.domain ∧
        DifferentiableAt ℝ U t ∧ DifferentiableAt ℝ W t ∧
        0 < Marking.Site.toReal B.direction * deriv U t := by
  obtain ⟨-, U, W, hU, hW, hl, hr, hWl, hWr, hp⟩ := h
  set σ := Marking.Site.toReal B.direction with hσ
  have hd : ∀ t ∈ Ioo B.left B.right, 0 < σ * deriv U t := fun t ht => by
    obtain ⟨-, -, -, -, hpos⟩ := hp t ht
    rw [hσ, Box.direction]
    split_ifs with hlt
    · simpa [Marking.Site.toReal] using (mul_pos_iff_of_pos_left (sub_pos.2 hlt)).1 hpos
    · have : B.last - B.first < 0 :=
        sub_neg.2 ((lt_or_gt_of_ne B.first_ne_last).resolve_left hlt)
      simp only [Marking.Site.toReal, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      nlinarith
  have hmono : StrictMonoOn (fun t => σ * U t) (Icc B.left B.right) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul hU) fun t ht => by
      rw [interior_Icc] at ht
      rw [deriv_const_mul _ (hp t ht).2.2.1]
      exact hd t ht
  have hσ1 : σ = 1 ∧ B.first < B.last ∨ σ = -1 ∧ B.last < B.first := by
    rw [hσ, Box.direction]
    split_ifs with hlt
    · exact .inl ⟨by simp [Marking.Site.toReal], hlt⟩
    · exact .inr ⟨by simp [Marking.Site.toReal],
        (lt_or_gt_of_ne B.first_ne_last).resolve_left hlt⟩
  refine ⟨U, W, hU, hW, hWl, hWr, hmono, fun u hu => ?_, fun t ht => ?_⟩
  · rcases hσ1 with ⟨-, hlt⟩ | ⟨-, hlt⟩
    · rw [min_eq_left hlt.le, max_eq_right hlt.le, ← hl, ← hr] at hu
      exact intermediate_value_Ioo B.left_lt_right.le hU hu
    · rw [min_eq_right hlt.le, max_eq_left hlt.le, ← hl, ← hr] at hu
      exact intermediate_value_Ioo' B.left_lt_right.le hU hu
  · obtain ⟨hgt, hWt, hdU, hdW, -⟩ := hp t ht
    refine ⟨hgt, ⟨?_, hWt⟩, hdU, hdW, hd t ht⟩
    have h1 : σ * U B.left < σ * U t :=
      hmono (left_mem_Icc.2 B.left_lt_right.le) (Ioo_subset_Icc_self ht) ht.1
    have h2 : σ * U t < σ * U B.right :=
      hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 B.left_lt_right.le) ht.2
    rw [hl] at h1
    rw [hr] at h2
    rcases hσ1 with ⟨he, hlt⟩ | ⟨he, hlt⟩ <;> rw [he] at h1 h2
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact ⟨by linarith, by linarith⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The points of the three curves in the box at times in the box. -/
theorem apply_mem_region (hb : B.IsClear γ) (hg : B.IsPass (γ (B.line 0))) {k : Fin 3}
    (hk : k = 2 → B.corner = true) {t : ℝ} (ht : t ∈ Ioo (B.lo k) (B.hi k)) :
    γ (B.line k) t ∈ B.region := by
  obtain ⟨U, W, -, -, -, -, -, -, hp⟩ := hg.exists_coordinates
  fin_cases k
  · obtain ⟨he, hd, -⟩ := hp t ht
    exact ⟨_, hd, he.symm⟩
  · obtain ⟨h1, h2⟩ : B.base + min B.first B.last < t ∧ t < B.base + max B.first B.last := ht
    have hu : t - B.base ∈ Ioo (min B.first B.last) (max B.first B.last) :=
      ⟨by linarith, by linarith⟩
    exact ⟨(t - B.base, 0), ⟨hu, neg_lt_zero.2 B.height_pos, B.height_pos⟩,
      (hb.chart_axis _ hu).trans (by rw [add_sub_cancel]; rfl)⟩
  · obtain ⟨h1, h2⟩ : B.base' - B.height < t ∧ t < B.base' + B.height := ht
    have hv : t - B.base' ∈ Ioo (-B.height) B.height := ⟨by linarith, by linarith⟩
    exact ⟨(0, t - B.base'), ⟨B.corner_mem (hk rfl), hv⟩,
      (hb.chart_vertical (hk rfl) _ hv).trans (by rw [add_sub_cancel]; rfl)⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The moving curve is in the box only at times in the box. -/
theorem mem_Ioo_of_mem_region {g : SimpleClosedCurve (𝓡 2) F} (hg : B.IsPass g) {t : ℝ}
    (ht : t ∈ Ico B.left (B.left + 1)) (h : g t ∈ B.region) : t ∈ Ioo B.left B.right := by
  by_contra hout
  rcases ht.1.eq_or_lt with rfl | hlt
  · exact hg.1 _ ⟨by linarith [B.right_lt], le_rfl⟩ (by rw [g.periodic B.left]; exact h)
  · exact hg.1 t ⟨not_lt.1 fun hr => hout ⟨hlt, hr⟩, ht.2.le⟩ h

variable [DecidableEq I] {X X₀ : Type} {o : ManifoldOrientation (𝓡 2) F}
  {M : Marking col X} {pt : X → F}

omit [DecidableEq I] in
/-- Crossings outside the box avoid its interval on each of its curves. -/
theorem avoid_of_notMem (hb : B.IsClear γ) (hg : B.IsPass (γ (B.line 0)))
    (h : IsMarkingOf o γ M pt) {x : X} {k : Fin 3} (hk : k = 2 → B.corner = true)
    (hx : M.On x (B.line k))
    (hout : pt x ∉ B.region) :
    M.pos x (B.line k) ≤ B.lo k ∨ B.hi k ≤ M.pos x (B.line k) := by
  by_contra! hin
  exact hout (h.apply_pos x _ hx ▸ apply_mem_region hb hg hk ⟨hin.1, hin.2⟩)

/-- The site of the box among the crossings outside. -/
abbrev site (B : Box F col) (O : Marking col X₀)
    (hO : ∀ x k, (k = 2 → B.corner = true) → O.On x (B.line k) →
      O.pos x (B.line k) ≤ B.lo k ∨ B.hi k ≤ O.pos x (B.line k)) : Marking.Site col X₀ where
  outer := O
  colour := B.colour
  line := B.line
  corner := B.corner
  col_line := B.col_line
  lo := B.lo
  hi := B.hi
  lo_lt_hi := B.lo_lt_hi
  outer_avoid := hO

omit [DecidableEq I] [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] in
theorem side_eq_one_iff {s : ℤˣ} {P : Prop} (hs : s = 1 ↔ P) (Z : Finset ℝ) (t : ℝ) :
    Marking.Site.side s Z t = 1 ↔ (P ↔ Even (Z.filter (· < t)).card) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Nat.even_or_odd (Z.filter (· < t)).card with he | he <;>
    simp [Marking.Site.side, he.neg_one_pow, ← hs, he, Nat.not_even_iff_odd.2]

/-- In a box the marking is that of the crossings outside with as many crossings on the
horizontal line as the sides of the ends require, up to moves. -/
theorem exists_related_insert [T2Space F] [Finite I] (hc : B.IsChart)
    (hl : IsLooseSystem col γ) (hb : B.IsClear γ)
    (hg : B.IsPass (γ (B.line 0))) (h : IsMarkingOf o γ M pt)
    (hw : ∀ x i, M.On x i → M.pos x i ∈ Ico (B.start i) (B.start i + 1))
    {χ : ℤˣ} (hχ : ∀ q ∈ B.domain, ∀ v w : ℝ × ℝ,
      (IsPositivePair o (B.chart q) (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.chart q v)
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.chart q w) ↔ 0 < ((χ : ℤ) : ℝ) * Link.planeCross v w))
    {O : Marking col X₀} (hO : ∀ x k, (k = 2 → B.corner = true) → O.On x (B.line k) →
      O.pos x (B.line k) ≤ B.lo k ∨ B.hi k ≤ O.pos x (B.line k))
    (f : X₀ → X) (hf : Injective f) (hrange : ∀ x, x ∈ Set.range f ↔ pt x ∉ B.region)
    (hmiss : ∀ x, M.miss (f x) = O.miss x) (hsign : ∀ x, M.sign (f x) = O.sign x)
    (hcurve : ∀ x c, c ≠ O.miss x → M.curve (f x) c = O.curve x c)
    (htime : ∀ x c, c ≠ O.miss x → M.time (f x) c = O.time x c) :
    ∃ (Z : Finset ℝ) (h0 : B.corner = true → (0 : ℝ) ∉ Z),
      (Even Z.card ↔ (0 < B.low ↔ 0 < B.high)) ∧
      ((B.site O hO).insert B.direction (χ * cyclicSign B.colour) B.entrySide Z h0).Related M := by
  classical
  obtain ⟨U, W, hUc, hWc, hWl, hWr, hmono, hsurj, hp⟩ := hg.exists_coordinates
  set σ := Marking.Site.toReal B.direction with hσ
  have hσσ : ∀ a : ℝ, σ * (σ * a) = a := fun a => by
    rcases Int.units_eq_one_or B.direction with he | he <;> simp [hσ, Marking.Site.toReal, he]
  have hlr := B.left_lt_right
  -- the velocities of the three curves in coordinates
  have hvel₀ : ∀ t ∈ Ioo B.left B.right, (γ (B.line 0)).velocity t =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.chart (U t, W t) (deriv U t, deriv W t) := fun t ht =>
    velocity_eq_of_chart ((isOpen_Ioo.eventually_mem ht).mono fun u hu => (hp u hu).1.symm)
      (hp t ht).2.2.1 (hp t ht).2.2.2.1 (hc.smooth _ (hp t ht).2.1)
  have hvel₁ : ∀ u ∈ Ioo (min B.first B.last) (max B.first B.last),
      (γ (B.line 1)).velocity (B.base + u) =
        differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.chart (u, 0) (1, 0) := fun u hu => by
    have h' := velocity_eq_of_chart (κ := B.chart) (γ := γ (B.line 1)) (t := B.base + u)
      (ξ := fun x => x - B.base) (η := fun _ => 0) ?_ (by fun_prop) (by fun_prop)
      (by simpa using hc.smooth (u, 0) ⟨hu, neg_lt_zero.2 B.height_pos, B.height_pos⟩)
    · simpa [deriv_sub_const] using h'
    · filter_upwards [(isOpen_Ioo.preimage (by fun_prop : Continuous fun x : ℝ => x - B.base))
        |>.eventually_mem
          (show B.base + u - B.base ∈ Ioo (min B.first B.last) (max B.first B.last) by
          rwa [add_sub_cancel_left])] with x hx
      simpa using hb.chart_axis _ hx
  have hvel₂ : B.corner = true → ∀ v ∈ Ioo (-B.height) B.height,
      (γ (B.line 2)).velocity (B.base' + v) =
        differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.chart (0, v) (0, 1) := fun hcor v hv => by
    have h' := velocity_eq_of_chart (κ := B.chart) (γ := γ (B.line 2)) (t := B.base' + v)
      (ξ := fun _ => 0) (η := fun x => x - B.base') ?_ (by fun_prop) (by fun_prop)
      (by simpa using hc.smooth (0, v) ⟨B.corner_mem hcor, hv⟩)
    · simpa [deriv_sub_const] using h'
    · filter_upwards [(isOpen_Ioo.preimage (by fun_prop : Continuous fun x : ℝ => x - B.base'))
        |>.eventually_mem (show B.base' + v - B.base' ∈ Ioo (-B.height) B.height by
          rwa [add_sub_cancel_left])] with x hx
      simpa using hb.chart_vertical hcor _ hx
  -- no triple point
  have hne : ∀ {k k' : Fin 3}, (k = 2 → B.corner = true) → (k' = 2 → B.corner = true) →
      k ≠ k' → col (B.line k) ≠ col (B.line k') := fun hk hk' hkk => by
    rw [B.col_line _ hk, B.col_line _ hk']
    exact B.colour.injective.ne hkk
  have hno : B.corner = true → ∀ t ∈ Ioo B.left B.right, U t = 0 → W t ≠ 0 := by
    intro hcor t ht hu hw0
    have he := (hp t ht).1
    rw [hu, hw0] at he
    refine hl.noTriple (B.line 0) (B.line 1) (B.line 2)
      (hne (by simp) (by simp) (by decide)) (hne (by simp) (fun _ => hcor) (by decide))
      (hne (fun _ => hcor) (by simp) (by decide)) (B.chart (0, 0)) ⟨t, he⟩ ?_ ?_
    · exact ⟨_, (hb.chart_axis 0 (B.corner_mem hcor)).symm⟩
    · exact ⟨_, (hb.chart_vertical hcor 0 ⟨neg_lt_zero.2 B.height_pos, B.height_pos⟩).symm⟩
  -- the zeros of the height
  have hin : ∀ t, t ∈ Icc B.left B.right → W t = 0 → t ∈ Ioo B.left B.right := fun t ht h0 =>
    ⟨ht.1.lt_of_ne fun he => B.low_ne (by rw [← hWl, he, h0]),
      ht.2.lt_of_ne fun he => B.high_ne (by rw [← hWr, ← he, h0])⟩
  have hzero : ∀ t ∈ Icc B.left B.right, W t = 0 →
      γ (B.line 0) t = γ (B.line 1) (B.base + U t) := fun t ht h0 => by
    obtain ⟨he, hd, -⟩ := hp t (hin t ht h0)
    rw [he, h0]
    exact hb.chart_axis _ hd.1
  have hfin : {t | t ∈ Icc B.left B.right ∧ W t = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun t => γ (B.line 0) t) ?_ ?_
    · refine (hl.finite_crossingSet o).subset ?_
      rintro _ ⟨t, ⟨ht, h0⟩, rfl⟩
      exact ⟨_, _, hne (by simp) (by simp) (show (0 : Fin 3) ≠ 1 by decide), ⟨t, rfl⟩,
        ⟨_, (hzero t ht h0).symm⟩⟩
    · intro a ha b hb' he
      exact eq_of_mem_Ico ⟨ha.1.1, by linarith [ha.1.2, B.right_lt]⟩
        ⟨hb'.1.1, by linarith [hb'.1.2, B.right_lt]⟩ he
  set T := hfin.toFinset with hTdef
  have hT : ∀ t, t ∈ T ↔ t ∈ Icc B.left B.right ∧ W t = 0 := fun t => hfin.mem_toFinset
  have hW' : ∀ t ∈ T, deriv W t ≠ 0 := by
    intro t ht h0
    obtain ⟨ht', hW0⟩ := (hT t).1 ht
    obtain ⟨-, hd, -⟩ := hp t (hin t ht' hW0)
    have htr := hl.transverse _ _ (hne (by simp) (by simp) (show (0 : Fin 3) ≠ 1 by decide))
      t (B.base + U t) (hzero t ht' hW0)
    rw [hvel₀ t (hin t ht' hW0), hvel₁ _ hd.1, hW0, h0] at htr
    set L := differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.chart (U t, 0)
    have hle : Submodule.span ℝ {L (deriv U t, 0), L (1, 0)} ≤ Submodule.span ℝ {L (1, 0)} := by
      refine Submodule.span_le.2 ?_
      rintro x (rfl | rfl)
      · refine Submodule.mem_span_singleton.2 ⟨deriv U t, ?_⟩
        rw [← map_smul]
        simp
      · exact Submodule.mem_span_singleton_self _
    rw [htr] at hle
    have hfr := Submodule.finrank_mono hle
    rw [finrank_top, finrank_euclideanSpace_fin] at hfr
    have hone : finrank ℝ (Submodule.span ℝ ({L (1, 0)} : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({L (1, 0)} : Set (EuclideanSpace ℝ (Fin 2)))
    omega
  have hpos := fun x (hx : x ∈ Icc B.left B.right) =>
    pos_iff_even_card T hT hWc (hWl ▸ B.low_ne) hW' hx
  have hmonoT : StrictMonoOn (fun t => σ * U t) (T : Set ℝ) :=
    hmono.mono fun t ht => ((hT t).1 ht).1
  let Z := T.image fun t => σ * U t
  have hcard : ∀ t ∈ Icc B.left B.right,
      (Z.filter (· < σ * U t)).card = (T.filter (· < t)).card := fun t ht => by
    rw [Finset.filter_image, Finset.card_image_of_injOn
      fun a ha b hb' he => hmonoT.injOn (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb').1 he]
    exact congrArg _ (Finset.filter_congr fun a ha =>
      hmono.lt_iff_lt ((hT a).1 ha).1 ht)
  have hentry : B.entrySide = 1 ↔ 0 < W B.left := by
    rw [hWl, entrySide]
    split_ifs with hlow <;> simp [hlow]
  have hside : ∀ t ∈ Icc B.left B.right,
      Marking.Site.side B.entrySide Z (σ * U t) = 1 ↔
        (0 < W B.left ↔ Even (T.filter (· < t)).card) := fun t ht => by
    rw [side_eq_one_iff hentry, hcard t ht]
  have hparity : Even Z.card ↔ (0 < B.low ↔ 0 < B.high) := by
    have hr := (hpos B.right (right_mem_Icc.2 hlr.le)).1 (hWr ▸ B.high_ne)
    have hall : T.filter (· < B.right) = T := Finset.filter_true_of_mem fun t ht =>
      (hin t ((hT t).1 ht).1 ((hT t).1 ht).2).2
    rw [hall, hWr, hWl] at hr
    rw [Finset.card_image_of_injOn hmonoT.injOn]
    tauto
  -- the crossings in the box
  have h0 : B.corner = true → (0 : ℝ) ∉ Z := fun hcor hmem => by
    obtain ⟨t, ht, he⟩ := Finset.mem_image.1 hmem
    obtain ⟨ht', hW0⟩ := (hT t).1 ht
    exact hno hcor t (hin t ht' hW0) (by rw [← hσσ (U t), he, mul_zero]) hW0
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, B.corner = true → t₀ ∈ Ioo B.left B.right ∧ U t₀ = 0 := by
    by_cases hcor : B.corner = true
    · obtain ⟨t, ht, hu⟩ := hsurj 0 (B.corner_mem hcor)
      exact ⟨t, fun _ => ⟨ht, hu⟩⟩
    · exact ⟨0, fun h' => absurd h' hcor⟩
  choose tz htzT htzU using fun τ : {τ // τ ∈ Z} => Finset.mem_image.1 τ.2
  have htz : ∀ τ, tz τ ∈ Ioo B.left B.right ∧ W (tz τ) = 0 := fun τ =>
    ⟨hin _ ((hT _).1 (htzT τ)).1 ((hT _).1 (htzT τ)).2, ((hT _).1 (htzT τ)).2⟩
  set S := B.site O hO
  let coord : S.Inner Z → ℝ × ℝ :=
    Sum.elim (fun τ => (U (tz τ), 0)) fun q => if q.1 = 0 then (0, W t₀) else (0, 0)
  let moving : S.Inner Z → ℝ := Sum.elim tz fun _ => t₀
  let place : S.Inner Z → Fin 3 → ℝ := fun z =>
    ![moving z, B.base + (coord z).1, B.base' + (coord z).2]
  have hdom : ∀ z, coord z ∈ B.domain := by
    have hh : (0 : ℝ) ∈ Ioo (-B.height) B.height := ⟨neg_lt_zero.2 B.height_pos, B.height_pos⟩
    rintro (τ | ⟨q, hq⟩)
    · exact ⟨((hp _ (htz τ).1).2.1).1, hh⟩
    · obtain ⟨ht, hu⟩ := ht₀ hq
      fin_cases q
      · exact ⟨B.corner_mem hq, ((hp _ ht).2.1).2⟩
      · exact ⟨B.corner_mem hq, hh⟩
  have hplace : ∀ z k, k ≠ S.innerMiss Z z → γ (B.line k) (place z k) = B.chart (coord z) ∧
      place z k ∈ Ioo (B.lo k) (B.hi k) ∧
      (γ (B.line k)).velocity (place z k) = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.chart (coord z)
        (![(deriv U (moving z), deriv W (moving z)), (1, 0), (0, 1)] k) := by
    have hh : (0 : ℝ) ∈ Ioo (-B.height) B.height := ⟨neg_lt_zero.2 B.height_pos, B.height_pos⟩
    rintro (τ | ⟨q, hq⟩) k hk
    · obtain ⟨ht, hw0⟩ := htz τ
      obtain ⟨he, hd, -⟩ := hp _ ht
      fin_cases k
      · refine ⟨?_, ht, ?_⟩
        · show γ (B.line 0) (tz τ) = B.chart (U (tz τ), 0)
          rw [he, hw0]
        · show (γ (B.line 0)).velocity (tz τ) = _
          rw [hvel₀ _ ht, hw0]
          rfl
      · exact ⟨(hb.chart_axis _ hd.1).symm, ⟨by simpa [lo, place, coord] using hd.1.1,
          by simpa [hi, place, coord] using hd.1.2⟩, hvel₁ _ hd.1⟩
      · exact absurd rfl hk
    · obtain ⟨ht, hu⟩ := ht₀ hq
      obtain ⟨he, hd, -⟩ := hp _ ht
      fin_cases q <;> fin_cases k
      · refine ⟨?_, ht, ?_⟩
        · show γ (B.line 0) t₀ = B.chart (0, W t₀)
          rw [he, hu]
        · show (γ (B.line 0)).velocity t₀ = _
          rw [hvel₀ _ ht, hu]
          rfl
      · exact absurd rfl hk
      · exact ⟨(hb.chart_vertical hq _ hd.2).symm,
          ⟨show B.base' - B.height < B.base' + W t₀ by linarith [hd.2.1],
            show B.base' + W t₀ < B.base' + B.height by linarith [hd.2.2]⟩, hvel₂ hq _ hd.2⟩
      · exact absurd rfl hk
      · exact ⟨(hb.chart_axis 0 (B.corner_mem hq)).symm, ⟨by
          simpa [lo, place, coord] using (B.corner_mem hq).1, by
          simpa [hi, place, coord] using (B.corner_mem hq).2⟩, hvel₁ 0 (B.corner_mem hq)⟩
      · exact ⟨(hb.chart_vertical hq 0 hh).symm, ⟨by simpa [lo, place, coord] using B.height_pos,
          by simpa [hi, place, coord] using B.height_pos⟩, hvel₂ hq 0 hh⟩
  have hcor : ∀ (z : S.Inner Z) k, k ≠ S.innerMiss Z z → k = 2 → B.corner = true :=
    fun z k hk => S.corner_of_role Z hk
  have hexists : ∀ z : S.Inner Z, ∃ x, pt x = B.chart (coord z) := fun z => by
    obtain ⟨n1, n2, n12⟩ := add_one_ne (S.innerMiss Z z)
    exact h.exists_crossing _ _ _ (hne (hcor z _ n1) (hcor z _ n2) n12)
      ⟨_, (hplace z _ n1).1⟩ ⟨_, (hplace z _ n2).1⟩
  choose xz hxz using hexists
  have hline : ∀ z k, k ≠ S.innerMiss Z z →
      M.On (xz z) (B.line k) ∧ M.pos (xz z) (B.line k) = place z k := fun z k hk => by
    obtain ⟨he, hI, -⟩ := hplace z k hk
    have hon : M.On (xz z) (B.line k) :=
      h.on_of_mem _ _ ⟨place z k, he.trans (hxz z).symm⟩
    have hwin := hw _ _ hon
    rw [B.start_line (hcor z k hk)] at hwin
    exact ⟨hon, eq_of_mem_Ico hwin ⟨hI.1.le, hI.2.trans_le (B.hi_le k)⟩
      ((h.apply_pos _ _ hon).trans ((hxz z).trans he.symm))⟩
  have hmissz : ∀ z, M.miss (xz z) = B.colour (S.innerMiss Z z) := fun z => by
    by_contra hmz
    have hk : B.colour.symm (M.miss (xz z)) ≠ S.innerMiss Z z := fun he =>
      hmz (by rw [← he, Equiv.apply_symm_apply])
    exact (hline z _ hk).1.1 (by rw [B.col_line _ (hcor z _ hk), Equiv.apply_symm_apply])
  have hcurvez : ∀ z k, k ≠ S.innerMiss Z z →
      M.curve (xz z) (B.colour k) = B.line k ∧ M.time (xz z) (B.colour k) = place z k :=
    fun z k hk => by
    obtain ⟨hon, hpz⟩ := hline z k hk
    have hcol := B.col_line k (hcor z k hk)
    exact ⟨by rw [← hcol]; exact hon.2, by rw [← hcol]; exact hpz⟩
  have hinj : Injective coord := by
    have hne0 : ∀ τ : {τ // τ ∈ Z}, B.corner = true → U (tz τ) ≠ 0 := fun τ hq hu =>
      h0 hq (by simpa [← htzU τ, hu] using τ.2)
    rintro (τ | ⟨q, hq⟩) (τ' | ⟨q', hq'⟩) he
    · exact congrArg _ (Subtype.ext (by rw [← htzU τ, ← htzU τ']; simp_all [coord]))
    · fin_cases q' <;> exact absurd (congrArg Prod.fst he) (hne0 τ hq')
    · fin_cases q <;> exact absurd (congrArg Prod.fst he).symm (hne0 τ' hq)
    · have hw := hno hq t₀ (ht₀ hq).1 (ht₀ hq).2
      fin_cases q <;> fin_cases q' <;> simp [coord, hw, Ne.symm hw] at he ⊢
  have hdisj : ∀ a z, f a ≠ xz z := fun a z he =>
    (hrange (f a)).1 ⟨a, rfl⟩ (by rw [he, hxz]; exact ⟨_, hdom z, rfl⟩)
  have hEbij : Bijective (Sum.elim f xz) := by
    refine ⟨fun u v he => ?_, fun x => ?_⟩
    · rcases u with a | z <;> rcases v with b | w
      · exact congrArg _ (hf he)
      · exact absurd he (hdisj a w)
      · exact absurd he.symm (hdisj b z)
      · exact congrArg _ (hinj (hc.injOn (hdom z) (hdom w)
          (by rw [← hxz z, ← hxz w]; exact congrArg pt he)))
    · by_cases hx : pt x ∈ B.region
      swap
      · obtain ⟨a, ha⟩ := (hrange x).2 hx
        exact ⟨.inl a, ha⟩
      obtain ⟨q, hq, he⟩ := hx
      have hmem : ∀ k, B.colour k ≠ M.miss x →
          B.chart q ∈ (γ (M.curve x (B.colour k))).range :=
        fun k hk => he ▸ ⟨_, h.apply_time hk⟩
      have hmov : B.colour 0 ≠ M.miss x → ∃ t ∈ Ioo B.left B.right, (U t, W t) = q := fun hk => by
        have hj := hb.eq_moving q hq _ (M.col_curve x _ hk) (hmem 0 hk)
        have hwin := hw x _ (Marking.on_curve hk)
        rw [Marking.pos_curve hk, hj, B.start_line (by simp)] at hwin
        have hgt : γ (B.line 0) (M.time x (B.colour 0)) = B.chart q := by
          rw [← hj, he]; exact h.apply_time hk
        have ht := mem_Ioo_of_mem_region hg hwin (hgt ▸ ⟨q, hq, rfl⟩)
        exact ⟨_, ht, hc.injOn (hp _ ht).2.1 hq ((hp _ ht).1.symm.trans hgt)⟩
      have hhor : B.colour 1 ≠ M.miss x → q.2 = 0 := fun hk =>
        (hb.eq_horizontal q hq _ (M.col_curve x _ hk) (hmem 1 hk)).2
      have hver : B.colour 2 ≠ M.miss x → B.corner = true ∧ q.1 = 0 := fun hk =>
        ⟨(hb.eq_vertical q hq _ (M.col_curve x _ hk) (hmem 2 hk)).1,
          (hb.eq_vertical q hq _ (M.col_curve x _ hk) (hmem 2 hk)).2.2⟩
      suffices hz : ∃ z, coord z = q by
        obtain ⟨z, hz⟩ := hz
        exact ⟨.inr z, h.injective ((hxz z).trans (hz ▸ he))⟩
      obtain ⟨m, hm⟩ : ∃ m, B.colour m = M.miss x := ⟨_, B.colour.apply_symm_apply _⟩
      have hother : ∀ k, k ≠ m → B.colour k ≠ M.miss x := fun k hk =>
        hm ▸ B.colour.injective.ne hk
      fin_cases m
      · obtain ⟨hcor', h1⟩ := hver (hother 2 (by decide))
        exact ⟨.inr ⟨1, hcor'⟩, Prod.ext h1.symm (hhor (hother 1 (by decide))).symm⟩
      · obtain ⟨hcor', h1⟩ := hver (hother 2 (by decide))
        obtain ⟨t, ht, htq⟩ := hmov (hother 0 (by decide))
        have htt : t = t₀ := hmono.injOn (Ioo_subset_Icc_self ht)
          (Ioo_subset_Icc_self (ht₀ hcor').1)
          (show σ * U t = σ * U t₀ by rw [(ht₀ hcor').2, ← h1, ← htq])
        refine ⟨.inr ⟨0, hcor'⟩, ?_⟩
        rw [← htq, htt, (ht₀ hcor').2]
        rfl
      · obtain ⟨t, ht, htq⟩ := hmov (hother 0 (by decide))
        have hw0 : W t = 0 := (congrArg Prod.snd htq).trans (hhor (hother 1 (by decide)))
        have htT : t ∈ T := (hT t).2 ⟨Ioo_subset_Icc_self ht, hw0⟩
        let τ : {τ // τ ∈ Z} := ⟨σ * U t, Finset.mem_image.2 ⟨t, htT, rfl⟩⟩
        have htt : tz τ = t := hmonoT.injOn (htzT τ) htT (htzU τ)
        refine ⟨.inl τ, ?_⟩
        show (U (tz τ), (0 : ℝ)) = q
        rw [htt, ← htq, hw0]
  refine ⟨Z, h0, hparity, .equiv (Equiv.ofBijective _ hEbij) ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (a | z)
    · exact hmiss a
    · exact hmissz z
  · rintro (a | z)
    · exact hsign a
    · obtain ⟨n1, n2, -⟩ := add_one_ne (S.innerMiss Z z)
      set vec : Fin 3 → ℝ × ℝ := ![(deriv U (moving z), deriv W (moving z)), (1, 0), (0, 1)]
      have hsx : M.sign (xz z) = 1 ↔ 0 < Marking.Site.toReal (χ * cyclicSign B.colour) *
          Link.planeCross (vec (S.innerMiss Z z + 1)) (vec (S.innerMiss Z z + 2)) := by
        rw [h.sign_iff, hmissz]
        obtain ⟨hcyc, hanti⟩ := symm_add_one B.colour (S.innerMiss Z z)
        by_cases hcy : B.colour 1 = B.colour 0 + 1
        · obtain ⟨e1, e2⟩ := hcyc hcy
          rw [← B.colour.eq_symm_apply.1 e1.symm, ← B.colour.eq_symm_apply.1 e2.symm,
            (hcurvez z _ n1).1, (hcurvez z _ n1).2, (hcurvez z _ n2).1, (hcurvez z _ n2).2,
            (hplace z _ n1).2.2, (hplace z _ n2).2.2, hxz, hχ _ (hdom z), cyclicSign, if_pos hcy,
            mul_one, Marking.Site.toReal]
        · obtain ⟨e1, e2⟩ := hanti hcy
          rw [← B.colour.eq_symm_apply.1 e1.symm, ← B.colour.eq_symm_apply.1 e2.symm,
            (hcurvez z _ n1).1, (hcurvez z _ n1).2, (hcurvez z _ n2).1, (hcurvez z _ n2).2,
            (hplace z _ n1).2.2, (hplace z _ n2).2.2, hxz, hχ _ (hdom z), cyclicSign, if_neg hcy,
            mul_neg, mul_one]
          simp only [Marking.Site.toReal, Units.val_neg, Int.cast_neg, Link.planeCross]
          constructor <;> intro <;> linarith
      suffices key : S.innerSign B.direction (χ * cyclicSign B.colour) B.entrySide Z z = 1 ↔
          0 < Marking.Site.toReal (χ * cyclicSign B.colour) *
            Link.planeCross (vec (S.innerMiss Z z + 1)) (vec (S.innerMiss Z z + 2)) by
        show M.sign (xz z) = S.innerSign B.direction (χ * cyclicSign B.colour) B.entrySide Z z
        rw [← hsx] at key
        rcases Int.units_eq_one_or (M.sign (xz z)) with hu | hu <;>
          rcases Int.units_eq_one_or (S.innerSign B.direction (χ * cyclicSign B.colour)
            B.entrySide Z z) with hv | hv <;> rw [hu, hv] at key ⊢ <;> simp at key ⊢
      have hmul : ∀ (r u : ℤˣ) (a : ℝ), (u = 1 ↔ 0 < a) → a ≠ 0 →
          (r * u = 1 ↔ 0 < Marking.Site.toReal r * a) := fun r u a hu ha => by
        rcases Int.units_eq_one_or r with rfl | rfl
        · simpa [Marking.Site.toReal] using hu
        · rcases Int.units_eq_one_or u with rfl | rfl
          · simpa [Marking.Site.toReal] using (hu.1 rfl).le
          · simp [Marking.Site.toReal] at hu ⊢
            exact hu.lt_of_ne ha
      generalize χ * cyclicSign B.colour = r at hsx ⊢
      rcases z with τ | ⟨q, hq⟩
      · obtain ⟨ht, hw0⟩ := htz τ
        have hd := hW' _ (htzT τ)
        have h1 := hside _ (Ioo_subset_Icc_self ht)
        rw [← ((hpos _ (Ioo_subset_Icc_self ht)).2 hw0).not_left, htzU] at h1
        show r * Marking.Site.side B.entrySide Z τ.1 = 1 ↔
          0 < Marking.Site.toReal r * Link.planeCross (vec 0) (vec 1)
        refine hmul r _ _ ?_ (by simpa [vec, Link.planeCross, moving] using hd)
        rw [h1, show Link.planeCross (vec 0) (vec 1) = -deriv W (tz τ) by
          simp [vec, Link.planeCross, moving], not_lt, neg_pos]
        exact ⟨fun hle => hle.lt_of_ne hd, le_of_lt⟩
      · fin_cases q
        · have hd := (hp t₀ (ht₀ hq).1).2.2.2.2
          show -r * B.direction = 1 ↔ 0 < Marking.Site.toReal r * Link.planeCross (vec 2) (vec 0)
          rw [neg_mul, ← mul_neg]
          have hd0 : deriv U t₀ ≠ 0 := fun he => by simp [he] at hd
          refine hmul r _ _ ?_ (by simpa [vec, Link.planeCross, moving] using hd0)
          rcases Int.units_eq_one_or B.direction with he | he <;> rw [hσ, he] at hd <;>
            simp [he, vec, Link.planeCross, moving, Marking.Site.toReal] at hd ⊢ <;> linarith
        · show r = 1 ↔ 0 < Marking.Site.toReal r * Link.planeCross (vec 1) (vec 2)
          simp [vec, Link.planeCross, Marking.Site.toReal_pos_iff]
  · rintro (a | z) c hcm
    · exact hcurve a c hcm
    · obtain ⟨k, rfl⟩ := B.colour.surjective c
      show M.curve (xz z) (B.colour k) = B.line (B.colour.symm (B.colour k))
      rw [Equiv.symm_apply_apply]
      exact (hcurvez z k fun he => hcm (by rw [he]; rfl)).1
  · have hout : ∀ a i, O.On a i → M.pos (f a) i = O.pos a i := fun a i ha => htime a _ ha.1
    rintro i (a | z) (b | w) hx hy hlt
    · show M.pos (f a) i < M.pos (f b) i
      rw [hout a i hx, hout b i hy]
      exact hlt
    · obtain ⟨k, hk, rfl⟩ := Marking.Site.on_inr.1 hy
      rw [Marking.Site.pos_inr hk] at hlt
      show M.pos (f a) (B.line k) < M.pos (xz w) (B.line k)
      rw [hout a _ hx, (hline w k hk).2]
      obtain ⟨-, hI, -⟩ := hplace w k hk
      have hm := Marking.squash_mem (S.lo_lt_hi k)
        (S.innerPos B.direction B.entrySide Z w k)
      have hlt' : O.pos a (B.line k) < Marking.squash (S.lo k) (S.hi k)
        (S.innerPos B.direction B.entrySide Z w k) := hlt
      rcases hO a k (hcor w k hk) hx with hs | hs
      · linarith [hI.1]
      · linarith [show B.hi k = S.hi k from rfl]
    · obtain ⟨k, hk, rfl⟩ := Marking.Site.on_inr.1 hx
      rw [Marking.Site.pos_inr hk] at hlt
      show M.pos (xz z) (B.line k) < M.pos (f b) (B.line k)
      rw [hout b _ hy, (hline z k hk).2]
      obtain ⟨-, hI, -⟩ := hplace z k hk
      have hm := Marking.squash_mem (S.lo_lt_hi k)
        (S.innerPos B.direction B.entrySide Z z k)
      have hlt' : Marking.squash (S.lo k) (S.hi k)
        (S.innerPos B.direction B.entrySide Z z k) < O.pos b (B.line k) := hlt
      rcases hO b k (hcor z k hk) hy with hs | hs
      · linarith [show B.lo k = S.lo k from rfl]
      · linarith [hI.2]
    · obtain ⟨k, hk, rfl⟩ := Marking.Site.on_inr.1 hx
      obtain ⟨k', hk', he⟩ := Marking.Site.on_inr.1 hy
      obtain rfl := B.line_injective (hcor z k hk) (hcor w k' hk') he
      rw [Marking.Site.pos_inr_lt hk hk'] at hlt
      show M.pos (xz z) (B.line k) < M.pos (xz w) (B.line k)
      rw [(hline z k hk).2, (hline w k hk').2]
      fin_cases k
      · have e0 : ∀ v : S.Inner Z, (0 : Fin 3) ≠ S.innerMiss Z v →
            moving v ∈ Icc B.left B.right ∧
              S.innerPos B.direction B.entrySide Z v 0 = σ * U (moving v) := by
          rintro (τ | ⟨q, hq⟩) hv
          · exact ⟨Ioo_subset_Icc_self (htz τ).1, (htzU τ).symm⟩
          · fin_cases q
            · refine ⟨Ioo_subset_Icc_self (ht₀ hq).1, ?_⟩
              show (0 : ℝ) = σ * U t₀
              rw [(ht₀ hq).2, mul_zero]
            · exact absurd rfl hv
        replace hlt : S.innerPos B.direction B.entrySide Z z 0 <
          S.innerPos B.direction B.entrySide Z w 0 := hlt
        rw [(e0 z hk).2, (e0 w hk').2] at hlt
        exact (hmono.lt_iff_lt (e0 z hk).1 (e0 w hk').1).1 hlt
      · have e1 : ∀ v : S.Inner Z, (1 : Fin 3) ≠ S.innerMiss Z v →
            S.innerPos B.direction B.entrySide Z v 1 = (coord v).1 := by
          rintro (τ | ⟨q, hq⟩) hv
          · show σ * τ.1 = U (tz τ)
            rw [← htzU τ, hσσ]
          · fin_cases q
            · exact absurd rfl hv
            · rfl
        replace hlt : S.innerPos B.direction B.entrySide Z z 1 <
          S.innerPos B.direction B.entrySide Z w 1 := hlt
        rw [e1 z hk, e1 w hk'] at hlt
        show B.base + _ < B.base + _
        linarith
      · show B.base' + _ < B.base' + _
        refine add_lt_add_right ?_ B.base'
        have hq₀ : B.corner = true →
            (Marking.Site.side B.entrySide Z 0 = 1 ↔ 0 < W t₀) := fun hq => by
          obtain ⟨ht, hu⟩ := ht₀ hq
          have h1 := hside t₀ (Ioo_subset_Icc_self ht)
          rw [hu, mul_zero] at h1
          rw [h1, (hpos t₀ (Ioo_subset_Icc_self ht)).1 (hno hq t₀ ht hu)]
        rcases z with τ | ⟨q, hq⟩
        · exact absurd rfl hk
        rcases w with τ | ⟨q', hq'⟩
        · exact absurd rfl hk'
        have hw0 := hno hq t₀ (ht₀ hq).1 (ht₀ hq).2
        fin_cases q <;> fin_cases q' <;>
          simp [Marking.Site.innerPos, coord, Marking.Site.toReal_pos_iff,
            Marking.Site.toReal_neg_iff] at hlt ⊢
        · exact lt_of_le_of_ne (not_lt.1 fun h1 => by simp [(hq₀ hq).2 h1] at hlt) hw0
        · exact (hq₀ hq).1 hlt

/-- Changing one curve in a box, with the same ends, keeps the marking up to moves. -/
theorem related [T2Space F] [Finite I] (hc : B.IsChart) (hl : IsLooseSystem col γ)
    (hl' : IsLooseSystem col γ') (heq : ∀ j, j ≠ B.line 0 → γ' j = γ j) (hb : B.IsClear γ)
    (hg : B.IsPass (γ (B.line 0))) (hg' : B.IsPass (γ' (B.line 0)))
    (hagree : ∀ t ∈ Icc B.right (B.left + 1),
      (γ' (B.line 0)).toFun =ᶠ[𝓝 t] (γ (B.line 0)).toFun)
    {Y : Type} {N : Marking col Y} {pt' : Y → F} (h : IsMarkingOf o γ M pt)
    (h' : IsMarkingOf o γ' N pt') : M.Related N := by
  classical
  obtain ⟨X₁, -, M₁, p₁, hM₁, hw₁⟩ := hl.exists_isMarkingOf o B.start
  obtain ⟨X₂, -, M₂, p₂, hM₂, hw₂⟩ := hl'.exists_isMarkingOf o B.start
  obtain ⟨χ, hχ⟩ := exists_chartSign o (s := B.domain)
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
    (⟨((B.first + B.last) / 2, 0), ⟨by
      constructor <;> rcases lt_or_gt_of_ne B.first_ne_last with h2 | h2 <;>
        simp [h2.le] <;> linarith, neg_lt_zero.2 B.height_pos, B.height_pos⟩⟩)
    hc.smooth hc.bijective
  have hb' : B.IsClear γ' := by
    have h1 : γ' (B.line 1) = γ (B.line 1) :=
      heq _ fun he => absurd (B.line_injective (by simp) (by simp) he) (by decide)
    have hnot : ∀ k : Fin 3, k ≠ 0 → ∀ j, col j = B.colour k → γ' j = γ j := fun k hk j hj =>
      heq j fun he => hk (B.colour.injective (by rw [← hj, he, B.col_line 0 (by simp)]))
    refine ⟨fun u hu => h1 ▸ hb.chart_axis u hu, fun hcor v hv => ?_,
      fun q hq j hj hm => ?_, fun q hq j hj hm => ?_, fun q hq j hj hm => ?_⟩
    · rw [heq _ fun he =>
        absurd (B.line_injective (fun _ => hcor) (by simp) he) (by decide)]
      exact hb.chart_vertical hcor v hv
    · by_contra hne
      exact hne (hb.eq_moving q hq j hj (heq j hne ▸ hm))
    · exact hb.eq_horizontal q hq j hj (hnot 1 (by decide) j hj ▸ hm)
    · exact hb.eq_vertical q hq j hj (hnot 2 (by decide) j hj ▸ hm)
  have htwin : ∀ t ∈ Ico B.left (B.left + 1), t ∉ Ioo B.left B.right →
      γ' (B.line 0) t = γ (B.line 0) t ∧
        (γ' (B.line 0)).velocity t = (γ (B.line 0)).velocity t := fun t ht hout => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, t + n ∈ Icc B.right (B.left + 1) := by
      rcases ht.1.eq_or_lt with rfl | hlt
      · exact ⟨1, by push_cast; exact ⟨by linarith [B.right_lt], le_rfl⟩⟩
      · exact ⟨0, by simpa using ⟨not_lt.1 fun hr => hout ⟨hlt, hr⟩, ht.2.le⟩⟩
    have he := hagree _ hn
    refine ⟨?_, ?_⟩
    · rw [← apply_add_int (γ' _) t n, ← apply_add_int (γ _) t n]
      exact he.self_of_nhds
    · rw [← SimpleClosedCurve.velocity_add_int (γ' _) t n,
        ← SimpleClosedCurve.velocity_add_int (γ _) t n]
      exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) he.mfderiv_eq
  have hiff : ∀ z, z ∉ B.region → ∀ j, z ∈ (γ' j).range ↔ z ∈ (γ j).range := by
    intro z hz j
    by_cases hj : j = B.line 0
    swap
    · rw [heq j hj]
    subst hj
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨s, hs, hst⟩ := (γ' (B.line 0)).periodic.exists_mem_Ico one_pos t B.left
      refine ⟨s, ?_⟩
      rw [← (htwin s hs fun hin => hz ?_).1]
      · exact hst.symm
      · exact hst ▸ apply_mem_region hb' hg' (k := 0) (by simp) hin
    · rintro ⟨t, rfl⟩
      obtain ⟨s, hs, hst⟩ := (γ (B.line 0)).periodic.exists_mem_Ico one_pos t B.left
      refine ⟨s, ?_⟩
      rw [(htwin s hs fun hin => hz ?_).1]
      · exact hst.symm
      · exact hst ▸ apply_mem_region hb hg (k := 0) (by simp) hin
  have hexists : ∀ x : {x // p₁ x ∉ B.region}, ∃ y, p₂ y = p₁ x.1 := fun x => by
    obtain ⟨n1, n2, n12⟩ := add_one_ne (M₁.miss x.1)
    exact hM₂.exists_crossing _ _ _ (by
        rw [M₁.col_curve _ _ n1, M₁.col_curve _ _ n2]; exact n12)
      ((hiff _ x.2 _).2 ⟨_, hM₁.apply_time n1⟩) ((hiff _ x.2 _).2 ⟨_, hM₁.apply_time n2⟩)
  choose φ hφ using hexists
  have hon : ∀ x i, M₂.On (φ x) i ↔ M₁.On x.1 i := fun x i => by
    rw [hM₂.on_iff, hM₁.on_iff, hφ, hiff _ x.2]
  have hmiss : ∀ x, M₂.miss (φ x) = M₁.miss x.1 := fun x => by
    by_contra hne
    have hc' := (hon x _).1 (Marking.on_curve (M := M₂) (Ne.symm hne))
    exact hc'.1 (M₂.col_curve _ _ (Ne.symm hne))
  have hcurve : ∀ x c, c ≠ M₁.miss x.1 → M₂.curve (φ x) c = M₁.curve x.1 c := fun x c hc' => by
    have := ((hon x _).2 (Marking.on_curve hc')).2
    rwa [M₁.col_curve _ _ hc'] at this
  have htime : ∀ x c, c ≠ M₁.miss x.1 → M₂.time (φ x) c = M₁.time x.1 c ∧
      (γ' (M₁.curve x.1 c)).velocity (M₁.time x.1 c) =
        (γ (M₁.curve x.1 c)).velocity (M₁.time x.1 c) := fun x c hc' => by
    have h1 := hw₁ x.1 _ (Marking.on_curve hc')
    have h2 := hw₂ (φ x) _ (Marking.on_curve (hmiss x ▸ hc'))
    rw [Marking.pos_curve hc'] at h1
    rw [Marking.pos_curve (hmiss x ▸ hc'), hcurve x c hc'] at h2
    have e2 := hM₂.apply_time (x := φ x) (hmiss x ▸ hc')
    rw [hcurve x c hc', hφ] at e2
    have e1 := hM₁.apply_time hc'
    by_cases hi : M₁.curve x.1 c = B.line 0
    · rw [hi, B.start_line (by simp)] at h1 h2
      rw [hi] at e1 e2 ⊢
      obtain ⟨he, hv⟩ := htwin _ h1 fun hin =>
        x.2 (e1 ▸ apply_mem_region hb hg (k := 0) (by simp) hin)
      exact ⟨eq_of_mem_Ico h2 h1 (e2.trans (e1.symm.trans he.symm)), hv⟩
    · rw [heq _ hi] at e2 ⊢
      exact ⟨eq_of_mem_Ico h2 h1 (e2.trans e1.symm), rfl⟩
  have hsign : ∀ x, M₂.sign (φ x) = M₁.sign x.1 := fun x => by
    obtain ⟨n1, n2, -⟩ := add_one_ne (M₁.miss x.1)
    have hiff' : M₂.sign (φ x) = 1 ↔ M₁.sign x.1 = 1 := by
      rw [hM₂.sign_iff, hM₁.sign_iff, hφ, hmiss, hcurve x _ n1, hcurve x _ n2, (htime x _ n1).1,
        (htime x _ n2).1, (htime x _ n1).2, (htime x _ n2).2]
    rcases Int.units_eq_one_or (M₂.sign (φ x)) with hu | hu <;>
      rcases Int.units_eq_one_or (M₁.sign x.1) with hv | hv <;> simp_all
  set O := M₁.comap (Subtype.val : {x // p₁ x ∉ B.region} → X₁) Subtype.val_injective
  have hO : ∀ x k, (k = 2 → B.corner = true) → O.On x (B.line k) →
      O.pos x (B.line k) ≤ B.lo k ∨ B.hi k ≤ O.pos x (B.line k) :=
    fun x k hk hx => avoid_of_notMem hb hg hM₁ hk hx x.2
  obtain ⟨Z₁, h₁, hp₁, hr₁⟩ := exists_related_insert hc hl hb hg hM₁ hw₁ hχ hO Subtype.val
    Subtype.val_injective (by simp) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ => rfl
  obtain ⟨Z₂, h₂, hp₂, hr₂⟩ := exists_related_insert hc hl' hb' hg' hM₂ hw₂ hχ hO φ
    (fun a b he => Subtype.ext (hM₁.injective (by rw [← hφ a, ← hφ b, he])))
    (fun y => ⟨fun ⟨x, hx⟩ => by rw [← hx, hφ]; exact x.2, fun hy => by
      obtain ⟨n1, n2, n12⟩ := add_one_ne (M₂.miss y)
      obtain ⟨x, hx⟩ := hM₁.exists_crossing _ _ _
        (by rw [M₂.col_curve _ _ n1, M₂.col_curve _ _ n2]; exact n12)
        ((hiff _ hy _).1 ⟨_, hM₂.apply_time n1⟩) ((hiff _ hy _).1 ⟨_, hM₂.apply_time n2⟩)
      exact ⟨⟨x, hx ▸ hy⟩, hM₂.injective ((hφ _).trans hx)⟩⟩)
    hmiss hsign hcurve fun x c hc' => (htime x c hc').1
  refine (h.related hl hM₁).trans (hr₁.symm.trans ((Marking.Site.related_insert ?_).trans
    (hr₂.trans (hM₂.related hl' h'))))
  have hev : Even Z₁.card ↔ Even Z₂.card := hp₁.trans hp₂.symm
  rw [Nat.even_iff, Nat.even_iff] at hev
  omega

end Box

end HandleCalculus

end
