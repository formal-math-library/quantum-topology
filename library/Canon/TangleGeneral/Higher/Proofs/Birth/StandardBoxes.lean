import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraph

/-!
# Straight members between walls

A straight member of a birth stands over a plane through a point of its axis; its height is a
profile of the axis coordinate and a form of the part across.  It is placed over intervals which
lie beyond walls: those of a row leave a gap about the axis above which the form outgrows the
profile, those of a coordinate which is not read leave more room than this coordinate takes
where the rows and the form are within their bounds, and the graph of the profile avoids the
intervals of the two last directions.  These conditions are convex in the intervals, so straight
moves of the intervals keep them.  Nothing here uses coordinates on the planes.

## Main definitions

* `TangleGeneral.Higher.BoxMember`: a straight member over intervals at one parameter.
* `TangleGeneral.Higher.WallBudget`: the bounds of the walls.
* `TangleGeneral.Higher.IsWalled`: the conditions across the axis.
* `TangleGeneral.Higher.IsWalledFold`: those on the profile.

## Main results

* `TangleGeneral.Higher.IsWalled.moved`: straight moves of the intervals keep the walls.
* `TangleGeneral.Higher.IsWalledFold.moved_first`, `moved_last`: and those of the profile.
* `TangleGeneral.Higher.isPlanePlaced_of_walled`: **such members are placed.**
-/

open Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- The horizontal directions of the rows before the axis. -/
abbrev IsLowerRow (p : Fin (n + 1)) (r : Fin (k + n)) : Prop :=
  k ≤ (r : ℕ) ∧ k + n ≤ (r : ℕ) + p + 1 ∧ (r : ℕ) + 1 < k + n

/-- The horizontal directions which are not read. -/
abbrev IsUnread (p : Fin (n + 1)) (r : Fin (k + n)) : Prop :=
  (r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + n

variable {K : Fin (k + (n + 1)) → ℕ}

/-- A straight member over intervals at one parameter: the ends of the intervals, a point and the
velocity of the axis, the part of the plane across it, the form there and the profile. -/
structure BoxMember (k n : ℕ) (K : Fin (k + (n + 1)) → ℕ) where
  /-- The lower ends of the intervals. -/
  lo : ∀ i, Fin (K i + 1) → ℝ
  /-- The upper ends. -/
  hi : ∀ i, Fin (K i + 1) → ℝ
  /-- The point of the axis over zero. -/
  centre : Fin (k + n) → ℝ
  /-- The velocity along the axis. -/
  speed : Fin (k + n) → ℝ
  /-- The vectors of the plane across the axis. -/
  across : Submodule ℝ (Fin (k + n) → ℝ)
  /-- The form across the axis. -/
  form : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) →L[ℝ] ℝ
  /-- The profile. -/
  profile : ℝ → ℝ

namespace BoxMember

variable (M : BoxMember k n K)

/-- The position of a point of the axis. -/
def base (X : ℝ) (r : Fin (k + n)) : ℝ :=
  M.centre r + X * M.speed r

/-- The member over intervals on the straight line to other ones. -/
def moved (lo' hi' : ∀ i, Fin (K i + 1) → ℝ) (t : ℝ) : BoxMember k n K :=
  { M with
    lo := fun i j ↦ (1 - t) * M.lo i j + t * lo' i j
    hi := fun i j ↦ (1 - t) * M.hi i j + t * hi' i j }

end BoxMember

/-- The bounds of walls. -/
structure WallBudget where
  /-- The least value of the axis over the box. -/
  left : ℝ
  /-- The greatest. -/
  right : ℝ
  /-- A bound of the rows across the axis. -/
  width : ℝ
  /-- A bound of the height against the profile over the box. -/
  height : ℝ
  /-- How steep the form is in each row. -/
  steep : ℝ
  /-- The gap at the rows. -/
  gap : ℝ
  /-- The room of the coordinates which are not read. -/
  room : ℝ

variable (p : Fin (n + 1))

/-- **Walls across the axis**, the intervals of each direction on given sides. -/
structure IsWalled (side : ∀ i, Fin (K i + 1) → Bool) (B : WallBudget) (M : BoxMember k n K) :
    Prop where
  /-- There is a time before the last. -/
  pos : 0 < n
  /-- The point over zero has no axis coordinate. -/
  centre_axis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → M.centre r = 0
  /-- The velocity has unit axis coordinate. -/
  speed_axis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → M.speed r = 1
  /-- Vectors across have none. -/
  across_axis : ∀ z ∈ M.across, ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → z r = 0
  /-- They have all values at the rows. -/
  onto : ∀ v : Fin (k + n) → ℝ, ∃ z ∈ M.across, ∀ r, IsLowerRow p r → z r = v r
  /-- The form is symmetrical. -/
  symm : ∀ z z', M.form z z' = M.form z' z
  /-- The form is steep in the rows. -/
  steep_pos : 0 < B.steep
  /-- The gap is not negative. -/
  gap_nonneg : 0 ≤ B.gap
  /-- The axis over the box is within the bounds. -/
  axis_span : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n →
    B.left ≤ M.lo r.castSucc 0 ∧ M.hi r.castSucc (Fin.last _) ≤ B.right
  /-- The rows are within theirs. -/
  row_span : ∀ r, IsLowerRow p r → ∀ X ∈ Icc B.left B.right,
    -B.width ≤ M.lo r.castSucc 0 - M.base X r ∧
      M.hi r.castSucc (Fin.last _) - M.base X r ≤ B.width
  /-- The height is within its bound. -/
  high : ∀ X ∈ Icc B.left B.right, M.hi (Fin.last (k + n)) (Fin.last _) - M.profile X ≤ B.height ∧
    M.profile X - M.lo (Fin.last (k + n)) 0 ≤ B.height
  /-- Beyond the gap the form outgrows the profile. -/
  rise : ∀ X ∈ Icc B.left B.right,
    M.profile X - M.lo (Fin.last (k + n)) 0 ≤ B.steep * B.gap ^ 2
  /-- The intervals of the rows leave the gap. -/
  row : ∀ r, IsLowerRow p r → ∀ j, ∀ X ∈ Icc B.left B.right,
    (side r.castSucc j = true → B.gap ≤ M.lo r.castSucc j - M.base X r) ∧
      (side r.castSucc j = false → M.hi r.castSucc j - M.base X r ≤ -B.gap)
  /-- Those which are not read leave the room. -/
  avoid : ∀ r, IsUnread p r → ∀ j, ∀ X ∈ Icc B.left B.right,
    (side r.castSucc j = true → B.room < M.lo r.castSucc j - M.base X r) ∧
      (side r.castSucc j = false → M.hi r.castSucc j - M.base X r < -B.room)
  /-- Where it is stationary off the rows the form is steep in each row. -/
  neg : ∀ z ∈ M.across, (∀ w ∈ M.across, (∀ r, IsLowerRow p r → w r = 0) → M.form z w = 0) →
    ∀ r, IsLowerRow p r → M.form z z ≤ -(B.steep * z r ^ 2)
  /-- Where the rows and the form are within their bounds so are those which are not read. -/
  confined : ∀ z ∈ M.across, (∀ r, IsLowerRow p r → |z r| ≤ B.width) →
    |M.form z z| ≤ B.height → ∀ r, IsUnread p r → |z r| ≤ B.room

/-- **The conditions on the profile**: over the intervals of the axis on the upper side it is
above the window, over those on the lower side below, and its critical values are below the
intervals of the last time on the upper side and above those on the lower. -/
structure IsWalledFold (side : ∀ i, Fin (K i + 1) → Bool) (M : BoxMember k n K) : Prop where
  /-- The profile over the intervals of the axis. -/
  first : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → ∀ j X,
    (side r.castSucc j = true → M.lo r.castSucc j ≤ X →
      M.hi (Fin.last (k + n)) (Fin.last _) ≤ M.profile X) ∧
    (side r.castSucc j = false → X ≤ M.hi r.castSucc j →
      M.profile X ≤ M.lo (Fin.last (k + n)) 0)
  /-- The critical values. -/
  last : ∀ X, deriv M.profile X = 0 → ∀ j,
    (side (Fin.last (k + n)) j = true → M.profile X < M.lo (Fin.last (k + n)) j) ∧
      (side (Fin.last (k + n)) j = false → M.hi (Fin.last (k + n)) j < M.profile X)

variable {p} {side : ∀ i, Fin (K i + 1) → Bool} {B : WallBudget} {M : BoxMember k n K}
  {lo' hi' : ∀ i, Fin (K i + 1) → ℝ}

/-- **Straight moves of the intervals keep the walls.** -/
theorem IsWalled.moved (h : IsWalled p side B M)
    (h' : IsWalled p side B { M with lo := lo', hi := hi' }) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsWalled p side B (M.moved lo' hi' t) := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have sum : ∀ a : ℝ, (1 - t) * a + t * a = a := fun a ↦ by ring
  have le : ∀ {a b c : ℝ}, a ≤ c → b ≤ c → (1 - t) * a + t * b ≤ c := fun {a b c} ha hb ↦
    (add_le_add (mul_le_mul_of_nonneg_left ha ht') (mul_le_mul_of_nonneg_left hb ht.1)).trans_eq
      (sum c)
  have ge : ∀ {a b c : ℝ}, c ≤ a → c ≤ b → c ≤ (1 - t) * a + t * b := fun {a b c} ha hb ↦
    (sum c).symm.trans_le
      (add_le_add (mul_le_mul_of_nonneg_left ha ht') (mul_le_mul_of_nonneg_left hb ht.1))
  have lt : ∀ {a b c : ℝ}, a < c → b < c → (1 - t) * a + t * b < c := fun {a b c} ha hb ↦
    (convex_Iio c) ha hb ht' ht.1 (sub_add_cancel 1 t)
  have gt : ∀ {a b c : ℝ}, c < a → c < b → c < (1 - t) * a + t * b := fun {a b c} ha hb ↦
    (convex_Ioi c) ha hb ht' ht.1 (sub_add_cancel 1 t)
  exact
  { h with
    axis_span := fun r hr ↦ ⟨ge (h.axis_span r hr).1 (h'.axis_span r hr).1,
      le (h.axis_span r hr).2 (h'.axis_span r hr).2⟩
    row_span := fun r hr X hX ↦ by
      obtain ⟨a₁, a₂⟩ := h.row_span r hr X hX
      obtain ⟨b₁, b₂⟩ := h'.row_span r hr X hX
      have l₁ := ge (add_le_add_left a₁ (M.base X r)) (add_le_add_left b₁ (M.base X r))
      have l₂ := le (add_le_add_left a₂ (M.base X r)) (add_le_add_left b₂ (M.base X r))
      simp only [BoxMember.base, BoxMember.moved] at *
      constructor <;> linarith
    high := fun X hX ↦ by
      have l₁ := le (h.high X hX).1 (h'.high X hX).1
      have l₂ := le (h.high X hX).2 (h'.high X hX).2
      simp only [BoxMember.moved] at *
      constructor <;> linarith
    rise := fun X hX ↦ by
      have l₁ := le (h.rise X hX) (h'.rise X hX)
      simp only [BoxMember.moved] at *
      linarith
    row := fun r hr j X hX ↦ by
      constructor <;> intro hs
      · have l₁ := ge ((h.row r hr j X hX).1 hs) ((h'.row r hr j X hX).1 hs)
        simp only [BoxMember.base, BoxMember.moved] at *
        linarith
      · have l₁ := le ((h.row r hr j X hX).2 hs) ((h'.row r hr j X hX).2 hs)
        simp only [BoxMember.base, BoxMember.moved] at *
        linarith
    avoid := fun r hr j X hX ↦ by
      constructor <;> intro hs
      · have l₁ := gt ((h.avoid r hr j X hX).1 hs) ((h'.avoid r hr j X hX).1 hs)
        simp only [BoxMember.base, BoxMember.moved] at *
        linarith
      · have l₁ := lt ((h.avoid r hr j X hX).2 hs) ((h'.avoid r hr j X hX).2 hs)
        simp only [BoxMember.base, BoxMember.moved] at *
        linarith }

/-- A number over a convex combination is over the less of the two. -/
theorem le_or_of_combination_le {a b t X : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (1 - t) * a + t * b ≤ X) : a ≤ X ∨ b ≤ X := by
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  exact h.not_gt ((convex_Ioi X) hc.1 hc.2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t))

/-- **Straight moves of the other intervals keep the conditions on the profile**, when those of
the last time stay. -/
theorem IsWalledFold.moved_first (h : IsWalledFold side M)
    (h' : IsWalledFold side { M with lo := lo', hi := hi' })
    (hlo : ∀ j, lo' (Fin.last (k + n)) j = M.lo (Fin.last (k + n)) j)
    (hhi : ∀ j, hi' (Fin.last (k + n)) j = M.hi (Fin.last (k + n)) j) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsWalledFold side (M.moved lo' hi' t) := by
  have el : ∀ j, (M.moved lo' hi' t).lo (Fin.last (k + n)) j = M.lo (Fin.last (k + n)) j :=
    fun j ↦ by
    simp only [BoxMember.moved, hlo]
    ring
  have eh : ∀ j, (M.moved lo' hi' t).hi (Fin.last (k + n)) j = M.hi (Fin.last (k + n)) j :=
    fun j ↦ by
    simp only [BoxMember.moved, hhi]
    ring
  refine ⟨fun r hr j X ↦ ?_, fun X hX j ↦ ?_⟩
  · rw [el, eh]
    constructor <;> intro hs hX
    · rcases le_or_of_combination_le ht hX with e | e
      · exact (h.first r hr j X).1 hs e
      · exact hhi _ ▸ (h'.first r hr j X).1 hs e
    · rcases le_or_of_combination_le (a := -M.hi r.castSucc j) (b := -hi' r.castSucc j) (X := -X)
        ht (by simp only [BoxMember.moved] at hX; linarith) with e | e
      · exact (h.first r hr j X).2 hs (neg_le_neg_iff.1 e)
      · exact hlo _ ▸ (h'.first r hr j X).2 hs (neg_le_neg_iff.1 e)
  · rw [el, eh]
    exact h.last X hX j

/-- **Straight moves of the intervals of the last time keep them**, when those of the axis
stay. -/
theorem IsWalledFold.moved_last (h : IsWalledFold side M)
    (h' : IsWalledFold side { M with lo := lo', hi := hi' })
    (hlo : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → ∀ j, lo' r.castSucc j = M.lo r.castSucc j)
    (hhi : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → ∀ j, hi' r.castSucc j = M.hi r.castSucc j)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsWalledFold side (M.moved lo' hi' t) := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine ⟨fun r hr j X ↦ ?_, fun X hX j ↦ ?_⟩
  · have el : (M.moved lo' hi' t).lo r.castSucc j = M.lo r.castSucc j := by
      simp only [BoxMember.moved, hlo r hr]
      ring
    have eh : (M.moved lo' hi' t).hi r.castSucc j = M.hi r.castSucc j := by
      simp only [BoxMember.moved, hhi r hr]
      ring
    rw [el, eh]
    constructor <;> intro hs hX
    · exact convex_Iic (M.profile X) (mem_Iic.2 ((h.first r hr j X).1 hs hX))
        (mem_Iic.2 ((h'.first r hr j X).1 hs ((hlo r hr j).trans_le hX))) ht' ht.1
        (sub_add_cancel 1 t)
    · exact convex_Ici (M.profile X) (mem_Ici.2 ((h.first r hr j X).2 hs hX))
        (mem_Ici.2 ((h'.first r hr j X).2 hs (hX.trans_eq (hhi r hr j).symm))) ht' ht.1
        (sub_add_cancel 1 t)
  · constructor <;> intro hs
    · exact convex_Ioi (M.profile X) (mem_Ioi.2 ((h.last X hX j).1 hs))
        (mem_Ioi.2 ((h'.last X hX j).1 hs)) ht' ht.1 (sub_add_cancel 1 t)
    · exact convex_Iio (M.profile X) (mem_Iio.2 ((h.last X hX j).2 hs))
        (mem_Iio.2 ((h'.last X hX j).2 hs)) ht' ht.1 (sub_add_cancel 1 t)

/-- The height of a member at horizontal coordinates, read at an axis direction. -/
def BoxMember.height (M : BoxMember k n K) (ax : Fin (k + n)) (y : Fin (k + n) → ℝ) : ℝ :=
  M.profile (y ax) + M.form (y - M.centre - y ax • M.speed) (y - M.centre - y ax • M.speed)

/-- The differential of the height. -/
theorem BoxMember.fderiv_height (M : BoxMember k n K) (hM : ∀ z z', M.form z z' = M.form z' z)
    {ax : Fin (k + n)} (hμ : Differentiable ℝ M.profile) (y u : Fin (k + n) → ℝ) :
    fderiv ℝ (M.height ax) y u = deriv M.profile (y ax) * u ax +
      2 * M.form (y - M.centre - y ax • M.speed) (u - u ax • M.speed) := by
  let π : (Fin (k + n) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ax
  have hz : HasFDerivAt (fun y : Fin (k + n) → ℝ ↦ y - M.centre - y ax • M.speed)
      (ContinuousLinearMap.id ℝ _ - π.smulRight M.speed) y :=
    ((hasFDerivAt_id y).sub_const M.centre).sub (π.hasFDerivAt.smul_const M.speed)
  have h₁ : HasFDerivAt (fun y : Fin (k + n) → ℝ ↦ M.profile (y ax))
      (deriv M.profile (y ax) • π) y :=
    (hμ (y ax)).hasDerivAt.comp_hasFDerivAt y π.hasFDerivAt
  have h₂ := (M.form.hasFDerivAt.comp y hz).clm_apply hz
  rw [show M.height ax = fun y ↦ M.profile (y ax) +
      M.form (y - M.centre - y ax • M.speed) (y - M.centre - y ax • M.speed) from rfl,
    show fderiv ℝ (fun y : Fin (k + n) → ℝ ↦ M.profile (y ax) +
      M.form (y - M.centre - y ax • M.speed) (y - M.centre - y ax • M.speed)) y = _ from
      (h₁.fun_add h₂).fderiv]
  show deriv M.profile (y ax) * u ax + (M.form (y - M.centre - y ax • M.speed)
      (u - u ax • M.speed) + M.form (u - u ax • M.speed) (y - M.centre - y ax • M.speed)) = _
  rw [hM (u - u ax • M.speed)]
  ring

/-- **Straight members between walls are placed**: a graph over planes which at each parameter is
that of a member between walls, over its intervals, is submersive to the later coordinates over
each interval in the box. -/
theorem isPlanePlaced_of_walled {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
    {P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (I : ∀ i, IntSimplex (K i) l) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)
    (hw : ∀ s : ExtSimplex l, ∃ (side : ∀ i, Fin (K i + 1) → Bool) (B : WallBudget)
      (M : BoxMember k n K), IsWalled p side B M ∧ IsWalledFold side M ∧
      (∀ i j, M.lo i j = (I i).a j s ∧ M.hi i j = (I i).b j s) ∧ M.centre = c s.1 ∧
      (∀ u, P s.1 u = u ↔ u - u ax • M.speed ∈ M.across) ∧
      Differentiable ℝ M.profile ∧ ∀ y, h (y, s.1) = M.height ax y) :
    IsPlanePlaced c P h I := by
  intro x hx i j h₁ h₂ w
  obtain ⟨side, B, M, hM, hF, hI, hc, hP, hμ, hheight⟩ := hw x.2.2
  obtain ⟨hbox, hplane, hlast⟩ := hx
  set y := horizontal k n x.2.1 with hy
  set X := y ax with hX
  set z := y - M.centre - X • M.speed with hz
  have hzM : z ∈ M.across := by
    have h₀ := (hP _).1 hplane
    rwa [← hc, show (y - M.centre) ax = X by simp [hM.centre_axis ax hax, X]] at h₀
  have hcoord : ∀ r : Fin (k + n), x.2.1 r.castSucc = M.base X r + z r := fun r ↦ by
    simp [hz, BoxMember.base, hy, horizontal]
  have hin : ∀ i, x.2.1 i ∈ Ioo (M.lo i 0) (M.hi i (Fin.last _)) := fun i ↦ by
    rw [(hI i 0).1, (hI i (Fin.last _)).2]
    exact hbox i
  have hXI : X ∈ Icc B.left B.right := by
    obtain ⟨s₁, s₂⟩ := hM.axis_span ax hax
    exact ⟨s₁.trans (hin ax.castSucc).1.le, (hin ax.castSucc).2.le.trans s₂⟩
  have hval : x.2.1 (Fin.last (k + n)) = M.profile X + M.form z z := by
    rw [hlast, hheight]
    rfl
  have hup : M.profile X + M.form z z < M.hi (Fin.last (k + n)) (Fin.last _) :=
    hval ▸ (hin (Fin.last (k + n))).2
  have hdown : M.lo (Fin.last (k + n)) 0 < M.profile X + M.form z z :=
    hval ▸ (hin (Fin.last (k + n))).1
  have hd : ∀ u, graphVector h y x.2.2.1 u (Fin.last (k + n)) =
      deriv M.profile X * u ax + 2 * M.form z (u - u ax • M.speed) := fun u ↦ by
    have e : (fderiv ℝ h (y, x.2.2.1)).comp (ContinuousLinearMap.inl ℝ _ _) =
        fderiv ℝ (M.height ax) y := by
      have := ((hh.differentiable (by simp) (y, x.2.2.1)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) y x.2.2.1)).fderiv
      rw [← this]
      exact congrArg (fun f ↦ fderiv ℝ f y) (funext hheight)
    simp only [graphVector, e, add_apply, ContinuousLinearMap.smulRight_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [horizontalIncl, lastUnit, M.fderiv_height hM.symm hμ, hz, X]
  have hhor : ∀ u (r : Fin (k + n)), graphVector h y x.2.2.1 u r.castSucc = u r := fun u r ↦
    congrFun (horizontal_graphVector (h := h) y x.2.2.1 u) r
  have hwidth : ∀ r, IsLowerRow p r → |z r| ≤ B.width := fun r hr ↦ by
    obtain ⟨w₁, w₂⟩ := hM.row_span r hr X hXI
    obtain ⟨i₁, i₂⟩ := hin r.castSucc
    rw [hcoord] at i₁ i₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hzero : (∀ v ∈ M.across, M.form z v = 0) → z = 0 := fun hst ↦ by
    have hzz := hst z hzM
    have hrows : ∀ r, IsLowerRow p r → z r = 0 := fun r hr ↦ by
      have := hM.neg z hzM (fun v hv _ ↦ hst v hv) r hr
      refine sq_eq_zero_iff.1 (le_antisymm ?_ (sq_nonneg _))
      exact nonpos_of_mul_nonpos_right (by linarith : B.steep * z r ^ 2 ≤ 0) hM.steep_pos
    funext r
    by_cases hr : IsUnread p r
    · by_contra hne
      -- all multiples are within the bounds
      have hall : ∀ a : ℝ, |a * z r| ≤ B.room := fun a ↦ by
        have h := hM.confined (a • z) (M.across.smul_mem a hzM) (fun r' hr' ↦ by
            simpa [hrows r' hr'] using (abs_nonneg (z r')).trans (hwidth r' hr'))
          (by
            rw [map_smul, map_smul, _root_.smul_apply, hzz, smul_zero, smul_zero, abs_zero]
            linarith [(hM.high X hXI).1]) r hr
        simpa using h
      have h := hall ((B.room + 1) / z r)
      rw [div_mul_cancel₀ _ hne] at h
      linarith [le_abs_self (B.room + 1)]
    · rw [not_or, not_lt, not_lt] at hr
      rcases eq_or_ne ((r : ℕ) + 1) (k + n) with e | e
      · exact hM.across_axis z hzM r e
      · exact hrows r ⟨hr.1, hr.2, by omega⟩
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨v, hv, hne⟩ : ∃ v, P x.2.2.1 v = v ∧
        graphVector h y x.2.2.1 v (Fin.last (k + n)) ≠ 0 := by
      by_contra hc'
      push Not at hc'
      have hμ0 : deriv M.profile X = 0 := by
        have e := hc' M.speed ((hP _).2 (by simp [hM.speed_axis ax hax]))
        simpa [hd, hM.speed_axis ax hax] using e
      have hz0 : z = 0 := hzero fun v hv ↦ by
        have hva := hM.across_axis v hv ax hax
        have e := hc' v ((hP v).2 (by simpa [hva] using hv))
        simpa [hd, hva] using e
      rw [hz0, map_zero, add_zero] at hval
      rcases hF.last X hμ0 j with ⟨f₁, f₂⟩
      have l₁ := (hI (Fin.last (k + n)) j).1 ▸ h₁.trans_eq hval
      have l₂ := (hI (Fin.last (k + n)) j).2 ▸ hval.symm.trans_le h₂
      cases hs : side (Fin.last (k + n)) j
      · exact (f₂ hs).not_ge l₂
      · exact (f₁ hs).not_ge l₁
    refine ⟨(w ⟨Fin.last (k + n), le_rfl⟩ / graphVector h y x.2.2.1 v (Fin.last (k + n))) • v,
      by rw [map_smul, hv], fun ⟨r, hr⟩ ↦ ?_⟩
    obtain rfl : r = Fin.last (k + n) := Fin.last_le_iff.1 hr
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ hne
  | cast r₀ =>
    rw [← (hI _ j).1, hcoord] at h₁
    rw [← (hI _ j).2, hcoord] at h₂
    -- only rows come after an interval in the box
    have hread : ¬ IsUnread p r₀ := fun hr ↦ by
      have hsign : |M.form z z| ≤ B.height := by
        obtain ⟨b₁, b₂⟩ := hM.high X hXI
        exact abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨r₁, r₂⟩ := abs_le.1 (hM.confined z hzM hwidth hsign r₀ hr)
      obtain ⟨a₁, a₂⟩ := hM.avoid r₀ hr j X hXI
      cases hs : side r₀.castSucc j
      · linarith [a₂ hs]
      · linarith [a₁ hs]
    rw [not_or, not_lt, not_lt] at hread
    obtain ⟨hr₁, hr₂⟩ := hread
    -- a vector across with these coordinates zero along which the height varies
    obtain ⟨v, hvM, hv0, hv⟩ : ∃ v ∈ M.across,
        (∀ r, IsLowerRow p r → r₀ ≤ r → v r = 0) ∧ M.form z v ≠ 0 := by
      by_contra hc'
      push Not at hc'
      rcases eq_or_ne ((r₀ : ℕ) + 1) (k + n) with e | e
      · have hz0 : z = 0 := hzero fun v hv ↦ hc' v hv fun r hr hle ↦ by
          have := Fin.le_def.1 hle
          have := hr.2.2
          omega
        obtain rfl : r₀ = ax := Fin.ext (by omega)
        rw [hz0] at h₁ h₂ hup hdown
        simp only [BoxMember.base, hM.centre_axis r₀ hax, hM.speed_axis r₀ hax, Pi.zero_apply,
          mul_one, zero_add, add_zero, map_zero] at h₁ h₂ hup hdown
        obtain ⟨f₁, f₂⟩ := hF.first r₀ hax j X
        cases hs : side r₀.castSucc j
        · exact hdown.not_ge (f₂ hs h₂)
        · exact hup.not_ge (f₁ hs h₁)
      · have hlr : IsLowerRow p r₀ := ⟨hr₁, hr₂, by omega⟩
        have hneg := hM.neg z hzM (fun v hv h0 ↦ hc' v hv fun r hr _ ↦ h0 r hr) r₀ hlr
        have hgap : B.gap ^ 2 ≤ z r₀ ^ 2 := by
          obtain ⟨a₁, a₂⟩ := hM.row r₀ hlr j X hXI
          cases hs : side r₀.castSucc j
          · have := a₂ hs
            nlinarith [hM.gap_nonneg]
          · exact pow_le_pow_left₀ hM.gap_nonneg (by linarith [a₁ hs]) 2
        linarith [mul_le_mul_of_nonneg_left hgap hM.steep_pos.le, hM.rise X hXI]
    have hva := hM.across_axis v hvM ax hax
    have hle : r₀ ≤ ax := Fin.le_def.2 (by omega)
    set a := w ⟨ax.castSucc, Fin.castSucc_le_castSucc_iff.2 hle⟩
    obtain ⟨z', hz'M, hz'⟩ := hM.onto fun r ↦ if h : r₀ ≤ r then
      w ⟨r.castSucc, Fin.castSucc_le_castSucc_iff.2 h⟩ - a * M.speed r else 0
    set u₀ := a • M.speed + z'
    have hu₀ : u₀ ax = a := by simp [u₀, hM.speed_axis ax hax, hM.across_axis z' hz'M ax hax]
    set q := (w ⟨Fin.last (k + n), Fin.le_last _⟩ -
      graphVector h y x.2.2.1 u₀ (Fin.last (k + n))) / (2 * M.form z v)
    have hu₁ : P x.2.2.1 u₀ = u₀ := (hP _).2 (by rw [hu₀]; simpa [u₀] using hz'M)
    refine ⟨u₀ + q • v, ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · rw [map_add, map_smul, hu₁, (hP v).2 (by simpa [hva] using hvM)]
    induction r using Fin.lastCases with
    | last =>
      show graphVector h y x.2.2.1 (u₀ + q • v) (Fin.last (k + n)) = _
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, hd v, hva]
      simp only [mul_zero, zero_add, zero_smul, sub_zero, smul_eq_mul, q]
      rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hv)]
      exact add_sub_cancel _ _
    | cast r =>
      have hr' : r₀ ≤ r := Fin.castSucc_le_castSucc_iff.1 hr
      rw [hhor]
      rcases eq_or_ne ((r : ℕ) + 1) (k + n) with e | e
      · obtain rfl : r = ax := Fin.ext (by omega)
        simp [hu₀, hva, a]
      · have hlr : IsLowerRow p r :=
          ⟨by have := Fin.le_def.1 hr'; omega, by have := Fin.le_def.1 hr'; omega, by
            have : (r : ℕ) < k + n := r.isLt
            omega⟩
        simp [u₀, hv0 r hlr hr', hz' r hlr, dif_pos hr']

end TangleGeneral.Higher
