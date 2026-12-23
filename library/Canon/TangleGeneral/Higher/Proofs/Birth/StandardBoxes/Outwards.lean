import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes

/-!
# Walls moved outwards one after the other

Between intervals and walls further out on their sides the coordinates which are not read move
first, then the rows, then the axis.  While the first move the given bounds hold; while the rows
move, the given gap holds with the room of the walls further out, over the given part of the axis;
while the axis moves, all bounds are those of the walls further out.  So a member between walls at
both ends is so on the whole way.

## Main definitions

* `TangleGeneral.Higher.IsOutward`: intervals further out on their sides, with the same last times.

## Main results

* `TangleGeneral.Higher.IsWalled.exists_outwards`: **the members on the way are between walls.**
* `TangleGeneral.Higher.IsWalledFold.outwards`: and their profiles.
-/

open Set Function HigherBord

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- **Intervals further out on their sides**, within longer spans, with the same last times. -/
structure IsOutward (side : ∀ i, Fin (K i + 1) → Bool) (lo hi lo' hi' : ∀ i, Fin (K i + 1) → ℝ) :
    Prop where
  /-- On the upper side the lower ends go up. -/
  up : ∀ i j, side i j = true → lo i j ≤ lo' i j
  /-- On the lower side the upper ends go down. -/
  down : ∀ i j, side i j = false → hi' i j ≤ hi i j
  /-- The spans grow. -/
  span : ∀ i, lo' i 0 ≤ lo i 0 ∧ hi i (Fin.last _) ≤ hi' i (Fin.last _)
  /-- The lower ends of the last times stay. -/
  last_lo : ∀ j, lo' (Fin.last (k + n)) j = lo (Fin.last (k + n)) j
  /-- So do the upper ends. -/
  last_hi : ∀ j, hi' (Fin.last (k + n)) j = hi (Fin.last (k + n)) j

namespace BoxMember

/-- The member over intervals on the way to other ones, with a time for each direction. -/
def movedBy (M : BoxMember k n K) (lo' hi' : ∀ i, Fin (K i + 1) → ℝ)
    (θ : Fin (k + (n + 1)) → ℝ) : BoxMember k n K :=
  { M with
    lo := fun i j ↦ (1 - θ i) * M.lo i j + θ i * lo' i j
    hi := fun i j ↦ (1 - θ i) * M.hi i j + θ i * hi' i j }

end BoxMember

/-- Between two numbers a combination is at least the less and at most the greater. -/
theorem combination_mem_Icc {a b θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (h : a ≤ b) :
    (1 - θ) * a + θ * b ∈ Icc a b := by
  constructor <;>
    nlinarith [mul_nonneg hθ.1 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 h)]

variable {p : Fin (n + 1)} {side : ∀ i, Fin (K i + 1) → Bool} {B₀ B : WallBudget}
  {M : BoxMember k n K} {lo' hi' : ∀ i, Fin (K i + 1) → ℝ} {θ : Fin (k + (n + 1)) → ℝ}

/-- **The conditions on the profile stay** as the intervals move outwards. -/
theorem IsWalledFold.outwards (h : IsWalledFold side M) (ho : IsOutward side M.lo M.hi lo' hi')
    (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) : IsWalledFold side (M.movedBy lo' hi' θ) := by
  have el : ∀ j, (M.movedBy lo' hi' θ).lo (Fin.last (k + n)) j = M.lo (Fin.last (k + n)) j :=
    fun j ↦ by
      simp only [BoxMember.movedBy, ho.last_lo]
      ring
  have eh : ∀ j, (M.movedBy lo' hi' θ).hi (Fin.last (k + n)) j = M.hi (Fin.last (k + n)) j :=
    fun j ↦ by
      simp only [BoxMember.movedBy, ho.last_hi]
      ring
  refine ⟨fun r hr j X ↦ ?_, fun X hX j ↦ by rw [el, eh]; exact h.last X hX j⟩
  rw [el, eh]
  exact ⟨fun hs hX ↦ (h.first r hr j X).1 hs
      ((combination_mem_Icc (hθ _) (ho.up _ j hs)).1.trans hX),
    fun hs hX ↦ (h.first r hr j X).2 hs <| hX.trans <| by
      have e := (combination_mem_Icc (a := hi' r.castSucc j) (b := M.hi r.castSucc j)
        (θ := 1 - θ r.castSucc) ⟨sub_nonneg.2 (hθ _).2, by linarith [(hθ r.castSucc).1]⟩
        (ho.down _ j hs)).2
      simp only [BoxMember.movedBy]
      linarith⟩

/-- **Between walls on the whole way**: the coordinates which are not read move first, at the time
`u`, then the rows, at `a`, then the axis, at `b`. -/
theorem IsWalled.exists_outwards (h₀ : IsWalled p side B₀ M)
    (h : IsWalled p side B { M with lo := lo', hi := hi' })
    (ho : IsOutward side M.lo M.hi lo' hi') (hwin : B.left ≤ B₀.left ∧ B₀.right ≤ B.right)
    {u a b : ℝ} (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1)
    (hu : ∀ r : Fin (k + n), IsUnread p r → θ r.castSucc = u)
    (ha : ∀ r : Fin (k + n), IsLowerRow p r → θ r.castSucc = a)
    (hb : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → θ r.castSucc = b)
    (hua : a = 0 ∨ u = 1) (hab : b = 0 ∨ a = 1) :
    ∃ B', IsWalled p side B' (M.movedBy lo' hi' θ) := by
  have up : ∀ i j, side i j = true →
      (1 - θ i) * M.lo i j + θ i * lo' i j ∈ Icc (M.lo i j) (lo' i j) := fun i j hs ↦
    combination_mem_Icc (hθ i) (ho.up i j hs)
  have down : ∀ i j, side i j = false →
      hi' i j ≤ (1 - θ i) * M.hi i j + θ i * hi' i j ∧
        (1 - θ i) * M.hi i j + θ i * hi' i j ≤ M.hi i j := fun i j hs ↦ by
    have e := combination_mem_Icc (θ := 1 - θ i) ⟨sub_nonneg.2 (hθ i).2, by linarith [(hθ i).1]⟩
      (ho.down i j hs)
    exact ⟨by linarith [e.1], by linarith [e.2]⟩
  have span : ∀ i, lo' i 0 ≤ (1 - θ i) * M.lo i 0 + θ i * lo' i 0 ∧
      (1 - θ i) * M.hi i (Fin.last _) + θ i * hi' i (Fin.last _) ≤ hi' i (Fin.last _) := fun i ↦ by
    have e := combination_mem_Icc (θ := 1 - θ i) ⟨sub_nonneg.2 (hθ i).2, by linarith [(hθ i).1]⟩
      (ho.span i).1
    exact ⟨by linarith [e.1], (combination_mem_Icc (hθ i) (ho.span i).2).2⟩
  have el : ∀ j, (1 - θ (Fin.last (k + n))) * M.lo (Fin.last (k + n)) j +
      θ (Fin.last (k + n)) * lo' (Fin.last (k + n)) j = M.lo (Fin.last (k + n)) j := fun j ↦ by
    rw [ho.last_lo]
    ring
  have eh : ∀ j, (1 - θ (Fin.last (k + n))) * M.hi (Fin.last (k + n)) j +
      θ (Fin.last (k + n)) * hi' (Fin.last (k + n)) j = M.hi (Fin.last (k + n)) j := fun j ↦ by
    rw [ho.last_hi]
    ring
  rcases hua with rfl | rfl
  · -- only the coordinates which are not read move
    obtain rfl : b = 0 := hab.resolve_right zero_ne_one
    exact ⟨B₀, { h₀ with
      axis_span := fun r hr ↦ by simpa [BoxMember.movedBy, hb r hr] using h₀.axis_span r hr
      row_span := fun r hr X hX ↦ by
        simpa [BoxMember.movedBy, BoxMember.base, ha r hr] using h₀.row_span r hr X hX
      high := fun X hX ↦ by simpa only [BoxMember.movedBy, el, eh] using h₀.high X hX
      rise := fun X hX ↦ by simpa only [BoxMember.movedBy, el] using h₀.rise X hX
      row := fun r hr j X hX ↦ by
        simpa [BoxMember.movedBy, BoxMember.base, ha r hr] using h₀.row r hr j X hX
      avoid := fun r hr j X hX ↦
        ⟨fun hs ↦ ((h₀.avoid r hr j X hX).1 hs).trans_le (sub_le_sub_right (up _ j hs).1 _),
          fun hs ↦ (sub_le_sub_right (down _ j hs).2 _).trans_lt
            ((h₀.avoid r hr j X hX).2 hs)⟩ }⟩
  rcases hab with rfl | rfl
  · -- the rows move over the given part of the axis
    have sub : ∀ {X}, X ∈ Icc B₀.left B₀.right → X ∈ Icc B.left B.right := fun hX ↦
      ⟨hwin.1.trans hX.1, hX.2.trans hwin.2⟩
    exact ⟨{ B with left := B₀.left, right := B₀.right, steep := B₀.steep, gap := B₀.gap },
      { h₀ with
        axis_span := fun r hr ↦ by simpa [BoxMember.movedBy, hb r hr] using h₀.axis_span r hr
        row_span := fun r hr X hX ↦ by
          obtain ⟨e₁, e₂⟩ := h.row_span r hr X (sub hX)
          exact ⟨e₁.trans (sub_le_sub_right (span _).1 _),
            (sub_le_sub_right (span _).2 _).trans e₂⟩
        high := fun X hX ↦ by
          have e := h.high X (sub hX)
          simp only [ho.last_lo, ho.last_hi] at e
          simpa only [BoxMember.movedBy, el, eh] using e
        rise := fun X hX ↦ by simpa only [BoxMember.movedBy, el] using h₀.rise X hX
        row := fun r hr j X hX ↦
          ⟨fun hs ↦ ((h₀.row r hr j X hX).1 hs).trans (sub_le_sub_right (up _ j hs).1 _),
            fun hs ↦ (sub_le_sub_right (down _ j hs).2 _).trans ((h₀.row r hr j X hX).2 hs)⟩
        avoid := fun r hr j X hX ↦ by
          simpa [BoxMember.movedBy, BoxMember.base, hu r hr] using h.avoid r hr j X (sub hX)
        confined := h.confined }⟩
  · -- the axis moves
    exact ⟨B, { h with
      axis_span := fun r hr ↦
        ⟨(h.axis_span r hr).1.trans (span _).1, (span _).2.trans (h.axis_span r hr).2⟩
      row_span := fun r hr X hX ↦ by
        simpa [BoxMember.movedBy, BoxMember.base, ha r hr] using h.row_span r hr X hX
      high := fun X hX ↦ by
        have e := h.high X hX
        simp only [ho.last_lo, ho.last_hi] at e
        simpa only [BoxMember.movedBy, el, eh] using e
      rise := fun X hX ↦ by
        have e := h.rise X hX
        simp only [ho.last_lo] at e
        simpa only [BoxMember.movedBy, el] using e
      row := fun r hr j X hX ↦ by
        simpa [BoxMember.movedBy, BoxMember.base, ha r hr] using h.row r hr j X hX
      avoid := fun r hr j X hX ↦ by
        simpa [BoxMember.movedBy, BoxMember.base, hu r hr] using h.avoid r hr j X hX }⟩

end TangleGeneral.Higher
