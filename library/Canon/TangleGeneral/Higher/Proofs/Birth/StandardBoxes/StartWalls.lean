import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FarWalls

/-!
# The walls of the first member

Let the intervals of a straight member be narrow about its axis in the rows and in the last time,
keep a distance from it in the rows and a room in the coordinates which are not read, so that where
the form is stationary off the rows and within the height the rows are within the distance, and
where rows and form are within their bounds so are the coordinates which are not read.  Then the
member is between walls: as the form scales by squares it is steep with the height over the square
of the distance.  The side of an interval is the same at all points of the axis over the window.

## Main results

* `TangleGeneral.Higher.side_of_avoids`: **one side along the axis.**
* `TangleGeneral.Higher.SaddlePath.IsSaddle.isWalled_of_bounds`: **the first member between
  walls.**
-/

open Set Function

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **One side along the axis**: an interval which a moving point with affine position keeps off
by a distance stays on its side. -/
theorem side_of_avoids {c v a b D X₁ X : ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (hX₁ : X₁ ∈ J)
    (hX : X ∈ J) (hab : a ≤ b) (hD : 0 ≤ D)
    (h : ∀ Y ∈ J, c + Y * v + D < a ∨ b + D < c + Y * v) :
    (c + X₁ * v < a → D < a - (c + X * v)) ∧ (b < c + X₁ * v → b - (c + X * v) < -D) := by
  -- between two points on either side there would be one at the lower end
  have key : ∀ {Y Z : ℝ}, Y ∈ J → Z ∈ J → c + Y * v < a → ¬ b + D < c + Z * v :=
    fun {Y Z} hY hZ h₁ h₂ ↦ by
    obtain ⟨T, hT, e⟩ := intermediate_value_uIcc (a := Y) (b := Z) (f := fun T ↦ c + T * v)
      (Continuous.continuousOn (by fun_prop))
      (show a ∈ uIcc (c + Y * v) (c + Z * v) from Icc_subset_uIcc ⟨h₁.le, by linarith⟩)
    dsimp only at e
    rcases h T (hJ.ordConnected.uIcc_subset hY hZ hT) with e' | e' <;> linarith
  constructor <;> intro h₁
  · rcases h X hX with e | e
    · linarith
    · exact absurd e (key hX₁ hX h₁)
  · rcases h X hX with e | e
    · refine absurd ?_ (key hX hX₁ (by linarith))
      rcases h X₁ hX₁ with e' | e' <;> linarith
    · linarith

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {p : Fin (n + 1)} {σ : ℝ}
  {Q : SaddlePath k n S T} {K : Fin (k + (n + 1)) → ℕ} {side : ∀ i, Fin (K i + 1) → Bool}

/-- **The first member between walls.** -/
theorem SaddlePath.IsSaddle.isWalled_of_bounds (hQ : Q.IsSaddle p σ) (q : S × T)
    {lo hi : ∀ i, Fin (K i + 1) → ℝ} {left right w H D room : ℝ} (hH : 0 < H) (hD : 0 < D)
    (haxis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n →
      left ≤ lo r.castSucc 0 ∧ hi r.castSucc (Fin.last _) ≤ right)
    (hwindow : ∀ X ∈ Icc left right, hi (Fin.last (k + n)) (Fin.last _) - Q.profile (X, q) ≤ H ∧
      Q.profile (X, q) - lo (Fin.last (k + n)) 0 ≤ H)
    (hnarrow : ∀ r, IsLowerRow p r → ∀ X ∈ Icc left right,
      -w ≤ lo r.castSucc 0 - (Q.centre q r + X * Q.speed q r) ∧
        hi r.castSucc (Fin.last _) - (Q.centre q r + X * Q.speed q r) ≤ w)
    (hrow : ∀ r, IsLowerRow p r → ∀ j, ∀ X ∈ Icc left right,
      (side r.castSucc j = true → D ≤ lo r.castSucc j - (Q.centre q r + X * Q.speed q r)) ∧
        (side r.castSucc j = false → hi r.castSucc j - (Q.centre q r + X * Q.speed q r) ≤ -D))
    (havoid : ∀ r, IsUnread p r → ∀ j, ∀ X ∈ Icc left right,
      (side r.castSucc j = true → room < lo r.castSucc j - (Q.centre q r + X * Q.speed q r)) ∧
        (side r.castSucc j = false → hi r.castSucc j - (Q.centre q r + X * Q.speed q r) < -room))
    (hrows : ∀ z, Q.acrossProj q z = z → (∀ v, Q.form q z (Q.restProj q v) = 0) →
      |Q.form q z z| ≤ H → ∀ r, IsLowerRow p r → |z r| ≤ D)
    (hunread : ∀ z, Q.acrossProj q z = z → (∀ r, IsLowerRow p r → |z r| ≤ w) →
      |Q.form q z z| ≤ H → ∀ r, IsUnread p r → |z r| ≤ room) :
    IsWalled p side ⟨left, right, w, H, H / D ^ 2, D, room⟩ (Q.member q lo hi) where
  pos := hQ.pos
  centre_axis := hQ.centre_axis q
  speed_axis := hQ.speed_axis q
  across_axis z hz := hQ.across_axis q z hz
  onto v := hQ.onto q v
  symm := hQ.symm q
  steep_pos := by positivity
  gap_nonneg := hD.le
  axis_span := haxis
  row_span := hnarrow
  high := hwindow
  rise X hX := by
    show Q.profile (X, q) - lo (Fin.last (k + n)) 0 ≤ H / D ^ 2 * D ^ 2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne')]
    exact (hwindow X hX).2
  row := hrow
  avoid := havoid
  neg z hz hst r hr := by
    replace hz : Q.acrossProj q z = z := hz
    have hst' : ∀ v, Q.form q z (Q.restProj q v) = 0 := fun v ↦
      hst _ (hQ.rest_mem q v).1 (hQ.rest_mem q v).2
    show Q.form q z z ≤ -(H / D ^ 2 * z r ^ 2)
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    set f := Q.form q z z with hf
    have hneg : f < 0 := hQ.neg q z hz hst' hz0
    -- the multiple of height `H`
    set t := Real.sqrt (H / -f)
    have ht : t ^ 2 = H / -f := Real.sq_sqrt (div_nonneg hH.le (neg_nonneg.2 hneg.le))
    have hD' := hrows (t • z) (by rw [map_smul, hz]) (fun v ↦ by simp [hst' v]) ?_ r hr
    · have h₂ := sq_le_sq.2 (hD'.trans (le_abs_self D))
      rw [Pi.smul_apply, smul_eq_mul, mul_pow, ht, div_mul_eq_mul_div,
        div_le_iff₀ (neg_pos.2 hneg)] at h₂
      rw [div_mul_eq_mul_div, le_neg, div_le_iff₀ (pow_pos hD 2)]
      linarith
    · have e : Q.form q (t • z) (t • z) = t ^ 2 * f := by
        simp [hf, sq, mul_assoc]
      rw [e, ht, abs_le]
      rw [div_mul_eq_mul_div, mul_div_assoc, show f / -f = -1 by rw [div_neg, div_self hneg.ne]]
      constructor <;> linarith
  confined := hunread

end TangleGeneral.Higher
