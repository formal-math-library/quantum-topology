/-
The turning curve in space and the blocks placed along it.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Profile
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Ribbon

/-!
# The turning curve in space

The turning curve in each of the slabs of the turned coupon, and the ribbons which affine maps
place along it.

## Main definitions

* `BordismPresentation.ModularFunctor.turnCurve`: the turning curve in space.
* `BordismPresentation.ModularFunctor.turnBlock`: the block of the upper turn.
* `BordismPresentation.ModularFunctor.placing`: the affine maps onto blocks.

## Main results

* `BordismPresentation.ModularFunctor.map_placing_forwards`, `map_placing_backwards`.
-/

open CategoryTheory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The turning curve in space, with the shift of the lines above the coupon. -/
def turnCurve (v : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, turnPlace v - 1 / 4 * turnStep (8 * turnHeight v - 3), turnHeight v)

/-- The turning curve is smooth. -/
theorem contDiff_turnCurve : ContDiff ℝ ∞ turnCurve := by
  have := contDiff_turnHeight
  have := contDiff_turnPlace
  have := contDiff_turnStep
  unfold turnCurve
  fun_prop

/-- The block of the upper turn. -/
def turnBlock (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (z.1, z.2.1 / 2, 1 / 2 + z.2.2 / 8)

/-- The affine map onto the block at the place `a + b y` and the height `e + k t`. -/
def placing (a b e k : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (z.1, a + b * z.2.1, e + k * z.2.2)

/-- The turning curve up to the first turn. -/
theorem turnCurve_first {v : ℝ} (h : v ≤ 1 / 2) :
    turnCurve v = (1 / 2, 1 / 2 - turnStep (8 * v) / 8 - turnStep (8 * v - 3) / 4, v) := by
  rw [turnCurve, turnHeight_of_le h, turnPlace, turnStep_of_le (s := 8 * v - 4) (by linarith),
    turnStep_of_le (s := 8 * v - 7) (by linarith), turnStep_of_le (s := 8 * v - 11) (by linarith)]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show _ = _
  ring

/-- The turning curve on the upper turn. -/
theorem turnCurve_upper {v : ℝ} (h : v ∈ Icc (1 / 2 : ℝ) (5 / 8)) :
    turnCurve v =
      (1 / 2, 1 / 8 + turnStep (8 * v - 4) / 4, 1 / 2 + arcHeight (8 * v - 4) / 8) := by
  have := arcHeight_nonneg (s := 8 * v - 4) ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [turnCurve, turnHeight_upper (by linarith [h.2]), turnPlace,
    turnStep_of_ge (s := 8 * v) (by linarith [h.1]),
    turnStep_of_le (s := 8 * v - 7) (by linarith [h.2]),
    turnStep_of_le (s := 8 * v - 11) (by linarith [h.2]),
    turnStep_of_ge (s := 8 * (1 / 2 + arcHeight (8 * v - 4) / 8) - 3) (by linarith)]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show _ = _
  ring

/-- The turning curve between the turns. -/
theorem turnCurve_middle {v : ℝ} (h : v ∈ Icc (5 / 8 : ℝ) (7 / 8)) :
    turnCurve v = (1 / 2, 5 / 8 - turnStep (6 - 8 * v) / 4, 9 / 8 - v) := by
  have e : turnHeight v = 9 / 8 - v := by
    rcases le_total v (3 / 4) with h' | h'
    · rw [turnHeight_upper (by linarith), arcHeight_of_ge (by linarith [h.1])]
      ring
    · rw [turnHeight_lower (by linarith), arcHeight_of_le (by linarith [h.2])]
      ring
  rw [turnCurve, e, turnPlace, turnStep_of_ge (s := 8 * v) (by linarith [h.1]),
    turnStep_of_ge (s := 8 * v - 4) (by linarith [h.1]),
    turnStep_of_le (s := 8 * v - 7) (by linarith [h.2]),
    turnStep_of_le (s := 8 * v - 11) (by linarith [h.2]),
    show 8 * (9 / 8 - v) - 3 = 6 - 8 * v by ring]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show _ = _
  ring

/-- The turning curve on the lower turn. -/
theorem turnCurve_lower {v : ℝ} (h : v ∈ Icc (7 / 8 : ℝ) 1) :
    turnCurve v =
      (1 / 2, 5 / 8 + turnStep (8 * v - 7) / 4, 1 / 4 - arcHeight (8 * v - 7) / 8) := by
  have := arcHeight_nonneg (s := 8 * v - 7) ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [turnCurve, turnHeight_lower (by linarith [h.1]), turnPlace,
    turnStep_of_ge (s := 8 * v) (by linarith [h.1]),
    turnStep_of_ge (s := 8 * v - 4) (by linarith [h.1]),
    turnStep_of_le (s := 8 * v - 11) (by linarith [h.2]),
    turnStep_of_le (s := 8 * (1 / 4 - arcHeight (8 * v - 7) / 8) - 3) (by linarith)]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show _ = _
  ring

/-- The turning curve after the second turn. -/
theorem turnCurve_last {v : ℝ} (h : 1 ≤ v) :
    turnCurve v =
      (1 / 2, 7 / 8 - turnStep (8 * v - 11) / 8 - turnStep (8 * v - 9) / 4, v - 3 / 4) := by
  rw [turnCurve, turnHeight_of_ge h, turnPlace, turnStep_of_ge (s := 8 * v) (by linarith),
    turnStep_of_ge (s := 8 * v - 4) (by linarith), turnStep_of_ge (s := 8 * v - 7) (by linarith),
    show 8 * (v - 3 / 4) - 3 = 8 * v - 9 by ring]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show _ = _
  ring

variable {C : Type u} [Category.{v} C]

/-- A placed ribbon that runs along the turning curve, forwards. -/
theorem map_placing_forwards {c : ℝ → ℝ × ℝ × ℝ} (hc : Differentiable ℝ c) {a b e k : ℝ}
    {v₀ v₁ : ℝ} (hv : v₀ < v₁)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, placing a b e k (c s) = turnCurve (v₀ + (v₁ - v₀) * s))
    (σ : ℝ) (X : C) :
    (planeRibbon c (Icc 0 1) σ X).map (placing a b e k) =
      planeRibbon turnCurve (Icc v₀ v₁) σ X := by
  rw [map_planeRibbon (τ := 1) (J := Icc v₀ v₁) (by unfold placing; fun_prop) hc
    (contDiff_turnCurve.differentiable (by simp)) (by fun_prop) one_pos (mul_one _)
    (fun s _ => by simp [sub_pos.2 hv]) h (fun s _ => Eventually.of_forall fun x => rfl) ?_,
    mul_one]
  ext u
  refine ⟨?_, fun hu => ⟨(u - v₀) / (v₁ - v₀), ⟨div_nonneg (by linarith [hu.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [hu.2])⟩, ?_⟩⟩
  · rintro ⟨s, hs, rfl⟩
    constructor <;> nlinarith [hs.1, hs.2]
  · show v₀ + (v₁ - v₀) * ((u - v₀) / (v₁ - v₀)) = u
    rw [mul_div_cancel₀ _ (by linarith)]
    ring

/-- A placed ribbon that runs along the turning curve, backwards. -/
theorem map_placing_backwards {c : ℝ → ℝ × ℝ × ℝ} (hc : Differentiable ℝ c) {a b e k : ℝ}
    {v₀ v₁ : ℝ} (hv : v₀ < v₁)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, placing a b e k (c s) = turnCurve (v₁ - (v₁ - v₀) * s))
    (σ : ℝ) (X : C) :
    (planeRibbon c (Icc 0 1) σ X).map (placing a b e k) =
      planeRibbon turnCurve (Icc v₀ v₁) (-σ) X := by
  rw [map_planeRibbon (τ := -1) (J := Icc v₀ v₁) (by unfold placing; fun_prop) hc
    (contDiff_turnCurve.differentiable (by simp)) (by fun_prop) one_pos (by norm_num)
    (fun s _ => by simp [sub_pos.2 hv]) h (fun s _ => Eventually.of_forall fun x => rfl) ?_,
    mul_neg_one]
  ext u
  refine ⟨?_, fun hu => ⟨(v₁ - u) / (v₁ - v₀), ⟨div_nonneg (by linarith [hu.2]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [hu.1])⟩, ?_⟩⟩
  · rintro ⟨s, hs, rfl⟩
    constructor <;> nlinarith [hs.1, hs.2]
  · show v₁ - (v₁ - v₀) * ((v₁ - u) / (v₁ - v₀)) = u
    rw [mul_div_cancel₀ _ (by linarith)]
    ring

end BordismPresentation.ModularFunctor

end
