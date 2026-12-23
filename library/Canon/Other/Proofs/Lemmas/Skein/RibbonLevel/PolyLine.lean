import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Polygonal lines through sequences of points

A sequence of points indexed by the whole numbers gives a path that runs linearly from each point
to the next in unit time. When all steps are close to one vector, so is every difference quotient
of the path.

## Main definitions

* `Canon.Skein.RibbonLevel.polyLine`: the path through a sequence of points.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (V : ℤ → E)

/-- The path through the points of a sequence, linear between whole times. -/
def polyLine (x : ℝ) : E :=
  (1 - Int.fract x) • V ⌊x⌋ + Int.fract x • V (⌊x⌋ + 1)

/-- At a whole time the path is at the point of the sequence. -/
lemma polyLine_intCast (l : ℤ) : polyLine V l = V l := by
  simp [polyLine]

/-- Between two whole times the path is linear. -/
lemma polyLine_intCast_add (l : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    polyLine V (l + t) = (1 - t) • V l + t • V (l + 1) := by
  rcases ht.2.eq_or_lt with rfl | h
  · rw [← Int.cast_one, ← Int.cast_add, polyLine_intCast]
    simp
  · rw [polyLine, Int.floor_intCast_add, Int.fract_intCast_add,
      Int.floor_eq_zero_iff.2 ⟨ht.1, h⟩, Int.fract_eq_self.2 ⟨ht.1, h⟩, add_zero]

/-- Between two whole times the path stays in a convex set that contains both points. -/
lemma polyLine_mem {C : Set E} (hC : Convex ℝ C) (l : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h₀ : V l ∈ C) (h₁ : V (l + 1) ∈ C) : polyLine V (l + t) ∈ C := by
  rw [polyLine_intCast_add V l ht]
  exact hC h₀ h₁ (by linarith [ht.2]) ht.1 (by ring)

/-- Translating the time translates the sequence. -/
lemma polyLine_add_intCast (x : ℝ) (m : ℤ) :
    polyLine V (x + m) = polyLine (fun l => V (l + m)) x := by
  simp [polyLine, add_right_comm]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (W : ℤ → F)

/-- If every step met between two times is close to `w`, the chord is close to `w` times the
duration, the error growing with the duration. -/
lemma norm_polyLine_sub_le {w : F} {ε x y : ℝ} (hxy : x ≤ y)
    (h : ∀ l : ℤ, ⌊x⌋ ≤ l → (l : ℝ) < y → ‖W (l + 1) - W l - w‖ ≤ ε) :
    ‖polyLine W y - polyLine W x - (y - x) • w‖ ≤ ε * (y - x) := by
  have hb : ∀ a b : ℝ, a ≤ b → b ≤ ⌊a⌋ + 1 →
      (a < b → ‖W (⌊a⌋ + 1) - W ⌊a⌋ - w‖ ≤ ε) →
      ‖polyLine W b - polyLine W a - (b - a) • w‖ ≤ ε * (b - a) := by
    intro a b hab hb1 hstep
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    have ha := Int.floor_le a
    obtain ⟨p, rfl⟩ : ∃ p, (⌊a⌋ : ℝ) + p = b := ⟨b - ⌊a⌋, by ring⟩
    have hp : p ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hq : Int.fract a ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩
    have e : polyLine W (⌊a⌋ + p) - polyLine W a - ((⌊a⌋ : ℝ) + p - a) • w =
        (p - Int.fract a) • (W (⌊a⌋ + 1) - W ⌊a⌋ - w) := by
      have hpa := polyLine_intCast_add W ⌊a⌋ hp
      have hqa := polyLine_intCast_add W ⌊a⌋ hq
      rw [Int.floor_add_fract] at hqa
      rw [hpa, hqa, show (⌊a⌋ : ℝ) + p - a = p - Int.fract a by rw [Int.fract]; ring]
      module
    have hpq : 0 ≤ p - Int.fract a := by rw [Int.fract]; linarith
    rw [e, norm_smul, Real.norm_of_nonneg hpq,
      show (⌊a⌋ : ℝ) + p - a = p - Int.fract a by rw [Int.fract]; ring, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hstep hlt) hpq
  obtain ⟨n, hn⟩ := exists_nat_ge (y - ((⌊x⌋ : ℝ) + 1))
  rw [sub_le_iff_le_add'] at hn
  induction n generalizing x with
  | zero =>
    exact hb x y hxy (by simpa using hn) fun hlt =>
      h _ le_rfl ((Int.floor_le x).trans_lt hlt)
  | succ n ih =>
    by_cases hy : y ≤ ⌊x⌋ + 1
    · exact hb x y hxy hy fun hlt => h _ le_rfl ((Int.floor_le x).trans_lt hlt)
    push Not at hy
    have hx := Int.lt_floor_add_one x
    have h1 := hb x ((⌊x⌋ : ℝ) + 1) hx.le le_rfl fun _ =>
      h _ le_rfl ((Int.floor_le x).trans_lt (hx.trans hy))
    have hfl : ⌊(⌊x⌋ : ℝ) + 1⌋ = ⌊x⌋ + 1 := by simp
    have h2 := ih hy.le (fun l hl => h l (by omega)) (by
      push_cast [hfl] at hn ⊢
      linarith)
    calc ‖polyLine W y - polyLine W x - (y - x) • w‖
        = ‖(polyLine W y - polyLine W (⌊x⌋ + 1) - (y - (⌊x⌋ + 1)) • w) +
            (polyLine W (⌊x⌋ + 1) - polyLine W x - ((⌊x⌋ : ℝ) + 1 - x) • w)‖ := by
          congr 1; module
      _ ≤ ε * (y - (⌊x⌋ + 1)) + ε * ((⌊x⌋ : ℝ) + 1 - x) := norm_add_le_of_le h2 h1
      _ = ε * (y - x) := by ring

end Canon.Skein.RibbonLevel

end
