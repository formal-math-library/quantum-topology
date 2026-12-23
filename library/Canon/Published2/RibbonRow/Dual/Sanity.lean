import Canon.Lemmas.Links2.RibbonSlices.Rows
import Canon.Published2.RibbonRow.Dual
import Canon.RibbonDiagram.Basic
import Mathlib.Tactic

/-!
# Tests for the dual of a row of signed colours
-/

namespace Published2.RibbonRow.DualSanity

universe v u

open RibbonGraphB Published2.RibbonSlices CategoryTheory

/-- The dual of the dual is the row. -/
theorem dual_dual {C : Type*} (w : List (C × Bool)) : dual (dual w) = w := by
  simp [dual, List.map_reverse, Function.comp_def]

/-- The dual of two rows side by side is the dual of the second row followed by that of the first
one. -/
theorem dual_append {C : Type*} (v w : List (C × Bool)) : dual (v ++ w) = dual w ++ dual v := by
  simp [dual]

/-- The dual of a row of two entries. -/
theorem dual_two : dual [(0, true), (1, true)] = [(1, false), (0, false)] := rfl

/-! ### Rotation by `π` -/

/-- The rotation of the cube by `π` about the line of sight, which exchanges the bottom and the top
face. -/
def halfTurn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, 1 - p.2.1, 1 - p.2.2)

/-- The derivative of the rotation. -/
theorem fderiv_halfTurn (p τ : ℝ × ℝ × ℝ) : fderiv ℝ halfTurn p τ = (τ.1, -τ.2.1, -τ.2.2) := by
  have h1 : HasFDerivAt (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_snd
  have h : HasFDerivAt halfTurn _ p :=
    hasFDerivAt_fst.prodMk ((h1.fst.const_sub 1).prodMk (h1.snd.const_sub 1))
  rw [h.fderiv]
  rfl

/-- The rotation by `π` takes a ribbon graph that a horizontal plane cuts in the row `w` to one that
the rotated plane cuts in the dual row. -/
theorem isRowAt_halfTurn {C : Type u} [Category.{v} C] {T : Figure C} {h : ℝ} {w : List (C × Bool)}
    (hw : IsRowAt T h w) : IsRowAt (T.map halfTurn) (1 - h) (dual w) := by
  obtain ⟨⟨h1, h2⟩, L, rfl, hL, hT⟩ := isRowAt_iff_exists.1 hw
  refine isRowAt_iff_exists.2
    ⟨⟨?_, ?_⟩, (L.map fun a => ((a.1.1, 1 - a.1.2), a.2.1, !a.2.2)).reverse, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ hh
    change (fderiv ℝ halfTurn z.1 z.2.1).2.2 ≠ 0
    rw [fderiv_halfTurn]
    exact neg_ne_zero.2 (h1 z hz (sub_right_injective hh))
  · rintro _ ⟨κ, hκ, rfl⟩ q hh
    exact h2 κ hκ q (sub_right_injective hh)
  · simp [dual, List.map_reverse, Function.comp_def]
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact hL.imp fun hab => sub_lt_sub_left hab 1
  · have hδ : ∀ δ t, outward (!δ) * -t = outward δ * t := by rintro (_ | _) t <;> simp [outward]
    rintro ⟨p, q⟩ X ε
    rw [List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨⟨⟨p, q⟩, X, ε⟩, ha, hpa⟩
      obtain ⟨τ, n, hz, hτ⟩ := (hT (p, q) X ε).1 ha
      simp only [Prod.mk.injEq] at hpa
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hpa
      refine ⟨_, _, ⟨_, hz, rfl⟩, ?_⟩
      change 0 < _ * (fderiv ℝ halfTurn _ τ).2.2
      rwa [fderiv_halfTurn, hδ]
    · rintro ⟨_, _, ⟨⟨⟨a, b, c⟩, τ, n, Y⟩, hz, hzp⟩, hτ⟩
      simp only [halfTurn, Prod.mk.injEq] at hzp
      obtain ⟨⟨rfl, rfl, hc⟩, rfl, rfl, rfl⟩ := hzp
      obtain rfl := sub_right_injective hc
      rw [fderiv_halfTurn] at hτ
      refine ⟨((a, b), Y, !ε), (hT (a, b) Y _).2 ⟨τ, n, hz, ?_⟩, by simp⟩
      rw [← hδ, Bool.not_not]
      exact hτ

end Published2.RibbonRow.DualSanity
