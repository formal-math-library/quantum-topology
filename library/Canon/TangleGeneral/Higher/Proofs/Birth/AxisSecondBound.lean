import Canon.TangleGeneral.Higher.Proofs.Birth.DualStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.SecondBound
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightReach

/-!
# The second derivatives at points of the axis in a box

Where the interval of a box in the direction of the axis is within a window, a point of the axis
in the box is over the window.  So the natural bound of the second derivatives of two profiles
over windows bounds those of a move of framings between them, and the numbers between zero and
these, wherever the axis is in the box.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.mem_Icc_of_axisPoint_mem`: the axis is over the window.
* `TangleGeneral.Higher.IsStraightFrame.abs_le_windowSecondBound`: **the bound of blends at the
  points of the axis in the box.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {kk : Fin (k + (n + 1)) → ℕ} {ι : Type} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} {ax : Fin (k + n)} {s : ExtSimplex l}

/-- **A point of the axis in a box is over a window** which holds the interval of the box in the
direction of the axis. -/
theorem IsStraightFrame.mem_Icc_of_axisPoint_mem (h : IsStraightFrame R F) (hn : 0 < n)
    (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι)
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    {J : ∀ a, IntSimplex (kk a) l} {τ Y : ℝ} (hY : (F.axisPoint ax τ Y s.1, s) ∈ boxFamily J)
    {W : AxisWindow (ExtSimplex l)} (hlo : W.left s ≤ (J ax.castSucc).a 0 s)
    (hhi : (J ax.castSucc).b (Fin.last _) s ≤ W.right s) : Y ∈ Icc (W.left s) (W.right s) := by
  have e : F.axisPoint ax τ Y s.1 ax.castSucc = Y :=
    (congrArg _ (Fin.ext (by simp [axisDir]; omega) : ax.castSucc = axisDir k n)).trans
      (h.axisPoint_axisDir hn hax a₀ hR τ Y)
  obtain ⟨h₁, h₂⟩ := hY ax.castSucc
  simp only [e] at h₁ h₂
  exact ⟨hlo.trans h₁.le, h₂.le.trans hhi⟩

variable {X : SSet.{0}} {S : SimplexData X}
  {P₀ P₁ : ∀ {L}, S.Data L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (W : ∀ {L}, S.Data L → AxisWindow (ExtSimplex L.unop.len))
  (hWc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → W D = W D')
  (hWn : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    W (S.comap f D) = (W D).comap (simplexParameter f))
  (h₀ : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (P₀ D)) (h₁ : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (P₁ D))
  (hc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ (s : ExtSimplex L.unop.len) Y, P₀ D (Y, s.1) = P₀ D' (Y, s.1) ∧
      P₁ D (Y, s.1) = P₁ D' (Y, s.1))
  (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len) Y,
    P₀ (S.comap f D) (Y, s.1) = P₀ D (Y, (ExtSimplex.map f.unop.toOrderHom s).1) ∧
      P₁ (S.comap f D) (Y, s.1) = P₁ D (Y, (ExtSimplex.map f.unop.toOrderHom s).1))
  {L : SimplexCategoryᵒᵖ} (D : S.Data L)

/-- **Between zero and the second derivative of a blend** at a point of the axis in the box all
numbers are within the bound over the window. -/
theorem IsStraightFrame.abs_le_windowSecondBound
    {R : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i L.unop.len} (h : IsStraightFrame R F) (hn : 0 < n)
    (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι) {s : ExtSimplex L.unop.len}
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    {J : ∀ a, IntSimplex (kk a) L.unop.len} {τ Y : ℝ}
    (hY : (F.axisPoint ax τ Y s.1, s) ∈ boxFamily J)
    (hlo : (W D).left s ≤ (J ax.castSucc).a 0 s)
    (hhi : (J ax.castSucc).b (Fin.last _) s ≤ (W D).right s) {θ c : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hc' : c ∈ uIcc 0 (deriv (deriv fun Z ↦ (1 - θ) * P₀ D (Z, s.1) + θ * P₁ D (Z, s.1)) Y)) :
    |c| ≤ (windowSecondBound W hWc hWn h₀ h₁ hc hnat).value (S.toSimplex D) s := by
  refine le_trans ?_ (abs_deriv_deriv_blend_le_windowSecondBound W hWc hWn h₀ h₁ hc hnat D s hθ
    (h.mem_Icc_of_axisPoint_mem hn hax a₀ hR hY hlo hhi))
  simpa using abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left hc')

end TangleGeneral.Higher
