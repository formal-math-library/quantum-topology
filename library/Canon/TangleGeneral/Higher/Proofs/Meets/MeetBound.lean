import Canon.TangleGeneral.Higher.Proofs.Birth.NaturalMargins
import Canon.TangleGeneral.Higher.Proofs.Meets.DualTailIn

/-!
# The bound of the second derivatives at the models of a meet

At the models of the chosen maps of a meet the slopes allow second derivatives along the axis
which, in the coordinates before the map, are within the bound of the cone times the factor.  So a
natural bound of the second derivatives gives a natural bound below which the factor must not be.

## Main definitions

* `TangleGeneral.Higher.meetFactorBound`: **the bound of the factor.**

## Main results

* `TangleGeneral.Higher.mul_axisEntry_sq_le`: factors above it.
-/

open CategoryTheory Opposite HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (hone : ∃ a, g a = 1)
  {X : SSet.{0}} {S : SimplexData X}
  (u : ∀ {L}, S.Data L → (meetFrameSet p g : SSet.{0}).obj L)
  (hu : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → u D = u D')
  (hun : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    u (S.comap f D) = (meetFrameSet p g : SSet.{0}).map f (u D))
  (bd : NaturalFunction X)

/-- **The bound of the factor**: the bound times the square of the entry on the axis over the bound
of the cone. -/
def meetFactorBound : NaturalFunction X :=
  NaturalFunction.map₂ (fun b w ↦ b * (w / 4) ^ 2 / meetConeBound)
    (by unfold meetConeBound; fun_prop) bd (meetWidth hone u hu hun)

/-- **Factors above it have the bound within that of the cone.** -/
theorem mul_axisEntry_sq_le {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len)
    {M : ℝ} (hM : (meetFactorBound hone u hu hun bd).value (S.toSimplex D) s ≤ M) :
    bd.value (S.toSimplex D) s * axisEntry (meetMap p hone (startDir (smoothPoint (u D) s).1)) ^ 2 ≤
      meetConeBound * M := by
  rw [meetFactorBound, NaturalFunction.map₂_value, meetWidth_value,
    mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at hM
  have h₀ : (0 : ℝ) < meetConeBound := by norm_num [meetConeBound]
  rwa [div_le_iff₀' h₀] at hM

end TangleGeneral.Higher

end
