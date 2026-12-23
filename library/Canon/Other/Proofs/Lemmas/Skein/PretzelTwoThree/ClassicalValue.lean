import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Traces
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.ClassicalValue

/-!
# The classical values of the relation curves of the `(-2, 3, 2n + 1)` pretzel knots

In the twice-punctured disc the left puncture carries the generator `w` and the right one the
meridian `a`, so `x`, `y`, `z` of the trace equations are minus the variables of the right, left
and outer loops. A knot with the word `F` differs at parameter `-1` from the meridian by the first
trace equation, and the knots with the words `w ^ (n - 1) * a * w * a⁻¹` and
`a * w * a * w ^ (n - 2)` differ by minus the second one.

## Main results

* `Canon.PretzelTwoThree.eval_X_add_surfacePoly`: the value of the word `F`.
* `Canon.PretzelTwoThree.map_symm_mk_sub`: the two knots of the second equation.
-/

noncomputable section

open MvPolynomial
open scoped Manifold ContDiff MatrixGroups

namespace Canon.PretzelTwoThree

open Skein Skein.TwicePuncturedDisc AxisPunctures

/-- The two generators, or their inverses, have the traces of the three loops. -/
private lemma trace_generators {a w : FreeGroup (Fin 2)}
    (h : a = .of 1 ∧ w = .of 0 ∨ a = (.of 1)⁻¹ ∧ w = (.of 0)⁻¹) (W V : SL(2, ℂ)) :
    (FreeGroup.lift ![W, V] a).1.trace = slTrace V ∧
      (FreeGroup.lift ![W, V] w).1.trace = slTrace W ∧
      (FreeGroup.lift ![W, V] a * FreeGroup.lift ![W, V] w).1.trace = slTrace (W * V) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← mul_inv_rev]
  · exact ⟨rfl, rfl, trace_mul_comm' V W⟩
  · exact ⟨slTrace_inv V, slTrace_inv W, slTrace_inv (W * V)⟩

variable {R : Type*} [CommRing R] {A : Rˣ} (φ : R →+* ℂ) (hφ : φ A = -1)
  (e : MvPolynomial (Fin 3) R ≃ₐ[R] SkeinAlgebra orientation R A)
  (he₀ : e (X 0) = SkeinAlgebra.mk orientation R A loopLeft.flatLift)
  (he₁ : e (X 1) = SkeinAlgebra.mk orientation R A loopRight.flatLift)
  (he₂ : e (X 2) = SkeinAlgebra.mk orientation R A loopOuter.flatLift)
  {a w : FreeGroup (Fin 2)} (haw : a = .of 1 ∧ w = .of 0 ∨ a = (.of 1)⁻¹ ∧ w = (.of 0)⁻¹)

include haw in
/-- The first trace equation, read at minus the traces of the three loops, is minus the trace of
the word `F`. -/
theorem eval_X_add_surfacePoly (W V : SL(2, ℂ)) :
    eval ![-slTrace W, -slTrace V, -slTrace (W * V)]
        (X 1 + surfacePoly (-X 1) (-X 0) (-X 2) : MvPolynomial (Fin 3) ℂ) =
      -(FreeGroup.lift ![W, V] (wordF a w)).1.trace := by
  obtain ⟨ha, hw, hz⟩ := trace_generators haw W V
  have h := trace_wordE_sub (FreeGroup.lift ![W, V] a) (FreeGroup.lift ![W, V] w)
  rw [← map_wordF, ha, hw, hz] at h
  have hE : (wordE (FreeGroup.lift ![W, V] a) (FreeGroup.lift ![W, V] w)).1.trace =
      slTrace V := by
    set α := FreeGroup.lift ![W, V] a
    set η := FreeGroup.lift ![W, V] w
    rw [wordE, show α * η * α⁻¹ * η⁻¹ * α⁻¹ = (η⁻¹ * α⁻¹)⁻¹ * α⁻¹ * (η⁻¹ * α⁻¹) by group,
      trace_inv_mul_mul, ← ha]
    exact slTrace_inv α
  rw [map_add, map_surfacePoly]
  simp [← hE] at h ⊢
  linear_combination -h

include hφ he₀ he₁ he₂

/-- The value of a knot with a given word. -/
private lemma eval_map_symm_mk_knot
    (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (twicePuncturedDisc × openUnitInterval))
    (hL : L.numComponents = 1) (g : FreeGroup (Fin 2))
    (hg : ∀ i, LoopRepresents (fun t => toAxisPlane (L.curve i t).1) (FreeGroup.lift (lasso 2) g))
    (W V : SL(2, ℂ)) :
    eval ![-slTrace W, -slTrace V, -slTrace (W * V)]
        (map φ (e.symm (SkeinAlgebra.mk orientation R A L))) =
      -(FreeGroup.lift ![W, V] g).1.trace := by
  rw [eval_map, eval₂_symm_mk φ hφ e he₀ he₁ he₂ L (fun _ => g) hg W V, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hL, pow_one]
  rfl

include haw

/-- The knots with the words `w ^ (n - 1) * a * w * a⁻¹` and `a * w * a * w ^ (n - 2)` differ by
minus the second trace equation. -/
theorem map_symm_mk_sub (n : ℤ)
    (L₁ L₂ : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (twicePuncturedDisc × openUnitInterval))
    (hL₁ : L₁.numComponents = 1) (hL₂ : L₂.numComponents = 1)
    (hg₁ : ∀ i, LoopRepresents (fun t => toAxisPlane (L₁.curve i t).1)
      (FreeGroup.lift (lasso 2) (w ^ (n - 1) * a * w * a⁻¹)))
    (hg₂ : ∀ i, LoopRepresents (fun t => toAxisPlane (L₂.curve i t).1)
      (FreeGroup.lift (lasso 2) (a * w * a * w ^ (n - 2)))) :
    map φ (e.symm (SkeinAlgebra.mk orientation R A L₁ - SkeinAlgebra.mk orientation R A L₂)) =
      -relationPoly n (-X 1) (-X 0) (-X 2) := by
  refine eq_of_eval_slTrace fun W V => ?_
  obtain ⟨ha, hw, hz⟩ := trace_generators haw W V
  have h := trace_relation_mul_a (FreeGroup.lift ![W, V] a) (FreeGroup.lift ![W, V] w) n
  rw [ha, hw, hz] at h
  set α := FreeGroup.lift ![W, V] a with hα
  set η := FreeGroup.lift ![W, V] w with hη
  have h₁ : (η ^ n * wordE α η * α).1.trace = (η ^ (n - 1) * α * η * α⁻¹).1.trace := by
    rw [wordE, show η ^ n * (α * η * α⁻¹ * η⁻¹ * α⁻¹) * α =
        (η⁻¹)⁻¹ * (η ^ (n - 1) * α * η * α⁻¹) * η⁻¹ by group, trace_inv_mul_mul]
  have h₂ : (wordF α η * η ^ n * α).1.trace = (α * η * α * η ^ (n - 2)).1.trace := by
    rw [wordF, show α⁻¹ * η⁻¹ * α * η * α * η⁻¹ * η ^ n * α =
        α⁻¹ * (η⁻¹ * (α * η * α * η ^ (n - 2)) * η) * α by group, trace_inv_mul_mul,
      trace_inv_mul_mul]
  rw [map_sub, map_sub, map_sub, eval_map_symm_mk_knot φ hφ e he₀ he₁ he₂ L₁ hL₁ _ hg₁,
    eval_map_symm_mk_knot φ hφ e he₀ he₁ he₂ L₂ hL₂ _ hg₂, map_neg, map_relationPoly]
  rw [h₁, h₂] at h
  simp only [map_mul, map_zpow, map_inv, map_neg, eval_X, ← hα, ← hη, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, neg_neg]
  linear_combination -h

end Canon.PretzelTwoThree

end
