import Canon.Published2.ModularGroup.Presentation
import Canon.Lemmas.ModularGroup.Presentation

/-!
# Tests for the presentation of the modular group by transvections

The two relators present the group `SL(2, ℤ)` on two elementary matrices.
-/

namespace Published2.ModularGroup.PresentationTests

open Matrix MatrixGroups

/-- Two elements of a group satisfy the relators exactly when they satisfy the braid relation and
their product has a sixth power equal to one. -/
theorem forall_relators_iff {G : Type*} [Group G] (x : Fin 2 → G) :
    (∀ r ∈ transvectionRelators, FreeGroup.lift x r = 1) ↔
      x 0 * x 1 * x 0 = x 1 * x 0 * x 1 ∧ (x 0 * x 1) ^ 6 = 1 := by
  rw [← mul_inv_eq_one (a := x 0 * x 1 * x 0)]
  simp [transvectionRelators, and_comm]

/-- The two relators present `SL(2, ℤ)`: the group with the two relators is isomorphic to it by an
isomorphism that takes the generators to the elementary matrices `(1 1; 0 1)` and `(1 0; -1 1)`. -/
theorem exists_mulEquiv : ∃ e : PresentedGroup transvectionRelators ≃* SL(2, ℤ),
    (e (.of 0) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] ∧
      (e (.of 1) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := by
  let x (i : Fin 2) : PresentedGroup transvectionRelators := .of i
  obtain ⟨hab, h6⟩ := (forall_relators_iff x).1 fun r hr => by
    rw [← PresentedGroup.one_of_mem hr]
    exact DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun i => FreeGroup.lift_apply_of) r
  have h3 : (x 0 * x 1 * x 0) ^ 2 = (x 0 * x 1) ^ 3 := by
    rw [pow_two, pow_three]
    nth_rw 2 [hab]
    simp only [mul_assoc]
  have h3' : (x 0 * x 1 * x 0) ^ 2 = (x 1 * x 0) ^ 3 := by
    rw [pow_two, pow_three]
    nth_rw 1 [hab]
    simp only [mul_assoc]
  let y : Fin 2 → SL(2, ℤ) := ![ModularGroup.T, ⟨!![1, 0; -1, 1], by simp⟩]
  have hrel : ∀ r ∈ transvectionRelators, FreeGroup.lift y r = 1 := by
    rw [forall_relators_iff]
    decide
  let f := PresentedGroup.toGroup hrel
  let g := ModularGroup.lift (x 0 * x 1 * x 0)⁻¹ (x 0)
    (by rw [inv_pow, h3', ← inv_pow]; congr 1; group)
    (by rw [inv_pow, show 4 = 2 * 2 from rfl, pow_mul, h3, ← pow_mul, h6, inv_one])
  have hf (i : Fin 2) : f (x i) = y i := PresentedGroup.toGroup.of hrel
  have hg (i : Fin 2) : g (y i) = x i := by
    have h0 : g (y 0) = x 0 := ModularGroup.lift_T _ _ _ _
    have h1 : y 1 = (y 0)⁻¹ * ModularGroup.S⁻¹ * (y 0)⁻¹ := by decide
    match i with
    | 0 => exact h0
    | 1 => rw [h1, map_mul, map_mul, map_inv, map_inv, h0, ModularGroup.lift_S]; group
  refine ⟨MonoidHom.toMulEquiv f g (PresentedGroup.ext fun i => ?_)
    (ModularGroup.monoidHom_ext ?_ ?_), ?_, ?_⟩
  · exact (congrArg g (hf i)).trans (hg i)
  · rw [MonoidHom.comp_apply, ModularGroup.lift_S, map_inv, map_mul, map_mul, hf, hf]
    decide
  · exact (congrArg f (hg 0)).trans (hf 0)
  · exact congrArg Subtype.val (hf 0)
  · exact congrArg Subtype.val (hf 1)

end Published2.ModularGroup.PresentationTests
