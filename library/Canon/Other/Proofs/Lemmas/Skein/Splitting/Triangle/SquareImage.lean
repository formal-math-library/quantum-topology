import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.Criterion
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.EndCounts

/-!
# Reaching the tensor square of the quantum coordinate algebra

An algebra map from stated tangles into the operators on the tensor square of `O_q(SL(2))`, with
products reversed, gives by its value at `1 ⊗ 1` a linear map to the tensor square. When every
entry of each of the two copies of the algebra is the value of a tangle with one end on the
matching one of two edges, every tensor of basis monomials is the value of a combination of tangles
with at most as many ends there as it has factors.

## Main definitions and results

* `Canon.QuantumTrace.squareValue`: the value at `1 ⊗ 1`.
* `Canon.QuantumTrace.squareMonomial_mem_map`
-/

noncomputable section

open Set Submodule MulOpposite TensorProduct
open scoped Manifold ContDiff

namespace Canon.QuantumTrace

open Skein
open Skein.BigonSkeinAlgebra (standardEntry)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R]
  {u q : Rˣ}

/-- The value at `1 ⊗ 1` of an algebra map into the operators on the tensor square, with products
reversed. -/
def squareValue (φ : StatedSkeinAlgebra o u →ₐ[R]
    (Module.End R (CoordinateSL2 (q ^ 4) ⊗[R] CoordinateSL2 (q ^ 4)))ᵐᵒᵖ) :
    StatedSkeinAlgebra o u →ₗ[R] CoordinateSL2 (q ^ 4) ⊗[R] CoordinateSL2 (q ^ 4) :=
  (LinearMap.applyₗ ((1 : CoordinateSL2 (q ^ 4)) ⊗ₜ[R] (1 : CoordinateSL2 (q ^ 4)))).comp
    ((opLinearEquiv R).symm.toLinearMap.comp φ.toLinearMap)

/-- `squareValue` applies the value to `1 ⊗ 1`. -/
@[simp] theorem squareValue_apply (φ : StatedSkeinAlgebra o u →ₐ[R]
    (Module.End R (CoordinateSL2 (q ^ 4) ⊗[R] CoordinateSL2 (q ^ 4)))ᵐᵒᵖ)
    (z : StatedSkeinAlgebra o u) : squareValue φ z = unop (φ z) (1 ⊗ₜ 1) := rfl

/-- When the entries of the two copies are values of tangles with one end on the first or on the
second of two edges, every tensor of basis monomials is the value of a combination of tangles with
no more ends there than it has factors. -/
theorem squareMonomial_mem_map (φ : StatedSkeinAlgebra o u →ₐ[R]
      (Module.End R (CoordinateSL2 (q ^ 4) ⊗[R] CoordinateSL2 (q ^ 4)))ᵐᵒᵖ) {a b : F}
    (hleft : ∀ p t, ∃ γ : StatedTangle F, (γ.endsOn a, γ.endsOn b) ≤ (1, 0) ∧
      unop (φ (StatedSkeinAlgebra.mk o u γ)) = squareLeft q (standardEntry (q ^ 4) p t))
    (hright : ∀ p t, ∃ γ : StatedTangle F, (γ.endsOn a, γ.endsOn b) ≤ (0, 1) ∧
      unop (φ (StatedSkeinAlgebra.mk o u γ)) = squareRight q (standardEntry (q ^ 4) p t))
    (i : (ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ)) :
    squareMonomial q i ∈ (span R {x | ∃ γ : StatedTangle F,
      (γ.endsOn a, γ.endsOn b) ≤ squareDegree i ∧
        x = StatedSkeinAlgebra.mk o u γ}).map (squareValue φ) := by
  let W : ℕ × ℕ → Submodule R (StatedSkeinAlgebra o u) := fun P => span R
    {x | ∃ γ : StatedTangle F, (γ.endsOn a, γ.endsOn b) ≤ P ∧ x = StatedSkeinAlgebra.mk o u γ}
  let S : ℕ × ℕ → Submodule R _ := fun P =>
    (W P).map ((opLinearEquiv R).symm.toLinearMap.comp φ.toLinearMap)
  have hmono : Monotone S := fun P Q h =>
    map_mono (span_mono fun x ⟨γ, hγ, e⟩ => ⟨γ, hγ.trans h, e⟩)
  have hone : (1 : Module.End R _) ∈ S 0 := by
    have h0 : ∀ x, (StatedTangle.empty F).endsOn x = 0 := fun x =>
      Nat.card_eq_zero.2 (.inl ⟨fun p => Fin.elim0 p.1.1⟩)
    exact ⟨1, subset_span ⟨StatedTangle.empty F, by rw [h0, h0]; exact le_rfl,
      (StatedSkeinAlgebra.mk_empty ..).symm⟩, by simp⟩
  have hmul : ∀ {P Q : ℕ × ℕ} {x y : Module.End R _},
      x ∈ S P → y ∈ S Q → x * y ∈ S (P + Q) := by
    rintro P Q _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨w * z, ?_, by simp⟩
    have h := Submodule.mul_mem_mul hw hz
    rw [span_mul_span] at h
    refine span_mono ?_ h
    rintro _ ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩
    refine ⟨α.stack β, ?_, StatedSkeinAlgebra.mk_mul_mk ..⟩
    rw [StatedTangle.endsOn_stack, add_comm P]
    exact ⟨add_le_add hα.1 hβ.1, add_le_add hα.2 hβ.2⟩
  have hl : squareLeft q (CoordinateSL2.basisMonomial i.1) ∈
      S (CoordinateSL2.monomialDegree i.1, 0) :=
    map_degreeSpan_le q (squareLeft q) (fun k => S (k, 0)) (fun _ _ h => hmono ⟨h, le_rfl⟩) hone
      (fun hx hy => by simpa using hmul hx hy)
      (fun p t => let ⟨γ, hγ, e⟩ := hleft p t; ⟨_, subset_span ⟨γ, hγ, rfl⟩, e⟩)
      (CoordinateSL2.basisMonomial_mem_degreeSpan _)
  have hr : squareRight q (CoordinateSL2.basisMonomial i.2) ∈
      S (0, CoordinateSL2.monomialDegree i.2) :=
    map_degreeSpan_le q (squareRight q) (fun k => S (0, k)) (fun _ _ h => hmono ⟨le_rfl, h⟩) hone
      (fun hx hy => by simpa using hmul hx hy)
      (fun p t => let ⟨γ, hγ, e⟩ := hright p t; ⟨_, subset_span ⟨γ, hγ, rfl⟩, e⟩)
      (CoordinateSL2.basisMonomial_mem_degreeSpan _)
  obtain ⟨z, hz, e⟩ := hmul hl hr
  refine ⟨z, span_mono ?_ hz, ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ.trans (by simp [squareDegree]), rfl⟩
  · exact (DFunLike.congr_fun e _).trans (squareLeft_mul_squareRight_one q _ _)

end Canon.QuantumTrace

end
