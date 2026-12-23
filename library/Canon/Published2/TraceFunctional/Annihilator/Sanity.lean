/-
Tests for the annihilator ideal of a trace functional.
-/
import Canon.Published2.TraceFunctional.Annihilator
import Canon.Lemmas.Hecke.TraceRadical
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Tests for the annihilator ideal of a trace functional

Matrices, characters and quotients, and the link with the radical of the trace of a Hecke algebra.
-/

namespace Published2.TraceFunctional.AnnihilatorSanity

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Value. The elements of the annihilator ideal. -/
theorem mem_annihilator {τ : A →ₗ[R] R} {hτ : ∀ a b, τ (a * b) = τ (b * a)} {a : A} :
    a ∈ annihilator τ hτ ↔ ∀ b, τ (a * b) = 0 := by
  rw [annihilator, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]

/-- Example. The annihilator ideal of the trace of matrices is zero. -/
theorem annihilator_matrixTrace (n : Type*) [Fintype n] [DecidableEq n] :
    annihilator (Matrix.traceLinearMap n R R) (fun a b => by simp [Matrix.trace_mul_comm a b]) =
      ⊥ := by
  ext a
  rw [mem_annihilator, TwoSidedIdeal.mem_bot]
  constructor
  · intro h
    ext i j
    have := h (Matrix.single j i 1)
    rwa [Matrix.traceLinearMap_apply, Matrix.trace_mul_single, MulOpposite.op_one,
      one_smul] at this
  · rintro rfl b
    rw [zero_mul, map_zero]

/-- Example. The annihilator ideal of a character is its kernel. -/
theorem annihilator_character (χ : A →ₐ[R] R) :
    annihilator χ.toLinearMap (fun a b => by simp [mul_comm]) = TwoSidedIdeal.ker χ := by
  ext a
  rw [mem_annihilator, TwoSidedIdeal.mem_ker]
  exact ⟨fun h => by simpa using h 1, fun h b => by simp [h]⟩

/-- Property. An element that is not killed by the functional is not in the annihilator ideal. -/
theorem notMem_annihilator {τ : A →ₗ[R] R} {hτ : ∀ a b, τ (a * b) = τ (b * a)} {a : A}
    (ha : τ a ≠ 0) : a ∉ annihilator τ hτ := fun h =>
  ha (by simpa using mem_annihilator.1 h 1)

/-- Property. The annihilator ideal of a functional that comes from a quotient, on which its form is
nondegenerate, is the kernel of the quotient map. -/
theorem annihilator_comp {B : Type*} [Ring B] [Algebra R B] {f : A →ₐ[R] B}
    (hf : Function.Surjective f) {τ : B →ₗ[R] R} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (h : annihilator τ hτ = ⊥) :
    annihilator (τ ∘ₗ f.toLinearMap) (fun a b => by simp [hτ]) = TwoSidedIdeal.ker f := by
  ext a
  have ha : f a ∈ annihilator τ hτ ↔ f a = 0 := by rw [h, TwoSidedIdeal.mem_bot]
  rw [mem_annihilator, TwoSidedIdeal.mem_ker, ← ha, mem_annihilator, hf.forall]
  simp

/-- Link. The radical of the trace of a Hecke algebra is the annihilator ideal of that trace. -/
theorem mem_traceRadical_iff {q : ℂ} {N n : ℕ} (hq : 1 + q ≠ 0)
    {tr : HeckeAlgebraB.Limit ℂ (q - 1) q →ₗ[ℂ] ℂ} (h : HeckeAlgebraB.IsMarkovTrace q tr)
    (hw : tr (HeckeAlgebraB.toLimit (q - 1) q 2 (HeckeAlgebraB.idem q 0)) =
      (q - q ^ N) / ((1 + q) * (1 - q ^ N))) {x : HeckeAlgebraB ℂ (q - 1) q n} :
    x ∈ HeckeAlgebraB.traceRadical q N n ↔
      x ∈ annihilator (tr ∘ₗ (HeckeAlgebraB.toLimit (q - 1) q n).toLinearMap)
        (fun a b => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            AlgHom.toLinearMap_apply, map_mul (HeckeAlgebraB.toLimit (q - 1) q n),
            map_mul (HeckeAlgebraB.toLimit (q - 1) q n), h.2.1]) := by
  rw [HeckeAlgebraB.mem_traceRadical_iff hq h hw, mem_annihilator]
  rfl

end Published2.TraceFunctional.AnnihilatorSanity
