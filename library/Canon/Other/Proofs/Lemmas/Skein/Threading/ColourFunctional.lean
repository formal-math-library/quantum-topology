import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundTwistValue
import Mathlib.RingTheory.AdjoinRoot

/-!
# Linear forms on a skein algebra killed by the colour `r - 1`

At a primitive `4r`-th root of unity a linear form on the skein algebra of a surface that vanishes
on every threading with `S_(r-1)` on a component sees a polynomial in a curve, between any two
skeins, by its values at the loops round at most `r - 2` strands.

## Main results

* `Canon.SkeinAlgebra.apply_mul_aeval_congr`, `Canon.SkeinAlgebra.apply_prod_congr`
-/

noncomputable section

open Function Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace Skein

open Encircling (loopEigen)

/-- At a primitive `4r`-th root of unity a polynomial that vanishes at the values of the loops is a
multiple of `S_(r-1)`. -/
theorem chebyshevS_dvd_of_eval_loopEigen {K : Type*} [Field K] {A : Kˣ} {r : ℕ}
    (hA : IsPrimitiveRoot A (4 * r)) (hr : 1 ≤ r) {Q : K[X]}
    (hQ : ∀ j < r - 1, Q.eval (loopEigen A j) = 0) :
    Chebyshev.S K ((r : ℤ) - 1) ∣ Q :=
  AdjoinRoot.mk_eq_zero.1 <| by
    rw [← AdjoinRoot.aeval_eq]
    exact aeval_eq_zero_of_eval_loopEigen hA hr hQ
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])

end Skein

open Skein.Encircling (loopEigen)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {K : Type*} [Field K] {A : Kˣ} {r : ℕ}
  {V : Type*} [AddCommGroup V] [Module K V] {Φ : SkeinAlgebra o K A →ₗ[K] V}
  (hΦ : ∀ (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (P : Fin L.numComponents → K[X]) i, P i = Chebyshev.S K ((r : ℤ) - 1) →
      Φ (SkeinModule.threadEach (Skein.thickeningOrientation o) A L P) = 0)

namespace SkeinAlgebra

include hΦ in
/-- The form vanishes at `S_(r-1)` of a curve between any two skeins. -/
theorem apply_mul_colour_mul_eq_zero (γ : SimpleClosedCurve I F) (a b : SkeinAlgebra o K A) :
    Φ (a * aeval (mk o K A γ.flatLift) (Chebyshev.S K ((r : ℤ) - 1)) * b) = 0 := by
  induction a using SkeinAlgebra.induction_on with
  | h0 => rw [zero_mul, zero_mul, map_zero]
  | hadd a a' ha ha' => rw [add_mul, add_mul, map_add, ha, ha', add_zero]
  | hmk s L =>
    rw [smul_mul_assoc, smul_mul_assoc, map_smul]
    refine smul_eq_zero_of_right _ ?_
    induction b using SkeinAlgebra.induction_on with
    | h0 => rw [mul_zero, map_zero]
    | hadd b b' hb hb' => rw [mul_add, map_add, hb, hb', add_zero]
    | hmk t M =>
      rw [mul_smul_comm, map_smul]
      refine smul_eq_zero_of_right _ ?_
      let t : ∀ N : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
          (Fin N.numComponents → K[X]) → SkeinAlgebra o K A :=
        SkeinModule.threadEach (Skein.thickeningOrientation o) A
      have hL : mk o K A L = t L fun _ => X := (SkeinModule.threadEach_X L).symm
      have hM : mk o K A M = t M fun _ => X := (SkeinModule.threadEach_X M).symm
      have hγ : aeval (mk o K A γ.flatLift) (Chebyshev.S K ((r : ℤ) - 1)) =
          t γ.flatLift fun _ => Chebyshev.S K ((r : ℤ) - 1) :=
        SkeinModule.isThreading_iff_eq_threadEach.1 (isThreading_flatLift γ)
      have hmul : ∀ N N' P Q, t N P * t N' Q = t (N.stack N') (Fin.append P Q) :=
        fun N N' P Q => (threadEach_stack N N' P Q).symm
      rw [hL, hM, hγ, hmul]
      erw [hmul]
      refine hΦ _ _ (Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1))) ?_
      exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)

variable (hA : IsPrimitiveRoot A (4 * r)) (hr : 1 ≤ r)
include hΦ hA hr

/-- Polynomials in a curve with the same values at the loops agree under the form. -/
theorem apply_mul_aeval_congr (γ : SimpleClosedCurve I F) {P Q : K[X]}
    (h : ∀ j < r - 1, P.eval (loopEigen A j) = Q.eval (loopEigen A j))
    (a b : SkeinAlgebra o K A) :
    Φ (a * aeval (mk o K A γ.flatLift) P * b) = Φ (a * aeval (mk o K A γ.flatLift) Q * b) := by
  obtain ⟨T, hT⟩ := Skein.chebyshevS_dvd_of_eval_loopEigen hA hr (Q := P - Q)
    fun j hj => by simp [h j hj]
  rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← mul_sub, ← map_sub, hT, map_mul (aeval _), ← mul_assoc,
    mul_assoc _ (aeval (mk o K A γ.flatLift) T) b]
  exact apply_mul_colour_mul_eq_zero hΦ γ a _

/-- Products of polynomials in curves with the same values at the loops, factor by factor, agree
under the form. -/
theorem apply_prod_congr : ∀ {n : ℕ} (γ : Fin n → SimpleClosedCurve I F) {P Q : Fin n → K[X]},
    (∀ i, ∀ j < r - 1, (P i).eval (loopEigen A j) = (Q i).eval (loopEigen A j)) →
    ∀ a b : SkeinAlgebra o K A,
      Φ (a * (List.ofFn fun i => aeval (mk o K A (γ i).flatLift) (P i)).prod * b) =
        Φ (a * (List.ofFn fun i => aeval (mk o K A (γ i).flatLift) (Q i)).prod * b)
  | 0, γ, P, Q, _, a, b => by simp only [List.ofFn_zero]
  | n + 1, γ, P, Q, h, a, b => by
    simp only [List.ofFn_succ, List.prod_cons]
    rw [← mul_assoc a, apply_prod_congr (fun i => γ i.succ) (fun i => h i.succ), mul_assoc _ _ b,
      apply_mul_aeval_congr hΦ hA hr (γ 0) (h 0), ← mul_assoc _ _ b, mul_assoc a]

end SkeinAlgebra

end Canon

end
