import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.LoopValue
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.NegligibleEndomorphism
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.LoopThreading
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.RowValue

/-!
# Negligible elements at flat rows

At `orderOf (A ^ 4) = r` let a linear map of the skein module kill every link with the colour
`r - 1` threaded along a component. A polynomial in one loop round a row of `r - 1` strands then
kills the idempotent, as its eigenvalue at the idempotent is not zero, and with it every negligible
element of every algebra at every flat row.

## Main results

* `Canon.Skein.BoxAlgebra.negligible_mem_killed`
-/

noncomputable section

open Set Function Module CategoryTheory Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open Encircling TL

section Values

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}

lemma isPrimitiveRoot_sq_neg_sq (hA : orderOf (A ^ 4) = r) :
    IsPrimitiveRoot (((-A ^ 2 : Kˣ) : K) ^ 2) r := by
  rw [← hA, show ((-A ^ 2 : Kˣ) : K) ^ 2 = ((A ^ 4 : Kˣ) : K) by push_cast; ring]
  exact IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf _)

lemma eval_S_ne_zero (hA : orderOf (A ^ 4) = r) {δ : K}
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) {j : ℕ} (hj : j + 1 < r) :
    (Chebyshev.S K j).eval δ ≠ 0 := by
  have h := chebyshevS_ne_zero_of_isPrimitiveRoot_sq (isPrimitiveRoot_sq_neg_sq hA) hj
  rwa [show ((-A ^ 2 : Kˣ) : K) + (((-A ^ 2)⁻¹ : Kˣ) : K) = δ by
    rw [hδA]; simp [inv_pow, sub_eq_add_neg]] at h

lemma eval_loopEigen_ne_zero (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0) :
    (Chebyshev.S K ((r : ℤ) - 1)).eval (loopEigen A (r - 1)) ≠ 0 := by
  have hpow : A ^ (4 * r) = 1 := by rw [pow_mul, ← hA, pow_orderOf_eq_one]
  have h2 : ((A : K) ^ (2 * r)) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * r * 2 = 4 * r by ring, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  rw [loopEigen, show 2 * (r - 1) + 2 = 2 * r by omega, Units.val_inv_eq_inv_val, inv_pow]
  rcases sq_eq_one_iff.1 h2 with h | h <;> rw [h]
  · rw [inv_one, show (-1 : K) - 1 = -2 by ring, Chebyshev.S_eval_neg_two]
    push_cast
    rw [sub_add_cancel, mul_ne_zero_iff]
    exact ⟨((Int.negOnePow _).isUnit.map (Int.castRingHom K)).ne_zero, hrK⟩
  · rw [inv_neg, inv_one, show -(-1 : K) - -1 = 2 by ring, Chebyshev.S_eval_two]
    push_cast
    rwa [sub_add_cancel]

end Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
  [SecondCountableTopology M] [J.Boundaryless]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M} {K : Type*} [Field K] {A : Kˣ} {δ : K}
  {V : Type*} [AddCommGroup V] [Module K V] {q : SkeinModule o K A →ₗ[K] V}
  (hE : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
  (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)

include hE hps hδA hδ

/-- The idempotent on `r - 1` strands is killed at every position. -/
theorem jonesWenzl_mem_killed {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (hq : ∀ (G : FramedLink J M) (i : Fin G.numComponents) (Q : Fin G.numComponents → K[X]),
      Q i = Chebyshev.S K ((r : ℤ) - 1) → q (SkeinModule.threadEach o A G Q) = 0)
    (x : Fin (r - 1) → ℝ) : jonesWenzl δ (r - 1) ∈ killed I p δ q x := by
  rcases em (StrictMono x ∧ ∀ i, |x i| < 1) with ⟨hx, hx1⟩ | hbad
  · refine mem_killed_of_div hE hps hδA hδ (t := 32) (by norm_num) ?_
    obtain ⟨ℓ, hℓ, hthread⟩ := exists_loopThreading (o := o) (δ := δ) A hps.isLineFibred
      (x := fun i => x i / 32) (fun i j h => div_lt_div_of_pos_right (hx h) (by norm_num))
      fun i => by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), div_lt_iff₀ (by norm_num)]
        exact (hx1 i).trans (by norm_num)
    have hg : (fun i : Fin (r - 1) => if h : (i : ℕ) < r - 1 then x ⟨i, h⟩ / 32 else 0) =
        fun i => x i / 32 := funext fun i => dif_pos i.isLt
    have h := jonesWenzl_asHom_mem_of_aeval_mem (δ := δ)
      (K := fun n => killed I p δ q fun i : Fin n =>
        if h : (i : ℕ) < r - 1 then x ⟨i, h⟩ / 32 else 0)
      (fun n a b w hw => mul_mem_killed_right hE hps hδA hδ
        (mul_mem_killed_left hE hps hδA hδ hw b) a)
      (fun j _ hj => eval_S_ne_zero hA hδA (by omega)) ℓ (Chebyshev.S K ((r : ℤ) - 1)) (by
        rw [hg]
        refine mem_killed.2 fun W C val hC hval => ?_
        obtain ⟨G, i, Q, hQ, e⟩ := hthread W C hC val hval (Chebyshev.S K ((r : ℤ) - 1))
        exact (congrArg q e).symm.trans (hq G i Q hQ))
      (by rw [hℓ]; exact eval_loopEigen_ne_zero hr hA hrK)
    rw [hg] at h
    exact h
  · exact mem_killed.2 fun W C val hC _ => absurd ⟨hC.strictMono, hC.abs_lt⟩ hbad

/-- **Negligible elements are killed.** A linear map that kills every threading of the colour
`r - 1` kills the value of every negligible element at every flat row. -/
theorem negligible_mem_killed {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (hq : ∀ (G : FramedLink J M) (i : Fin G.numComponents) (Q : Fin G.numComponents → K[X]),
      Q i = Chebyshev.S K ((r : ℤ) - 1) → q (SkeinModule.threadEach o A G Q) = 0)
    {N : ℕ} {z : TemperleyLieb δ N} (hz : TL.IsNegligible z.asHom) (x : Fin N → ℝ) :
    z ∈ killed I p δ q x := by
  have h := mem_of_isNegligible_end (K := fun n => ⨅ y : Fin n → ℝ, killed I p δ q y)
    (fun n a b w hw => ?_) (fun n w hw => ?_) hδ (N := r - 1)
    (fun j _ hj => eval_S_ne_zero hA hδA (by omega)) ?_ hz
  · exact (Submodule.mem_iInf _).1 h x
  · simp only [Submodule.mem_iInf] at hw ⊢
    exact fun y => mul_mem_killed_right hE hps hδA hδ
      (mul_mem_killed_left hE hps hδA hδ (hw y) b) a
  · simp only [Submodule.mem_iInf] at hw ⊢
    exact fun y => tensorHom_id_mem_killed hE hps hδA hδ hw y
  · exact (Submodule.mem_iInf _).2 fun y => jonesWenzl_mem_killed hE hps hδA hδ hr hA hrK hq y

end Canon.Skein.BoxAlgebra

end
