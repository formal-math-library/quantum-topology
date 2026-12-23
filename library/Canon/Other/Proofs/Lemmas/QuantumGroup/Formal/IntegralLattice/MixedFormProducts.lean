import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenDualStable
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedFormFactors

/-!
# Products in the mixed integral form

As the adjoint action of the divided powers of the `F i` preserves the even dual lattice, the
formula `F_i^(n) ▷ x = ∑ ± v^? F_i^(j) x F_i^(n-j) K_i^n` moves them past it into the mixed
lattice, which is then closed under products, as are its tensor powers (Habiro–Lê, Theorem 8.11).

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.mul_mem_mixedLattice`: products.
* `Canon.FormalQuantumGroup.IsStandardData.mul_mem_mixedPower`: products in the powers.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open Finsupp (single)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- The powers of `q i` at the symmetrisers lie in `ℤ[v, v⁻¹]`. -/
theorem q_zpow_eq_formalParameterHom {i : I} (hd : (d i : ℂ) = D.d i) (z : ℤ) :
    ((q d i ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      formalParameterHom (T ((D.d i : ℤ) * z)) := by
  rw [formalParameterHom, LaurentPolynomial.eval₂_T, q_eq_vParam_pow hd, ← zpow_natCast,
    ← zpow_mul]
  rfl

variable (h : IsStandardData D d w)
include h

/-- An element of the even dual lattice times a divided power of `F i` is in the mixed lattice. -/
theorem IsStandardData.evenDualLattice_mul_dividedF_mem (i : I) (n : ℕ)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ evenDualLattice D d w) :
    x * dividedF D.a d i n ∈ mixedLattice D d w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set U := mixedLattice D d w
    set s := (h.antipode (F D.a d i)).unop with hs
    set e : ℕ → ℤ[T;T⁻¹] := fun m ↦ (-1) ^ m * T ((D.d i : ℤ) * (-2 * (m.choose 2 : ℤ)))
    have hterm : ∀ m, invFactorial d i m • s ^ m =
        formalParameterHom (e m) • (dividedF D.a d i m * K D.a d ((m : ℤ) • single i (1 : ℤ))) := by
      intro m
      rw [hs, IsStandardData.antipode, antipodeHom_F, ← K_single_one,
        ← neg_one_smul (PowerSeries ℂ) (F D.a d i * _), smul_pow, smul_comm,
        invFactorial_smul_F_mul_K_pow h.coe_scaling, smul_smul,
        q_zpow_eq_formalParameterHom (h.coe_scaling i)]
      congr 1
      simp [e]
    have hT : ∀ m, m < n → x * (invFactorial d i m • s ^ m) ∈ U := fun m hm ↦ by
      rw [hterm, mul_smul_comm, ← mul_assoc]
      exact Submodule.smul_mem _ (⟨_, e m, rfl⟩ : ↥formalParameterHom.range)
        (h.mul_K_mem_mixedLattice _ (ih m hm))
    have h0 : x * (invFactorial d i n • s ^ n) ∈ U := by
      have hA := h.evenDualLattice_le_mixedLattice
        (h.adjoint_mem_evenDualLattice (dividedF_mem_integralForm i n) hx)
      rw [h.adjoint_dividedF, Finset.sum_range_succ'] at hA
      have hz : ((q d i ^ (-(((0 : ℕ) : ℤ) * ((n : ℤ) - (0 : ℕ)))) : (PowerSeries ℂ)ˣ) :
            PowerSeries ℂ) • (dividedF D.a d i 0 * (x * invFactorial d i (n - 0) • s ^ (n - 0)) *
              K D.a d (single i (1 : ℤ)) ^ 0) = x * invFactorial d i n • s ^ n := by
        simp [dividedF, invFactorial, qFactorial_zero]
      rw [← hs, hz] at hA
      refine (Submodule.add_mem_iff_right _ (sum_mem fun j hj ↦ ?_)).1 hA
      rw [q_zpow_eq_formalParameterHom (h.coe_scaling i), K_pow]
      exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥formalParameterHom.range)
        (h.mul_K_mem_mixedLattice _ (h.dividedF_mul_mem_mixedLattice i _
          (hT _ (by have := Finset.mem_range.1 hj; omega))))
    rw [hterm, mul_smul_comm, ← mul_assoc] at h0
    have h1 := h.mul_K_mem_mixedLattice (-((n : ℤ) • single i (1 : ℤ)))
      (Submodule.smul_mem U (⟨_, (-1) ^ n * T (-((D.d i : ℤ) * (-2 * (n.choose 2 : ℤ)))), rfl⟩ :
        ↥formalParameterHom.range) h0)
    rwa [Subring.smul_def, smul_smul, ← map_mul,
      show (-1) ^ n * T (-((D.d i : ℤ) * (-2 * (n.choose 2 : ℤ)))) * e n = 1 by
        rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
          ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero],
      map_one, one_smul, mul_assoc _ (K D.a d _) (K D.a d _), K_mul_K, add_neg_cancel,
        K_zero_eq_one, mul_one] at h1

/-- The mixed lattice is stable under the divided powers of the `F i` on the right. -/
theorem IsStandardData.mul_dividedF_mem_mixedLattice (i : I) (n : ℕ)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ mixedLattice D d w) :
    x * dividedF D.a d i n ∈ mixedLattice D d w := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨J, rfl⟩ := hy
    rw [mixedMonomial, mul_assoc, mul_assoc]
    exact h.pbwMonomial_mul_mem_mixedLattice _ (h.K_mul_mem_mixedLattice _
      (h.evenDualLattice_mul_dividedF_mem i n
        (positiveHalf_le_evenDualLattice (Submodule.subset_span ⟨J.2.2, rfl⟩))))
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [Subring.smul_def, smul_mul_assoc]; exact Submodule.smul_mem _ r ha

/-- The mixed lattice is closed under products. -/
theorem IsStandardData.mul_mem_mixedLattice {x y : FormalQuantumGroup D.a d}
    (hx : x ∈ mixedLattice D d w) (hy : y ∈ mixedLattice D d w) :
    x * y ∈ mixedLattice D d w := by
  let S : Subring (FormalQuantumGroup D.a d) :=
    { carrier := {a | ∀ y ∈ mixedLattice D d w, y * a ∈ mixedLattice D d w}
      mul_mem' := fun ha hb y hy ↦ by rw [← mul_assoc]; exact hb _ (ha y hy)
      one_mem' := fun y hy ↦ by rwa [mul_one]
      add_mem' := fun ha hb y hy ↦ by rw [mul_add]; exact add_mem (ha y hy) (hb y hy)
      zero_mem' := fun y _ ↦ by rw [mul_zero]; exact zero_mem _
      neg_mem' := fun ha y hy ↦ by rw [mul_neg]; exact neg_mem (ha y hy) }
  have hS := h.pbwMonomial_mem_of_generators S
    (fun i s y hy ↦ h.mul_dividedF_mem_mixedLattice i s hy)
    (fun γ y hy ↦ h.mul_K_mem_mixedLattice γ hy)
    (fun c a ha y hy ↦ by
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ (⟨_, c, rfl⟩ : ↥formalParameterHom.range) (ha y hy))
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨J, rfl⟩ := hz
    rw [mixedMonomial, ← mul_assoc, ← mul_assoc]
    exact h.mul_positiveHalf_mem_mixedLattice (h.mul_K_mem_mixedLattice _ (hS J.1 x hx))
      (Submodule.subset_span ⟨J.2.2, rfl⟩)
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul r a _ ha => rw [Subring.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ r ha

/-- The powers of the mixed lattice are closed under products. -/
theorem IsStandardData.mul_mem_mixedPower {n : ℕ} {x y : RootPower D.a d n}
    (hx : x ∈ mixedPower D d w n) (hy : y ∈ mixedPower D d w n) :
    x * y ∈ mixedPower D d w n := by
  refine Submodule.span_induction₂ (p := fun x y _ _ ↦ x * y ∈ mixedPower D d w n) ?_
    (fun y _ ↦ by simp) (fun x _ ↦ by simp) (fun x y z _ _ _ hx hy ↦ by
      rw [add_mul]; exact add_mem hx hy) (fun x y z _ _ _ hx hy ↦ by
      rw [mul_add]; exact add_mem hx hy) (fun r x y _ _ hxy ↦ by
      rw [Subring.smul_def, smul_mul_assoc]; exact Submodule.smul_mem _ r hxy)
    (fun r x y _ _ hxy ↦ by
      rw [Subring.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ r hxy) hx hy
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  rw [legTensor_mul]
  simp only [← map_mul]
  exact legTensor_mem_mixedPower fun i ↦
    h.mul_mem_mixedLattice (mixedMonomial_mem _) (mixedMonomial_mem _)

end Canon.FormalQuantumGroup

end
