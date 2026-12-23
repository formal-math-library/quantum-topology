/-
Lusztig's operators `T_i⁻¹` and `T_i` on the integrable modules of a quantum group.
-/
import Mathlib.Algebra.DirectSum.Module
import Canon.QuantumGroup.WeightModule
import Canon.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.PointwiseSum

/-!
# Lusztig's operators on integrable modules

Let `U = QuantumGroup.Uq k q R` be the quantum group of a Cartan datum, with generators `E_i`,
`F_i` and `K_μ`, and write `q_i = q ^ d i` and `E_i^(n) = E_i ^ n / [n]_(q_i)!`,
`F_i^(n) = F_i ^ n / [n]_(q_i)!` for the divided powers.  A `U`-module `M` is integrable when it
is the direct sum of its weight spaces `M_λ` and every `E_i` and `F_i` is locally nilpotent on
it.  On such a module Lusztig defines, for each index `i`, the operator

`x ↦ ∑ (-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c) x` for `x` in `M_λ`,

the sum over all natural numbers `a`, `b`, `c` with `a - b + c = ⟨λ, α_i^∨⟩`.  It is his
`T'_{i,-1}`, written `T_i⁻¹`; Andersen, Jantzen and Soergel write `P(s_α)`.  Its inverse is his
`T''_{i,1}`, written `T_i`.

## Main definitions

* `QuantumGroup.Uq.lusztigTInv q R M i`: the operator `T_i⁻¹` of the module `M`.
* `QuantumGroup.Uq.lusztigT q R M i`: the operator `T_i` of the module `M`, its inverse.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)

namespace Uq

/-- The element `(-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c)` of the quantum group, for an
integer `n` and the pair `p = (a, c)` of natural numbers, where `b = a + c - n`, so that
`a - b + c = n`; here `q_i = q ^ d i` and `E_i^(b)`, `F_i^(a)` are the divided powers at `q_i`.
It is zero when `a + c - n` is negative. -/
noncomputable def lusztigTerm (i : I) (n : ℤ) (p : ℕ × ℕ) : Uq k q R :=
  (if 0 ≤ (p.1 : ℤ) + p.2 - n then
      (-1 : k) ^ ((p.1 : ℤ) + p.2 - n).toNat *
        (((q ^ C.d i) ^ ((p.1 : ℤ) * p.2 - ((p.1 : ℤ) + p.2 - n)) : kˣ) : k)
    else 0) •
    (dividedPowerB (q ^ C.d i) (F k q R i) p.1 *
      dividedPowerB (q ^ C.d i) (E k q R i) ((p.1 : ℤ) + p.2 - n).toNat *
      dividedPowerB (q ^ C.d i) (F k q R i) p.2)

variable (M : Type*) [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

/-- The sum `∑ (-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c) x` over all natural numbers `a`,
`b`, `c` with `a - b + c = n`, for a vector `x` of a module over the quantum group and an integer
`n`.  The sum runs over the pairs `(a, c)`, with `b = a + c - n`; it is zero if infinitely many
terms are non-zero. -/
noncomputable def lusztigSum (i : I) (n : ℤ) (x : M) : M :=
  ∑ᶠ p : ℕ × ℕ, lusztigTerm q R i n p • x

/-- On a module on which `E_i` and `F_i` are locally nilpotent, the sum
`∑ (-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c) x` over `a - b + c = n` has finitely many
non-zero terms at each vector `x` and is linear in `x`. -/
theorem isLinearMap_lusztigSum (i : I) (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (n : ℤ) :
    IsLinearMap k (lusztigSum q R M i n) :=
  isLinearMap_finsum_smul (lusztigTerm q R i n) fun x =>
    finite_support_mul_mul_smul (dividedPowerB (q ^ C.d i) (E k q R i))
      (dividedPowerB (q ^ C.d i) (F k q R i))
      (exists_forall_dividedPower_smul_eq_zero (q ^ C.d i) hE)
      (exists_forall_dividedPower_smul_eq_zero (q ^ C.d i) hF) (lusztigTerm q R i n)
      (fun p => ((p.1 : ℤ) + p.2 - n).toNat)
      (fun _ => ⟨_, (smul_mul_assoc _ _ _).symm.trans
        (congrArg (· * _) (smul_mul_assoc _ _ _).symm)⟩)
      (fun B c => (Set.finite_Iio (B + n.natAbs + 1)).subset fun a ha => by
        have h0 : 0 ≤ (a : ℤ) + c - n := by
          by_contra h0
          exact ha.2 (by rw [lusztigTerm, if_neg h0, zero_smul])
        have h1 : ((a : ℤ) + c - n).toNat < B := ha.1
        exact Set.mem_Iio.mpr (by omega)) x

/-- Lusztig's operator `T_i⁻¹` (his `T'_{i,-1}`; the operator `P(s_α)` of Andersen, Jantzen and
Soergel) on an integrable module `M` of the quantum group: the linear map given on each weight
space `M_λ` by

`x ↦ ∑ (-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c) x`,

the sum over all natural numbers `a`, `b`, `c` with `a - b + c = ⟨λ, α_i^∨⟩`, where
`q_i = q ^ d i` and `E_i^(b)`, `F_i^(a)` are the divided powers at `q_i`.

See more: andersen-jantzen-soergel p.286
See more: andersen-jantzen-soergel p.286
Convention: zero unless `M` is the direct sum of its weight spaces with `E_i`, `F_i` locally nilpotent; `⟨λ, α_i^∨⟩` is `λ (root i) / d i`, integer division, exact on `M_λ ≠ 0` if `q` is not a root of unity; any field `k` and unit `q` stand for the source's `ℚ(v)` and `v`. -/
noncomputable def lusztigTInv (i : I) : Module.End k M := by
  classical
  exact
    if h : DirectSum.IsInternal (weightSpace q R M) ∧
        (∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0) ∧ ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0 then
      (DirectSum.toModule k (Λ →+ ℤ) M fun wt =>
          (isLinearMap_lusztigSum q R M i h.2.1 h.2.2 (wt (R.root i) / (C.d i : ℤ))).mk' _ ∘ₗ
            (weightSpace q R M wt).subtype) ∘ₗ
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace q R M)) h.1).symm.toLinearMap
    else 0

/-- Lusztig's operator `T_i` (his `T''_{i,1}`) on an integrable module `M` of the quantum group:
the inverse of the operator `T_i⁻¹ = lusztigTInv q R M i`.

See more: andersen-jantzen-soergel p.286
See more: andersen-jantzen-soergel p.286
Convention: the inverse is `Ring.inverse`: zero if `T_i⁻¹` is not invertible, as on a non-zero module that is not integrable; `T_i⁻¹` is invertible on every integrable module if `q` is not a root of unity, the case of the source. -/
noncomputable def lusztigT (i : I) : Module.End k M :=
  Ring.inverse (lusztigTInv q R M i)

end Uq

end QuantumGroup
