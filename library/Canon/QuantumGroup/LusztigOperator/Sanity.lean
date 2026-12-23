/-
Tests for Lusztig's operators on the integrable modules of a quantum group.
-/
import Canon.QuantumGroup.LusztigOperator
import Canon.Lemmas.QuantumGroup.LusztigOperator
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice

/-!
# Tests for Lusztig's operators `T_i⁻¹` and `T_i`

The first part is about every integrable module `M` over `U = Uq k q R`: a module that is the
direct sum of its weight spaces on which `E_i` and `F_i` are locally nilpotent.  It writes out the
formula of the definition on the weight spaces, in the source's form for the weights of the root
lattice datum, and proves, for `q` not a root of unity, the values of the sources on the strings
`F_i^(j) η` of the vectors `η` with `E_i η = 0` (Lusztig, Introduction to Quantum Groups,
Proposition 5.2.2; the formulas (2) and (3) of Andersen, Jantzen and Soergel), that `T_i⁻¹` and
`T_i` are inverse to each other, that `T_i` is given by the formula of Lusztig's `T''_{i,1}`,
that `T_i⁻¹` maps the vectors of weight `λ` to vectors of weight `s_i λ`, and the identity
`P(s_α) (T_α(u) x) = u P(s_α) x` of the source for `u = E_α` and `u = F_α`.  Outside the domain
of the source both operators are zero.

The second part is about the trivial module: both operators are the identity when `q` is not a
root of unity, and at `q = 1`, where the weights of a vector are not determined, both take their
default value.

The third part is about the module `V(λ) = IntegrableModule.RootForm C n` over `ℚ(q)`, with
`⟨h_i, λ⟩ = n i` and highest weight vector `v_λ = vector C n`, on which `F_i` acts as `θ_i`:
it is integrable, and both operators are computed on the string of `v_λ`.
-/

namespace QuantumGroup

namespace LusztigOperatorSanity

section Generic

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

open Classical in
/-- The formula of the definition: on an integrable module, at a vector `x` of a weight `λ` with
`λ (root i) = d i * n`, that is `⟨λ, α_i^∨⟩ = n`, the operator `T_i⁻¹` is the sum of
`(-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c) x` over the natural numbers `a`, `b`, `c` with
`a - b + c = n`, written over the pairs `(a, c)` with `b = a + c - n ≥ 0`. -/
theorem lusztigTInv_apply_of_mem_weightSpace (i : I)
    (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F k q R i ^ N • x = 0) (wt : Λ →+ ℤ) (n : ℤ)
    (hn : wt (R.root i) = (C.d i : ℤ) * n) (x : M) (hx : x ∈ weightSpace q R M wt) :
    Uq.lusztigTInv q R M i x =
      ∑ᶠ p : ℕ × ℕ,
        if 0 ≤ (p.1 : ℤ) + p.2 - n then
          ((-1 : k) ^ ((p.1 : ℤ) + p.2 - n).toNat *
            (((q ^ C.d i) ^ ((p.1 : ℤ) * p.2 - ((p.1 : ℤ) + p.2 - n)) : kˣ) : k)) •
            dividedPowerB (q ^ C.d i) (Uq.F k q R i) p.1 •
              dividedPowerB (q ^ C.d i) (Uq.E k q R i) ((p.1 : ℤ) + p.2 - n).toNat •
                dividedPowerB (q ^ C.d i) (Uq.F k q R i) p.2 • x
        else 0 := by
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [Uq.lusztigTInv_apply_of_mem_weightSpace i hint hE hF hx, Uq.lusztigSum_eq_finsum, hn,
    Int.mul_ediv_cancel_left _ hd]

open Classical in
/-- The values on strings (Lusztig, Proposition 5.2.2).  Let `q` be not a root of unity and `M`
integrable.  If `E_i η = 0` and `K_i η = q_i ^ N η`, then for `j ≤ N`
`T_i⁻¹ (F_i^(j) η) = (-1)^j q_i^(-j (N - j + 1)) F_i^(N-j) η`. -/
theorem lusztigTInv_string (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F k q R i ^ N • x = 0) (η : M) (N j : ℕ) (hj : j ≤ N)
    (hEη : Uq.E k q R i • η = 0)
    (hKη : Uq.K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    Uq.lusztigTInv q R M i (dividedPowerB (q ^ C.d i) (Uq.F k q R i) j • η) =
      ((-1 : k) ^ j * (((q ^ C.d i) ^ (-((j : ℤ) * ((N : ℤ) - j + 1))) : kˣ) : k)) •
        dividedPowerB (q ^ C.d i) (Uq.F k q R i) (N - j) • η :=
  Uq.lusztigTInv_dividedPower_smul hq hint.submodule_iSup_eq_top i hE hF hj hEη hKη

open Classical in
/-- Formula (2) of Andersen, Jantzen and Soergel: if `E_i η = 0` and `K_i η = q_i ^ N η`, then
`T_i⁻¹ η = F_i^(N) η`. -/
theorem lusztigTInv_primitive (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F k q R i ^ N • x = 0) (η : M) (N : ℕ)
    (hEη : Uq.E k q R i • η = 0)
    (hKη : Uq.K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    Uq.lusztigTInv q R M i η = dividedPowerB (q ^ C.d i) (Uq.F k q R i) N • η := by
  have h := Uq.lusztigTInv_dividedPower_smul hq hint.submodule_iSup_eq_top i hE hF
    (Nat.zero_le N) hEη hKη
  simpa using h

open Classical in
/-- Formula (3) of Andersen, Jantzen and Soergel: if `E_i η = 0` and `K_i η = q_i ^ N η`, then
`T_i⁻¹ (F_i^(N) η) = (-1)^N q_i^(-N) η`. -/
theorem lusztigTInv_lowest (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F k q R i ^ N • x = 0) (η : M) (N : ℕ)
    (hEη : Uq.E k q R i • η = 0)
    (hKη : Uq.K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    Uq.lusztigTInv q R M i (dividedPowerB (q ^ C.d i) (Uq.F k q R i) N • η) =
      ((-1 : k) ^ N * (((q ^ C.d i) ^ (-(N : ℤ)) : kˣ) : k)) • η := by
  have h := Uq.lusztigTInv_dividedPower_smul hq hint.submodule_iSup_eq_top i hE hF
    (le_refl N) hEη hKη
  simpa using h

open Classical in
/-- On an integrable module, for `q` not a root of unity, `T_i` and `T_i⁻¹` are inverse to each
other: the default value of the definition of `T_i` is not used. -/
theorem lusztigT_mul_lusztigTInv (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F k q R i ^ N • x = 0) :
    Uq.lusztigT q R M i * Uq.lusztigTInv q R M i = 1 ∧
      Uq.lusztigTInv q R M i * Uq.lusztigT q R M i = 1 :=
  ⟨Uq.lusztigT_mul_lusztigTInv hq hint.submodule_iSup_eq_top i hE hF,
    Uq.lusztigTInv_mul_lusztigT hq hint.submodule_iSup_eq_top i hE hF⟩

open Classical in
/-- The operator `T_i` is Lusztig's `T''_{i,1}`: on an integrable module, for `q` not a root of
unity, at a vector `x` of a weight `λ` with `⟨λ, α_i^∨⟩ = n` it is the sum of
`(-1)^b q_i^(b - a c) E_i^(a) F_i^(b) E_i^(c) x` over the natural numbers `a`, `b`, `c` with
`-a + b - c = n`, written over the pairs `(a, c)` with `b = n + a + c ≥ 0`. -/
theorem lusztigT_apply_of_mem_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F k q R i ^ N • x = 0) (wt : Λ →+ ℤ) (n : ℤ)
    (hn : wt (R.root i) = (C.d i : ℤ) * n) (x : M) (hx : x ∈ weightSpace q R M wt) :
    Uq.lusztigT q R M i x =
      ∑ᶠ p : ℕ × ℕ,
        if 0 ≤ n + p.1 + p.2 then
          ((-1 : k) ^ (n + p.1 + p.2).toNat *
            (((q ^ C.d i) ^ (((n + p.1 + p.2).toNat : ℤ) - p.1 * p.2) : kˣ) : k)) •
            dividedPowerB (q ^ C.d i) (Uq.E k q R i) p.1 •
              dividedPowerB (q ^ C.d i) (Uq.F k q R i) (n + p.1 + p.2).toNat •
                dividedPowerB (q ^ C.d i) (Uq.E k q R i) p.2 • x
        else 0 := by
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [Uq.lusztigT_apply_of_mem_weightSpace hq i hint hE hF hx, Uq.braidSum_toEnd_eq_finsum, hn,
    Int.mul_ediv_cancel_left _ hd]

open Classical in
/-- The values of `T_i` on strings: if `E_i η = 0` and `K_i η = q_i ^ N η`, then for `j ≤ N`
`T_i (F_i^(j) η) = (-1)^(N + j) q_i^(N - 2 j + j (N - j + 1)) F_i^(N-j) η`. -/
theorem lusztigT_string (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F k q R i ^ N • x = 0) (η : M) (N j : ℕ) (hj : j ≤ N)
    (hEη : Uq.E k q R i • η = 0)
    (hKη : Uq.K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    Uq.lusztigT q R M i (dividedPowerB (q ^ C.d i) (Uq.F k q R i) j • η) =
      ((-1 : k) ^ (N + j) *
          (((q ^ C.d i) ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) : kˣ) : k)) •
        dividedPowerB (q ^ C.d i) (Uq.F k q R i) (N - j) • η :=
  Uq.lusztigT_dividedPower_smul hq hint.submodule_iSup_eq_top i hE hF hj hEη hKη

open Classical in
/-- The operator `T_i⁻¹` reflects the weights: on an integrable module it maps the vectors of a
weight `λ` with `⟨λ, α_i^∨⟩ = n` to vectors of weight `s_i λ = λ - n α_i`.  This is the
compatibility `T_i⁻¹ (K_(s_i μ) x) = K_μ (T_i⁻¹ x)` with the torus. -/
theorem lusztigTInv_mem_weightSpace (i : I) (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F k q R i ^ N • x = 0) (wt : Λ →+ ℤ) (n : ℤ)
    (hn : wt (R.root i) = (C.d i : ℤ) * n) (x : M) (hx : x ∈ weightSpace q R M wt) :
    Uq.lusztigTInv q R M i x ∈ weightSpace q R M (wt - n • R.pairing i) := by
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have h := Uq.lusztigTInv_mem_weightSpace i hint hE hF hx
  rwa [hn, Int.mul_ediv_cancel_left _ hd] at h

open Classical in
/-- The compatibility with the braid operator of the algebra for the generators of the index
`i`.  Lusztig's automorphism `T_α = T''_{i,1}` has `T_α (E_α) = -F_α K_α` and
`T_α (F_α) = -K_α⁻¹ E_α`, and the identity `P(s_α) (T_α(u) x) = u P(s_α) x` of the source holds
for `u = E_α` and `u = F_α` on every integrable module, when `q` is not a root of unity. -/
theorem lusztigTInv_braid_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F k q R i ^ N • x = 0) (x : M) :
    Uq.lusztigTInv q R M i ((-(Uq.F k q R i * Uq.K k q R (R.root i))) • x) =
        Uq.E k q R i • Uq.lusztigTInv q R M i x ∧
      Uq.lusztigTInv q R M i ((-(Uq.K k q R (-R.root i) * Uq.E k q R i)) • x) =
        Uq.F k q R i • Uq.lusztigTInv q R M i x :=
  ⟨(Uq.E_smul_lusztigTInv hq hint.submodule_iSup_eq_top i hE hF x).symm,
    (Uq.F_smul_lusztigTInv hq hint.submodule_iSup_eq_top i hE hF x).symm⟩

open Classical in
/-- Outside the domain of the source: on a module that is not the direct sum of its weight
spaces, or on which `E_i` or `F_i` is not locally nilpotent, both operators are zero. -/
theorem lusztigTInv_eq_zero_of_not (i : I)
    (h : ¬ (DirectSum.IsInternal (weightSpace q R M) ∧
      (∀ x : M, ∃ N : ℕ, Uq.E k q R i ^ N • x = 0) ∧
      ∀ x : M, ∃ N : ℕ, Uq.F k q R i ^ N • x = 0)) :
    Uq.lusztigTInv q R M i = 0 ∧ Uq.lusztigT q R M i = 0 :=
  ⟨Uq.lusztigTInv_eq_zero_of_not i h, Uq.lusztigT_eq_zero_of_not i h⟩

end Generic

section RootLattice

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M]

open Classical in
/-- The formula of the source.  For the quantum group of the root lattice datum, at a vector `x`
of the weight `λ = C.weight y` with `⟨λ, α_i^∨⟩ = y i`, the operator `T_i⁻¹` of an integrable
module is the sum of `(-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c) x` over the natural numbers
`a`, `b`, `c` with `a - b + c = ⟨λ, α_i^∨⟩`.  Over `k = ℚ(v)` with `q = v` this is the operator
`P(s_α)` of the source. -/
theorem lusztigTInv_apply_of_mem_weightSpace_weight (i : I)
    (hint : DirectSum.IsInternal (weightSpace q (RootDatum.rootLattice C) M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E k q (RootDatum.rootLattice C) i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F k q (RootDatum.rootLattice C) i ^ N • x = 0) (y : I → ℤ)
    (x : M) (hx : x ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight y)) :
    Uq.lusztigTInv q (RootDatum.rootLattice C) M i x =
      ∑ᶠ p : ℕ × ℕ,
        if 0 ≤ (p.1 : ℤ) + p.2 - y i then
          ((-1 : k) ^ ((p.1 : ℤ) + p.2 - y i).toNat *
            (((q ^ C.d i) ^ ((p.1 : ℤ) * p.2 - ((p.1 : ℤ) + p.2 - y i)) : kˣ) : k)) •
            dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) p.1 •
              dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i)
                  ((p.1 : ℤ) + p.2 - y i).toNat •
                dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) p.2 • x
        else 0 :=
  lusztigTInv_apply_of_mem_weightSpace i hint hE hF (C.weight y) (y i)
    (LatticeDatum.weight_rootLattice_root C y i) x hx

end RootLattice

section Trivial

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V]

/-- On the trivial module, where `E_i` and `F_i` act by zero and every vector has weight `0`,
both operators are the identity, when `q` is not a root of unity: the only term of the sum is
that of `a = b = c = 0`. -/
theorem lusztigTInv_trivial (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    Uq.lusztigTInv q R (RepModule (Uq.scalarRep V (Uq.trivialHom q R))) i = 1 ∧
      Uq.lusztigT q R (RepModule (Uq.scalarRep V (Uq.trivialHom q R))) i = 1 :=
  ⟨Uq.lusztigTInv_trivial q R V hq i, Uq.lusztigT_trivial q R V hq i⟩

/-- Something that is not an integrable module: at `q = 1` every vector of a trivial module has
every weight, the sum of the weight spaces of a non-zero trivial module is not direct, and both
operators take their default value `0` instead of the identity. -/
theorem lusztigTInv_trivial_one [Nontrivial V] (i : I) :
    Uq.lusztigTInv (1 : kˣ) R (RepModule (Uq.scalarRep V (Uq.trivialHom (1 : kˣ) R))) i = 0 ∧
      Uq.lusztigT (1 : kˣ) R (RepModule (Uq.scalarRep V (Uq.trivialHom (1 : kˣ) R))) i = 0 :=
  ⟨Uq.lusztigTInv_trivial_one R V i, Uq.lusztigT_trivial_one R V i⟩

end Trivial

section Integrable

open IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

open Classical in
/-- The module `V(λ)` over `ℚ(q)` is integrable: it is the direct sum of its weight spaces, and
`E_i` and `F_i` are locally nilpotent on it.  So the tests of the first part apply to it, at
the parameter `q = RatFunc.X`, which is not a root of unity. -/
theorem integrableModule_integrable (i : I) :
    DirectSum.IsInternal (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n)) ∧
      (∀ x : IntegrableModule.RootForm C n, ∃ N : ℕ,
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i ^ N • x = 0) ∧
      (∀ x : IntegrableModule.RootForm C n, ∃ N : ℕ,
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i ^ N • x = 0) ∧
      ∀ m : ℕ, m ≠ 0 → Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m ≠ 1 :=
  ⟨isInternal_uq_weightSpace C n, exists_E_pow_smul_eq_zero C n i,
    exists_F_pow_smul_eq_zero C n i, IntegrableModule.mk0_X_pow_ne_one⟩

/-- On `V(λ)`, for `j ≤ n i = ⟨h_i, λ⟩`:
`T_i⁻¹ (θ_i^(j) v_λ) = (-1)^j q_i^(-j (n i - j + 1)) θ_i^(n i - j) v_λ`, with `q_i = q ^ d i`. -/
theorem lusztigTInv_dividedPower_theta_smul_vector (i : I) (j : ℕ) (hj : j ≤ n i) :
    Uq.lusztigTInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) j • vector C n) =
      ((-1 : RatFunc ℚ) ^ j *
          ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (-((j : ℤ) * ((n i : ℤ) - j + 1)))) •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (n i - j) • vector C n :=
  IntegrableModule.RootForm.lusztigTInv_dividedPower_theta_smul_vector C n i hj

/-- On `V(λ)`, for `j ≤ n i = ⟨h_i, λ⟩`:
`T_i (θ_i^(j) v_λ) = (-1)^(n i + j) q_i^(n i - 2 j + j (n i - j + 1)) θ_i^(n i - j) v_λ`. -/
theorem lusztigT_dividedPower_theta_smul_vector (i : I) (j : ℕ) (hj : j ≤ n i) :
    Uq.lusztigT (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) j • vector C n) =
      ((-1 : RatFunc ℚ) ^ (n i + j) *
          ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^
            ((n i : ℤ) - 2 * j + (j : ℤ) * ((n i : ℤ) - j + 1))) •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (n i - j) • vector C n :=
  IntegrableModule.RootForm.lusztigT_dividedPower_theta_smul_vector C n i hj

/-- `T_i⁻¹ v_λ = θ_i^(n i) v_λ`, the lowest vector of the `i`-string of `v_λ`, which is not
zero. -/
theorem lusztigTInv_vector (i : I) :
    Uq.lusztigTInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i (vector C n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) (n i) • vector C n ∧
    Uq.lusztigTInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i (vector C n) ≠ 0 := by
  refine ⟨IntegrableModule.RootForm.lusztigTInv_vector C n i, ?_⟩
  rw [IntegrableModule.RootForm.lusztigTInv_vector C n i]
  exact dividedPower_theta_smul_vector_ne_zero C n i le_rfl

/-- If `n i = ⟨h_i, λ⟩ = 1`, then `T_i⁻¹ (θ_i v_λ) = -q_i⁻¹ v_λ`: the term of
`(a, b, c) = (0, 1, 0)`, with its sign `(-1)^b` and its power `q_i^(a c - b)`. -/
theorem lusztigTInv_theta_smul_vector (i : I) (hn : n i = 1) :
    Uq.lusztigTInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
        (LusztigAlgebraB.theta C i • vector C n) =
      -((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • vector C n :=
  IntegrableModule.RootForm.lusztigTInv_theta_smul_vector C n i hn

/-- If `n i = ⟨h_i, λ⟩ = 1`, then `T_i (θ_i v_λ) = v_λ`. -/
theorem lusztigT_theta_smul_vector (i : I) (hn : n i = 1) :
    Uq.lusztigT (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
        (LusztigAlgebraB.theta C i • vector C n) = vector C n :=
  IntegrableModule.RootForm.lusztigT_theta_smul_vector C n i hn

end Integrable

end LusztigOperatorSanity

end QuantumGroup
