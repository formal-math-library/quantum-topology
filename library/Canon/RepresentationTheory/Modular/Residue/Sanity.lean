import Canon.RepresentationTheory.Modular.Residue
import Canon.RepresentationTheory.Modular.SingularRoots
import Canon.Lemmas.RootSystem.PositiveSum
import Canon.Lemmas.RootSystem.SlTwoStructuralHom
import Canon.Lemmas.RootSystem.SpFourDatum
import Canon.Lemmas.RootSystem.SymmetrizerValues
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Tests for the residue of a weight at a root
-/

namespace ResidueSanity

open RootPairing
open scoped TensorProduct

section Arithmetic

/-- Every integer is congruent modulo `p > 0` to exactly one integer of `(0, p]`;
existence. -/
lemma exists_pos_le_dvd_sub {p : ℕ} (hp : 0 < p) (a : ℤ) :
    ∃ n : ℤ, 0 < n ∧ n ≤ p ∧ (p : ℤ) ∣ a - n := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  refine ⟨(a - 1) % p + 1, by have := Int.emod_nonneg (a - 1) hp'.ne'; omega,
    by have := Int.emod_lt_of_pos (a - 1) hp'; omega, (a - 1) / p, ?_⟩
  have := Int.emod_add_mul_ediv (a - 1) p
  omega

/-- Every integer is congruent modulo `p` to at most one integer of `(0, p]`. -/
lemma eq_of_pos_le_of_dvd_sub {p : ℕ} {n n' : ℤ} (h0 : 0 < n) (hp : n ≤ p) (h0' : 0 < n')
    (hp' : n' ≤ p) (h : (p : ℤ) ∣ n - n') : n = n' := by
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
  omega

end Arithmetic

section General

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Fintype ι]
  (b : P.Base) {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### The elements `H_β` and `K_β` -/

omit [Fintype ι] in
/-- `H_{-β} = -H_β`. -/
theorem cartanElement_reflectionPerm_self (β : ι) :
    P.cartanElement k (P.reflectionPerm β β) = -P.cartanElement k β := by
  rw [cartanElement, cartanElement, P.coroot_eq_neg_iff.2 rfl, TensorProduct.tmul_neg, map_neg]

omit [Fintype ι] in
/-- `H_β = H_γ + H_δ` when `β^∨ = γ^∨ + δ^∨`. -/
theorem cartanElement_eq_add {β γ δ : ι} (h : P.coroot β = P.coroot γ + P.coroot δ) :
    P.cartanElement k β = P.cartanElement k γ + P.cartanElement k δ := by
  rw [cartanElement, cartanElement, cartanElement, h, TensorProduct.tmul_add, map_add]

omit [Fintype ι] in
/-- `K_β = K_γ K_δ` when `β = γ + δ`. -/
theorem torusElement_eq_mul {β γ δ : ι} (h : P.root β = P.root γ + P.root δ) :
    P.torusElement k β = P.torusElement k γ * P.torusElement k δ := by
  rw [torusElement, torusElement, torusElement, AddMonoidAlgebra.single_mul_single, mul_one]
  exact congrArg (AddMonoidAlgebra.single · (1 : k)) (Subtype.ext h)

omit [Fintype ι] in
/-- `K_β K_{-β} = 1`. -/
theorem torusElement_mul_reflectionPerm_self (β : ι) :
    P.torusElement k β * P.torusElement k (P.reflectionPerm β β) = 1 := by
  rw [torusElement, torusElement, AddMonoidAlgebra.single_mul_single, mul_one,
    AddMonoidAlgebra.one_def]
  refine congrArg (AddMonoidAlgebra.single · (1 : k)) (Subtype.ext ?_)
  change P.root β + P.root (P.reflectionPerm β β) = 0
  rw [P.root_eq_neg_iff.2 rfl, add_neg_cancel]

/-! ### The integers `d_β` -/

open scoped Classical in
/-- For the least symmetrising family `d` of the root pairing, the integers `d_β` of the source,
the residue in the quantum case is the integer `n` of `(0, p]` with
`π(K_β)² ζ ^ (2 d_β ⟨μ + ρ, β^∨⟩) = ζ ^ (2 d_β n)` in `F`. -/
theorem isResidue_quantum_iff {d : ι → ℕ} (hd : IsLeast P.symmetrizers d) (p : ℕ) (ζ : kˣ)
    (π : AddMonoidAlgebra k (P.rootSpan ℤ) →ₐ[k] F) (μ : M) (β : ι) (n : ℤ) :
    b.IsResidue p (.inr (ζ, π)) μ β n ↔ 0 < n ∧ n ≤ p ∧
      ∃ m : ℤ, 2 * m = ∑ α ∈ Finset.univ.filter b.IsPos, P.pairing α β ∧
        π (P.torusElement k β) ^ 2 * algebraMap k F ζ ^ (2 * (d β : ℤ) * (P.coroot' β μ + m)) =
          algebraMap k F ζ ^ (2 * (d β : ℤ) * n) := by
  constructor
  · rintro ⟨h0, hp, m, hm, d', hd', h⟩
    obtain rfl := eq_of_isLeast_symmetrizers hd hd'
    exact ⟨h0, hp, m, hm, h⟩
  · rintro ⟨h0, hp, m, hm, h⟩
    exact ⟨h0, hp, m, hm, d, hd, h⟩

/-- A weight has a residue in the quantum case only if the root pairing has a least symmetrising
family. -/
theorem exists_isLeast_symmetrizers_of_isResidue_quantum {p : ℕ} {ζ : kˣ}
    {π : AddMonoidAlgebra k (P.rootSpan ℤ) →ₐ[k] F} {μ : M} {β : ι} {n : ℤ}
    (h : b.IsResidue p (.inr (ζ, π)) μ β n) : ∃ d, IsLeast P.symmetrizers d := by
  obtain ⟨-, -, m, -, d, hd, -⟩ := h
  exact ⟨d, hd⟩

/-! ### Reduced root pairings: the link with `rhoPairing` -/

open scoped Classical in
/-- In a reduced root pairing `b.rhoPairing β` is half the sum of the `⟨α, β^∨⟩` over
the positive roots `α`. -/
lemma two_mul_rhoPairing [P.IsReduced] (β : ι) :
    2 * b.rhoPairing β = ∑ α ∈ Finset.univ.filter b.IsPos, P.pairing α β := by
  obtain ⟨m, hm⟩ := b.exists_two_mul_eq_sum_pairing_isPos β
  rw [Base.rhoPairing, ← hm]
  omega

/-- In a reduced root pairing the residue in the modular case is the integer `n` of `(0, p]`
with `π(H_β) + ⟨μ, β^∨⟩ + ⟨ρ, β^∨⟩ = n` in `F`, where `⟨ρ, β^∨⟩` is `b.rhoPairing β`. -/
theorem isResidue_modular_iff_rhoPairing [P.IsReduced] (p : ℕ)
    (π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F) (μ : M) (β : ι) (n : ℤ) :
    b.IsResidue p (.inl π) μ β n ↔ 0 < n ∧ n ≤ p ∧
      π (P.cartanElement k β) + ((P.coroot' β μ + b.rhoPairing β : ℤ) : F) = n := by
  have hρ := two_mul_rhoPairing b β
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    obtain rfl : m = b.rhoPairing β := by omega
    exact ⟨h0, hp, h⟩
  · rintro ⟨h0, hp, h⟩
    exact ⟨h0, hp, b.rhoPairing β, hρ, h⟩

/-- In a reduced root pairing the residue in the quantum case is the integer `n` of `(0, p]`
with `π(K_β)² ζ ^ (2 d_β (⟨μ, β^∨⟩ + ⟨ρ, β^∨⟩)) = ζ ^ (2 d_β n)` in `F`, where `⟨ρ, β^∨⟩` is
`b.rhoPairing β` and `d` is the least symmetrising family. -/
theorem isResidue_quantum_iff_rhoPairing [P.IsReduced] (p : ℕ) (ζ : kˣ) {d : ι → ℕ}
    (hd : IsLeast P.symmetrizers d)
    (π : AddMonoidAlgebra k (P.rootSpan ℤ) →ₐ[k] F) (μ : M) (β : ι) (n : ℤ) :
    b.IsResidue p (.inr (ζ, π)) μ β n ↔ 0 < n ∧ n ≤ p ∧
      π (P.torusElement k β) ^ 2 *
          algebraMap k F ζ ^ (2 * (d β : ℤ) * (P.coroot' β μ + b.rhoPairing β)) =
        algebraMap k F ζ ^ (2 * (d β : ℤ) * n) := by
  have hρ := two_mul_rhoPairing b β
  rw [isResidue_quantum_iff b hd]
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    obtain rfl : m = b.rhoPairing β := by omega
    exact ⟨h0, hp, h⟩
  · rintro ⟨h0, hp, h⟩
    exact ⟨h0, hp, b.rhoPairing β, hρ, h⟩

/-- At a simple root `β` of a reduced root pairing `⟨ρ, β^∨⟩ = 1`: the modular residue is the
integer `n` of `(0, p]` with `π(H_β) + ⟨μ, β^∨⟩ + 1 = n` in `F`. -/
theorem isResidue_modular_iff_of_mem_support [P.IsReduced] (p : ℕ)
    (π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F) (μ : M) {β : ι} (hβ : β ∈ b.support) (n : ℤ) :
    b.IsResidue p (.inl π) μ β n ↔ 0 < n ∧ n ≤ p ∧
      π (P.cartanElement k β) + ((P.coroot' β μ + 1 : ℤ) : F) = n := by
  have hρ := b.sum_pairing_isPos_of_mem_support hβ
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    obtain rfl : m = 1 := by omega
    exact ⟨h0, hp, h⟩
  · rintro ⟨h0, hp, h⟩
    exact ⟨h0, hp, 1, by omega, h⟩

/-! ### Uniqueness -/

/-- `x ^ (2 d n) = (x ^ (2 d)) ^ n`. -/
lemma zpow_two_mul_mul (x : F) (d : ℕ) (n : ℤ) : x ^ (2 * (d : ℤ) * n) = (x ^ (2 * d)) ^ n := by
  rw [zpow_mul, ← zpow_natCast x (2 * d), Nat.cast_mul, Nat.cast_ofNat]

/-- A primitive root of unity in a field has equal powers only at exponents congruent
modulo its order. -/
lemma dvd_sub_of_zpow_eq {ω : F} {p : ℕ} (hω : IsPrimitiveRoot ω p) [NeZero p] {i j : ℤ}
    (h : ω ^ i = ω ^ j) : (p : ℤ) ∣ i - j := by
  have h0 : ω ≠ 0 := hω.ne_zero (NeZero.ne p)
  rw [← hω.zpow_eq_one_iff_dvd, zpow_sub₀ h0, h, div_self (zpow_ne_zero _ h0)]

/-- A primitive root of unity has equal powers at exponents congruent modulo its
order. -/
lemma zpow_eq_of_dvd_sub {ω : F} {p : ℕ} (hω : IsPrimitiveRoot ω p) [NeZero p] {i j : ℤ}
    (h : (p : ℤ) ∣ i - j) : ω ^ i = ω ^ j := by
  have h0 : ω ≠ 0 := hω.ne_zero (NeZero.ne p)
  rw [← hω.zpow_eq_one_iff_dvd, zpow_sub₀ h0] at h
  exact (div_eq_one_iff_eq (zpow_ne_zero _ h0)).1 h

/-- Over a field of characteristic `p` a weight has at most one residue at a root in the modular
case. -/
theorem isResidue_modular_unique {p : ℕ} [CharP F p]
    {π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F} {μ : M} {β : ι} {n n' : ℤ}
    (h : b.IsResidue p (.inl π) μ β n) (h' : b.IsResidue p (.inl π) μ β n') : n = n' := by
  obtain ⟨h0, hp, m, hm, h⟩ := h
  obtain ⟨h0', hp', m', hm', h'⟩ := h'
  obtain rfl : m = m' := by omega
  have hc : (n : F) = (n' : F) := h.symm.trans h'
  rw [CharP.intCast_eq_intCast F p, Int.modEq_iff_dvd] at hc
  exact (eq_of_pos_le_of_dvd_sub h0' hp' h0 hp hc).symm

/-- When `ζ ^ (2 d_β)` is a primitive `p`-th root of unity in `F`, a weight has at most one
residue at the root `β` in the quantum case. -/
theorem isResidue_quantum_unique {p : ℕ} [NeZero p] {ζ : kˣ} {d : ι → ℕ}
    (hd : IsLeast P.symmetrizers d)
    {π : AddMonoidAlgebra k (P.rootSpan ℤ) →ₐ[k] F} {μ : M} {β : ι} {n n' : ℤ}
    (hζ : IsPrimitiveRoot (algebraMap k F ζ ^ (2 * d β)) p)
    (h : b.IsResidue p (.inr (ζ, π)) μ β n) (h' : b.IsResidue p (.inr (ζ, π)) μ β n') :
    n = n' := by
  obtain ⟨h0, hp, m, hm, h⟩ := (isResidue_quantum_iff b hd p ζ π μ β n).1 h
  obtain ⟨h0', hp', m', hm', h'⟩ := (isResidue_quantum_iff b hd p ζ π μ β n').1 h'
  obtain rfl : m = m' := by omega
  have hc := h.symm.trans h'
  rw [zpow_two_mul_mul, zpow_two_mul_mul] at hc
  exact eq_of_pos_le_of_dvd_sub h0 hp h0' hp' (dvd_sub_of_zpow_eq hζ hc)

/-! ### Existence: the roots of `R_π` -/

/-- In a field of prime characteristic `p` the integers are fixed by `x ↦ x ^ p`. -/
lemma intCast_pow_char (p : ℕ) [Fact p.Prime] [CharP F p] (c : ℤ) : (c : F) ^ p = c :=
  (Subfield.mem_bot_iff_pow_eq_self F p).1 (intCast_mem _ c)

/-- In a field of prime characteristic `p` an element fixed by `x ↦ x ^ p` is an
integer. -/
lemma exists_intCast_eq_of_pow_char (p : ℕ) [Fact p.Prime] [CharP F p] {x : F} (hx : x ^ p = x) :
    ∃ c : ℤ, (c : F) = x :=
  (mem_bot_iff_intCast p F).1 ((Subfield.mem_bot_iff_pow_eq_self F p).2 hx)

/-- Case 1 on the hypotheses of the source (`p` prime, `F` of characteristic `p`, a reduced root
pairing): a weight has a residue at the root `β` exactly when `π(H_β)` lies in the prime field,
that is when `β` is in `R_π`. -/
theorem exists_isResidue_modular_iff [P.IsReduced] (p : ℕ) [Fact p.Prime] [CharP F p]
    (π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F) (μ : M) (β : ι) :
    (∃ n, b.IsResidue p (.inl π) μ β n) ↔
      π (P.cartanElement k β) ^ p = π (P.cartanElement k β) := by
  constructor
  · rintro ⟨n, -, -, m, -, h⟩
    have h' : π (P.cartanElement k β) = ((n - (P.coroot' β μ + m) : ℤ) : F) := by
      rw [Int.cast_sub, ← h, add_sub_cancel_right]
    rw [h', intCast_pow_char]
  · intro hx
    obtain ⟨c, hc⟩ := exists_intCast_eq_of_pow_char p hx
    obtain ⟨m, hm⟩ := b.exists_two_mul_eq_sum_pairing_isPos β
    obtain ⟨n, h0, hp, hn⟩ :=
      exists_pos_le_dvd_sub (Fact.out : p.Prime).pos (c + (P.coroot' β μ + m))
    refine ⟨n, h0, hp, m, hm, ?_⟩
    change π (P.cartanElement k β) + ((P.coroot' β μ + m : ℤ) : F) = n
    rw [← hc, ← Int.cast_add, CharP.intCast_eq_intCast F p, Int.modEq_iff_dvd]
    exact (dvd_sub_comm).1 hn

/-- Case 2 on the hypotheses of the source (`ζ ^ (2 d_β)` a primitive `p`-th root of unity in
`F`, a reduced root pairing): a weight has a residue at the root `β` exactly when
`π(K_β) ^ (2 p) = 1`, that is when `β` is in `R_π`. -/
theorem exists_isResidue_quantum_iff [P.IsReduced] (p : ℕ) [NeZero p] (ζ : kˣ) {d : ι → ℕ}
    (hd : IsLeast P.symmetrizers d)
    (π : AddMonoidAlgebra k (P.rootSpan ℤ) →ₐ[k] F) (μ : M) (β : ι)
    (hζ : IsPrimitiveRoot (algebraMap k F ζ ^ (2 * d β)) p) :
    (∃ n, b.IsResidue p (.inr (ζ, π)) μ β n) ↔ π (P.torusElement k β) ^ (2 * p) = 1 := by
  have h0 : algebraMap k F ζ ^ (2 * d β) ≠ 0 := hζ.ne_zero (NeZero.ne p)
  simp only [isResidue_quantum_iff b hd]
  constructor
  · rintro ⟨n, -, -, m, -, h⟩
    rw [zpow_two_mul_mul, zpow_two_mul_mul, ← eq_div_iff (zpow_ne_zero _ h0), ← zpow_sub₀ h0] at h
    rw [pow_mul, h, ← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, hζ.pow_eq_one, one_zpow]
  · intro hx
    rw [pow_mul] at hx
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hx
    obtain ⟨m, hm⟩ := b.exists_two_mul_eq_sum_pairing_isPos β
    obtain ⟨n, hn0, hp, hn⟩ := exists_pos_le_dvd_sub (NeZero.pos p) (i + (P.coroot' β μ + m))
    refine ⟨n, hn0, hp, m, hm, ?_⟩
    rw [zpow_two_mul_mul, zpow_two_mul_mul, ← hi, ← zpow_natCast, ← zpow_add₀ h0]
    exact zpow_eq_of_dvd_sub hζ hn

/-- On the hypotheses of the source the definition gives its notion back in Case 1: at a root
`β` of `R_π` exactly one integer is the residue `n_β(μ)`. -/
theorem existsUnique_isResidue_modular [P.IsReduced] (p : ℕ) [Fact p.Prime] [CharP F p]
    (π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F) (μ : M) (β : ι)
    (hβ : π (P.cartanElement k β) ^ p = π (P.cartanElement k β)) :
    ∃! n, b.IsResidue p (.inl π) μ β n := by
  obtain ⟨n, hn⟩ := (exists_isResidue_modular_iff b p π μ β).2 hβ
  exact ⟨n, hn, fun n' hn' => isResidue_modular_unique b hn' hn⟩

/-- On the hypotheses of the source the definition gives its notion back in Case 2: at a root
`β` of `R_π` exactly one integer is the residue `n_β(μ)`. -/
theorem existsUnique_isResidue_quantum [P.IsReduced] (p : ℕ) [NeZero p] (ζ : kˣ) {d : ι → ℕ}
    (hd : IsLeast P.symmetrizers d)
    (π : AddMonoidAlgebra k (P.rootSpan ℤ) →ₐ[k] F) (μ : M) (β : ι)
    (hζ : IsPrimitiveRoot (algebraMap k F ζ ^ (2 * d β)) p)
    (hβ : π (P.torusElement k β) ^ (2 * p) = 1) :
    ∃! n, b.IsResidue p (.inr (ζ, π)) μ β n := by
  obtain ⟨n, hn⟩ := (exists_isResidue_quantum_iff b p ζ hd π μ β hζ).2 hβ
  exact ⟨n, hn, fun n' hn' => isResidue_quantum_unique b hd hζ hn' hn⟩

/-! ### The link with `singularRoots`, `singularRootsQuantum` and `singularResidue` -/

/-- The additive map `y ↦ π(1 ⊗ y)` on coweights given by a structural homomorphism of
Case 1. -/
noncomputable def coweightHom (π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F) : N →+ F :=
  (π.toLinearMap.comp (SymmetricAlgebra.ι k (k ⊗[ℤ] N))).toAddMonoidHom.comp
    (TensorProduct.mk ℤ k N 1).toAddMonoidHom

omit [Fintype ι] in
/-- `coweightHom π` sends `β^∨` to `π(H_β)`. -/
lemma coweightHom_coroot (π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F) (β : ι) :
    coweightHom π (P.coroot β) = π (P.cartanElement k β) := rfl

/-- Case 1 on the hypotheses of the source: the roots at which a weight has a residue are the
`π`-singular roots `P.singularRoots p`. -/
theorem exists_isResidue_modular_iff_mem_singularRoots [P.IsReduced] (p : ℕ) [Fact p.Prime]
    [CharP F p] (π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F) (μ : M) (β : ι) :
    (∃ n, b.IsResidue p (.inl π) μ β n) ↔ β ∈ P.singularRoots p (coweightHom π) := by
  rw [exists_isResidue_modular_iff, singularRoots, Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not,
    sub_eq_zero, coweightHom_coroot]

/-- Case 2 on the hypotheses of the source: the roots at which a weight has a residue are the
`π`-singular roots `P.singularRootsQuantum p`. -/
theorem exists_isResidue_quantum_iff_mem_singularRootsQuantum [P.IsReduced] (p : ℕ) [NeZero p]
    (ζ : kˣ) {d : ι → ℕ} (hd : IsLeast P.symmetrizers d)
    (π : AddMonoidAlgebra k (P.rootSpan ℤ) →ₐ[k] F) (μ : M) (β : ι)
    (hζ : IsPrimitiveRoot (algebraMap k F ζ ^ (2 * d β)) p) :
    (∃ n, b.IsResidue p (.inr (ζ, π)) μ β n) ↔
      β ∈ P.singularRootsQuantum p ((AddMonoidAlgebra.lift k F (P.rootSpan ℤ)).symm π) := by
  rw [exists_isResidue_quantum_iff b p ζ hd π μ β hζ, singularRootsQuantum, Set.mem_ofPred_eq,
    isUnit_iff_ne_zero, not_not, sub_eq_zero]
  rfl

/-! ### Translation by `p` and reflection -/

/-- Over a field of characteristic `p` the residue in Case 1 depends on the weight only modulo
`p`. -/
theorem isResidue_modular_add_nsmul_iff (p : ℕ) [CharP F p]
    (π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F) (μ ν : M) (β : ι) (n : ℤ) :
    b.IsResidue p (.inl π) (μ + p • ν) β n ↔ b.IsResidue p (.inl π) μ β n := by
  have key : ∀ m : ℤ, ((P.coroot' β (μ + p • ν) + m : ℤ) : F) = ((P.coroot' β μ + m : ℤ) : F) :=
    fun m => by
      rw [map_add, map_nsmul, CharP.intCast_eq_intCast F p, Int.modEq_iff_dvd]
      exact ⟨-P.coroot' β ν, by rw [nsmul_eq_mul]; ring⟩
  constructor <;> rintro ⟨h0, hp, m, hm, h⟩ <;> refine ⟨h0, hp, m, hm, ?_⟩
  · exact (key m) ▸ h
  · exact (key m).symm ▸ h

/-- When `ζ ^ (2 d_β p) = 1` in `F` the residue in Case 2 depends on the weight only modulo
`p`. -/
theorem isResidue_quantum_add_nsmul_iff (p : ℕ) (ζ : kˣ) {d : ι → ℕ}
    (hd : IsLeast P.symmetrizers d)
    (π : AddMonoidAlgebra k (P.rootSpan ℤ) →ₐ[k] F) (μ ν : M) (β : ι) (n : ℤ)
    (hζ : algebraMap k F ζ ^ (2 * d β * p) = 1) :
    b.IsResidue p (.inr (ζ, π)) (μ + p • ν) β n ↔ b.IsResidue p (.inr (ζ, π)) μ β n := by
  rw [isResidue_quantum_iff b hd, isResidue_quantum_iff b hd]
  have key : ∀ m : ℤ, algebraMap k F ζ ^ (2 * (d β : ℤ) * (P.coroot' β (μ + p • ν) + m)) =
      algebraMap k F ζ ^ (2 * (d β : ℤ) * (P.coroot' β μ + m)) := fun m => by
    have h0 : algebraMap k F ζ ≠ 0 := (ζ.isUnit.map (algebraMap k F)).ne_zero
    have e : 2 * (d β : ℤ) * (P.coroot' β (μ + p • ν) + m) =
        2 * (d β : ℤ) * (P.coroot' β μ + m) + ((2 * d β * p : ℕ) : ℤ) * P.coroot' β ν := by
      rw [map_add, map_nsmul, nsmul_eq_mul]; push_cast; ring
    rw [e, zpow_add₀ h0, zpow_mul _ ((2 * d β * p : ℕ) : ℤ), zpow_natCast, hζ, one_zpow, mul_one]
  constructor <;> rintro ⟨h0, hp, m, hm, h⟩ <;> refine ⟨h0, hp, m, hm, ?_⟩
  · rwa [key m] at h
  · rwa [key m]

/-- Over a field of characteristic `p`, in Case 1: if `n < p` is the residue of `μ` at `β`, then
`p - n` is the residue of `μ - n β` at `β`. -/
theorem isResidue_modular_sub_zsmul_root {p : ℕ} [CharP F p]
    {π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F} {μ : M} {β : ι} {n : ℤ}
    (h : b.IsResidue p (.inl π) μ β n) (hn : n < p) :
    b.IsResidue p (.inl π) (μ - n • P.root β) β (p - n) := by
  obtain ⟨h0, hp, m, hm, h⟩ := h
  refine ⟨by omega, by omega, m, hm, ?_⟩
  change π (P.cartanElement k β) + ((P.coroot' β μ + m : ℤ) : F) = n at h
  change π (P.cartanElement k β) + ((P.coroot' β (μ - n • P.root β) + m : ℤ) : F) =
    ((p - n : ℤ) : F)
  have e : P.coroot' β (μ - n • P.root β) + m = P.coroot' β μ + m - 2 * n := by
    rw [map_sub, map_zsmul, P.root_coroot'_eq_pairing, P.pairing_same, smul_eq_mul]; ring
  rw [e, Int.cast_sub, ← add_sub_assoc, h, Int.cast_sub, Int.cast_natCast, CharP.cast_eq_zero,
    Int.cast_mul, Int.cast_ofNat]
  ring

/-- Over a field of characteristic `p`, in Case 1: if `p` is the residue of `μ` at `β`, it is
also the residue of `μ - p β` at `β`. -/
theorem isResidue_modular_sub_nsmul_root {p : ℕ} [CharP F p]
    {π : SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F} {μ : M} {β : ι}
    (h : b.IsResidue p (.inl π) μ β p) :
    b.IsResidue p (.inl π) (μ - p • P.root β) β p := by
  have := (isResidue_modular_add_nsmul_iff b p π (μ - p • P.root β) (P.root β) β p).1
  rw [sub_add_cancel] at this
  exact this h

/-- When `ζ ^ (2 d_β p) = 1` in `F`, in Case 2: if `n < p` is the residue of `μ` at `β`, then
`p - n` is the residue of `μ - n β` at `β`. -/
theorem isResidue_quantum_sub_zsmul_root {p : ℕ} {ζ : kˣ} {d : ι → ℕ}
    (hd : IsLeast P.symmetrizers d)
    {π : AddMonoidAlgebra k (P.rootSpan ℤ) →ₐ[k] F} {μ : M} {β : ι} {n : ℤ}
    (hζ : algebraMap k F ζ ^ (2 * d β * p) = 1)
    (h : b.IsResidue p (.inr (ζ, π)) μ β n) (hn : n < p) :
    b.IsResidue p (.inr (ζ, π)) (μ - n • P.root β) β (p - n) := by
  obtain ⟨h0, hp, m, hm, h⟩ := (isResidue_quantum_iff b hd p ζ π μ β n).1 h
  refine (isResidue_quantum_iff b hd p ζ π _ β _).2 ⟨by omega, by omega, m, hm, ?_⟩
  have hz : algebraMap k F ζ ≠ 0 := (ζ.isUnit.map (algebraMap k F)).ne_zero
  have e : 2 * (d β : ℤ) * (P.coroot' β (μ - n • P.root β) + m) =
      2 * (d β : ℤ) * (P.coroot' β μ + m) - 2 * (2 * (d β : ℤ) * n) := by
    rw [map_sub, map_zsmul, P.root_coroot'_eq_pairing, P.pairing_same, smul_eq_mul]; ring
  have e' : 2 * (d β : ℤ) * ((p : ℤ) - n) =
      ((2 * d β * p : ℕ) : ℤ) + (2 * (d β : ℤ) * n - 2 * (2 * (d β : ℤ) * n)) := by
    push_cast; ring
  rw [e, zpow_sub₀ hz, ← mul_div_assoc, h, ← zpow_sub₀ hz, e', zpow_add₀ hz, zpow_natCast, hζ,
    one_mul]

end General

section SlTwo

open RootDatumSl2

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- `5` is prime. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The root datum of `SL₂` is reduced. -/
instance sl2_isReduced : sl2.IsReduced :=
  ⟨fun u v _ => by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp [sl2]⟩

/-! ### `SL₂`: the elements `H_α` and `K_α` -/

variable {F} in
/-- For `SL₂` the symmetric algebra of `k ⊗ ℤ` is the polynomial ring in `H = H_α`: the
homomorphism to `F` with `H ↦ a` sends `H_{±α}` to `±a`. -/
theorem cartanHom_cartanElement (a : F) (u : ℤˣ) :
    cartanHom k a (sl2.cartanElement k u) = (u : ℤ) * a :=
  cartanHom_ι_coroot k a u

variable {F} in
/-- For `SL₂` the root lattice is `2ℤ ⊆ ℤ`: the homomorphism to `F` with `K_x ↦ a ^ x` sends
`K_{±α}` to `a ^ (±2)`. -/
theorem torusHom_torusElement (a : Fˣ) (u : ℤˣ) :
    torusHom k a (sl2.torusElement k u) = (a : F) ^ (2 * (u : ℤ)) :=
  torusHom_single_root k a u

/-! ### `SL₂`, Case 1 in characteristic `5` -/

/-- The equation of Case 1 for `SL₂` in characteristic `5`, with `π(H_α) = c`, is a
congruence modulo `5`. -/
lemma sl2_modular_eq_iff [CharP F 5] (c μ m n : ℤ) (u : ℤˣ) :
    cartanHom k (c : F) (sl2.cartanElement k u) + ((sl2.coroot' u μ + m : ℤ) : F) = (n : F) ↔
      (5 : ℤ) ∣ u * c + μ * u + m - n := by
  rw [cartanHom_cartanElement, sl2_coroot', ← Int.cast_mul, ← Int.cast_add,
    CharP.intCast_eq_intCast F 5, Int.modEq_iff_dvd, ← dvd_sub_comm]
  exact iff_of_eq (by push_cast; ring_nf)

/-- `SL₂` in characteristic `5` with `π(H_α) = c` an integer: the residue of `μ` at `±α` is the
integer of `(0, 5]` congruent to `±(c + μ + 1)` modulo `5`. -/
theorem sl2_isResidue_modular_iff [CharP F 5] (c μ : ℤ) (u : ℤˣ) (n : ℤ) :
    sl2Base.IsResidue 5 (.inl (cartanHom k (c : F))) μ u n ↔
      0 < n ∧ n ≤ 5 ∧ (5 : ℤ) ∣ u * (c + μ + 1) - n := by
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sl2Base_sum_pairing_isPos] at hm
    obtain rfl : m = u := by omega
    refine ⟨h0, by exact_mod_cast hp, ?_⟩
    have := (sl2_modular_eq_iff k F c μ u n u).1 h
    rwa [show (u : ℤ) * (c + μ + 1) - n = u * c + μ * u + u - n by ring]
  · rintro ⟨h0, hp, h⟩
    refine ⟨h0, by exact_mod_cast hp, u, by rw [sl2Base_sum_pairing_isPos], ?_⟩
    refine (sl2_modular_eq_iff k F c μ u n u).2 ?_
    rwa [show (u : ℤ) * c + μ * u + u - n = u * (c + μ + 1) - n by ring]

/-- `SL₂` in characteristic `5`, `π(H_α) = 0`: `n_α(0) = 1`. -/
theorem sl2_isResidue_modular_zero_iff [CharP F 5] (n : ℤ) :
    sl2Base.IsResidue 5 (.inl (cartanHom k (0 : F))) 0 1 n ↔ n = 1 := by
  have key := fun m n : ℤ => sl2_modular_eq_iff k F 0 0 m n 1
  simp only [Int.cast_zero] at key
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sl2Base_sum_pairing_isPos] at hm
    have h' := (key m n).1 h
    norm_num at hm hp h'
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 1, by rw [sl2Base_sum_pairing_isPos]; norm_num,
      (key 1 1).2 (by norm_num)⟩

/-- `SL₂` in characteristic `5`, `π(H_α) = 0`: `n_α(-1) = 5`, the upper end of the range, and
not `0`. -/
theorem sl2_isResidue_modular_neg_one_iff [CharP F 5] (n : ℤ) :
    sl2Base.IsResidue 5 (.inl (cartanHom k (0 : F))) (-1) 1 n ↔ n = 5 := by
  have key := fun m n : ℤ => sl2_modular_eq_iff k F 0 (-1) m n 1
  simp only [Int.cast_zero] at key
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sl2Base_sum_pairing_isPos] at hm
    have h' := (key m n).1 h
    norm_num at hm hp h'
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 1, by rw [sl2Base_sum_pairing_isPos]; norm_num,
      (key 1 5).2 (by norm_num)⟩

/-- `SL₂` in characteristic `5`, `π(H_α) = 0`: `n_α(3) = 4`. -/
theorem sl2_isResidue_modular_three_iff [CharP F 5] (n : ℤ) :
    sl2Base.IsResidue 5 (.inl (cartanHom k (0 : F))) 3 1 n ↔ n = 4 := by
  have key := fun m n : ℤ => sl2_modular_eq_iff k F 0 3 m n 1
  simp only [Int.cast_zero] at key
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sl2Base_sum_pairing_isPos] at hm
    have h' := (key m n).1 h
    norm_num at hm hp h'
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 1, by rw [sl2Base_sum_pairing_isPos]; norm_num,
      (key 1 4).2 (by norm_num)⟩

/-- `SL₂` in characteristic `5`, `π(H_α) = 2`: `n_α(0) = 3`. -/
theorem sl2_isResidue_modular_two_iff [CharP F 5] (n : ℤ) :
    sl2Base.IsResidue 5 (.inl (cartanHom k (2 : F))) 0 1 n ↔ n = 3 := by
  have key := fun m n : ℤ => sl2_modular_eq_iff k F 2 0 m n 1
  simp only [Int.cast_ofNat] at key
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sl2Base_sum_pairing_isPos] at hm
    have h' := (key m n).1 h
    norm_num at hm hp h'
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 1, by rw [sl2Base_sum_pairing_isPos]; norm_num,
      (key 1 3).2 (by norm_num)⟩

/-- `SL₂` in characteristic `5`, `π(H_α) = 0`, at the negative root: `n_{-α}(0) = 4`. -/
theorem sl2_isResidue_modular_neg_root_iff [CharP F 5] (n : ℤ) :
    sl2Base.IsResidue 5 (.inl (cartanHom k (0 : F))) 0 (-1) n ↔ n = 4 := by
  have key := fun m n : ℤ => sl2_modular_eq_iff k F 0 0 m n (-1)
  simp only [Int.cast_zero] at key
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sl2Base_sum_pairing_isPos] at hm
    have h' := (key m n).1 h
    norm_num at hm hp h'
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, -1, by rw [sl2Base_sum_pairing_isPos]; norm_num,
      (key (-1) 4).2 (by norm_num)⟩

/-- An example of the source's kind in Case 1: `k = F` an algebraic closure of `𝔽₅`, the root
datum of `SL₂`, `π(H_α) = 2`; then `n_α(0) = 3`. -/
theorem sl2_isResidue_modular_algebraicClosure :
    sl2Base.IsResidue 5 (.inl (cartanHom (AlgebraicClosure (ZMod 5))
      (2 : AlgebraicClosure (ZMod 5)))) 0 1 3 :=
  (sl2_isResidue_modular_two_iff _ _ 3).2 rfl

/-- `X ^ 5 ≠ X` in `𝔽₅(X)`. -/
lemma ratFunc_X_pow_ne : (RatFunc.X : RatFunc (ZMod 5)) ^ 5 ≠ RatFunc.X := by
  rw [ne_eq, ← sub_eq_zero, ← RatFunc.algebraMap_X, ← map_pow, ← map_sub,
    map_eq_zero_iff _ (RatFunc.algebraMap_injective (K := ZMod 5))]
  exact FiniteField.X_pow_card_sub_X_ne_zero (ZMod 5) (by norm_num)

/-- Non-example in Case 1: over `F = 𝔽₅(X)` with `π(H_α) = X`, which is not in the prime field,
the root `α` is not in `R_π` and no weight has a residue at `α`. -/
theorem sl2_not_isResidue_modular_ratFunc (μ n : ℤ) :
    ¬sl2Base.IsResidue 5
      (.inl (cartanHom (ZMod 5) (RatFunc.X : RatFunc (ZMod 5)))) μ 1 n := by
  intro h
  have h' := (exists_isResidue_modular_iff sl2Base 5 _ μ 1).1 ⟨n, h⟩
  rw [cartanHom_cartanElement, Units.val_one, Int.cast_one, one_mul] at h'
  exact ratFunc_X_pow_ne h'

/-! ### `SL₂`, Case 2 at a fifth root of unity -/

variable {k F} in
/-- The equation of Case 2 for `SL₂` at a primitive fifth root of unity `ζ`, with
`π(K_x) = ζ ^ (j x)`, is a congruence modulo `5`. -/
lemma sl2_quantum_eq_iff {ζ : kˣ} (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5) (j : ℤ) (d : ℕ)
    (μ m n : ℤ) (u : ℤˣ) :
    torusHom k (Units.map (algebraMap k F : k →* F) ζ ^ j) (sl2.torusElement k u) ^ 2 *
        algebraMap k F ζ ^ (2 * (d : ℤ) * (sl2.coroot' u μ + m)) =
      algebraMap k F ζ ^ (2 * (d : ℤ) * n) ↔
      (5 : ℤ) ∣ 4 * j * u + 2 * d * (μ * u + m) - 2 * d * n := by
  have h0 : algebraMap k F ζ ≠ 0 := hζ.ne_zero (by norm_num)
  rw [torusHom_torusElement, sl2_coroot', Units.val_zpow_eq_zpow_val, Units.coe_map,
    MonoidHom.coe_coe, ← zpow_mul, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ h0]
  constructor
  · intro h
    have := dvd_sub_of_zpow_eq hζ h
    rwa [show j * (2 * (u : ℤ)) * ((2 : ℕ) : ℤ) + 2 * (d : ℤ) * (μ * u + m) - 2 * d * n =
      4 * j * u + 2 * d * (μ * u + m) - 2 * d * n by push_cast; ring] at this
  · intro h
    refine zpow_eq_of_dvd_sub hζ ?_
    rwa [show j * (2 * (u : ℤ)) * ((2 : ℕ) : ℤ) + 2 * (d : ℤ) * (μ * u + m) - 2 * d * n =
      4 * j * u + 2 * d * (μ * u + m) - 2 * d * n by push_cast; ring]

variable {k F} in
/-- `SL₂` at a primitive fifth root of unity `ζ`, `d_α = 1`, `π(K_α) = 1`: `n_α(0) = 1`. -/
theorem sl2_isResidue_quantum_one_iff {ζ : kˣ} (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5)
    (n : ℤ) :
    sl2Base.IsResidue 5 (.inr (ζ, torusHom k (1 : Fˣ))) 0 1 n ↔ n = 1 := by
  have key := fun m n : ℤ => sl2_quantum_eq_iff hζ 0 1 0 m n 1
  simp only [zpow_zero] at key
  rw [isResidue_quantum_iff sl2Base sl2_isLeast_symmetrizers]
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sl2Base_sum_pairing_isPos] at hm
    have h' := (key m n).1 h
    norm_num at hm hp h'
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 1, by rw [sl2Base_sum_pairing_isPos]; norm_num,
      (key 1 1).2 (by norm_num)⟩

variable {k F} in
/-- `SL₂` at a primitive fifth root of unity `ζ`, `d_α = 1`, `π(K_α) = 1`: `n_α(-1) = 5`, the
upper end of the range, and not `0`. -/
theorem sl2_isResidue_quantum_one_neg_one_iff {ζ : kˣ}
    (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5) (n : ℤ) :
    sl2Base.IsResidue 5 (.inr (ζ, torusHom k (1 : Fˣ))) (-1) 1 n ↔ n = 5 := by
  have key := fun m n : ℤ => sl2_quantum_eq_iff hζ 0 1 (-1) m n 1
  simp only [zpow_zero] at key
  rw [isResidue_quantum_iff sl2Base sl2_isLeast_symmetrizers]
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sl2Base_sum_pairing_isPos] at hm
    have h' := (key m n).1 h
    norm_num at hm hp h'
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 1, by rw [sl2Base_sum_pairing_isPos]; norm_num,
      (key 1 5).2 (by norm_num)⟩

variable {k F} in
/-- `SL₂` at a primitive fifth root of unity `ζ`, `d_α = 1`, `π(K_α) = ζ²`: `n_α(0) = 3`. -/
theorem sl2_isResidue_quantum_zeta_iff {ζ : kˣ} (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5)
    (n : ℤ) :
    sl2Base.IsResidue 5
      (.inr (ζ, torusHom k (Units.map (algebraMap k F : k →* F) ζ))) 0 1 n ↔
      n = 3 := by
  have key := fun m n : ℤ => sl2_quantum_eq_iff hζ 1 1 0 m n 1
  simp only [zpow_one] at key
  rw [isResidue_quantum_iff sl2Base sl2_isLeast_symmetrizers]
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sl2Base_sum_pairing_isPos] at hm
    have h' := (key m n).1 h
    norm_num at hm hp h'
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 1, by rw [sl2Base_sum_pairing_isPos]; norm_num,
      (key 1 3).2 (by norm_num)⟩

variable {k F} in
/-- `SL₂` at a primitive fifth root of unity `ζ`, `d_α = 1`, `π(K_α) = ζ²`, at the negative
root: `n_{-α}(0) = 2`. -/
theorem sl2_isResidue_quantum_neg_root_iff {ζ : kˣ} (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5)
    (n : ℤ) :
    sl2Base.IsResidue 5
      (.inr (ζ, torusHom k (Units.map (algebraMap k F : k →* F) ζ))) 0 (-1) n ↔
      n = 2 := by
  have key := fun m n : ℤ => sl2_quantum_eq_iff hζ 1 1 0 m n (-1)
  simp only [zpow_one] at key
  rw [isResidue_quantum_iff sl2Base sl2_isLeast_symmetrizers]
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sl2Base_sum_pairing_isPos] at hm
    have h' := (key m n).1 h
    norm_num at hm hp h'
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, -1, by rw [sl2Base_sum_pairing_isPos]; norm_num,
      (key (-1) 2).2 (by norm_num)⟩

/-- A primitive fifth root of unity of the cyclotomic field `ℚ(ζ₅)`, as a unit. -/
noncomputable def zetaFive : (CyclotomicField 5 ℚ)ˣ :=
  ((@IsCyclotomicExtension.zeta_spec 5 _ ℚ (CyclotomicField 5 ℚ) _ _ _
    (CyclotomicField.isCyclotomicExtension 5 ℚ)).isUnit (by norm_num)).unit

/-- `zetaFive` is a primitive fifth root of unity. -/
lemma zetaFive_spec :
    IsPrimitiveRoot (algebraMap (CyclotomicField 5 ℚ) (CyclotomicField 5 ℚ) zetaFive) 5 :=
  @IsCyclotomicExtension.zeta_spec 5 _ ℚ (CyclotomicField 5 ℚ) _ _ _
    (CyclotomicField.isCyclotomicExtension 5 ℚ)

/-- An example of the source's kind in Case 2: `k = F = ℚ(ζ)` for a primitive fifth root of
unity `ζ`, the root datum of `SL₂` with `d_α = 1`, `π(K_α) = ζ²`; then `n_α(0) = 3`. -/
theorem sl2_isResidue_quantum_cyclotomic :
    sl2Base.IsResidue 5 (.inr (zetaFive, torusHom (CyclotomicField 5 ℚ)
      (Units.map (algebraMap (CyclotomicField 5 ℚ) (CyclotomicField 5 ℚ) :
        CyclotomicField 5 ℚ →* CyclotomicField 5 ℚ) zetaFive))) 0 1 3 :=
  (sl2_isResidue_quantum_zeta_iff zetaFive_spec 3).2 rfl

variable {k F} in
/-- Non-example in Case 2: in characteristic zero with `π(K_α) = 4`, which is not a root of
unity, the root `α` is not in `R_π` and no weight has a residue at `α`. -/
theorem sl2_not_isResidue_quantum_four [CharZero F] {ζ : kˣ}
    (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5) (μ n : ℤ) :
    ¬sl2Base.IsResidue 5
      (.inr (ζ, torusHom k (Units.mk0 (2 : F) two_ne_zero))) μ 1 n := by
  intro h
  have h' := (exists_isResidue_quantum_iff sl2Base 5 ζ sl2_isLeast_symmetrizers _ μ 1
    (hζ.pow_of_coprime 2 (by norm_num))).1 ⟨n, h⟩
  rw [torusHom_torusElement, Units.val_mk0, Units.val_one, mul_one] at h'
  norm_num at h'

end SlTwo

section SpFour

open RootDatumSp4

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-! ### `Sp₄`: a root datum with two root lengths

The positive roots of `sp4` are `2e₁`, `2e₂`, `e₁ + e₂`, `e₁ - e₂` with coroots `e₁`, `e₂`,
`e₁ + e₂`, `e₁ - e₂`, and `ρ = (2, 1)`; so `⟨ρ, β^∨⟩` is `2` at the long root `β = 2e₁` (index
`0`) and `3` at the short root `β = e₁ + e₂` (index `2`), neither of them simple. The structural
homomorphism of Case 1 is the one that vanishes on `𝔥`. -/

/-- The equation of Case 1 for `Sp₄` in characteristic `5`, with `π` zero on `𝔥`, is a
congruence modulo `5`. -/
lemma sp4_modular_eq_iff [CharP F 5] (μ : ℤ × ℤ) (m n : ℤ) (β : Fin 8) :
    SymmetricAlgebra.lift (0 : k ⊗[ℤ] (ℤ × ℤ) →ₗ[k] F) (sp4.cartanElement k β) +
        ((sp4.coroot' β μ + m : ℤ) : F) = (n : F) ↔
      (5 : ℤ) ∣ dot μ (sp4Coroot β) + m - n := by
  rw [cartanElement, SymmetricAlgebra.lift_ι_apply, LinearMap.zero_apply, zero_add, sp4_coroot',
    CharP.intCast_eq_intCast F 5, Int.modEq_iff_dvd, ← dvd_sub_comm, Nat.cast_ofNat]

/-- `Sp₄` in characteristic `5`, `π` zero on `𝔥`, at the long root `β = 2e₁`, where
`⟨ρ, β^∨⟩ = 2`: `n_β(0) = 2`. -/
theorem sp4_isResidue_modular_long_iff [CharP F 5] (n : ℤ) :
    sp4Base.IsResidue 5 (.inl (SymmetricAlgebra.lift (0 : k ⊗[ℤ] (ℤ × ℤ) →ₗ[k] F)))
      0 0 n ↔ n = 2 := by
  have e : dot (4, 2) (sp4Coroot 0) = 4 := by decide
  have e' : dot 0 (sp4Coroot 0) = 0 := by decide
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sp4Base_sum_pairing_isPos, e] at hm
    have h' := (sp4_modular_eq_iff k F 0 m n 0).1 h
    rw [e'] at h'
    norm_num at hp
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 2, by rw [sp4Base_sum_pairing_isPos, e]; norm_num,
      (sp4_modular_eq_iff k F 0 2 2 0).2 (by rw [e']; norm_num)⟩

/-- `Sp₄` in characteristic `5`, `π` zero on `𝔥`, at the short root `β = e₁ + e₂`, where
`⟨ρ, β^∨⟩ = 3`: `n_β(0) = 3` and `n_β((1, 1)) = 5`. -/
theorem sp4_isResidue_modular_short_iff [CharP F 5] (n : ℤ) :
    (sp4Base.IsResidue 5 (.inl (SymmetricAlgebra.lift (0 : k ⊗[ℤ] (ℤ × ℤ) →ₗ[k] F)))
      0 2 n ↔ n = 3) ∧
    (sp4Base.IsResidue 5 (.inl (SymmetricAlgebra.lift (0 : k ⊗[ℤ] (ℤ × ℤ) →ₗ[k] F)))
      (1, 1) 2 n ↔ n = 5) := by
  have e : dot (4, 2) (sp4Coroot 2) = 6 := by decide
  have e' : dot 0 (sp4Coroot 2) = 0 := by decide
  have e'' : dot (1, 1) (sp4Coroot 2) = 2 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sp4Base_sum_pairing_isPos, e] at hm
    have h' := (sp4_modular_eq_iff k F 0 m n 2).1 h
    rw [e'] at h'
    norm_num at hp
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 3, by rw [sp4Base_sum_pairing_isPos, e]; norm_num,
      (sp4_modular_eq_iff k F 0 3 3 2).2 (by rw [e']; norm_num)⟩
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sp4Base_sum_pairing_isPos, e] at hm
    have h' := (sp4_modular_eq_iff k F (1, 1) m n 2).1 h
    rw [e''] at h'
    norm_num at hp
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 3, by rw [sp4Base_sum_pairing_isPos, e]; norm_num,
      (sp4_modular_eq_iff k F (1, 1) 3 5 2).2 (by rw [e'']; norm_num)⟩

/-! ### `Sp₄`, Case 2: the integers `d_β` are `2` at the long roots and `1` at the short ones

The least symmetrising family of `sp4` is `sp4D`, with `d_β = 2` at the long roots `±2eᵢ` and
`d_β = 1` at the short roots `±e₁ ± e₂`. -/

variable {k F} in
/-- The equation of Case 2 for `Sp₄` at a primitive fifth root of unity, with
`π(K_x) = 1` for all `x`, is a congruence modulo `5`. -/
lemma sp4_quantum_eq_iff {ζ : kˣ} (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5) (μ : ℤ × ℤ)
    (m n : ℤ) (β : Fin 8) :
    AddMonoidAlgebra.lift k F (sp4.rootSpan ℤ) 1 (sp4.torusElement k β) ^ 2 *
        algebraMap k F ζ ^ (2 * (sp4D β : ℤ) * (sp4.coroot' β μ + m)) =
      algebraMap k F ζ ^ (2 * (sp4D β : ℤ) * n) ↔
      (5 : ℤ) ∣ 2 * sp4D β * (dot μ (sp4Coroot β) + m - n) := by
  rw [torusElement, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.one_apply, one_pow, one_mul,
    sp4_coroot']
  constructor
  · intro h
    have := dvd_sub_of_zpow_eq hζ h
    rwa [← mul_sub] at this
  · intro h
    refine zpow_eq_of_dvd_sub hζ ?_
    rwa [← mul_sub]

variable {k F} in
/-- `Sp₄` at a primitive fifth root of unity, `π(K_x) = 1` for all `x`, at the long root
`β = 2e₁`, where `d_β = 2` and `⟨ρ, β^∨⟩ = 2`: `n_β(0) = 2`. -/
theorem sp4_isResidue_quantum_long_iff {ζ : kˣ} (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5)
    (n : ℤ) :
    sp4Base.IsResidue 5 (.inr (ζ, AddMonoidAlgebra.lift k F (sp4.rootSpan ℤ) 1))
      0 0 n ↔ n = 2 := by
  have e : dot (4, 2) (sp4Coroot 0) = 4 := by decide
  have e' : dot 0 (sp4Coroot 0) = 0 := by decide
  have ed : ((sp4D 0 : ℕ) : ℤ) = 2 := by decide
  rw [isResidue_quantum_iff sp4Base sp4_isLeast_symmetrizers]
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sp4Base_sum_pairing_isPos, e] at hm
    have h' := (sp4_quantum_eq_iff hζ 0 m n 0).1 h
    rw [e', ed] at h'
    norm_num at hp
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 2, by rw [sp4Base_sum_pairing_isPos, e]; norm_num,
      (sp4_quantum_eq_iff hζ 0 2 2 0).2 (by rw [e', ed]; norm_num)⟩

variable {k F} in
/-- The equation of Case 2 for `Sp₄` at a primitive fifth root of unity `ζ`, with
`π(K_x) = ζ ^ x₁` for `x = (x₁, x₂)`, is a congruence modulo `5`. -/
lemma sp4_quantum_zeta_eq_iff {ζ : kˣ} (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5) (μ : ℤ × ℤ)
    (m n : ℤ) (β : Fin 8) :
    RootDatumSp4.torusHom k (Units.map (algebraMap k F : k →* F) ζ) (sp4.torusElement k β) ^ 2 *
        algebraMap k F ζ ^ (2 * (sp4D β : ℤ) * (sp4.coroot' β μ + m)) =
      algebraMap k F ζ ^ (2 * (sp4D β : ℤ) * n) ↔
      (5 : ℤ) ∣ 2 * (sp4Root β).1 + 2 * sp4D β * (dot μ (sp4Coroot β) + m) - 2 * sp4D β * n := by
  have h0 : algebraMap k F ζ ≠ 0 := hζ.ne_zero (by norm_num)
  rw [torusElement, RootDatumSp4.torusHom_single_root, sp4_coroot', Units.coe_map,
    MonoidHom.coe_coe, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ h0]
  constructor
  · intro h
    have := dvd_sub_of_zpow_eq hζ h
    rwa [show (sp4Root β).1 * ((2 : ℕ) : ℤ) + 2 * (sp4D β : ℤ) * (dot μ (sp4Coroot β) + m) -
      2 * sp4D β * n = 2 * (sp4Root β).1 + 2 * sp4D β * (dot μ (sp4Coroot β) + m) -
        2 * sp4D β * n by push_cast; ring] at this
  · intro h
    refine zpow_eq_of_dvd_sub hζ ?_
    rwa [show (sp4Root β).1 * ((2 : ℕ) : ℤ) + 2 * (sp4D β : ℤ) * (dot μ (sp4Coroot β) + m) -
      2 * sp4D β * n = 2 * (sp4Root β).1 + 2 * sp4D β * (dot μ (sp4Coroot β) + m) -
        2 * sp4D β * n by push_cast; ring]

variable {k F} in
/-- The integer `d_β` matters. `Sp₄` at a primitive fifth root of unity `ζ`, `π(K_x) = ζ ^ x₁`, at
the long root `β = 2e₁`, where `d_β = 2`, `⟨ρ, β^∨⟩ = 2` and `π(K_β) = ζ²`: `n_β(0) = 3`, the
solution of `4 + 8 ≡ 4 n` modulo `5` (with `d_β = 1` it would be `4`). -/
theorem sp4_isResidue_quantum_long_zeta_iff {ζ : kˣ} (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5)
    (n : ℤ) :
    sp4Base.IsResidue 5
      (.inr (ζ, RootDatumSp4.torusHom k (Units.map (algebraMap k F : k →* F) ζ))) 0 0 n ↔
      n = 3 := by
  have e : dot (4, 2) (sp4Coroot 0) = 4 := by decide
  have e' : dot 0 (sp4Coroot 0) = 0 := by decide
  have ed : ((sp4D 0 : ℕ) : ℤ) = 2 := by decide
  have er : (sp4Root 0).1 = 2 := by decide
  rw [isResidue_quantum_iff sp4Base sp4_isLeast_symmetrizers]
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sp4Base_sum_pairing_isPos, e] at hm
    have h' := (sp4_quantum_zeta_eq_iff hζ 0 m n 0).1 h
    rw [e', ed, er] at h'
    norm_num at hp
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 2, by rw [sp4Base_sum_pairing_isPos, e]; norm_num,
      (sp4_quantum_zeta_eq_iff hζ 0 2 3 0).2 (by rw [e', ed, er]; norm_num)⟩

variable {k F} in
/-- `Sp₄` at a primitive fifth root of unity `ζ`, `π(K_x) = ζ ^ x₁`, at the short root
`β = e₁ + e₂`, where `d_β = 1`, `⟨ρ, β^∨⟩ = 3` and `π(K_β) = ζ`: `n_β(0) = 4`, the solution of
`2 + 6 ≡ 2 n` modulo `5` (with `d_β = 2` it would be `1`). -/
theorem sp4_isResidue_quantum_short_zeta_iff {ζ : kˣ} (hζ : IsPrimitiveRoot (algebraMap k F ζ) 5)
    (n : ℤ) :
    sp4Base.IsResidue 5
      (.inr (ζ, RootDatumSp4.torusHom k (Units.map (algebraMap k F : k →* F) ζ))) 0 2 n ↔
      n = 4 := by
  have e : dot (4, 2) (sp4Coroot 2) = 6 := by decide
  have e' : dot 0 (sp4Coroot 2) = 0 := by decide
  have ed : ((sp4D 2 : ℕ) : ℤ) = 1 := by decide
  have er : (sp4Root 2).1 = 1 := by decide
  rw [isResidue_quantum_iff sp4Base sp4_isLeast_symmetrizers]
  constructor
  · rintro ⟨h0, hp, m, hm, h⟩
    rw [sp4Base_sum_pairing_isPos, e] at hm
    have h' := (sp4_quantum_zeta_eq_iff hζ 0 m n 2).1 h
    rw [e', ed, er] at h'
    norm_num at hp
    omega
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 3, by rw [sp4Base_sum_pairing_isPos, e]; norm_num,
      (sp4_quantum_zeta_eq_iff hζ 0 3 4 2).2 (by rw [e', ed, er]; norm_num)⟩

end SpFour

end ResidueSanity
