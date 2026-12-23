import Canon.RepresentationTheory.Lie.ParabolicWeights
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The integral root system `Σ_λ = {α ∈ Σ | α̌(λ) ∈ ℤ}` of `λ ∈ h*`, as a set of root indices.
It is all of `Σ` for `λ = 0` and for `λ` in the root lattice of a crystallographic pairing.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-integral-root-system. -/
def integralRoots (l : M) : Set ι :=
  {i | ∃ n : ℤ, P.toLinearMap l (P.coroot i) = n}

/-- The integral Weyl group `W_λ = {w ∈ W | wλ − λ ∈ Q(Σ)}` of `λ ∈ h*`, with `Q(Σ)` the root
lattice `P.rootSpan ℤ` (the `ℤ`-span of the roots), as a subgroup of the Weyl group `P.weylGroup`.
It is a subgroup because every automorphism of `P` permutes the roots, so preserves `Q(Σ)`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-integral-weyl-group. -/
def integralWeylGroup (l : M) : Subgroup P.weylGroup :=
  have key (g : P.Aut) {x : M} (hx : x ∈ P.rootSpan ℤ) : g • x ∈ P.rootSpan ℤ := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [← Equiv.root_indexEquiv_eq_smul]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => rw [smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | smul n y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ n hy
  { carrier := {w | (w : P.Aut) • l - l ∈ P.rootSpan ℤ}
    one_mem' := by
      simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, one_smul, sub_self, zero_mem]
    mul_mem' := fun {v w} hv hw => by
      have h : ((v * w : P.weylGroup) : P.Aut) • l - l =
          (v : P.Aut) • ((w : P.Aut) • l - l) + ((v : P.Aut) • l - l) := by
        rw [Subgroup.coe_mul, mul_smul, smul_sub]; abel
      simp only [Set.mem_ofPred_eq, h]
      exact add_mem (key _ hw) hv
    inv_mem' := fun {w} hw => by
      have h : ((w⁻¹ : P.weylGroup) : P.Aut) • l - l =
          -((w : P.Aut)⁻¹ • ((w : P.Aut) • l - l)) := by
        rw [Subgroup.coe_inv, smul_sub, inv_smul_smul, neg_sub]
      simp only [Set.mem_ofPred_eq, h]
      exact neg_mem (key _ hw) }

/-- A weight `λ ∈ h*` (over `ℂ`) is strongly antidominant for the positive system of the base `b`
if `Re α̌(λ) ≤ 0` for every positive root `α ∈ Σ⁺`. With no roots every weight is.
See more: milicic-localization-book, §9, unnumbered (p. 82, prose, before Lemma 9.9).
Catalogue: rt-def-strongly-antidominant-weight. -/
def Base.IsStronglyAntidominant {M' N' : Type*} [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N']
    [Module ℂ N'] {Q : RootPairing ι ℂ M' N'} (b : Q.Base) (l : M') : Prop :=
  ∀ i, b.IsPos i → (Q.toLinearMap l (Q.coroot i)).re ≤ 0

/-- The relation `λ ≼ μ` on `h*` (over `ℂ`): `μ − λ = Σ_{α ∈ Π} c_α α` with `Re c_α ≥ 0` for the
simple roots `Π` of the base `b`. The source calls it an ordering; it is reflexive and
transitive but not antisymmetric (`λ ≼ λ + iα ≼ λ`), so only a preorder.
See more: milicic-localization-book, §9, unnumbered (p. 82, prose, before Lemma 9.9).
Catalogue: rt-def-partial-order-4-h. -/
def Base.ReWeightLE {M' N' : Type*} [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N']
    [Module ℂ N'] {Q : RootPairing ι ℂ M' N'} (b : Q.Base) (l m : M') : Prop :=
  ∃ c : ι → ℂ, (∀ i, 0 ≤ (c i).re) ∧ m - l = ∑ i ∈ b.support, c i • Q.root i

/-- The weight `ρ ∈ h*`: half the sum of the positive roots of the base `b` (over a field; `ι`
finite). With no roots `ρ = 0`. This is Canon's Weyl vector `RootPairing.Base.weylVector`
(qt-def-weyl-vector), with `⅟2` supplied by `2 ≠ 0` in characteristic zero.
See more: milicic-localization-book, §1, unnumbered (p. 20, prose).
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
noncomputable abbrev Base.rho {K : Type*} [Field K] [CharZero K] [Module K M] [Module K N]
    [Fintype ι] {Q : RootPairing ι K M N} (b : Q.Base) : M :=
  letI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  b.weylVector

/-- The shift `λ ↦ λ + ρ` between two labellings of the sheaves of twisted differential operators
on the flag variety `X`: in the source `D_λ = D_{X, λ+ρ}`, so that `D_{-ρ} = D_{X,0}` is the sheaf
`D_X` of differential operators.

This is the shift of the parameter alone. Neither the flag variety nor the two families of sheaves
is defined here, so their identification, which the source asserts, is missing.
See more: milicic-localization-book, §1, unnumbered (p. 20, prose).
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
noncomputable def Base.tdoParameter {K : Type*} [Field K] [CharZero K] [Module K M] [Module K N]
    [Fintype ι] {Q : RootPairing ι K M N} (b : Q.Base) (l : M) : M :=
  l + b.rho

end RootPairing

namespace Module

variable {K A V : Type*} [CommRing K] [Ring A] [Algebra K A] [AddCommGroup V] [Module A V]

/-- The generalized eigenspace `V[χ] = {v ∈ V | ∀ z ∈ Z(A), ∃ k, (z − χ(z))^k v = 0}` of a character
`χ : Z(A) → K` of the centre of `A`, an `A`-submodule since `Z(A)` is central. For `A = U(𝔤)` and
`χ = χ_λ` this is `V[λ]`; for a `U°`-module it is taken on sections.
See more: milicic-localization-book, §2, unnumbered (p. 22, prose).
Catalogue: rt-def-v-generalized-eigensheaf-u-module-v. -/
def genCentralEigenspace (χ : Subalgebra.center K A →ₐ[K] K) : Submodule A V where
  carrier := {v | ∀ z : Subalgebra.center K A, ∃ k : ℕ,
    ((z : A) - algebraMap K A (χ z)) ^ k • v = 0}
  zero_mem' z := ⟨0, smul_zero _⟩
  add_mem' {v w} hv hw z := by
    obtain ⟨k, hk⟩ := hv z
    obtain ⟨m, hm⟩ := hw z
    refine ⟨k + m, ?_⟩
    simp only [smul_add, pow_add, mul_smul, hm, smul_zero, add_zero]
    rw [← mul_smul, ← pow_add, add_comm k m, pow_add, mul_smul, hk, smul_zero]
  smul_mem' a v hv z := by
    obtain ⟨k, hk⟩ := hv z
    have hc : Commute ((z : A) - algebraMap K A (χ z)) a :=
      Commute.sub_left (Subalgebra.mem_center_iff.1 z.2 a).symm (Algebra.commutes _ a)
    refine ⟨k, ?_⟩
    rw [← mul_smul, (hc.pow_left k).eq, mul_smul, hk, smul_zero]

end Module
