/-
The quasi-R-matrix of a quantum group: the family of its components, at a formal value of the
parameter and at a value in a ring.
-/
import Canon.QuantumGroup.Restricted
import Canon.RootSystem.Basic
import Canon.Lemmas.QuantumGroup.MonomialSpan

/-!
# The quasi-R-matrix of a quantum group

Let `U` be the quantum group of a Cartan datum over `ℚ(X)`, at the parameter `X`, with the
coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, and let `Δ̄` be its
conjugate under the bar involution, `Δ̄ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`,
`Δ̄ F_i = F_i ⊗ K_i + 1 ⊗ F_i`.  The quasi-R-matrix is a formal sum `Θ = ∑ Θ_ν` over the
elements `ν` of the root lattice, with `Θ_ν` in `U⁻_ν ⊗ U⁺_ν`, such that `Θ_0 = 1 ⊗ 1` and
`Δ(u) Θ = Θ Δ̄(u)`.  A component has a value at a unit `ζ` of a commutative ring if its
denominators are units at `ζ`.  In finite type there are no denominators: the components are
combinations, with coefficients in `ℤ[X, X⁻¹]`, of tensors of elements of the integral forms of
`U⁻` and `U⁺`.  In type `A_1^(1)` the denominator `X + X⁻¹` occurs.

* `QuantumGroup.RestrictedUq.IsQuasiRMatrix C B ζ Θ`: the family `Θ` of elements of the tensor
  square of the restricted quantum group at the unit `ζ` of `B` is the quasi-R-matrix at `ζ`.

The quasi-R-matrix over a field is carried by an auxiliary definition,
`QuantumGroup.Uq.IsQuasiRMatrix k q C Θ`: the three conditions above for a family `Θ` of elements
of the tensor square of the quantum group at `q` over `k`, with the pieces `U^±_ν` given as the
spans `QuantumGroup.Uq.monomialSpan` of the monomials of degree `ν` in the `E_i` and in the
`F_i`.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {I : Type*}

namespace Uq

variable (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- A family `Θ` of elements of the tensor square of the quantum group `U = U_q(𝔤)` of the root
lattice over a field, indexed by the root lattice, is the quasi-R-matrix `∑ Θ_ν` of `U` for the
coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`: `Θ_0 = 1 ⊗ 1`, each
`Θ_ν` is a combination of tensors `x ⊗ y` with `x` in `U⁻_ν` and `y` in `U⁺_ν`, and
`Δ(u) Θ = Θ Δ̄(u)` for `u = E_i` and `u = F_i`, where `Δ̄ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i` and
`Δ̄ F_i = F_i ⊗ K_i + 1 ⊗ F_i`.  The last condition is read in each degree: it relates `Θ_ν`
and `Θ_(ν - α_i)`. -/
def IsQuasiRMatrix (Θ : (I →₀ ℤ) →
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) : Prop :=
  Θ 0 = 1 ∧
    (∀ ν : I →₀ ℤ, Θ ν ∈ Submodule.span k {t | ∃ x ∈ monomialSpan k q C (F k q _) ν,
      ∃ y ∈ monomialSpan k q C (E k q _) ν, t = x ⊗ₜ[k] y}) ∧
    (∀ (ν : I →₀ ℤ) (i : I),
      (E k q _ i ⊗ₜ[k] 1) * Θ ν + (K k q _ ((RootDatum.rootLattice C).root i) ⊗ₜ[k] E k q _ i) *
          Θ (ν - (RootDatum.rootLattice C).root i) =
        Θ ν * (E k q _ i ⊗ₜ[k] 1) + Θ (ν - (RootDatum.rootLattice C).root i) *
          (K k q _ (-(RootDatum.rootLattice C).root i) ⊗ₜ[k] E k q _ i)) ∧
    ∀ (ν : I →₀ ℤ) (i : I),
      (1 ⊗ₜ[k] F k q _ i) * Θ ν + (F k q _ i ⊗ₜ[k] K k q _ (-(RootDatum.rootLattice C).root i)) *
          Θ (ν - (RootDatum.rootLattice C).root i) =
        Θ ν * (1 ⊗ₜ[k] F k q _ i) + Θ (ν - (RootDatum.rootLattice C).root i) *
          (F k q _ i ⊗ₜ[k] K k q _ ((RootDatum.rootLattice C).root i))

end Uq

namespace RestrictedUq

variable (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- A family `Θ = (Θ_ν)`, indexed by the root lattice, of elements of the tensor square of the
quantum group `U_ζ` of a Cartan datum at a unit `ζ` of a commutative ring `B` — Lusztig's
integral form over `ℤ[X, X⁻¹]` of the quantum group of the root lattice, specialised at
`X ↦ ζ` — is the quasi-R-matrix at `ζ`: the value at `ζ` of the quasi-R-matrix of the quantum
group `U` over `ℚ(X)`.  That is, there is a family `Θ₀` of elements of `U ⊗ U` with
`Θ₀_0 = 1 ⊗ 1`, with `Θ₀_ν` in `U⁻_ν ⊗ U⁺_ν` and with `Δ(u) Θ₀ = Θ₀ Δ̄(u)` for `u = E_i` and
`u = F_i`, where `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` and `Δ̄` is
the conjugate of `Δ` under the bar involution (`Uq.IsQuasiRMatrix`), such that `Θ_ν` is the value
of `Θ₀_ν` at `ζ`: for some `d` in `ℤ[X, X⁻¹]` with `d(ζ)` a unit, `d Θ₀_ν` is a sum of tensors
`x ⊗ y` with `x` in the integral form of `U⁻` and in `U⁻_ν`, `y` in the integral form of `U⁺` and
in `U⁺_ν`, and `d(ζ) Θ_ν` is the sum of the tensors `(1 ⊗ x) ⊗ (1 ⊗ y)` of their images in `U_ζ`.
In finite type `d = 1` will do: this is the last condition, which follows from the others
(`FurtherNotions.QuasiRFamily.isQuasiRMatrix_iff`).  For `B = ℚ(X)` and `ζ = X` this is the
quasi-R-matrix at a formal parameter, for `B = ℂ` the one at a nonzero complex number; there is
none if a component has a pole at `ζ`, as in type `A_1^(1)` at `ζ = i`.

See more: ganev-jordan-safronov p.18
See more: ganev-jordan-safronov p.18
Convention: the page's integrality, as we formalise it, fails for `A_1^(1)`: `Θ_ν` at `ζ` is the value of the formal `Θ_ν`, if denominators are units (none in finite type). `q = ζ`, a unit of any commutative ring `B`; no root `v`; `Θ_ν = 0` unless `ν ≥ 0`; `Δ(u)Θ = ΘΔ̄(u)` by degrees for `E_i`, `F_i`; monomials span `U^±_ν`. -/
def IsQuasiRMatrix (Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ) : Prop :=
  letI := specializationAlgebra B ζ
  let R := RootDatum.rootLattice C
  -- `t'` is the specialisation at `ζ` of `t`, an element of `U⁻_ν ⊗ U⁺_ν`
  let isSpecialization (ν : I →₀ ℤ)
      (t : Uq (RatFunc ℚ) (genericParameter ℚ) R ⊗[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R)
      (t' : RestrictedUq R B ζ ⊗[B] RestrictedUq R B ζ) : Prop :=
    ∃ (n : ℕ) (x y : Fin n → Uq.lusztigForm ℤ ℚ R),
      (∀ s, (x s).1 ∈ Uq.lusztigFormNeg ℤ ℚ R ∧
        (x s).1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.F _ _ _) ν ∧
        (y s).1 ∈ Uq.lusztigFormPos ℤ ℚ R ∧
        (y s).1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.E _ _ _) ν) ∧
      t = ∑ s, (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1 ∧
      t' = ∑ s, ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] x s : RestrictedUq R B ζ) ⊗ₜ[B]
        ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] y s : RestrictedUq R B ζ)
  ∃ Θ₀ : (I →₀ ℤ) → Uq (RatFunc ℚ) (genericParameter ℚ) R ⊗[RatFunc ℚ]
      Uq (RatFunc ℚ) (genericParameter ℚ) R,
    (Uq.IsQuasiRMatrix (RatFunc ℚ) (genericParameter ℚ) C Θ₀ ∧
      ∀ ν, ∃ d : laurentSubalgebra ℤ ℚ, IsUnit (algebraMap (laurentSubalgebra ℤ ℚ) B d) ∧
        isSpecialization ν ((d : RatFunc ℚ) • Θ₀ ν)
          (algebraMap (laurentSubalgebra ℤ ℚ) B d • Θ ν)) ∧
      ∀ (ν : I →₀ ℤ) [Fintype I] [Fact C.IsFiniteType], isSpecialization ν (Θ₀ ν) (Θ ν)

end RestrictedUq

end QuantumGroup
