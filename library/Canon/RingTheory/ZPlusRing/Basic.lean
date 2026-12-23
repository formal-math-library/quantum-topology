import Mathlib.LinearAlgebra.Basis.Defs

noncomputable section

/-- A `ℤ`-basis `b` of a ring is a Z₊-basis if every product `bᵢ bⱼ = ∑ₖ cᵢⱼᵏ bₖ` has
non-negative integer structure constants `cᵢⱼᵏ`.
See more: egno-tensor-categories, Definition 3.1.1(i).
Catalogue: qt-def-z-basis. -/
def Module.Basis.IsZPlusBasis {ι A : Type*} [Ring A] (b : Module.Basis ι ℤ A) : Prop :=
  ∀ i j k, 0 ≤ b.repr (b i * b j) k

/-- A Z₊-ring: a ring `A` with a fixed Z₊-basis `{bᵢ}_{i ∈ ι}` such that `1` is a non-negative
integer combination of the `bᵢ`.
See more: egno-tensor-categories, Definition 3.1.1(ii).
Catalogue: qt-def-z-ring. -/
structure ZPlusRing (ι A : Type*) [Ring A] where
  /-- The Z₊-basis `{bᵢ}`. -/
  basis : Module.Basis ι ℤ A
  isZPlusBasis : basis.IsZPlusBasis
  repr_one_nonneg : ∀ i, 0 ≤ basis.repr 1 i

namespace ZPlusRing

variable {ι A : Type*} [Ring A] (R : ZPlusRing ι A)

/-- A Z₊-ring is unital if `1` is itself one of the basis elements.
See more: egno-tensor-categories, Definition 3.1.1(iii).
Catalogue: qt-def-unital-z-ring. -/
def IsUnital : Prop := ∃ i, R.basis i = 1

/-- The index set `I₀ ⊆ ι` of the basis elements occurring in the decomposition of `1`.
See more: egno-tensor-categories, p. 49, eq. (3.1).
Catalogue: qt-con-the-index-set-i0-and-the-homomorphism. -/
def unitIndices : Set ι := {i | R.basis.repr 1 i ≠ 0}

/-- The homomorphism `τ : A → ℤ` with `τ(bᵢ) = 1` for `i ∈ I₀` and `τ(bᵢ) = 0` otherwise.
See more: egno-tensor-categories, p. 49, eq. (3.1).
Catalogue: qt-con-the-index-set-i0-and-the-homomorphism. -/
def tau : A →ₗ[ℤ] ℤ := R.basis.constr ℤ (R.unitIndices.indicator 1)

/-- The `ℤ`-linear map `∑ aᵢ bᵢ ↦ ∑ aᵢ b_{d(i)}` induced by a map `d : ι → ι` of the index set;
for the involution of a based ring it is `a ↦ a*`.
See more: egno-tensor-categories, Definition 3.1.3.
Catalogue: qt-def-based-ring. -/
def dualMap (d : ι → ι) : A →ₗ[ℤ] A := R.basis.constr ℤ (R.basis ∘ d)

end ZPlusRing

/-- A based ring: a Z₊-ring with an involution `i ↦ i*` of the index set whose induced `ℤ`-linear
map `a ↦ a*` is an anti-involution of `A`, and with `τ(bᵢ bⱼ) = 1` if `i = j*` and `0` otherwise.
See more: egno-tensor-categories, Definition 3.1.3.
Catalogue: qt-def-based-ring. -/
structure BasedRing (ι A : Type*) [Ring A] extends ZPlusRing ι A where
  /-- The involution `i ↦ i*` of the index set. -/
  dual : ι → ι
  dual_involutive : Function.Involutive dual
  dualMap_mul : ∀ a b, toZPlusRing.dualMap dual (a * b) =
    toZPlusRing.dualMap dual b * toZPlusRing.dualMap dual a
  tau_mul_dual : ∀ i, toZPlusRing.tau (basis i * basis (dual i)) = 1
  tau_mul_of_ne : ∀ i j, i ≠ dual j → toZPlusRing.tau (basis i * basis j) = 0

/-- A weak based ring: as a based ring, but with `τ(bᵢ bⱼ) = dᵢ δ_{i, j*}` for positive integers
`dᵢ` in place of `τ(bᵢ bⱼ) = δ_{i, j*}`.
See more: egno-tensor-categories, §3.8, unnumbered.
Catalogue: qt-def-weak-based-ring. -/
structure WeakBasedRing (ι A : Type*) [Ring A] extends ZPlusRing ι A where
  /-- The involution `i ↦ i*` of the index set. -/
  dual : ι → ι
  dual_involutive : Function.Involutive dual
  dualMap_mul : ∀ a b, toZPlusRing.dualMap dual (a * b) =
    toZPlusRing.dualMap dual b * toZPlusRing.dualMap dual a
  /-- The positive integers `dᵢ = τ(bᵢ b_{i*})`. -/
  d : ι → ℤ
  d_pos : ∀ i, 0 < d i
  tau_mul_dual : ∀ i, toZPlusRing.tau (basis i * basis (dual i)) = d i
  tau_mul_of_ne : ∀ i j, i ≠ dual j → toZPlusRing.tau (basis i * basis j) = 0

/-- A multifusion ring: a based ring of finite rank.
See more: egno-tensor-categories, Definition 3.1.7.
Catalogue: qt-def-multifusion-ring. -/
structure MultifusionRing (ι A : Type*) [Ring A] extends BasedRing ι A where
  finite_index : Finite ι

/-- A fusion ring: a unital based ring of finite rank.
See more: egno-tensor-categories, Definition 3.1.7.
Catalogue: qt-def-fusion-ring. -/
structure FusionRing (ι A : Type*) [Ring A] extends MultifusionRing ι A where
  isUnital : toZPlusRing.IsUnital

/-- A weak multifusion ring: a weak based ring of finite rank.
See more: egno-tensor-categories, §3.8, unnumbered.
Catalogue: qt-def-weak-fusion-ring. -/
structure WeakMultifusionRing (ι A : Type*) [Ring A] extends WeakBasedRing ι A where
  finite_index : Finite ι

/-- A weak fusion ring: a unital weak multifusion ring.
See more: egno-tensor-categories, §3.8, unnumbered.
Catalogue: qt-def-weak-fusion-ring. -/
structure WeakFusionRing (ι A : Type*) [Ring A] extends WeakMultifusionRing ι A where
  isUnital : toZPlusRing.IsUnital

end
