import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Relation

/-!
# Quantum seeds and their mutations

A quantum seed in a skew field `F` consists of an exchange matrix, a compatible skew-symmetric
matrix and a frame: a family of quasi-commuting monomials in `F` indexed by a lattice, whose span is
a based quantum torus with fraction field `F`. Seeds are related by mutation at a mutable index and
by reordering of indices.
-/

namespace Canon

variable {ι : Type*} [DecidableEq ι] {ex : Finset ι}

/-- The mutation at `i` of an exchange matrix `B`, with rows indexed by all indices and columns by
the mutable ones: the entries in row or column `i` change sign, and any other entry `B j l` grows
by half of `|B j i| * B i l + B j i * |B i l|`, which is always an even number.

-/
def mutateExchangeMatrix (B : Matrix ι ex ℤ) (i : ex) : Matrix ι ex ℤ :=
  fun j l => if j = (i : ι) ∨ l = i then -B j l
    else B j l + (|B j i| * B i l + B j i * |B i l|) / 2

variable [Fintype ι]

open Matrix

/-- A quantum seed of skew-symmetric type in the skew field `F`, over a commutative ring `k` with a
unit `v` standing for the square root of `q`. The indices are a finite type `ι`, of which those in
`ex` are mutable. Its data are the exchange matrix `B`, whose principal part is skew-symmetric, the
skew-symmetric matrix `Λ` with `Λ * B = D * incl`, `D` diagonal and positive, and the frame `M`,
with `M α * M β = v ^ Λ(α, β) • M (α + β)`. The monomials `M α` are independent over `k` (so none is
zero and they span a based quantum torus) and every element of `F` is a fraction of two elements of
their span.


-/
@[ext]
structure QuantumSeed {k : Type*} [CommRing k] (v : kˣ) (F : Type*) [DivisionRing F] [Algebra k F]
    (ex : Finset ι) where
  /-- The exchange matrix. -/
  B : Matrix ι ex ℤ
  /-- The compatibility matrix. -/
  Λ : Matrix ι ι ℤ
  /-- The frame, sending an exponent vector to its monomial. -/
  M : (ι → ℤ) → F
  B_skew : ∀ i j : ex, B i j = -B j i
  Λ_skew : ∀ i j, Λ i j = -Λ j i
  compatible : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧
    ∀ (i : ι) (j : ex), (Λ * B) i j = if i = j then d i else 0
  M_mul : ∀ α β, M α * M β = ((v ^ (α ⬝ᵥ (Λ *ᵥ β)) : kˣ) : k) • M (α + β)
  linearIndependent_M : LinearIndependent k M
  exists_fraction : ∀ x : F, ∃ a ∈ Submodule.span k (Set.range M),
    ∃ b ∈ Submodule.span k (Set.range M), b ≠ 0 ∧ x = b⁻¹ * a

namespace QuantumSeed

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]

/-- The exponent `-e i + ∑ j, max (B j i) 0 • e j` of the first monomial in the exchange relation
at `i`. -/
def exchangePos (S : QuantumSeed v F ex) (i : ex) : ι → ℤ :=
  -Pi.single (i : ι) 1 + fun j => max (S.B j i) 0

/-- The exponent `-e i + ∑ j, max (-B j i) 0 • e j` of the second monomial in the exchange relation
at `i`. -/
def exchangeNeg (S : QuantumSeed v F ex) (i : ex) : ι → ℤ :=
  -Pi.single (i : ι) 1 + fun j => max (-S.B j i) 0

/-- The seed `S'` is the mutation of `S` at the mutable index `i`: its exchange matrix is the
mutated one, it has the monomials of `S` at exponents without `i`-th component, its `i`-th variable
is the sum of the two monomials of the exchange relation, and its compatibility matrix gives the
quasi-commutation of that sum with the old variables.


-/
structure IsMutationAt (i : ex) (S S' : QuantumSeed v F ex) : Prop where
  exchangeMatrix_eq : S'.B = mutateExchangeMatrix S.B i
  eq_of_apply_eq_zero : ∀ α : ι → ℤ, α i = 0 → S'.M α = S.M α
  clusterRelation : S'.M (Pi.single (i : ι) 1) = S.M (S.exchangePos i) + S.M (S.exchangeNeg i)
  compatibilityMatrix_eq_of_ne : ∀ j l : ι, j ≠ i → l ≠ i → S'.Λ j l = S.Λ j l
  compatibilityMatrix_eq : ∀ j : ι, j ≠ i → S'.Λ j i = (S.Λ *ᵥ S.exchangeNeg i) j

/-- The seed `S'` is `S` with the indices reordered by `σ`, a permutation of `ι` mapping the
mutable indices to mutable indices.


-/
structure IsReindexing (σ : Equiv.Perm ι) (S S' : QuantumSeed v F ex) : Prop where
  mem_iff : ∀ j, σ j ∈ ex ↔ j ∈ ex
  exchangeMatrix_eq : ∀ (j : ι) (l : ex) (h : σ l ∈ ex), S'.B (σ j) ⟨σ l, h⟩ = S.B j l
  compatibilityMatrix_eq : ∀ j l : ι, S'.Λ (σ j) (σ l) = S.Λ j l
  frame_eq : ∀ α : ι → ℤ, S'.M (α ∘ σ.symm) = S.M α

/-- Two quantum seeds in `F` are mutation equivalent if a sequence of mutations and reorderings
of indices relates them.

-/
def MutationEquivalent : QuantumSeed v F ex → QuantumSeed v F ex → Prop :=
  Relation.EqvGen fun S S' => (∃ i, IsMutationAt i S S') ∨ ∃ σ, IsReindexing σ S S'

lemma M_ne_zero (S : QuantumSeed v F ex) (α : ι → ℤ) : S.M α ≠ 0 :=
  have : Nontrivial k := RingHom.domain_nontrivial (algebraMap k F)
  S.linearIndependent_M.ne_zero α

lemma M_zero (S : QuantumSeed v F ex) : S.M 0 = 1 := by
  have h := S.M_mul 0 0
  rw [zero_dotProduct, zpow_zero, Units.val_one, one_smul, add_zero] at h
  exact mul_left_cancel₀ (S.M_ne_zero 0) (by rw [h, mul_one])

end QuantumSeed

end Canon
