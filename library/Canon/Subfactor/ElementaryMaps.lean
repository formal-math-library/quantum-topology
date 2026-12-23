import Canon.Lemmas.Subfactor.TensorPowerSlot
import Canon.Lemmas.Subfactor.ExpectationLinearMap
import Canon.Subfactor.RenormalizedProjection

/-!
# The elementary maps between the tensor powers of a subfactor

Let `N ⊆ M` be factors of type II₁ of finite index, `E` the conditional expectation of `M` onto
`N` and `δ` the square root of the index. Jones builds the planar algebra of the subfactor from
five kinds of maps between the tensor powers `M ⊗_N ⋯ ⊗_N M`, each of which acts at one place of
a pure tensor: `a_j` applies `E` to a factor, `μ_j` multiplies two neighbouring factors, `η_j`
inserts the unit, `κ_j` inserts a Pimsner–Popa basis and `α_{j,c}` inserts a central vector `c`.
They are maps of bimodules over `N`, so they restrict to the spaces `V_k` of central vectors.

## Main definitions

* `Subfactor.elementaryMaps hN hM hNM hfin htr hb`: the five families of maps, each map with
  its restriction to the central vectors.

The maps are built for a subalgebra `N` of a complex algebra `M` first, under the names
`Subfactor.elementaryMaps.expectAt`, `mulAt`, `unitBefore`, `scaledBasisAfter` and `insertAt`,
from a map of bimodules that acts on the last or on the first factors of a tensor power and is
then extended by the identity of the other factors.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite TensorPowerSucc

universe u

namespace elementaryMaps

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

section Expect

variable (E : M →ₗ[ℂ] M) (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)

/-- For a map `E : M → M` of bimodules over `N` and a place `j` among the first `k + 1` of the
`k + 2` factors, the map of bimodules
`x_0 ⊗ ⋯ ⊗ x_j ⊗ x_(j + 1) ⊗ ⋯ ⊗ x_(k + 1) ↦ x_0 ⊗ ⋯ ⊗ x_j E(x_(j + 1)) ⊗ ⋯ ⊗ x_(k + 1)`: at the
last place it is `y ⊗ x ↦ y E(x)`, and at an earlier place it acts on the factors before the
last one, which is kept. -/
noncomputable def expectNext (k : ℕ) : Fin (k + 1) → bimodHom N (k + 1) k :=
  Nat.rec (motive := fun k => Fin (k + 1) → bimodHom N (k + 1) k)
    (fun _ => ⟨expect N E hEl 0, expect_mem_bimodHom N E hEl hEr 0⟩)
    (fun k ih => Fin.lastCases ⟨expect N E hEl (k + 1), expect_mem_bimodHom N E hEl hEr (k + 1)⟩
      (fun i => snocMap (ih i))) k

/-- For a map `E : M → M` of bimodules over `N`, a scalar `δ` and a place `j` among the `k + 2`
factors, the map of bimodules from the tensor power with `k + 2` factors to the one with `k + 1`
factors that applies `E` to the factor of index `j`, multiplies the result into a neighbouring
factor and multiplies by `δ`: for `j = 0` it is `x_0 ⊗ x_1 ⊗ ⋯ ↦ δ • E(x_0) x_1 ⊗ ⋯`, and for
`j = i + 1` it is `⋯ ⊗ x_i ⊗ x_(i + 1) ⊗ ⋯ ↦ δ • ⋯ ⊗ x_i E(x_(i + 1)) ⊗ ⋯`. -/
noncomputable def expectAt (δ : ℂ) (k : ℕ) (j : Fin (k + 2)) : bimodHom N (k + 1) k :=
  δ • Fin.cases
    ⟨consLift N k ((lmul N k).comp E) (lmul_comp_balanced N E hEr k),
      consLift_lmul_comp_mem N E hEl hEr k⟩
    (expectNext N E hEl hEr k) j

end Expect

/-- For a place `j` among the first `k + 1` of the `k + 2` factors, the map of bimodules from the
tensor power with `k + 2` factors to the one with `k + 1` factors that multiplies the factors of
indices `j` and `j + 1`:
`x_0 ⊗ ⋯ ⊗ x_j ⊗ x_(j + 1) ⊗ ⋯ ⊗ x_(k + 1) ↦ x_0 ⊗ ⋯ ⊗ x_j x_(j + 1) ⊗ ⋯ ⊗ x_(k + 1)`. -/
noncomputable def mulAt (k : ℕ) (j : Fin (k + 1)) : bimodHom N (k + 1) k :=
  expectNext N LinearMap.id (fun _ _ _ => rfl) (fun _ _ _ => rfl) k j

/-- For a place `j` among the `k + 1` factors, the map of bimodules from the tensor power with
`k + 1` factors to the one with `k + 2` factors that inserts the unit before the factor of index
`j`: `x_0 ⊗ ⋯ ⊗ x_k ↦ x_0 ⊗ ⋯ ⊗ x_(j - 1) ⊗ 1 ⊗ x_j ⊗ ⋯ ⊗ x_k`. At the first place it is
`t ↦ 1 ⊗ t`, and at a later place it acts on the factors after the first one, which is kept. -/
noncomputable def unitBefore (k : ℕ) : Fin (k + 1) → bimodHom N k (k + 1) :=
  Nat.rec (motive := fun k => Fin (k + 1) → bimodHom N k (k + 1))
    (fun _ => ⟨cons N 0 1, cons_one_mem_bimodHom N 0⟩)
    (fun k ih => Fin.cases ⟨cons N (k + 1) 1, cons_one_mem_bimodHom N (k + 1)⟩
      (fun i => consMap (ih i))) k

section Basis

variable (E : M →ₗ[ℂ] M) {ι : Type*} [Fintype ι] (b bs : ι → M) (hEN : ∀ x, E x ∈ N)
  (hb : ∀ x, ∑ i, b i * E (bs i * x) = x) (hbs : ∀ x, ∑ i, E (x * b i) * bs i = x)

/-- For families `b`, `bs` of elements of `M` that are dual to each other for a map `E : M → N`,
in the sense that `x = ∑ i, b i * E (bs i * x) = ∑ i, E (x * b i) * bs i`, and a place `j` among
the `k + 1` factors, the map of bimodules
`x_0 ⊗ ⋯ ⊗ x_k ↦ ∑ i, x_0 ⊗ ⋯ ⊗ x_j (b i) ⊗ bs i ⊗ x_(j + 1) ⊗ ⋯ ⊗ x_k`: at the last place it is
`t ↦ ∑ i, t (b i) ⊗ bs i`, and at an earlier place it acts on the factors before the last one,
which is kept. -/
noncomputable def basisAfter (k : ℕ) : Fin (k + 1) → bimodHom N k (k + 1) :=
  Nat.rec (motive := fun k => Fin (k + 1) → bimodHom N k (k + 1))
    (fun _ => ⟨∑ i, (snoc N 0).flip (bs i) ∘ₗ rmul N 0 (b i),
      sum_snoc_rmul_mem_bimodHom N E b bs hEN hb hbs 0⟩)
    (fun k ih => Fin.lastCases
      ⟨∑ i, (snoc N (k + 1)).flip (bs i) ∘ₗ rmul N (k + 1) (b i),
        sum_snoc_rmul_mem_bimodHom N E b bs hEN hb hbs (k + 1)⟩
      (fun i => snocMap (ih i))) k

/-- For a scalar `δ` and a place `j` among the `k + 1` factors, the map of bimodules
`x_0 ⊗ ⋯ ⊗ x_k ↦ δ⁻¹ • ∑ i, x_0 ⊗ ⋯ ⊗ x_j (b i) ⊗ bs i ⊗ x_(j + 1) ⊗ ⋯ ⊗ x_k` from the tensor
power with `k + 1` factors to the one with `k + 2` factors. -/
noncomputable def scaledBasisAfter (δ : ℂ) (k : ℕ) (j : Fin (k + 1)) : bimodHom N k (k + 1) :=
  δ⁻¹ • basisAfter N E b bs hEN hb hbs k j

end Basis

section Central

variable {n : ℕ} (c : TensorPowerSucc N n) (hc : ∀ a ∈ N, lmul N n a c = rmul N n a c)

/-- For a central vector `c` of the tensor power with `n + 1` factors, the map of bimodules
`t ↦ c ⊗ t` from the tensor power with `k + 1` factors to the one with `n + k + 2` factors: on
one factor it is `x ↦ c ⊗ x`, and on more factors it acts on the factors before the last one,
which is kept. -/
noncomputable def prepend (k : ℕ) : bimodHom N k (n + k + 1) :=
  Nat.rec (motive := fun k => bimodHom N k (n + k + 1))
    ⟨(snoc N n c).comp (zeroEquiv N).toLinearMap, snoc_central_mem_bimodHom N c hc⟩
    (fun _ ih => snocMap ih) k

/-- For a central vector `c` of the tensor power with `n + 1` factors and a place `j` among the
`k + 2` places before, between and after the `k + 1` factors, the map of bimodules from the
tensor power with `k + 1` factors to the one with `n + k + 2` factors that inserts `c` at the
place `j`: `x_0 ⊗ ⋯ ⊗ x_k ↦ x_0 ⊗ ⋯ ⊗ x_(j - 1) ⊗ c ⊗ x_j ⊗ ⋯ ⊗ x_k`. On one factor it is
`x ↦ c ⊗ x` for `j = 0` and `x ↦ x ⊗ c` for `j = 1`; on more factors it is `t ↦ c ⊗ t` for
`j = 0`, and at a later place it acts on the factors after the first one, which is kept. -/
noncomputable def insertAt (k : ℕ) : Fin (k + 2) → bimodHom N k (n + k + 1) :=
  Nat.rec (motive := fun k => Fin (k + 2) → bimodHom N k (n + k + 1))
    (Fin.cases (prepend N c hc 0) (fun _ =>
      ⟨((consₗ N n).flip c).comp (zeroEquiv N).toLinearMap, cons_central_mem_bimodHom N c hc⟩))
    (fun k ih => Fin.cases (prepend N c hc (k + 1)) (fun i => consMap (ih i))) k

end Central

/-- A map of bimodules `φ` between two tensor powers, with its restriction to the central
vectors: the pair of the linear map `φ` and of the linear map that it induces from the central
vectors of the tensor power with `a + 1` factors to those of the tensor power with `b + 1`
factors. -/
noncomputable def withRestriction {a b : ℕ} (φ : bimodHom N a b) :
    (TensorPowerSucc N a →ₗ[ℂ] TensorPowerSucc N b) ×
      (TensorPower.centralVectors N a.succPNat →ₗ[ℂ] TensorPower.centralVectors N b.succPNat) :=
  (φ.1, φ.1.restrict (bimodHom_map_mem_centralVectors N φ))

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a subfactor `N ≤ M` of finite index, the pairs of a linear map from the tensor power
`M ⊗_N ⋯ ⊗_N M` with `a + 1` factors to the one with `b + 1` factors and of a linear map from the
central vectors of the first tensor power to the central vectors of the second. -/
abbrev MapPair (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (a b : ℕ) : Type u :=
  (TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) a →ₗ[ℂ]
      TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) b) ×
    (centralVectors N M hN hM hNM hfin a.succPNat →ₗ[ℂ]
      centralVectors N M hN hM hNM hfin b.succPNat)

end elementaryMaps

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

open elementaryMaps in
/-- **Jones's elementary maps `a_j`, `μ_j`, `η_j`, `κ_j`, `α_{j,c}`.** Let `N ≤ M` be factors of
type II₁ of finite index, `tr` the trace of `M`, `E` the conditional expectation of `M` onto `N`
that preserves `tr`, `b` a Pimsner–Popa basis of `M` over `N` and `δ` the square root of the
index. Write `T_k` for the tensor power `M ⊗_N ⋯ ⊗_N M` with `k + 1` factors and `V_k` for its
central vectors. The five components are families of linear maps between these tensor powers,
each given with its restriction to the central vectors; on pure tensors, for a place `j`:

1. `a`: for `j` among the `k + 2` factors, `T_(k + 1) → T_k`,
   `x_0 ⊗ ⋯ ⊗ x_(k + 1) ↦ δ • E(x_0) x_1 ⊗ x_2 ⊗ ⋯ ⊗ x_(k + 1)` for `j = 0` and
   `x_0 ⊗ ⋯ ⊗ x_(k + 1) ↦ δ • x_0 ⊗ ⋯ ⊗ x_(j - 1) E(x_j) ⊗ x_(j + 1) ⊗ ⋯ ⊗ x_(k + 1)` for `j ≥ 1`;
2. `μ`: for `j` among the first `k + 1` factors, `T_(k + 1) → T_k`,
   `x_0 ⊗ ⋯ ⊗ x_(k + 1) ↦ x_0 ⊗ ⋯ ⊗ x_j x_(j + 1) ⊗ ⋯ ⊗ x_(k + 1)`;
3. `η`: for `j` among the `k + 1` factors, `T_k → T_(k + 1)`,
   `x_0 ⊗ ⋯ ⊗ x_k ↦ x_0 ⊗ ⋯ ⊗ x_(j - 1) ⊗ 1 ⊗ x_j ⊗ ⋯ ⊗ x_k`;
4. `κ`: for `j` among the `k + 1` factors, `T_k → T_(k + 1)`,
   `x_0 ⊗ ⋯ ⊗ x_k ↦ δ⁻¹ • ∑ i, x_0 ⊗ ⋯ ⊗ x_j (b i) ⊗ (b i)⋆ ⊗ x_(j + 1) ⊗ ⋯ ⊗ x_k`;
5. `α`: for `c` in `V_n` and `j` among the `k + 2` places before, between and after the `k + 1`
   factors, `T_k → T_(n + k + 1)`, `x_0 ⊗ ⋯ ⊗ x_k ↦ x_0 ⊗ ⋯ ⊗ x_(j - 1) ⊗ c ⊗ x_j ⊗ ⋯ ⊗ x_k`.

The tensor powers are those of `N` seen as a subalgebra of the algebra `M`: `T_k` is
`Subfactor.TensorPowerSucc _ k`, and `V_k` is `Subfactor.centralVectors N M hN hM hNM hfin` at
`k + 1`.

The hypotheses place the maps in the source's setting: `tr` is the trace of the factor `M`, and
`hb` makes `E` the conditional expectation for this trace, which `N`, `M` and `tr` determine on
`M`, and `b` a basis for it.

See more: jones-planar-algebras-i p.86
Convention: factors and places are counted from `0` and `T_k` has `k + 1` factors: the components are Jones's `a_(j+1)`, `μ_(j+2)`, `η_(j+1)`, `κ_(j+1)`, `α_(j+1,c)`. His condition `θ(c) ∈ N' ∩ M_(n-1)` on `c` is taken as: `c` is a central vector. `δ` is `Subfactor.jonesDelta N M`. -/
noncomputable def elementaryMaps (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (_htr : M.IsTrace tr) {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M tr E b) :
    (∀ k : ℕ, Fin (k + 2) → MapPair N M hN hM hNM hfin (k + 1) k) ×
    (∀ k : ℕ, Fin (k + 1) → MapPair N M hN hM hNM hfin (k + 1) k) ×
    (∀ k : ℕ, Fin (k + 1) → MapPair N M hN hM hNM hfin k (k + 1)) ×
    (∀ k : ℕ, Fin (k + 1) → MapPair N M hN hM hNM hfin k (k + 1)) ×
    (∀ n k : ℕ, Fin (k + 2) → centralVectors N M hN hM hNM hfin n.succPNat →
      MapPair N M hN hM hNM hfin k (n + k + 1)) :=
  (fun k j => withRestriction _ (expectAt _ hb.isExpectation.toLinearMap
      hb.isExpectation.toLinearMap_mul_left hb.isExpectation.toLinearMap_mul_right
      (jonesDelta N M : ℂ) k j),
    fun k j => withRestriction _ (mulAt _ k j),
    fun k j => withRestriction _ (unitBefore _ k j),
    fun k j => withRestriction _ (scaledBasisAfter _ hb.isExpectation.toLinearMap
      hb.isQuasiBasis.elem hb.isQuasiBasis.starElem hb.isExpectation.toLinearMap_mem
      (hb.isQuasiBasis.sum_elem_mul hb.isExpectation)
      (hb.isQuasiBasis.sum_mul_starElem hb.isExpectation) (jonesDelta N M : ℂ) k j),
    fun _ k j c => withRestriction _ (insertAt _ c.1 (fun a ha => c.2 ⟨a, ha⟩) k j))

end Subfactor
