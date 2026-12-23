/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Data/Fin/Parity.lean
  Copyright (c) 2023 Yury Kudryashov. Authors: Yury Kudryashov, Iván Renison
Mathlib/LinearAlgebra/Alternating/Uncurry/Fin.lean
  Copyright (c) 2025 Yury Kudryashov. Authors: Yury Kudryashov
-/
import Canon.RepresentationTheory.Lie.ParabolicWeights
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Lie.Character
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basic

universe u u₁ v₁ u₂ v₂ w

namespace KoszulTypeComplex

open scoped TensorProduct
open Fin Function

section Alt

variable {R : Type*} {M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] {n : ℕ}

/-- `i.succAbove j + j.predAbove i` is even exactly when `i + j` is odd.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem even_succAbove_add_predAbove (i : Fin (n + 1)) (j : Fin n) :
    Even (i.succAbove j + j.predAbove i : ℕ) ↔ Odd (i + j : ℕ) := by
  rcases lt_or_ge j.castSucc i with hji | hij
  · have : 1 ≤ (i : ℕ) := (Nat.zero_le j).trans_lt hji
    simp [succAbove_of_castSucc_lt _ _ hji, predAbove_of_castSucc_lt _ _ hji, this, iff_comm,
      parity_simps]
  · simp [succAbove_of_le_castSucc _ _ hij, predAbove_of_le_castSucc _ _ hij,
      ← Nat.not_even_iff_odd, not_iff, not_iff_comm, parity_simps]

/-- `(-1)^(i.succAbove j + j.predAbove i) = -(-1)^(i + j)`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem neg_one_pow_succAbove_add_predAbove (i : Fin (n + 1)) (j : Fin n) :
    (-1 : R) ^ (i.succAbove j + j.predAbove i : ℕ) = -(-1) ^ (i + j : ℕ) := by
  rw [← neg_one_mul (_ ^ _), ← pow_succ', neg_one_pow_congr]
  rw [even_succAbove_add_predAbove, Nat.even_add_one, Nat.not_even_iff_odd]

/-- An alternating map at `p.insertNth x v` is `(-1)^p` times its value at `Fin.cons x v`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem map_insertNth (f : M [⋀^Fin (n + 1)]→ₗ[R] N) (p : Fin (n + 1)) (x : M) (v : Fin n → M) :
    f (p.insertNth x v) = (-1 : R) ^ (p : ℕ) • f (Fin.cons x v) := by
  rw [← cons_comp_cycleRange, AlternatingMap.map_perm]
  simp [Units.smul_def, ← Int.cast_smul_eq_zsmul R]

/-- `map_insertNth` with the sign on the other side.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem neg_one_pow_smul_map_insertNth (f : M [⋀^Fin (n + 1)]→ₗ[R] N) (p : Fin (n + 1)) (x : M)
    (v : Fin n → M) :
    (-1 : R) ^ (p : ℕ) • f (p.insertNth x v) = f (Fin.cons x v) := by
  rw [map_insertNth, smul_smul, ← pow_add, Even.neg_one_pow, one_smul]
  use p

/-- If `v i = v j`, `i ≠ j`, the terms `(-1)^i f(v̂ᵢ)` and `(-1)^j f(v̂ⱼ)` cancel.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem neg_one_pow_smul_map_removeNth_add_eq_zero_of_eq (f : M [⋀^Fin n]→ₗ[R] N)
    {v : Fin (n + 1) → M} {i j : Fin (n + 1)} (hvij : v i = v j) (hij : i ≠ j) :
    (-1 : R) ^ (i : ℕ) • f (i.removeNth v) + (-1 : R) ^ (j : ℕ) • f (j.removeNth v) = 0 := by
  rcases exists_succAbove_eq hij with ⟨i, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, m + 1 = n := by simp [i.pos]
  rw [← (i.predAbove j).insertNth_self_removeNth (removeNth _ _), ← removeNth_removeNth_eq_swap,
    removeNth, succAbove_succAbove_predAbove, map_insertNth, ← neg_one_pow_smul_map_insertNth,
    insertNth_removeNth, update_eq_self_iff.2, smul_smul, ← pow_add,
    neg_one_pow_succAbove_add_predAbove, neg_smul, pow_add, mul_smul,
    smul_smul (_ ^ i.val), ← sq, ← pow_mul, pow_mul', neg_one_pow_two, one_pow, one_smul,
    neg_add_cancel]
  exact hvij.symm

/-- The alternatization `v ↦ Σᵢ (-1)^i f (v i) (v̂ᵢ)` of a map linear in its first
argument and alternating in the others (signs in `R`).
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
def altUncurry (f : M →ₗ[R] M [⋀^Fin n]→ₗ[R] N) : M [⋀^Fin (n + 1)]→ₗ[R] N where
  toMultilinearMap :=
    ∑ p : Fin (n + 1), (-1 : R) ^ (p : ℕ) •
      LinearMap.uncurryMid p (AlternatingMap.toMultilinearMapLM ∘ₗ f)
  map_eq_zero_of_eq' := by
    intro v i j hvij hij
    suffices ∑ k : Fin (n + 1), (-1 : R) ^ (k : ℕ) • f (v k) (k.removeNth v) = 0 by simpa
    calc
      _ = (-1 : R) ^ (i : ℕ) • f (v i) (i.removeNth v)
          + (-1 : R) ^ (j : ℕ) • f (v j) (j.removeNth v) := by
        refine Fintype.sum_eq_add _ _ hij fun k ⟨hki, hkj⟩ ↦ ?_
        rcases exists_succAbove_eq hki.symm with ⟨i, rfl⟩
        rcases exists_succAbove_eq hkj.symm with ⟨j, rfl⟩
        rw [(f (v k)).map_eq_zero_of_eq _ hvij (ne_of_apply_ne _ hij), smul_zero]
      _ = 0 := by
        rw [hvij, neg_one_pow_smul_map_removeNth_add_eq_zero_of_eq] <;> assumption

/-- The value of `altUncurry f` on `v`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem altUncurry_apply (f : M →ₗ[R] M [⋀^Fin n]→ₗ[R] N) (v : Fin (n + 1) → M) :
    altUncurry f v = ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) • f (v i) (removeNth i v) := by
  simp [altUncurry]

end Alt

section Ext

variable {K : Type*} [Field K] {N : Type*} [LieRing N] [LieAlgebra K N]

/-- `Fin.cons x w` without its entry `i + 1` is `Fin.cons x` of `w` without its entry `i`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem removeNth_succ_cons {α : Type*} {n : ℕ} (i : Fin (n + 1)) (x : α) (w : Fin (n + 1) → α) :
    i.succ.removeNth (Fin.cons x w : Fin (n + 2) → α) = Fin.cons x (i.removeNth w) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.removeNth_apply]
  · simp [Fin.removeNth_apply]

/-- Left exterior multiplication `x ∧ - : ∧^k N → ∧^(k+1) N`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def eL (k : ℕ) : N →ₗ[K] ⋀[K]^k N →ₗ[K] ⋀[K]^(k + 1) N :=
  (exteriorPower.alternatingMapLinearEquiv (R := K) (M := N) (N := ⋀[K]^(k + 1) N)
      (n := k)).toLinearMap ∘ₗ (exteriorPower.ιMulti K (k + 1) (M := N)).curryLeft

/-- `x ∧ (w₀ ∧ ⋯) = ιMulti (Fin.cons x w)`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem eL_ιMulti (k : ℕ) (x : N) (w : Fin k → N) :
    eL k x (exteriorPower.ιMulti K k w) = exteriorPower.ιMulti K (k + 1) (Fin.cons x w) := by
  simp [eL]
  rfl

/-- The alternating map `v ↦ Σᵢ (-1)^i [x, vᵢ] ∧ v̂ᵢ` inducing `θ x` on `∧^(k+1) N`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def θAlt (k : ℕ) (x : N) : N [⋀^Fin (k + 1)]→ₗ[K] ⋀[K]^(k + 1) N :=
  altUncurry ((exteriorPower.ιMulti K (k + 1) (M := N)).curryLeft ∘ₗ (LieModule.toEnd K N N x))

/-- The value of `θAlt k x` on `v`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem θAlt_apply (k : ℕ) (x : N) (v : Fin (k + 1) → N) :
    θAlt (K := K) k x v = ∑ i : Fin (k + 1), (-1 : K) ^ (i : ℕ) •
      exteriorPower.ιMulti K (k + 1) (Fin.cons ⁅x, v i⁆ (i.removeNth v)) := by
  simp [θAlt, altUncurry_apply]
  rfl

/-- `θAlt_apply` written with `eL`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem θAlt_apply' (k : ℕ) (x : N) (v : Fin (k + 1) → N) :
    θAlt (K := K) k x v = ∑ i : Fin (k + 1), (-1 : K) ^ (i : ℕ) •
      eL k ⁅x, v i⁆ (exteriorPower.ιMulti K k (i.removeNth v)) := by
  simp only [θAlt_apply, eL_ιMulti]

/-- `θAlt` is additive in `x`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem θAlt_add (k : ℕ) (x y : N) : θAlt (K := K) k (x + y) = θAlt k x + θAlt k y := by
  ext v
  simp only [θAlt_apply', AlternatingMap.add_apply, add_lie, map_add, LinearMap.add_apply,
    smul_add, Finset.sum_add_distrib]

/-- `θAlt` is homogeneous in `x`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem θAlt_smul (k : ℕ) (c : K) (x : N) : θAlt (K := K) k (c • x) = c • θAlt k x := by
  ext v
  simp only [θAlt_apply', AlternatingMap.smul_apply, smul_lie, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_comm c]

/-- The action `θ x` of `x ∈ N` on `∧^k N` induced by the bracket (zero for `k = 0`).
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def θ : (k : ℕ) → N →ₗ[K] ⋀[K]^k N →ₗ[K] ⋀[K]^k N
  | 0 => 0
  | k + 1 =>
    { toFun := fun x => exteriorPower.alternatingMapLinearEquiv (θAlt k x)
      map_add' := fun x y => by rw [θAlt_add, map_add]
      map_smul' := fun c x => by rw [θAlt_smul, map_smul]; rfl }

/-- `θ x = 0` on `∧^0 N`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem θ_zero (x : N) : θ (K := K) 0 x = 0 := rfl

/-- `θ x (v₀ ∧ ⋯ ∧ v_k) = Σᵢ (-1)^i [x, vᵢ] ∧ v̂ᵢ`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem θ_succ_ιMulti (k : ℕ) (x : N) (v : Fin (k + 1) → N) :
    θ (k + 1) x (exteriorPower.ιMulti K (k + 1) v) = ∑ i : Fin (k + 1), (-1 : K) ^ (i : ℕ) •
      eL k ⁅x, v i⁆ (exteriorPower.ιMulti K k (i.removeNth v)) := by
  rw [← θAlt_apply']
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- `θ x (v₀ ∧ ⋯) = Σᵢ v₀ ∧ ⋯ ∧ [x, vᵢ] ∧ ⋯` (the derivation form).
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem θ_ιMulti (k : ℕ) (x : N) (v : Fin k → N) :
    θ k x (exteriorPower.ιMulti K k v) =
      ∑ i : Fin k, exteriorPower.ιMulti K k (Function.update v i ⁅x, v i⁆) := by
  cases k with
  | zero => simp [θ_zero]
  | succ k =>
    rw [θ_succ_ιMulti]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eL_ιMulti, ← Fin.insertNth_removeNth, map_insertNth]

/-- Linear maps out of `∧^(k+1) N` that agree on every `x ∧ w` are equal.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem eL_ext {P : Type*} [AddCommGroup P] [Module K P] {k : ℕ}
    {f g : ⋀[K]^(k + 1) N →ₗ[K] P} (h : ∀ x w, f (eL k x w) = g (eL k x w)) : f = g := by
  apply exteriorPower.linearMap_ext
  ext v
  have hv : exteriorPower.ιMulti K (k + 1) v
      = eL k (v 0) (exteriorPower.ιMulti K k (Fin.tail v)) := by
    rw [eL_ιMulti, Fin.cons_self_tail]
  simp only [LinearMap.compAlternatingMap_apply, hv, h]

/-- `θ x (y ∧ w) = [x, y] ∧ w + y ∧ θ x w`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem θ_eL (k : ℕ) (x y : N) (w : ⋀[K]^k N) :
    θ (k + 1) x (eL k y w) = eL k ⁅x, y⁆ w + eL k y (θ k x w) := by
  suffices h : (θ (k + 1) x) ∘ₗ (eL k y) = eL k ⁅x, y⁆ + (eL k y) ∘ₗ (θ k x) by
    simpa using LinearMap.congr_fun h w
  apply exteriorPower.linearMap_ext
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.add_apply,
    eL_ιMulti, θ_ιMulti, map_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, Fin.cons_update]

/-- `θ x θ y = θ y θ x + θ [x, y]` (from the Jacobi identity).
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem θ_comm (k : ℕ) (x y : N) (w : ⋀[K]^k N) :
    θ k x (θ k y w) = θ k y (θ k x w) + θ k ⁅x, y⁆ w := by
  induction k with
  | zero => simp [θ_zero]
  | succ k ih =>
    suffices h : (θ (k + 1) x) ∘ₗ (θ (k + 1) y) =
        (θ (k + 1) y) ∘ₗ (θ (k + 1) x) + θ (k + 1) ⁅x, y⁆ by
      simpa using LinearMap.congr_fun h w
    apply eL_ext
    intro z w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, θ_eL, map_add, ih, leibniz_lie x y z,
      LinearMap.add_apply]
    abel

end Ext

section CE

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
  {N : Type*} [LieRing N] [LieAlgebra K N]

/-- `E x (u ⊗ w) = u ⊗ (x ∧ w)`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def E (k : ℕ) (x : N) : A ⊗[K] ⋀[K]^k N →ₗ[K] A ⊗[K] ⋀[K]^(k + 1) N :=
  LinearMap.lTensor A (eL k x)

/-- The value of `E k x` on `u ⊗ w`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem E_tmul (k : ℕ) (x : N) (u : A) (w : ⋀[K]^k N) :
    E k x (u ⊗ₜ[K] w) = u ⊗ₜ[K] eL k x w := rfl

/-- `Θ x (u ⊗ w) = u ⊗ θ x w`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def Θ (k : ℕ) (x : N) : A ⊗[K] ⋀[K]^k N →ₗ[K] A ⊗[K] ⋀[K]^k N :=
  LinearMap.lTensor A (θ k x)

/-- The value of `Θ k x` on `u ⊗ w`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Θ_tmul (k : ℕ) (x : N) (u : A) (w : ⋀[K]^k N) :
    Θ k x (u ⊗ₜ[K] w) = u ⊗ₜ[K] θ k x w := rfl

/-- Right multiplication by `φ x` on the first factor, `Mr x (u ⊗ w) = u φ(x) ⊗ w`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def Mr (φ : N →ₗ[K] A) (k : ℕ) (x : N) :
    A ⊗[K] ⋀[K]^k N →ₗ[K] A ⊗[K] ⋀[K]^k N :=
  LinearMap.rTensor (⋀[K]^k N) (LinearMap.mulRight K (φ x))

/-- The value of `Mr φ k x` on `u ⊗ w`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Mr_tmul (φ : N →ₗ[K] A) (k : ℕ) (x : N) (u : A) (w : ⋀[K]^k N) :
    Mr φ k x (u ⊗ₜ[K] w) = (u * φ x) ⊗ₜ[K] w := rfl

/-- The operator `Rop x = Mr x - Θ x`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def Rop (φ : N →ₗ[K] A) (k : ℕ) (x : N) :
    A ⊗[K] ⋀[K]^k N →ₗ[K] A ⊗[K] ⋀[K]^k N :=
  Mr φ k x - Θ k x

/-- The value of `Rop φ k x`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Rop_apply (φ : N →ₗ[K] A) (k : ℕ) (x : N) (W : A ⊗[K] ⋀[K]^k N) :
    Rop φ k x W = Mr φ k x W - Θ k x W := rfl

/-- `Φ x w = φ(x) ⊗ w - 2⁻¹ • (1 ⊗ θ x w)`, bilinear.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def Φ (φ : N →ₗ[K] A) (k : ℕ) : N →ₗ[K] ⋀[K]^k N →ₗ[K] A ⊗[K] ⋀[K]^k N :=
  LinearMap.mk₂ K (fun x w => φ x ⊗ₜ[K] w - (2⁻¹ : K) • ((1 : A) ⊗ₜ[K] θ k x w))
    (fun x y w => by
      simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add,
        smul_add]
      abel)
    (fun c x w => by
      simp only [map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_sub, smul_comm c])
    (fun x w w' => by
      simp only [map_add, TensorProduct.tmul_add, smul_add]
      abel)
    (fun c x w => by
      simp only [map_smul, TensorProduct.tmul_smul, smul_sub, smul_comm c])

/-- The value of `Φ φ k x` on `w`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Φ_apply (φ : N →ₗ[K] A) (k : ℕ) (x : N) (w : ⋀[K]^k N) :
    Φ φ k x w = φ x ⊗ₜ[K] w - (2⁻¹ : K) • ((1 : A) ⊗ₜ[K] θ k x w) := rfl

/-- `x ↦ (w ↦ Φ x (w₀ ∧ ⋯))`, linear in `x` and alternating in `w`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def F (φ : N →ₗ[K] A) (k : ℕ) : N →ₗ[K] N [⋀^Fin k]→ₗ[K] A ⊗[K] ⋀[K]^k N where
  toFun x := (Φ φ k x).compAlternatingMap (exteriorPower.ιMulti K k)
  map_add' x y := by ext v; simp
  map_smul' c x := by ext v; simp

/-- The differential on `∧^(k+1) N`, the alternatization of `F`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def g (φ : N →ₗ[K] A) (k : ℕ) : ⋀[K]^(k + 1) N →ₗ[K] A ⊗[K] ⋀[K]^k N :=
  exteriorPower.alternatingMapLinearEquiv (altUncurry (F φ k))

/-- `g (v₀ ∧ ⋯ ∧ v_k) = Σᵢ (-1)^i Φ (vᵢ) (v̂ᵢ)`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem g_ιMulti (φ : N →ₗ[K] A) (k : ℕ) (v : Fin (k + 1) → N) :
    g φ k (exteriorPower.ιMulti K (k + 1) v) = ∑ i : Fin (k + 1), (-1 : K) ^ (i : ℕ) •
      Φ φ k (v i) (exteriorPower.ιMulti K k (i.removeNth v)) := by
  rw [g, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, altUncurry_apply]
  rfl

/-- The differential `A ⊗ ∧^(k+1) N → A ⊗ ∧^k N`, `A`-linear for left multiplication,
`d (u ⊗ w) = u • g w`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def d (φ : N →ₗ[K] A) (k : ℕ) :
    A ⊗[K] ⋀[K]^(k + 1) N →ₗ[A] A ⊗[K] ⋀[K]^k N :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton A _ (g φ k))

/-- The value of `d φ k` on `u ⊗ w`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem d_tmul (φ : N →ₗ[K] A) (k : ℕ) (u : A) (w : ⋀[K]^(k + 1) N) :
    d φ k (u ⊗ₜ[K] w) = u • g φ k w := by
  simp [d]

/-- `d (u ⊗ v₀ ∧ ⋯ ∧ v_k) = Σᵢ (-1)^i (Mr (vᵢ) - 2⁻¹ • Θ (vᵢ)) (u ⊗ v̂ᵢ)`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem d_tmul_ιMulti (φ : N →ₗ[K] A) (k : ℕ) (u : A) (v : Fin (k + 1) → N) :
    d φ k (u ⊗ₜ[K] exteriorPower.ιMulti K (k + 1) v) =
      ∑ i : Fin (k + 1), (-1 : K) ^ (i : ℕ) •
        (Mr φ k (v i) (u ⊗ₜ[K] exteriorPower.ιMulti K k (i.removeNth v))
          - (2⁻¹ : K) • Θ k (v i) (u ⊗ₜ[K] exteriorPower.ιMulti K k (i.removeNth v))) := by
  rw [d_tmul, g_ιMulti, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm, Φ_apply, smul_sub, smul_comm u, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, Mr_tmul, Θ_tmul]

/-- Induction on `A ⊗ ∧^k N`: zero, sums and the elements `u ⊗ v₀ ∧ ⋯`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem C_induction' {k : ℕ} {P : A ⊗[K] ⋀[K]^k N → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hι : ∀ (u : A) (v : Fin k → N), P (u ⊗ₜ[K] exteriorPower.ιMulti K k v)) :
    ∀ W, P W := by
  intro W
  induction W using TensorProduct.induction_on with
  | zero => exact h0
  | add a b ha hb => exact hadd a b ha hb
  | tmul u w =>
    have hw : w ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K k (M := N))) := by
      rw [exteriorPower.ιMulti_span]
      exact Submodule.mem_top
    revert u
    refine Submodule.span_induction (p := fun w _ => ∀ u : A, P (u ⊗ₜ[K] w)) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v, rfl⟩ u
      exact hι u v
    · intro u
      rw [TensorProduct.tmul_zero]
      exact h0
    · intro a b _ _ ha hb u
      rw [TensorProduct.tmul_add]
      exact hadd _ _ (ha u) (hb u)
    · intro c a _ ha u
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      exact ha (c • u)

/-- `u ⊗ ιMulti (Fin.cons x v) = E x (u ⊗ ιMulti v)`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem tmul_ιMulti_cons (k : ℕ) (x : N) (u : A) (v : Fin k → N) :
    u ⊗ₜ[K] exteriorPower.ιMulti K (k + 1) (Fin.cons x v)
      = E k x (u ⊗ₜ[K] exteriorPower.ιMulti K k v) := by
  rw [E_tmul, eL_ιMulti]

/-- Induction on `A ⊗ ∧^(k+1) N`: zero, sums and the elements `E x W`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem C_induction {k : ℕ} {P : A ⊗[K] ⋀[K]^(k + 1) N → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hE : ∀ (x : N) (W : A ⊗[K] ⋀[K]^k N), P (E k x W)) :
    ∀ W, P W := by
  refine C_induction' h0 hadd fun u v => ?_
  rw [← Fin.cons_self_tail v, tmul_ιMulti_cons]
  exact hE _ _

/-- `Θ x = 0` on `A ⊗ ∧^0 N`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Θ_zero (x : N) (W : A ⊗[K] ⋀[K]^0 N) : Θ 0 x W = 0 := by
  simp [Θ, θ_zero]

/-- `Mr y` commutes with `E x`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Mr_E (φ : N →ₗ[K] A) (k : ℕ) (y x : N) (V : A ⊗[K] ⋀[K]^k N) :
    Mr φ (k + 1) y (E k x V) = E k x (Mr φ k y V) := by
  induction V using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u w => rfl

/-- `Θ y (E x V) = E [y, x] V + E x (Θ y V)`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Θ_E (k : ℕ) (y x : N) (V : A ⊗[K] ⋀[K]^k N) :
    Θ (k + 1) y (E k x V) = E k ⁅y, x⁆ V + E k x (Θ k y V) := by
  induction V using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | tmul u w => simp only [E_tmul, Θ_tmul, θ_eL, TensorProduct.tmul_add]

/-- `Mr x` commutes with `Θ y`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Mr_Θ (φ : N →ₗ[K] A) (k : ℕ) (x y : N) (V : A ⊗[K] ⋀[K]^k N) :
    Mr φ k x (Θ k y V) = Θ k y (Mr φ k x V) := by
  induction V using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u w => rfl

/-- `Mr x Mr y = Mr y Mr x - Mr [x, y]`, from `φ [x, y] = φ x φ y - φ y φ x`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Mr_Mr (φ : N →ₗ[K] A) (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (k : ℕ) (x y : N)
    (V : A ⊗[K] ⋀[K]^k N) :
    Mr φ k x (Mr φ k y V) = Mr φ k y (Mr φ k x V) - Mr φ k ⁅x, y⁆ V := by
  induction V using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | tmul u w =>
    simp only [Mr_tmul, hφ, mul_sub, TensorProduct.sub_tmul, mul_assoc]
    abel

/-- `Θ x Θ y = Θ y Θ x + Θ [x, y]`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Θ_Θ (k : ℕ) (x y : N) (V : A ⊗[K] ⋀[K]^k N) :
    Θ k x (Θ k y V) = Θ k y (Θ k x V) + Θ k ⁅x, y⁆ V := by
  induction V using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | tmul u w => simp only [Θ_tmul, θ_comm k x y w, TensorProduct.tmul_add]

/-- `Rop x (E y W) = E y (Rop x W) - E [x, y] W`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Rop_E (φ : N →ₗ[K] A) (k : ℕ) (x y : N) (W : A ⊗[K] ⋀[K]^k N) :
    Rop φ (k + 1) x (E k y W) = E k y (Rop φ k x W) - E k ⁅x, y⁆ W := by
  simp only [Rop_apply, Mr_E, Θ_E, map_sub]
  abel

/-- `Rop x Rop y = Rop y Rop x - Rop [x, y]`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Rop_comm (φ : N →ₗ[K] A) (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (k : ℕ)
    (x y : N) (W : A ⊗[K] ⋀[K]^k N) :
    Rop φ k x (Rop φ k y W) = Rop φ k y (Rop φ k x W) - Rop φ k ⁅x, y⁆ W := by
  simp only [Rop_apply, map_sub, Mr_Mr φ hφ k x y W, Θ_Θ k x y W, Mr_Θ]
  abel

/-- `E (-z) = -E z`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem E_neg (k : ℕ) (z : N) (V : A ⊗[K] ⋀[K]^k N) : E k (-z) V = -E k z V := by
  simp [E]

/-- The operator `Ψ y = Mr y - 2⁻¹ • Θ y`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def Ψ (φ : N →ₗ[K] A) (k : ℕ) (y : N) :
    A ⊗[K] ⋀[K]^k N →ₗ[K] A ⊗[K] ⋀[K]^k N :=
  Mr φ k y - (2⁻¹ : K) • Θ k y

/-- The value of `Ψ φ k y`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Ψ_apply (φ : N →ₗ[K] A) (k : ℕ) (y : N) (W : A ⊗[K] ⋀[K]^k N) :
    Ψ φ k y W = Mr φ k y W - (2⁻¹ : K) • Θ k y W := rfl

/-- `d_tmul_ιMulti` written with `Ψ`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem d_tmul_ιMulti' (φ : N →ₗ[K] A) (k : ℕ) (u : A) (v : Fin (k + 1) → N) :
    d φ k (u ⊗ₜ[K] exteriorPower.ιMulti K (k + 1) v) =
      ∑ i : Fin (k + 1), (-1 : K) ^ (i : ℕ) •
        Ψ φ k (v i) (u ⊗ₜ[K] exteriorPower.ιMulti K k (i.removeNth v)) :=
  d_tmul_ιMulti φ k u v

/-- `Ψ y (E x V) = E x (Ψ y V) + 2⁻¹ • E [x, y] V`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Ψ_E (φ : N →ₗ[K] A) (k : ℕ) (y x : N) (V : A ⊗[K] ⋀[K]^k N) :
    Ψ φ (k + 1) y (E k x V) = E k x (Ψ φ k y V) + (2⁻¹ : K) • E k ⁅x, y⁆ V := by
  rw [Ψ_apply, Ψ_apply, Mr_E, Θ_E, ← lie_skew y x, E_neg, map_sub, map_smul, smul_add, smul_neg]
  abel

/-- `Θ x (u ⊗ w₀ ∧ ⋯ ∧ w_k) = Σⱼ (-1)^j E [x, wⱼ] (u ⊗ ŵⱼ)`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem Θ_succ_tmul_ιMulti (k : ℕ) (x : N) (u : A) (w : Fin (k + 1) → N) :
    Θ (k + 1) x (u ⊗ₜ[K] exteriorPower.ιMulti K (k + 1) w) =
      ∑ j : Fin (k + 1), (-1 : K) ^ (j : ℕ) •
        E k ⁅x, w j⁆ (u ⊗ₜ[K] exteriorPower.ιMulti K k (j.removeNth w)) := by
  rw [Θ_tmul, θ_succ_ιMulti, TensorProduct.tmul_sum]
  simp only [TensorProduct.tmul_smul, E_tmul]

/-- `d (E x W) = Rop x W` in degree `0`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem d_zero_E (φ : N →ₗ[K] A) (x : N) (W : A ⊗[K] ⋀[K]^0 N) :
    d φ 0 (E 0 x W) = Rop φ 0 x W := by
  refine C_induction' (P := fun W => d φ 0 (E 0 x W) = Rop φ 0 x W) ?_ ?_ ?_ W
  · simp
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro u v
    rw [← tmul_ιMulti_cons, d_tmul_ιMulti', Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero, one_smul,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Ψ_apply, Rop_apply, Θ_zero, smul_zero]

/-- Two halves of `c` make `c` when `2 ≠ 0`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem half_aux {M : Type*} [AddCommGroup M] [Module K M] (h2 : (2 : K) ≠ 0) (a c s : M) :
    a - (2⁻¹ : K) • c + (-s - (2⁻¹ : K) • c) = a - c - s := by
  have h : (2⁻¹ : K) • c + (2⁻¹ : K) • c = c := by
    rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
  calc a - (2⁻¹ : K) • c + (-s - (2⁻¹ : K) • c)
      = a - ((2⁻¹ : K) • c + (2⁻¹ : K) • c) - s := by abel
    _ = a - c - s := by rw [h]

/-- `d (E x W) = Rop x W - E x (d W)` when `2 ≠ 0`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem d_succ_E (φ : N →ₗ[K] A) (h2 : (2 : K) ≠ 0) (k : ℕ) (x : N)
    (W : A ⊗[K] ⋀[K]^(k + 1) N) :
    d φ (k + 1) (E (k + 1) x W) = Rop φ (k + 1) x W - E k x (d φ k W) := by
  refine C_induction'
    (P := fun W => d φ (k + 1) (E (k + 1) x W) = Rop φ (k + 1) x W - E k x (d φ k W)) ?_ ?_ ?_ W
  · simp
  · intro a b ha hb
    simp only [map_add, ha, hb]
    abel
  · intro u w
    rw [← tmul_ιMulti_cons, d_tmul_ιMulti', Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.removeNth_zero, Fin.tail_cons,
      removeNth_succ_cons, Fin.val_zero, Fin.val_succ, pow_zero, one_smul, tmul_ιMulti_cons, Ψ_E]
    have hS : ∑ j : Fin (k + 1), (-1 : K) ^ ((j : ℕ) + 1) •
          (E k x (Ψ φ k (w j) (u ⊗ₜ[K] exteriorPower.ιMulti K k (j.removeNth w))) +
            (2⁻¹ : K) • E k ⁅x, w j⁆ (u ⊗ₜ[K] exteriorPower.ιMulti K k (j.removeNth w)))
        = -∑ j : Fin (k + 1), (-1 : K) ^ (j : ℕ) •
              E k x (Ψ φ k (w j) (u ⊗ₜ[K] exteriorPower.ιMulti K k (j.removeNth w)))
          - (2⁻¹ : K) • ∑ j : Fin (k + 1), (-1 : K) ^ (j : ℕ) •
              E k ⁅x, w j⁆ (u ⊗ₜ[K] exteriorPower.ιMulti K k (j.removeNth w)) := by
      simp only [pow_succ, mul_neg, mul_one, neg_smul, smul_add, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.smul_sum, smul_comm (2⁻¹ : K)]
      abel
    rw [hS, d_tmul_ιMulti', map_sum, Rop_apply, Ψ_apply, Θ_succ_tmul_ιMulti]
    simp only [map_smul]
    exact half_aux h2 _ _ _

/-- The differential commutes with every `Rop x` when `2 ≠ 0`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem d_Rop (φ : N →ₗ[K] A) (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (h2 : (2 : K) ≠ 0)
    (k : ℕ) (x : N) (W : A ⊗[K] ⋀[K]^(k + 1) N) :
    d φ k (Rop φ (k + 1) x W) = Rop φ k x (d φ k W) := by
  induction k generalizing x with
  | zero =>
    refine C_induction
      (P := fun W => d φ 0 (Rop φ (0 + 1) x W) = Rop φ 0 x (d φ 0 W)) ?_ ?_ ?_ W
    · simp
    · intro a b ha hb
      simp only [map_add, ha, hb]
    · intro y V
      rw [Rop_E, map_sub, d_zero_E, d_zero_E, d_zero_E, Rop_comm φ hφ 0 x y V]
  | succ k ih =>
    refine C_induction
      (P := fun W => d φ (k + 1) (Rop φ (k + 1 + 1) x W) = Rop φ (k + 1) x (d φ (k + 1) W))
      ?_ ?_ ?_ W
    · simp
    · intro a b ha hb
      simp only [map_add, ha, hb]
    · intro y V
      rw [Rop_E, map_sub, d_succ_E φ h2, d_succ_E φ h2, d_succ_E φ h2, ih, map_sub, Rop_E,
        Rop_comm φ hφ (k + 1) x y V]
      abel

/-- The differential squares to zero when `2 ≠ 0`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem d_d (φ : N →ₗ[K] A) (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (h2 : (2 : K) ≠ 0)
    (k : ℕ) (W : A ⊗[K] ⋀[K]^(k + 1 + 1) N) :
    d φ k (d φ (k + 1) W) = 0 := by
  induction k with
  | zero =>
    refine C_induction (P := fun W => d φ 0 (d φ (0 + 1) W) = 0) ?_ ?_ ?_ W
    · simp
    · intro a b ha hb
      simp only [map_add, ha, hb, add_zero]
    · intro x V
      rw [d_succ_E φ h2, map_sub, d_zero_E, d_Rop φ hφ h2, sub_self]
  | succ k ih =>
    refine C_induction (P := fun W => d φ (k + 1) (d φ (k + 1 + 1) W) = 0) ?_ ?_ ?_ W
    · simp
    · intro a b ha hb
      simp only [map_add, ha, hb, add_zero]
    · intro x V
      rw [d_succ_E φ h2, map_sub, d_succ_E φ h2, d_Rop φ hφ h2, ih, map_zero, sub_zero, sub_self]

/-- The value of `d φ 0` on `u ⊗ v₀`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem d_zero_formula (φ : N →ₗ[K] A) (u : A) (v : Fin 1 → N) :
    d φ 0 (u ⊗ₜ[K] exteriorPower.ιMulti K 1 v)
      = (u * φ (v 0)) ⊗ₜ[K] exteriorPower.ιMulti K 0 0 := by
  have hv : (0 : Fin 1).removeNth v = 0 := Subsingleton.elim _ _
  rw [d_tmul_ιMulti, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, hv, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, Mr_tmul, Θ_zero, smul_zero, sub_zero]

/-- A double alternating sum of a family antisymmetric in its pair of indices is `-2` times
the sum over the pairs `i < j`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem halving {M : Type*} [AddCommGroup M] [Module K M] {n : ℕ}
    (X : Fin (n + 2) → Fin (n + 1) → M)
    (hX : ∀ i j : Fin (n + 1), i ≤ j → X j.succ i = -X i.castSucc j) :
    ∑ i : Fin (n + 2), (-1 : K) ^ (i : ℕ) • ∑ j : Fin (n + 1), (-1 : K) ^ (j : ℕ) • X i j
      = -((2 : K) • ∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
          if i < i.succAbove j then (-1 : K) ^ ((i : ℕ) + (i.succAbove j : ℕ)) • X i j else 0) := by
  simp only [Finset.smul_sum]
  rw [Fin.sum_sum_eq_sum_triangle_add, Fin.sum_sum_eq_sum_triangle_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≤ j := Finset.mem_Ici.mp hj
  have h1 : i.castSucc.succAbove j = j.succ :=
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hij)
  have h3 : i.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hij
  have h2 : j.succ.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ h3
  have h4 : ¬ j.succ < i.castSucc := not_lt.mpr h3.le
  rw [h1, h2, if_pos h3, if_neg h4, hX i j hij]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, pow_add, mul_neg, mul_one, neg_smul,
    smul_neg, smul_smul]
  module

/-- The value of `d φ (k + 1)` on `u ⊗ v₀ ∧ ⋯ ∧ v_{k+1}` when `2 ≠ 0`: the two sums of the
printed formula.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem d_succ_formula (φ : N →ₗ[K] A) (h2 : (2 : K) ≠ 0) (k : ℕ) (u : A)
    (v : Fin (k + 2) → N) :
    d φ (k + 1) (u ⊗ₜ[K] exteriorPower.ιMulti K (k + 2) v) =
      (∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) •
        ((u * φ (v i)) ⊗ₜ[K] exteriorPower.ιMulti K (k + 1) (i.removeNth v))) +
      ∑ i : Fin (k + 2), ∑ j : Fin (k + 1), if i < i.succAbove j then
        (-1 : K) ^ ((i : ℕ) + (i.succAbove j : ℕ)) • (u ⊗ₜ[K] exteriorPower.ιMulti K (k + 1)
          (Fin.cons ⁅v i, v (i.succAbove j)⁆ (j.removeNth (i.removeNth v)))) else 0 := by
  have key := halving (K := K)
    (fun (i : Fin (k + 2)) (j : Fin (k + 1)) =>
      E k ⁅v i, v (i.succAbove j)⁆ (u ⊗ₜ[K] exteriorPower.ιMulti K k (j.removeNth (i.removeNth v))))
    (by
      intro i j hij
      have h3 : i.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hij
      have h1 : i.castSucc.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hij)
      have h2 : j.succ.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ h3
      have h5 : i.predAbove j.succ = j := by
        rw [Fin.predAbove_of_castSucc_lt _ _ h3, Fin.pred_succ]
      rw [Fin.removeNth_removeNth_eq_swap, h1, h2, h5, ← lie_skew, E_neg])
  have hΘ : ∀ i : Fin (k + 2),
      Θ (k + 1) (v i) (u ⊗ₜ[K] exteriorPower.ιMulti K (k + 1) (i.removeNth v)) =
        ∑ j : Fin (k + 1), (-1 : K) ^ (j : ℕ) • E k ⁅v i, v (i.succAbove j)⁆
          (u ⊗ₜ[K] exteriorPower.ιMulti K k (j.removeNth (i.removeNth v))) :=
    fun i => Θ_succ_tmul_ιMulti k (v i) u (i.removeNth v)
  rw [d_tmul_ιMulti]
  simp only [smul_sub, Finset.sum_sub_distrib, Mr_tmul]
  rw [sub_eq_add_neg]
  congr 1
  simp only [hΘ, tmul_ιMulti_cons, smul_comm _ (2⁻¹ : K), ← Finset.smul_sum]
  rw [key, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ h2, one_smul]

end CE

section Final

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

/-- The composite `𝔫 → L → U(L)` as a linear map.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def φ𝔫 (𝔫 : LieSubalgebra K L) : 𝔫 →ₗ[K] UniversalEnvelopingAlgebra K L where
  toFun x := UniversalEnvelopingAlgebra.ι K (x : L)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- `φ𝔫 [x, y] = φ𝔫 x φ𝔫 y - φ𝔫 y φ𝔫 x`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem φ𝔫_lie (𝔫 : LieSubalgebra K L) (x y : 𝔫) :
    φ𝔫 𝔫 ⁅x, y⁆ = φ𝔫 𝔫 x * φ𝔫 𝔫 y - φ𝔫 𝔫 y * φ𝔫 𝔫 x := by
  have h := @LieHom.map_lie K L (UniversalEnvelopingAlgebra K L) _ _ _ LieRing.ofAssociativeRing
    LieAlgebra.ofAssociativeAlgebra (UniversalEnvelopingAlgebra.ι K) (x : L) (y : L)
  rw [LieRing.of_associative_ring_bracket] at h
  show UniversalEnvelopingAlgebra.ι K ((⁅x, y⁆ : 𝔫) : L) = _
  rw [LieSubalgebra.coe_bracket, h]
  rfl

end Final

end KoszulTypeComplex

open CategoryTheory Limits
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] {L : Type u} [LieRing L] [LieAlgebra K L]

/-- The Verma module `U(𝔤) ⊗_{U(𝔟)} K_χ = U(𝔤) ⧸ U(𝔤)·{x - χ(x) : x ∈ 𝔟}` of a character `χ` of `𝔟`
(Miličić's `M(λ)`: `χ = λ - ρ` on `𝔥`, `0` on `𝔫`).
See more: milicic-localization-book, p. 96, unnumbered.
Catalogue: rt-def-dual-verma-module. -/
abbrev inducedCharacterModule (𝔟 : LieSubalgebra K L) (χ : LieAlgebra.LieCharacter K 𝔟) : Type u :=
  UniversalEnvelopingAlgebra K L ⧸ Submodule.span (UniversalEnvelopingAlgebra K L)
    (Set.range fun x : 𝔟 ↦ ι K (x : L) - algebraMap K _ (χ x))

/-- The induced module `U(𝔤) ⊗_{U(𝔭)} E = (U(𝔤) ⊗_K E) ⧸ ⟨x ⊗ e - 1 ⊗ ρ(x) e : x ∈ 𝔭⟩`.
See more: milicic-localization-book, §2, unnumbered, p. 121.
Catalogue: rt-con-dual-generalized-verma-module. -/
abbrev inducedModule (𝔭 : LieSubalgebra K L) {E : Type u} [AddCommGroup E] [Module K E]
    (ρ : 𝔭 →ₗ⁅K⁆ Module.End K E) : Type u :=
  (UniversalEnvelopingAlgebra K L ⊗[K] E) ⧸ Submodule.span (UniversalEnvelopingAlgebra K L)
    (Set.range fun p : 𝔭 × E ↦
      ι K (p.1 : L) ⊗ₜ[K] p.2 - (1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] ρ p.1 p.2)

variable (σ : L →ₗ⁅K⁆ L) (V : Type u) [AddCommGroup V] [Module K V]
  [Module (UniversalEnvelopingAlgebra K L) V] [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]

variable (K) (B : Type u) [LieRing B] [LieAlgebra K B] (N : LieIdeal K B)

/-- The coinvariants functor `V ↦ V ⧸ 𝔫 V` on `U(𝔟)`-modules, for an ideal `𝔫` of `𝔟`. The values
are `U(𝔟)`-modules on which `𝔫` acts trivially, i.e. `𝔟/𝔫`-modules (`𝔥 = 𝔟_x/𝔫_x` in the source);
for `𝔫 = 𝔟` this is `V ↦ K ⊗_{U(𝔫)} V`.
See more: milicic-localization-book, p. 90, unnumbered.
Catalogue: rt-def-lie-algebra-homology. -/
def coinvariantsFunctor :
    ModuleCat.{u} (UniversalEnvelopingAlgebra K B) ⥤
      ModuleCat.{u} (UniversalEnvelopingAlgebra K B) where
  obj V := ModuleCat.of _ (V ⧸ Submodule.span (UniversalEnvelopingAlgebra K B)
    (Set.range fun p : N × V ↦ ι K (p.1 : B) • p.2))
  map {V W} f := ModuleCat.ofHom (Submodule.mapQ _ _ f.hom (Submodule.span_le.2 (by
    rintro _ ⟨⟨x, v⟩, rfl⟩
    exact Submodule.subset_span ⟨(x, f.hom v), (map_smul f.hom _ v).symm⟩)))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The coinvariants functor is additive.
See more: milicic-localization-book, p. 90, unnumbered.
Catalogue: rt-def-lie-algebra-homology. -/
instance : (coinvariantsFunctor K B N).Additive where
  map_add := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

/-- `𝔫`-homology `H_p(𝔫, V)` of a `U(𝔟)`-module `V`, for an ideal `𝔫` of `𝔟`: the `p`-th left
derived functor of coinvariants in `U(𝔟)`-modules, so a `𝔟/𝔫 = 𝔥`-module; as a vector space it is
`Tor_p^{U(𝔫)}(K, V)` (`U(𝔟)` is free over `U(𝔫)`).
See more: milicic-localization-book, p. 90, unnumbered.
Catalogue: rt-def-lie-algebra-homology. -/
noncomputable def lieHomology (p : ℕ) :
    ModuleCat.{u} (UniversalEnvelopingAlgebra K B) ⥤
      ModuleCat.{u} (UniversalEnvelopingAlgebra K B) :=
  (coinvariantsFunctor K B N).leftDerived p

end UniversalEnvelopingAlgebra

namespace LieSubalgebra

open UniversalEnvelopingAlgebra

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

/-- The differential `C^{-(k+1)} → C^{-k}` of the Koszul-type complex `C^{-k} = U(𝔤) ⊗ ∧^k 𝔫`,
`U(𝔤)`-linear for left multiplication. The source prints
`d(u ⊗ v₁ ∧ v₂ ∧ ⋯ ∧ v_k) = Σ_{i=1}^{k} (-1)^{i+1} u vᵢ ⊗ v₁ ∧ v₂ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ v_k
+ Σ_{1≤i<j≤k} (-1)^{i+j} u ⊗ [vᵢ, vⱼ] ∧ v₁ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ v̂ⱼ ∧ ⋯ ∧ v_k`
and asserts that this is well defined and that `d² = 0`. Here the printed values are
`koszulDifferential_zero` and `koszulDifferential_succ` (indices from `0`, so `(-1)^{i+1}` reads
`(-1)^i`; the parity of `i + j` is unchanged) and `d² = 0` is `koszulDifferential_comp`.
Regime: `2 ≠ 0` in `K` (`[NeZero (2 : K)]`). The map is defined by
`u ⊗ v₀ ∧ ⋯ ∧ v_k ↦ Σᵢ (-1)^i (u vᵢ ⊗ wᵢ - 2⁻¹ • (u ⊗ θ(vᵢ) wᵢ))`, `wᵢ = v₀ ∧ ⋯ v̂ᵢ ⋯ ∧ v_k`,
`θ(x)` the action of `x` on `∧^k 𝔫` by the bracket; it has the printed values because `2` is
invertible. Characteristic `2` is not covered. The source's own hypotheses (p. 17): `𝔤` is a
complex semisimple Lie algebra, `X` its flag variety, `𝔫°` the sheaf of local sections of the
bundle of nilpotent radicals of the Borel subalgebras.
Differences from the source. (1) The source's `C^·` is a complex of sheaves
`𝒰° ⊗_{𝒪_X} ∧𝔫°` on `X`; here only `U(𝔤) ⊗_K ∧^k 𝔫` for one Lie subalgebra `𝔫` (the fibre at
a point of `X`). The sheaf complex, the second `𝔤`-action `κ` and the `G`-action (the
`(𝔤 × 𝔤, G)`-module structure) are not formalised: the flag variety and its sheaves are outside
Mathlib. (2) Wider parameters: any field `K` with `2 ≠ 0`, any Lie algebra `L` over `K`, any Lie
subalgebra `𝔫`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §6,
unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def koszulDifferential [NeZero (2 : K)] (𝔫 : LieSubalgebra K L) (k : ℕ) :
    UniversalEnvelopingAlgebra K L ⊗[K] ⋀[K]^(k + 1) 𝔫 →ₗ[UniversalEnvelopingAlgebra K L]
      UniversalEnvelopingAlgebra K L ⊗[K] ⋀[K]^k 𝔫 :=
  KoszulTypeComplex.d (KoszulTypeComplex.φ𝔫 𝔫) k

/-- The printed value of the differential in the lowest degree: `d(u ⊗ v₁) = u v₁ ⊗ 1` (the
second sum is empty).
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem koszulDifferential_zero [NeZero (2 : K)] (𝔫 : LieSubalgebra K L)
    (u : UniversalEnvelopingAlgebra K L) (v : Fin 1 → 𝔫) :
    koszulDifferential 𝔫 0 (u ⊗ₜ exteriorPower.ιMulti K 1 v) =
      (u * ι K (v 0 : L)) ⊗ₜ exteriorPower.ιMulti K 0 0 :=
  KoszulTypeComplex.d_zero_formula (KoszulTypeComplex.φ𝔫 𝔫) u v

/-- The printed value of the differential on `u ⊗ v₀ ∧ ⋯ ∧ v_{k+1}`: the two printed sums, indices
from `0`, the bracket `[vᵢ, vⱼ]` (`i < j`) put first.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem koszulDifferential_succ [NeZero (2 : K)] (𝔫 : LieSubalgebra K L) (k : ℕ)
    (u : UniversalEnvelopingAlgebra K L) (v : Fin (k + 2) → 𝔫) :
    koszulDifferential 𝔫 (k + 1) (u ⊗ₜ exteriorPower.ιMulti K (k + 2) v) =
      (∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) •
        ((u * ι K (v i : L)) ⊗ₜ exteriorPower.ιMulti K (k + 1) (i.removeNth v))) +
      ∑ i : Fin (k + 2), ∑ j : Fin (k + 1), if i < i.succAbove j then
        (-1 : K) ^ ((i : ℕ) + (i.succAbove j : ℕ)) • (u ⊗ₜ exteriorPower.ιMulti K (k + 1)
          (Fin.cons ⁅v i, v (i.succAbove j)⁆ (j.removeNth (i.removeNth v)))) else 0 :=
  KoszulTypeComplex.d_succ_formula (KoszulTypeComplex.φ𝔫 𝔫) (NeZero.ne (2 : K)) k u v

/-- The differential of the Koszul-type complex squares to zero: `d² = 0`.
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
theorem koszulDifferential_comp [NeZero (2 : K)] (𝔫 : LieSubalgebra K L) (k : ℕ) :
    koszulDifferential 𝔫 k ∘ₗ koszulDifferential 𝔫 (k + 1) = 0 :=
  LinearMap.ext fun W ↦ KoszulTypeComplex.d_d (KoszulTypeComplex.φ𝔫 𝔫)
    (KoszulTypeComplex.φ𝔫_lie 𝔫) (NeZero.ne (2 : K)) k W

/-- The chain complex `⋯ → C^{-1} → C^0` of `U(𝔤)`-modules (homological degree `k` is `C^{-k}`),
with the differential `koszulDifferential`; in the regime `2 ≠ 0`, and for one Lie subalgebra only
(see `koszulDifferential` for the differences from the source's complex of sheaves).
See more: milicic-localization-book, §6, unnumbered, prose construction before Lemma 6.2.
Catalogue: rt-con-koszul-type-complex-c-dot-u-degree-tensor-wedge-n-degree. -/
noncomputable def koszulTypeComplex [NeZero (2 : K)] (𝔫 : LieSubalgebra K L) :
    ChainComplex (ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of _ (UniversalEnvelopingAlgebra K L ⊗[K] ⋀[K]^k 𝔫))
    (fun k ↦ ModuleCat.ofHom (koszulDifferential 𝔫 k))
    (fun k ↦ ModuleCat.hom_ext (koszulDifferential_comp 𝔫 k))

end LieSubalgebra

namespace CochainComplex

variable (C : Type u₁) [Category.{v₁} C]

/-- Bounded-above complexes: `K^i = 0` for `i ≫ 0`.
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
protected def minus [HasZeroMorphisms C] : ObjectProperty (CochainComplex C ℤ) :=
  fun K ↦ ∃ n : ℤ, K.IsStrictlyLE n

/-- The category of bounded-above complexes.
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
abbrev Minus [HasZeroMorphisms C] := (CochainComplex.minus C).FullSubcategory

/-- Quasi-isomorphisms of bounded-above complexes; `D^-(C)` is the localization at them.
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
def Minus.quasiIso [HasZeroMorphisms C] [CategoryWithHomology C] : MorphismProperty (Minus C) :=
  (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).inverseImage (CochainComplex.minus C).ι

/-- The canonical functor `D^-(C) ⥤ D(C)`, induced by the inclusion of bounded-above complexes
into all complexes (quasi-isomorphisms become isomorphisms in `D(C)`).
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
noncomputable def Minus.toDerivedCategory [Abelian C] [HasDerivedCategory.{w} C] :
    (Minus.quasiIso C).Localization ⥤ DerivedCategory C :=
  Localization.lift (W := Minus.quasiIso C) ((CochainComplex.minus C).ι ⋙ DerivedCategory.Q)
    (fun _ _ _ hf ↦ Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) _ hf) (Minus.quasiIso C).Q

end CochainComplex

/-- `F` applied termwise to a bounded-above complex, then taken to `D(B)`.
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
noncomputable def CategoryTheory.Functor.mapMinusQ {A : Type u₁} [Category.{v₁} A] [Abelian A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w} B] (F : A ⥤ B)
    [F.Additive] : CochainComplex.Minus A ⥤ DerivedCategory B :=
  (CochainComplex.minus A).ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- `F` applied termwise to a bounded-above complex, as a bounded-above complex (the dual of
Mathlib's `Functor.mapCochainComplexPlus`).
See more: milicic-localization-book, §3, unnumbered (p. 49, prose after Lemma 3.4).
Catalogue: rt-con-derived-intertwining-functor. -/
def CategoryTheory.Functor.mapMinus {A : Type u₁} [Category.{v₁} A] [HasZeroMorphisms A]
    {B : Type u₂} [Category.{v₂} B] [HasZeroMorphisms B] (F : A ⥤ B) [F.PreservesZeroMorphisms] :
    CochainComplex.Minus A ⥤ CochainComplex.Minus B :=
  ObjectProperty.lift _ ((CochainComplex.minus A).ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
    fun K ↦ by
      obtain ⟨n, hn⟩ := K.2
      exact ⟨n, by dsimp; infer_instance⟩
