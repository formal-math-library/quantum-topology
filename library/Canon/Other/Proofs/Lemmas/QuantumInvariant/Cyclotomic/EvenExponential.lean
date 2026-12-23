import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Exponential sums in a colour

Let `q = v²`. An exponential sum is a combination of the functions `N ↦ q ^ (e N)` of an integer
`N`. It is its value at `j` plus a multiple of `q ^ N - q ^ j`, so over a domain one that vanishes
at given points is a multiple of the product of their factors.

## Main definitions

* `Canon.expSums`: the exponential sums.
* `Canon.cyclotomicProd`: the product `∏_{lo ≤ i < hi} (q ^ i - 1)`.

## Main results

* `Canon.prod_rootFactor_dvd`.
-/

noncomputable section

open Finset

namespace Canon

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The combinations of the functions `N ↦ v ^ (2 e N)`. -/
def expSums : Subalgebra R (ℤ → R) :=
  Algebra.adjoin R (Set.range fun e : ℤ => fun N : ℤ => ((v ^ (2 * e * N) : Rˣ) : R))

lemma zpow_mem_expSums (e : ℤ) : (fun N : ℤ => ((v ^ (2 * e * N) : Rˣ) : R)) ∈ expSums v :=
  Algebra.subset_adjoin ⟨e, rfl⟩

/-- The factor of an exponential sum at a root. -/
def rootFactor (j N : ℤ) : R := ((v ^ (2 * N) : Rˣ) : R) - ((v ^ (2 * j) : Rˣ) : R)

/-- An exponential sum is its value at `j` plus a multiple of the factor at `j`. -/
lemma exists_eq_add_rootFactor_mul {f : ℤ → R} (hf : f ∈ expSums v) (j : ℤ) :
    ∃ g ∈ expSums v, ∀ N, f N = f j + rootFactor v j N * g N := by
  induction hf using Algebra.adjoin_induction with
  | algebraMap r => exact ⟨0, zero_mem _, fun N => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha, ha'⟩ := hf
    obtain ⟨b, hb, hb'⟩ := hg
    exact ⟨a + b, add_mem ha hb, fun N => by simp [ha' N, hb' N]; ring⟩
  | mul f g hf' hg' hf hg =>
    obtain ⟨a, ha, ha'⟩ := hf
    obtain ⟨b, hb, hb'⟩ := hg
    refine ⟨a * g + algebraMap R (ℤ → R) (f j) * b,
      add_mem (mul_mem ha hg') (mul_mem (Subalgebra.algebraMap_mem _ _) hb), fun N => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    linear_combination g N * ha' N + f j * hb' N
  | mem f hf =>
    obtain ⟨e, rfl⟩ := hf
    induction e with
    | zero => exact ⟨0, zero_mem _, fun N => by simp⟩
    | succ e ih =>
      obtain ⟨g, hg, hg'⟩ := ih
      refine ⟨(fun N : ℤ => ((v ^ (2 * 1 * N) : Rˣ) : R)) * g +
        algebraMap R (ℤ → R) ((v ^ (2 * (e : ℤ) * j) : Rˣ) : R),
        add_mem (mul_mem (zpow_mem_expSums v 1) hg) (Subalgebra.algebraMap_mem _ _), fun N => ?_⟩
      have hs : ∀ x : ℤ, ((v ^ (2 * ((e : ℤ) + 1) * x) : Rˣ) : R) =
          ((v ^ (2 * x) : Rˣ) : R) * ((v ^ (2 * (e : ℤ) * x) : Rˣ) : R) := fun x => by
        rw [← Units.val_mul, ← zpow_add]; ring_nf
      simp only [Pi.mul_apply, Pi.add_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, hs, mul_one, rootFactor] at hg' ⊢
      linear_combination ((v ^ (2 * N) : Rˣ) : R) * hg' N
    | pred e ih =>
      obtain ⟨g, hg, hg'⟩ := ih
      refine ⟨(fun N : ℤ => ((v ^ (2 * (-1) * N) : Rˣ) : R)) *
        (g - algebraMap R (ℤ → R) ((v ^ (2 * (-(e : ℤ) - 1) * j) : Rˣ) : R)),
        mul_mem (zpow_mem_expSums v (-1)) (sub_mem hg (Subalgebra.algebraMap_mem _ _)),
        fun N => ?_⟩
      have hs : ∀ x : ℤ, ((v ^ (2 * -(e : ℤ) * x) : Rˣ) : R) =
          ((v ^ (2 * x) : Rˣ) : R) * ((v ^ (2 * (-(e : ℤ) - 1) * x) : Rˣ) : R) := fun x => by
        rw [← Units.val_mul, ← zpow_add]; ring_nf
      have hinv : ((v ^ (2 * (-1) * N) : Rˣ) : R) * ((v ^ (2 * N) : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, ← zpow_add]; simp
      have h := hg' N
      simp only [hs, rootFactor] at h ⊢
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
      linear_combination ((v ^ (2 * (-1) * N) : Rˣ) : R) * h +
        (((v ^ (2 * (-(e : ℤ) - 1) * j) : Rˣ) : R) -
          ((v ^ (2 * (-(e : ℤ) - 1) * N) : Rˣ) : R)) * hinv

/-- The product `∏_{lo ≤ i < hi} (q ^ i - 1)`. -/
def cyclotomicProd (lo hi : ℕ) : R := ∏ i ∈ Ico lo hi, (((v ^ (2 * (i : ℤ)) : Rˣ) : R) - 1)

lemma cyclotomicProd_dvd {lo lo' hi hi' : ℕ} (h : lo' ≤ lo) (h' : hi ≤ hi') :
    (cyclotomicProd v lo hi : R) ∣ cyclotomicProd v lo' hi' :=
  prod_dvd_prod_of_subset _ _ _ (Finset.Ico_subset_Ico h h')

variable {v} [IsDomain R] (hv : ∀ e : ℤ, v ^ e = 1 → e = 0)
include hv

omit [IsDomain R] in
lemma rootFactor_ne_zero {j t : ℤ} (h : j ≠ t) : rootFactor v j t ≠ 0 := fun h0 => h <| by
  have e : v ^ (2 * t) = v ^ (2 * j) := Units.ext (sub_eq_zero.1 h0)
  have := hv (2 * t - 2 * j) (by rw [zpow_sub, e, mul_inv_cancel])
  omega

/-- An exponential sum that vanishes at given points is a multiple of the product of their
factors. -/
lemma prod_rootFactor_dvd {J : Finset ℤ} : ∀ {f : ℤ → R}, f ∈ expSums v → (∀ j ∈ J, f j = 0) →
    ∀ N, ∏ j ∈ J, rootFactor v j N ∣ f N := by
  induction J using Finset.cons_induction with
  | empty => simp
  | cons j J hj ih =>
    intro f hf h0 N
    obtain ⟨g, hg, hg'⟩ := exists_eq_add_rootFactor_mul v hf j
    rw [prod_cons, hg' N, h0 j (mem_cons_self _ _), zero_add]
    refine mul_dvd_mul_left _ (ih hg (fun t ht => ?_) N)
    have h := hg' t
    rw [h0 t (mem_cons_of_mem ht), h0 j (mem_cons_self _ _), zero_add] at h
    exact (mul_eq_zero.1 h.symm).resolve_left
      (rootFactor_ne_zero hv fun e : j = t => hj (e ▸ ht))

end Canon

end
