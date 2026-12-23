/-
The conditional expectations of the tower of Hecke algebras of type A.
-/
import Canon.Lemmas.Hecke.OcneanuTrace

/-!
# The conditional expectations of the tower of Hecke algebras

The Ocneanu trace of the Hecke algebra on `n + 1` strands is computed one strand at a time: a
linear map to the algebra on `n` strands keeps the elements of the latter and replaces the last
generator by the parameter `z` of the trace.

## Main definitions

* `Published2.HeckeTower.conditionalExpectation a b z n`: this map.

## Main results

* `Published2.HeckeTower.existsUnique_conditionalExpectation`: there is exactly one such map.
-/

namespace Published2.HeckeTower

open HeckeAlgebraB

variable {R : Type*} [CommRing R]

/-- There is exactly one linear map from the Hecke algebra on `n + 1` strands to the one on `n`
strands that is the identity on the latter and sends `x * g * y` to `z * (x * y)` for `x` and `y`
from the latter and the last generator `g` of the former. -/
theorem existsUnique_conditionalExpectation (a b z : R) (n : ℕ) :
    ∃! E : HeckeAlgebraB R a b (n + 1) →ₗ[R] HeckeAlgebraB R a b n,
      (∀ x, E (incl a b (Nat.le_succ n) x) = x) ∧
        ∀ (x y : HeckeAlgebraB R a b n) (i : Fin (n + 1 - 1)), (i : ℕ) + 1 = n →
          E (incl a b (Nat.le_succ n) x * T a b i * incl a b (Nat.le_succ n) y) = z • (x * y) := by
  cases n with
  | zero =>
    refine ⟨(Algebra.linearMap R _).comp (Induced.aug 1 (le_refl 1)).toLinearMap, ⟨fun x => ?_,
      fun _ _ i => i.elim0⟩, fun E hE => LinearMap.ext fun u => ?_⟩
    · obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) x
      simp
    · obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one (le_refl 1) u
      have := hE.1 (algebraMap R _ r)
      rw [AlgHom.commutes] at this
      simp [this]
  | succ m =>
    refine ⟨Induced.eps z m, ⟨Induced.eps_up z m, fun x y i hi => ?_⟩, fun E hE =>
      LinearMap.ext fun u => ?_⟩
    · have h := Induced.eps_mid z m x y
      rw [Induced.gen_of_lt (Nat.lt_succ_self m)] at h
      obtain rfl : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.succ.inj hi)
      exact h
    · induction u using Induced.induction_up with
      | hup x => exact (hE.1 x).trans (Induced.eps_up z m x).symm
      | hmid x y =>
        rw [Induced.eps_mid, Induced.gen_of_lt (Nat.lt_succ_self m)]
        exact hE.2 x y ⟨m, Nat.lt_succ_self m⟩ rfl
      | hadd x y hx hy => rw [map_add, map_add, hx, hy]

/-- The **conditional expectation** `E : H_(n+1) → H_n` with parameter `z` of the tower of Hecke
algebras: the linear map with `E x = x` and `E (x g y) = z x y` for all `x` and `y` of `H_n`, where
`g` is the last generator of `H_(n+1)`.  There is exactly one such map
(`Published2.HeckeTower.existsUnique_conditionalExpectation`).  Composed with the Ocneanu trace of
parameter `z` on `H_n` it gives the one on `H_(n+1)`.

See more: standard textbooks
See more: birman-brendle-braids-survey p.48
Convention: the parameter `z` is the value on the last generator, as for the trace `tr` of the survey; `n ≥ 0`, and for `n = 0`, where there is no generator, it is the identification of two copies of the ground ring. -/
noncomputable def conditionalExpectation (a b z : R) (n : ℕ) :
    HeckeAlgebraB R a b (n + 1) →ₗ[R] HeckeAlgebraB R a b n :=
  Classical.choose (existsUnique_conditionalExpectation a b z n).exists

end Published2.HeckeTower
