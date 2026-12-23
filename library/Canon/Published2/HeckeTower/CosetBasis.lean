/-
The Hecke algebra of type A as a free module over the algebra on one strand less.
-/
import Canon.Lemmas.Hecke.Rank

/-!
# The Hecke algebra as a free module over the algebra on one strand less

The cosets of the symmetric group on `n` letters in the one on `n + 1` letters have the shortest
representatives `s_j s_(j+1) ⋯ s_(n-1)`, one for each `j ≤ n`.  The corresponding products of
generators are a basis of the Hecke algebra on `n + 1` strands as a right module over the one on `n`
strands.

## Main definitions

* `Published2.HeckeTower.cosetWord a b n j`: the product `T_j T_(j+1) ⋯ T_(n-1)`.
* `Published2.HeckeTower.cosetEquiv a b n`: the coordinates with respect to these products.
-/

namespace Published2.HeckeTower

open HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R) (n : ℕ)

/-- The **coset word** `T_j T_(j+1) ⋯ T_(n-1)` in the Hecke algebra on `n + 1` strands, the product
of the generators from the `j`-th to the last one in increasing order.  For `j = n` it is `1`.

See more: birman-brendle-braids-survey p.48
Convention: the last factor of the products (17) of the source, read backwards; the generators are numbered from 0. -/
def cosetWord (j : Fin (n + 1)) : HeckeAlgebraB R a b (n + 1) :=
  (((List.finRange n).filter fun i : Fin n => (j : ℕ) ≤ i).map fun i => T a b (n := n + 1) i).prod

/-- The coset words of this file are those of the library. -/
theorem cosetWord_eq_cw (j : Fin (n + 1)) : cosetWord a b n j = Induced.cw n j := by
  have h : ((List.finRange n).filter fun i : Fin n => (j : ℕ) ≤ i).map (fun i : Fin n => (i : ℕ)) =
      List.range' j (n - j) := by
    have h1 : ((List.finRange n).filter fun i : Fin n => (j : ℕ) ≤ i).map
        (fun i : Fin n => (i : ℕ)) = (List.range n).filter fun i => (j : ℕ) ≤ i := by
      rw [← List.map_coe_finRange_eq_range, List.filter_map]
      rfl
    rw [h1]
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun x y _ _ h h' => absurd h (lt_asymm h'))
      ((List.pairwise_lt_range).filter _) (List.pairwise_lt_range' ..) ?_
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range' ..)).2 ?_
    intro i
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_range'_1]
    omega
  rw [Induced.cw, ← h, List.map_map, cosetWord]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact (Induced.gen_of_lt i.2).symm

/-- The combination `∑ j, T_j T_(j+1) ⋯ T_(n-1) x_j` of the coset words with coefficients `x_j` from
the Hecke algebra on `n` strands, as a linear map of the coefficients. -/
def cosetSum : (Fin (n + 1) → HeckeAlgebraB R a b n) →ₗ[R] HeckeAlgebraB R a b (n + 1) where
  toFun x := ∑ j, cosetWord a b n j * incl a b (Nat.le_succ n) (x j)
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum]

/-- Every element of the Hecke algebra on `n + 1` strands is a combination of the coset words with
unique coefficients. -/
theorem cosetSum_bijective : Function.Bijective (cosetSum a b n) := by
  cases n with
  | zero =>
    have h : ⇑(cosetSum a b 0) = (Induced.equivOfLeOne (le_refl 1)).symm ∘
        Induced.equivOfLeOne (Nat.zero_le 1) ∘ fun x => x 0 := by
      funext x
      obtain ⟨r, hr⟩ := Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) (x 0)
      have h1 : Induced.equivOfLeOne (Nat.zero_le 1) (x 0) = r := by
        rw [hr]
        exact AlgHom.commutes _ r
      rw [Function.comp_apply, Function.comp_apply, h1]
      show ∑ j, cosetWord a b 0 j * incl a b (Nat.le_succ 0) (x j) = algebraMap R _ r
      rw [Fin.sum_univ_one, hr, AlgHom.commutes]
      exact one_mul (algebraMap R (HeckeAlgebraB R a b 1) r)
    rw [h]
    refine (LinearEquiv.bijective _).comp ((LinearEquiv.bijective _).comp ?_)
    exact (Equiv.funUnique (Fin 1) _).bijective
  | succ m =>
    have h : ⇑(cosetSum a b (m + 1)) = ⇑((Induced.M0EquivPi m).symm.trans (Induced.equiv m)) := by
      funext x
      show _ = Induced.Phi m _
      rw [Induced.Phi_apply, Finset.sum_range]
      show ∑ j, cosetWord a b (m + 1) j * incl a b (Nat.le_succ (m + 1)) (x j) = _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cosetWord_eq_cw]
      congr 2
      exact (congrFun ((Induced.M0EquivPi m).apply_symm_apply x) j).symm
    rw [h]
    exact LinearEquiv.bijective _

/-- The Hecke algebra on `n + 1` strands as a **free right module of rank `n + 1`** over the Hecke
algebra on `n` strands: the linear equivalence that sends a family `x` of `n + 1` elements of the
latter to `∑ j, T_j T_(j+1) ⋯ T_(n-1) x_j`.

See more: birman-brendle-braids-survey p.48
Convention: the source's products (17) have the coset word, in decreasing order, as their last factor; reversing all products gives the form used here. -/
noncomputable def cosetEquiv :
    (Fin (n + 1) → HeckeAlgebraB R a b n) ≃ₗ[R] HeckeAlgebraB R a b (n + 1) :=
  LinearEquiv.ofBijective (cosetSum a b n) (cosetSum_bijective a b n)

end Published2.HeckeTower
