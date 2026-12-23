/-
Tests for the Hecke algebra as a free module over the algebra on one strand less.
-/
import Canon.Lemmas.Hecke.Reverse
import Canon.Lemmas.Hecke.TowerInjective
import Canon.Published2.HeckeTower.CosetBasis

/-!
# Tests for the Hecke algebra as a free module over the algebra on one strand less

The coset words on three strands are written out, the coordinates are linear over the smaller
algebra, and reversing all products turns them into the normal form with descending last factors.
-/

namespace Published2.HeckeTower.CosetBasisSanity

open HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R) (n : ℕ)

/-- On three strands the coset words are `T₀ T₁`, `T₁` and `1`. -/
theorem cosetWord_three :
    cosetWord a b 2 0 = T a b (n := 3) 0 * T a b (n := 3) 1 ∧
      cosetWord a b 2 1 = T a b (n := 3) 1 ∧ cosetWord a b 2 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (_ * ·) (mul_one _)
  · exact mul_one _
  · rfl

/-- The last coset word is empty. -/
theorem cosetWord_last : cosetWord a b n (Fin.last n) = 1 := by
  rw [cosetWord_eq_cw]
  exact Induced.cw_of_le le_rfl

/-- A coset word is its first generator times the next coset word. -/
theorem cosetWord_castSucc (j : Fin n) :
    cosetWord a b n j.castSucc = T a b (n := n + 1) j * cosetWord a b n j.succ := by
  rw [cosetWord_eq_cw, cosetWord_eq_cw]
  exact (Induced.cw_of_lt j.2).trans (congrArg (· * _) (Induced.gen_of_lt j.2))

/-- The element with the coordinates `x` is `∑ j, T_j ⋯ T_(n-1) x_j`. -/
theorem cosetEquiv_apply (x : Fin (n + 1) → HeckeAlgebraB R a b n) :
    cosetEquiv a b n x = ∑ j, cosetWord a b n j * incl a b (Nat.le_succ n) (x j) :=
  rfl

/-- The coordinates of `1` are `0, …, 0, 1`, and those of the last generator `0, …, 0, 1, 0`. -/
theorem cosetEquiv_symm_apply :
    (cosetEquiv a b n).symm 1 = Pi.single (Fin.last n) 1 ∧
      (cosetEquiv a b (n + 1)).symm (T a b (n := n + 2) (Fin.last n)) =
        Pi.single (Fin.last n).castSucc 1 := by
  have h (m : ℕ) (j : Fin (m + 1)) : cosetEquiv a b m (Pi.single j 1) = cosetWord a b m j := by
    rw [cosetEquiv_apply, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, map_one, mul_one]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, map_zero, mul_zero]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  constructor
  · rw [LinearEquiv.symm_apply_eq, h, cosetWord_last]
  · rw [LinearEquiv.symm_apply_eq, h, cosetWord_castSucc, Fin.succ_last, cosetWord_last, mul_one]

/-- The coordinates are linear over the smaller algebra, acting from the right. -/
theorem cosetEquiv_mul_right (x : Fin (n + 1) → HeckeAlgebraB R a b n) (y : HeckeAlgebraB R a b n) :
    cosetEquiv a b n (fun j => x j * y) = cosetEquiv a b n x * incl a b (Nat.le_succ n) y := by
  rw [cosetEquiv_apply, cosetEquiv_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]

/-- The rank over the ground ring grows from `n` to `n + 1` strands by the factor `n + 1`. -/
theorem finrank_succ [Nontrivial R] :
    Module.finrank R (HeckeAlgebraB R a b (n + 1)) =
      (n + 1) * Module.finrank R (HeckeAlgebraB R a b n) := by
  have := HeckeAlgebraB.free R a b n
  have := HeckeAlgebraB.finite R a b n
  rw [← (cosetEquiv a b n).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The normal form with descending last factors: every element of the Hecke algebra on `n + 1`
strands is `∑ j, x_j T_(n-1) ⋯ T_j` with unique elements `x_j` of the algebra on `n` strands. -/
theorem existsUnique_descending (u : HeckeAlgebraB R a b (n + 1)) :
    ∃! x : Fin (n + 1) → HeckeAlgebraB R a b n,
      u = ∑ j, incl a b (Nat.le_succ n) (x j) * rev a b (cosetWord a b n j) := by
  have h (x : Fin (n + 1) → HeckeAlgebraB R a b n) :
      (u = ∑ j, incl a b (Nat.le_succ n) (x j) * rev a b (cosetWord a b n j)) ↔
        (cosetEquiv a b n).symm (rev a b u) = fun j => rev a b (x j) := by
    rw [LinearEquiv.symm_apply_eq, cosetEquiv_apply]
    constructor
    · rintro rfl
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [rev_mul, rev_rev, rev_incl]
    · intro h
      rw [← rev_rev a b u, h, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [rev_mul, rev_incl, rev_rev]
  simp only [h]
  refine ⟨fun j => rev a b ((cosetEquiv a b n).symm (rev a b u) j), ?_, fun x hx => ?_⟩
  · funext j
    exact (rev_rev a b _).symm
  · funext j
    rw [hx, rev_rev]

/-- On three strands the descending last factors are `T₁ T₀`, `T₁` and `1`. -/
theorem rev_cosetWord_three :
    rev a b (cosetWord a b 2 0) = T a b (n := 3) 1 * T a b (n := 3) 0 ∧
      rev a b (cosetWord a b 2 1) = T a b (n := 3) 1 ∧ rev a b (cosetWord a b 2 2) = 1 := by
  have h := cosetWord_three a b
  rw [h.1, h.2.1, h.2.2, rev_mul]
  exact ⟨congrArg₂ (· * ·) (rev_T a b _) (rev_T a b _), rev_T a b _, rev_one a b⟩

end Published2.HeckeTower.CosetBasisSanity
