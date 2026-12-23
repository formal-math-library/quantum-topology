/-
Tests for the full twist of the first strands.
-/
import Canon.BraidRep.Basic.Sanity
import Canon.Published3.Braid.JucysMurphy.Sanity
import Canon.Published3.Braid.PrefixTwist

/-!
# Tests for the full twist of the first strands

* The full twist of all strands is the square of Garside's half twist; that of at most one strand is
  trivial, and that of the first two strands is `σ₀²`.
* The next strand runs around the first `m` ones. There are `m (m - 1)` crossings, the braid is pure
  and it commutes with the crossings of the first `m` strands.
* The full twist of the first two factors is the square of the braiding of these factors.
* In a symmetric monoidal category the action on the tensor powers is trivial. On the graded line of
  degree one with the braiding `2` the full twist of the first `m` factors is `2 ^ (m (m - 1))`.
-/

namespace Published3.PrefixTwistSanity

open Published3.Braid _root_.Braid _root_.Braid.BraidGroup CategoryTheory BraidSanity

/-- The full twist of all the strands is the square of the half twist. -/
theorem prefixTwist_self (n : ℕ) : prefixTwist n n = garside n ^ 2 := by
  rw [garside_sq_eq_prod, prefixTwist, List.ofFn_eq_map, List.take_of_length_le]
  rw [List.length_finRange]

/-- No strand is twisted. -/
theorem prefixTwist_zero (n : ℕ) : prefixTwist n 0 = 1 :=
  rfl

/-- The next strand runs once around the first ones. -/
theorem prefixTwist_succ {n : ℕ} (m : Fin n) :
    prefixTwist n (m + 1) = prefixTwist n m * jucysMurphy m := by
  rw [prefixTwist, prefixTwist, List.take_succ_eq_append_getElem (by simp), List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton, List.getElem_finRange]
  rfl

/-- One strand is not twisted. -/
theorem prefixTwist_one (n : ℕ) : prefixTwist n 1 = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := prefixTwist_succ (0 : Fin (n + 1))
    rwa [jucysMurphy_zero, mul_one] at h

/-- Two strands make a full twist, the double crossing. -/
theorem prefixTwist_two (n : ℕ) : prefixTwist (n + 2) 2 = σ (0 : Fin (n + 1)) ^ 2 := by
  have h := prefixTwist_succ (1 : Fin (n + 2))
  have h1 := jucysMurphy_one (n := n + 2) (0 : Fin (n + 1)) rfl
  exact h.trans ((congrArg (· * _) (prefixTwist_one _)).trans ((one_mul _).trans h1))

/-- The twist is a pure braid. -/
theorem prefixTwist_mem_pureBraidGroup (n m : ℕ) : prefixTwist n m ∈ PureBraidGroup n := by
  refine list_prod_mem fun b hb => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
  exact jucysMurphy_mem_pureBraidGroup k

/-- The twist of `m` strands has `m (m - 1)` crossings. -/
theorem exponentSum_prefixTwist {n m : ℕ} (h : m ≤ n) :
    exponentSum n (prefixTwist n m) = Multiplicative.ofAdd ((m : ℤ) * (m - 1)) := by
  induction m with
  | zero => exact map_one _
  | succ m ih =>
    have h1 := prefixTwist_succ (⟨m, h⟩ : Fin n)
    rw [show m + 1 = (⟨m, h⟩ : Fin n) + 1 from rfl, h1, map_mul, ih (by omega),
      exponentSum_jucysMurphy, ← ofAdd_add]
    congr 1
    push_cast
    ring

/-- The twist commutes with the crossings of the twisted strands. -/
theorem commute_prefixTwist_σ {n m : ℕ} (hm : m ≤ n) {i : Fin (n - 1)} (hi : i.val + 1 < m) :
    Commute (prefixTwist n m) (σ i) := by
  -- the strands before the strand `i` do not meet the crossing
  have h0 : ∀ k ≤ i.val, Commute (prefixTwist n k) (σ i) := fun k hk => by
    induction k with
    | zero => exact Commute.one_left _
    | succ k ih =>
      have h1 : ∀ j, 0 ≤ j → j < 0 + k → Commute (σ i) (σNat n j) := fun j _ hj => by
        have h2 := (artinFamily_σNat n).comm (i := j) (j := i) (by omega) (by omega)
        rw [σNat_val] at h2
        exact h2.symm
      have h3 := prefixTwist_succ (⟨k, by omega⟩ : Fin n)
      rw [show k + 1 = (⟨k, by omega⟩ : Fin n) + 1 from rfl, h3]
      exact (ih (by omega)).mul_left
        ((Garside.commute_descRun h1).mul_right (Garside.commute_ascRun h1)).symm
  induction m, (show i.val + 2 ≤ m from hi) using Nat.le_induction with
  | base =>
    set a := jucysMurphy (⟨i, by omega⟩ : Fin n)
    have h1 : prefixTwist n (i + 2) = prefixTwist n i * (a * (σ i * a * σ i)) := by
      rw [← jucysMurphy_succ, ← mul_assoc]
      exact (prefixTwist_succ (⟨i + 1, by omega⟩ : Fin n)).trans
        (congrArg (· * _) (prefixTwist_succ (⟨i, by omega⟩ : Fin n)))
    have h2 : a * (σ i * a * σ i) = σ i * a * σ i * a :=
      jucysMurphy_succ i ▸ commute_jucysMurphy _ _
    rw [h1]
    refine (h0 i le_rfl).mul_left ?_
    rw [Commute, SemiconjBy, h2]
    nth_rw 1 [mul_assoc, ← h2]
    simp only [mul_assoc]
  | succ m h1 ih =>
    rw [show m + 1 = (⟨m, hm⟩ : Fin n) + 1 from rfl, prefixTwist_succ]
    exact (ih (by omega) (by omega)).mul_left (commute_jucysMurphy_σ _ i h1)

open BraidRep MonoidalCategory GradedLines

/-- The full twist of the first two strands acts by the double braiding of the first two factors. -/
theorem prefixTwistAut_two_hom {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (X : C) (n : ℕ) : (prefixTwistAut X (n + 2) 2).hom = (α_ X X (tensorPow X n)).inv ≫
      ((β_ X X).hom ≫ (β_ X X).hom) ▷ tensorPow X n ≫ (α_ X X (tensorPow X n)).hom := by
  have h := rep_σ_zero_hom X n
  rw [prefixTwistAut, prefixTwist_two, map_pow, sq]
  change (rep X (n + 2) (σ (0 : Fin (n + 1)))).hom ≫ (rep X (n + 2) (σ (0 : Fin (n + 1)))).hom = _
  rw [h, comp_whiskerRight]
  simp

/-- In a symmetric monoidal category the twists act trivially. -/
theorem prefixTwistAut_symmetric {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) (n m : ℕ) : prefixTwistAut X n m = 1 := by
  obtain ⟨φ, hφ⟩ := exists_rep_eq_comp_toPerm X n
  rw [prefixTwistAut, hφ, MonoidHom.comp_apply,
    (show toPerm n (prefixTwist n m) = 1 from prefixTwist_mem_pureBraidGroup n m), map_one]

/-- On the graded line of degree one with the braiding `2` the twist of the first `m` factors is the
multiplication by `2 ^ (m (m - 1))`. -/
theorem prefixTwistAut_lines {n m : ℕ} (h : m ≤ n) :
    Lines.autUnit _ (prefixTwistAut (Lines.of (intBichar ratTwo) 1) n m) =
      ratTwo ^ ((m : ℤ) * (m - 1)) := by
  rw [prefixTwistAut, Lines.autUnit_rep, exponentSum_prefixTwist h]
  simp [mul_comm]

end Published3.PrefixTwistSanity
