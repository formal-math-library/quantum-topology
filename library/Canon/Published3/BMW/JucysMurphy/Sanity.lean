/-
Tests for the Jucys–Murphy elements of the Birman–Wenzl–Murakami algebras.
-/
import Canon.Lemmas.BMW.MinusTower
import Canon.Lemmas.Links2.HeckeA.StandardBasis
import Canon.Lemmas.Links3.BMW.HeckeQuotient
import Canon.Lemmas.Links3.BMW.JucysMurphy
import Canon.Published3.BMW.JucysMurphy
import Canon.Published3.Hecke.JucysMurphy.Sanity

/-!
# Tests for the Jucys–Murphy elements of the Birman–Wenzl–Murakami algebras

The values for the first strands, the relation to the braids in which a strand runs around the
strands before it, the commutation of the elements, and their images in the Hecke algebra, which are
the Murphy operators, the additive form of the Jucys–Murphy elements there.
-/

namespace Published3.BWMAlgebra.JucysMurphySanity

open _root_.BWMAlgebra Garside.Perm Published2.HeckeA

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

/-! ### Values -/

/-- There is no strand before the first one. -/
theorem jucysMurphy_first : jucysMurphy lam δ z (0 : Fin (n + 1)) = 0 :=
  rfl

/-- The element of the second of two strands. -/
theorem jucysMurphy_second : jucysMurphy lam δ z (1 : Fin 2) =
    g lam δ z (n := 2) (0 : Fin 1) - ((lam⁻¹ : Rˣ) : R) • e lam δ z (n := 2) (0 : Fin 1) := by
  rw [← (relations lam δ z (n := 2)).g_mul_e]
  change _ * 0 * _ + _ * (1 - _) = _
  rw [mul_zero, zero_mul, zero_add, mul_sub, mul_one]
  rfl

/-- The element of the third of three strands. -/
theorem jucysMurphy_third : jucysMurphy lam δ z (2 : Fin 3) =
    g lam δ z (n := 3) (1 : Fin 2) * jucysMurphy lam δ z (1 : Fin 3) *
      g lam δ z (n := 3) (1 : Fin 2) +
      g lam δ z (n := 3) (1 : Fin 2) * (1 - e lam δ z (n := 3) (1 : Fin 2)) :=
  rfl

/-- On a cup over a cap of the first two strands the element of the second strand is the scalar
`λ⁻¹ (1 - δ)`. -/
theorem e_mul_jucysMurphy_second :
    e lam δ z (n := 2) (0 : Fin 1) * jucysMurphy lam δ z (1 : Fin 2) =
      (((lam⁻¹ : Rˣ) : R) * (1 - δ)) • e lam δ z (n := 2) (0 : Fin 1) := by
  have r := relations lam δ z (n := 2)
  rw [jucysMurphy_second, mul_sub, mul_smul_comm, r.e_mul_g, r.e_mul_e]
  module

/-- More strands after the others do not change the elements. -/
theorem incl_jucysMurphy {m : ℕ} (h : m ≤ n) (k : Fin m) :
    incl lam δ z h (jucysMurphy lam δ z k) = jucysMurphy lam δ z (k.castLE h) := by
  obtain _ | m := m
  · exact k.elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hmn : m ≤ n := Nat.le_of_succ_le_succ h
  induction k using Fin.induction with
  | zero => exact map_zero _
  | succ k ih =>
    have hk : k.succ.castLE h = (k.castLE hmn).succ := rfl
    have hk' : k.castSucc.castLE h = (k.castLE hmn).castSucc := rfl
    have hg := incl_g lam δ z h k
    have he := incl_e lam δ z h k
    rw [hk, jucysMurphy_succ, jucysMurphy_succ, map_add, map_mul, map_mul, map_mul, map_sub,
      map_one, ih, hk', hg, he]

/-! ### Braids -/

/-- The braid in which the strand `k` runs once around the strands before it acts as `1 - z x`, for
`x` the element of the strand `k`. -/
theorem one_sub_smul_eq_ofBraid (k : Fin n) :
    1 - z • jucysMurphy lam δ z k = ofBraid lam δ z n (Braid.jucysMurphy k) :=
  one_sub_smul_jucysMurphy lam δ z k

/-- The element of a strand commutes with the generators that do not move the strand. -/
theorem commute_gen (k : Fin (n + 1)) (i : Fin n) (h : (i : ℕ) + 1 < k ∨ (k : ℕ) < i) :
    Commute (jucysMurphy lam δ z k) (g lam δ z (n := n + 1) i) ∧
      Commute (jucysMurphy lam δ z k) (e lam δ z (n := n + 1) i) :=
  h.elim (commute_jucysMurphy_of_succ_lt lam δ z k i) (commute_jucysMurphy_of_lt lam δ z k i)

/-- The elements of all strands commute. -/
theorem commute_all (j k : Fin n) : Commute (jucysMurphy lam δ z j) (jucysMurphy lam δ z k) :=
  commute_jucysMurphy lam δ z j k

/-! ### The Hecke algebra -/

/-- The positive braid of the exchange of `j` and `k + 1`, by that of `j` and `k`. -/
theorem standardBasis_swap_succ (a b : R) (k : Fin n) {j : Fin (n + 1)} (h : j < k.castSucc) :
    standardBasis a b (n + 1) (Equiv.swap j k.succ) = HeckeAlgebraB.T (n := n + 1) a b k *
      standardBasis a b (n + 1) (Equiv.swap j k.castSucc) * HeckeAlgebraB.T (n := n + 1) a b k := by
  have hk : k.castSucc < k.succ := Fin.castSucc_lt_succ
  have hj : adjSwap k j = j := Equiv.swap_apply_of_ne_of_ne h.ne (h.trans hk).ne
  have h1 : invCount (Equiv.swap j k.castSucc * adjSwap k) =
      invCount (Equiv.swap j k.castSucc) + 1 := by
    refine invCount_mul_adjSwap_of_lt ?_
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (h.trans hk).ne' hk.ne']
    exact h.trans hk
  have h2 : invCount (adjSwap k * (Equiv.swap j k.castSucc * adjSwap k)) =
      invCount (Equiv.swap j k.castSucc * adjSwap k) + 1 := by
    refine invCount_adjSwap_mul_of_lt ?_
    rw [mul_inv_rev, adjSwap_inv, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right, hj, Equiv.swap_apply_of_ne_of_ne (h.trans hk).ne' hk.ne',
      adjSwap_succ]
    exact h
  have h3 : Equiv.swap j k.succ = adjSwap k * (Equiv.swap j k.castSucc * adjSwap k) := by
    rw [← mul_assoc, Equiv.mul_swap_eq_swap_mul, hj, adjSwap_castSucc, mul_assoc, adjSwap_mul_self,
      mul_one]
  rw [h3, ← standardBasis_mul a b (by rw [h2, invCount_adjSwap, add_comm]),
    ← standardBasis_mul a b (by rw [h1, invCount_adjSwap]), standardBasis_adjSwap, mul_assoc]

/-- In the Hecke algebra, where the cups over caps vanish, the element of the strand `k` is the
Murphy operator: the sum of the positive braids that exchange `k` with a strand before it. -/
theorem toHecke_jucysMurphy {c : R}
    (φ : BWMAlgebra R lam δ z (n + 1) →ₐ[R] HeckeAlgebraB R c 1 (n + 1))
    (hg : ∀ i : Fin n, φ (g lam δ z (n := n + 1) i) = HeckeAlgebraB.T (n := n + 1) c 1 i)
    (he : ∀ i : Fin n, φ (e lam δ z (n := n + 1) i) = 0) (k : Fin (n + 1)) :
    φ (jucysMurphy lam δ z k) = ∑ j with j < k, standardBasis c 1 (n + 1) (Equiv.swap j k) := by
  induction k using Fin.induction with
  | zero => simp [jucysMurphy_zero]
  | succ k ih =>
    have h : (Finset.univ.filter fun j : Fin (n + 1) => j < k.succ) =
        insert k.castSucc (Finset.univ.filter fun j => j < k.castSucc) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
        Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [h, Finset.sum_insert (by simp), jucysMurphy_succ, map_add, map_mul, map_mul, map_mul,
      map_sub, map_one, hg, he, sub_zero, mul_one, ih, Finset.mul_sum, Finset.sum_mul]
    exact (add_comm _ _).trans (congrArg₂ (· + ·) (standardBasis_adjSwap c 1 k).symm
      (Finset.sum_congr rfl fun j hj =>
        (standardBasis_swap_succ c 1 k (Finset.mem_filter.1 hj).2).symm))

/-- In the Hecke algebra the multiplicative form of the element of the strand `k` is the
multiplicative Jucys–Murphy element there. -/
theorem toHecke_one_sub_smul {c : R} (hc : c = -z)
    (φ : BWMAlgebra R lam δ z (n + 1) →ₐ[R] HeckeAlgebraB R c 1 (n + 1))
    (hg : ∀ i : Fin n, φ (g lam δ z (n := n + 1) i) = HeckeAlgebraB.T (n := n + 1) c 1 i)
    (he : ∀ i : Fin n, φ (e lam δ z (n := n + 1) i) = 0) (k : Fin (n + 1)) :
    φ (1 - z • jucysMurphy lam δ z k) = heckeJucysMurphy c 1 k := by
  subst hc
  induction k using Fin.induction with
  | zero =>
    rw [jucysMurphy_zero, smul_zero, sub_zero, map_one]
    exact (HeckeJucysMurphySanity.heckeJucysMurphy_zero (-z) 1 n.succ_pos).symm
  | succ k ih =>
    refine Eq.trans ?_ (HeckeJucysMurphySanity.heckeJucysMurphy_succ (-z) 1 k
      (Nat.succ_lt_succ k.isLt)).symm
    change _ = HeckeAlgebraB.T (n := n + 1) (-z) 1 k * heckeJucysMurphy (-z) 1 k.castSucc *
      HeckeAlgebraB.T (n := n + 1) (-z) 1 k
    have h := HeckeAlgebraB.T_mul_self (n := n + 1) (-z) 1 k
    rw [← ih, jucysMurphy_succ]
    simp only [map_sub, map_one, map_smul, map_add, map_mul, hg, he, sub_zero, mul_one, mul_sub,
      mul_zero, sub_mul, mul_smul_comm, smul_mul_assoc, h]
    module

end Published3.BWMAlgebra.JucysMurphySanity
