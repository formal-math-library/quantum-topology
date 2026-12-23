/-
Tests for the Jucys–Murphy elements of the Hecke algebras of type A.
-/
import Canon.Hecke.Tower
import Canon.Lemmas.Braid.SortBraid
import Canon.Published.Hecke.JucysMurphy
import Mathlib

/-!
# Tests for the Jucys–Murphy elements

* The element of the first strand is zero, those of the next two strands are `b⁻¹ T_0` and
  `b⁻¹ T_1 + b⁻² T_1 T_0 T_1`, and there is a recursion for the others.
* The Jucys–Murphy elements commute with each other, and with the generators that do not move their
  strand.
* In the two characters of the Hecke algebra with `(T - q) (T + 1) = 0` they take the quantum
  integers as values.
* In the group algebra of the symmetric group they are the sums of transpositions.
-/

namespace Published.Hecke

namespace JucysMurphySanity

open Garside.Perm HeckeAlgebraB
open _root_.Hecke (positivePermBraid)

variable {R : Type*} [CommRing R] (a b : R) {n : ℕ}

/-- The positive braid of the transposition of neighbouring strands is a generator. -/
theorem positivePermBraid_swap_castSucc_succ (k : Fin n) :
    positivePermBraid (Equiv.swap k.castSucc k.succ) = Braid.BraidGroup.σ (n := n + 1) k :=
  permBraid_adjSwap (Braid.braidRel_σ n) k

/-- The positive braid of the transposition of `i` and `k + 1`, from that of `i` and `k`. -/
theorem positivePermBraid_swap_succ {i : Fin (n + 1)} (k : Fin n) (h : i < k.castSucc) :
    positivePermBraid (Equiv.swap i k.succ) = Braid.BraidGroup.σ (n := n + 1) k *
      positivePermBraid (Equiv.swap i k.castSucc) * Braid.BraidGroup.σ (n := n + 1) k := by
  have h' : i < k.succ := h.trans Fin.castSucc_lt_succ
  have e : Equiv.swap i k.succ = adjSwap k * (Equiv.swap i k.castSucc * adjSwap k) := by
    rw [← mul_assoc, adjSwap, Equiv.swap_mul_swap_mul_swap h.ne h'.ne, Equiv.swap_comm]
  have h1 : invCount (Equiv.swap i k.castSucc * adjSwap k) =
      invCount (Equiv.swap i k.castSucc) + 1 := by
    refine invCount_mul_adjSwap_of_lt ?_
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h'.ne' Fin.castSucc_lt_succ.ne']
    exact h'
  have h2 : invCount (adjSwap k * (Equiv.swap i k.castSucc * adjSwap k)) =
      invCount (Equiv.swap i k.castSucc * adjSwap k) + 1 := by
    refine invCount_adjSwap_mul_of_lt ?_
    rw [mul_inv_rev, adjSwap_inv, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h'.ne' Fin.castSucc_lt_succ.ne',
      adjSwap_succ, adjSwap, Equiv.swap_apply_of_ne_of_ne h.ne h'.ne]
    exact h
  have hσ := Braid.braidRel_σ n
  rw [e, positivePermBraid, permBraid_mul hσ (by rw [h2, invCount_adjSwap, add_comm]),
    permBraid_mul hσ (by rw [h1, invCount_adjSwap]), permBraid_adjSwap hσ, ← mul_assoc]
  rfl

/-- The class of an Artin generator is a generator of the Hecke algebra. -/
theorem braidHom_σ [Invertible b] (i : Fin (n - 1)) :
    braidHom a b n (Braid.BraidGroup.σ i) = T a b i := by
  simp [braidHom, braidUnitHom, unitT]

/-- Value. The Jucys–Murphy element of the first strand is zero. -/
theorem jucysMurphy_zero [Invertible b] : jucysMurphy a b (0 : Fin (n + 1)) = 0 :=
  Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.1 hi) (Fin.not_lt_zero i)

/-- The strands before the strand `k + 1`. -/
theorem Iio_succ (k : Fin n) : Finset.Iio k.succ = insert k.castSucc (Finset.Iio k.castSucc) := by
  ext i
  simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
    Fin.val_castSucc]
  omega

/-- Property. The recursion `L_(j + 1) = b⁻¹ (T_j L_j T_j + T_j)`. -/
theorem jucysMurphy_succ [Invertible b] (j : Fin n) :
    jucysMurphy a b j.succ = ⅟b • (T a b (n := n + 1) j * jucysMurphy a b j.castSucc *
      T a b (n := n + 1) j + T a b (n := n + 1) j) := by
  rw [jucysMurphy, Iio_succ, Finset.sum_insert (by simp), positivePermBraid_swap_castSucc_succ,
    braidHom_σ, smul_add, jucysMurphy, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine (add_comm _ _).trans (congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (by simp))
  have hi' : i < j.castSucc := Finset.mem_Iio.1 hi
  rw [positivePermBraid_swap_succ j hi', map_mul, map_mul, braidHom_σ, mul_smul_comm,
    smul_mul_assoc, smul_smul, ← pow_succ', Fin.val_succ, Fin.val_castSucc,
    Nat.sub_add_comm (show i.1 ≤ j.1 from hi'.le)]

/-- Value. The Jucys–Murphy element of the second strand is `b⁻¹ T_0`. -/
theorem jucysMurphy_one [Invertible b] :
    jucysMurphy a b (1 : Fin (n + 2)) = ⅟b • T a b (n := n + 2) (0 : Fin (n + 1)) := by
  have := jucysMurphy_succ a b (0 : Fin (n + 1))
  rwa [show (0 : Fin (n + 1)).castSucc = 0 from rfl, jucysMurphy_zero, mul_zero, zero_mul,
    zero_add] at this

/-- Value. The Jucys–Murphy element of the third strand is `b⁻¹ T_1 + b⁻² T_1 T_0 T_1`. -/
theorem jucysMurphy_two [Invertible b] :
    jucysMurphy a b (2 : Fin (n + 3)) = ⅟b • T a b (n := n + 3) (1 : Fin (n + 2)) +
      ⅟b ^ 2 • (T a b (n := n + 3) (1 : Fin (n + 2)) * T a b (n := n + 3) (0 : Fin (n + 2)) *
        T a b (n := n + 3) (1 : Fin (n + 2))) := by
  have := jucysMurphy_succ a b (1 : Fin (n + 2))
  rw [show (1 : Fin (n + 2)).castSucc = 1 from rfl, jucysMurphy_one] at this
  refine this.trans ?_
  rw [smul_add, sq, mul_smul_comm, smul_mul_assoc, smul_smul]
  exact add_comm _ _

/-- Property. A generator commutes with the Jucys–Murphy element of a strand before its two
strands. -/
theorem commute_T_jucysMurphy_of_lt [Invertible b] (i : Fin n) (j : Fin (n + 1)) (h : j.1 < i.1) :
    Commute (T a b (n := n + 1) i) (jucysMurphy a b j) := by
  induction j using Fin.induction with
  | zero => rw [jucysMurphy_zero]; exact Commute.zero_right _
  | succ k ih =>
    have hk : Commute (T a b (n := n + 1) i) (T a b (n := n + 1) k) :=
      (T_comm (n := n + 1) a b k i (Nat.succ_le_of_lt (by simpa using h))).symm
    have := ih (by simp at h ⊢; omega)
    rw [jucysMurphy_succ]
    exact (((hk.mul_right this).mul_right hk).add_right hk).smul_right _

/-- The computation for two neighbouring generators `x` and `y`. -/
theorem commute_aux {A : Type*} [Ring A] [Algebra R A] [Invertible b] {x y l : A}
    (hx : x * x = a • x + algebraMap R A b) (hxy : x * y * x = y * x * y) (hl : Commute y l) :
    Commute x (y * (⅟b • (x * l * x + x)) * y + y) := by
  have h1 : x * (y * (x * l * x) * y) = y * (x * l * x) * y * x := by
    calc x * (y * (x * l * x) * y) = (x * y * x) * l * x * y := by noncomm_ring
      _ = y * x * (y * l) * x * y := by rw [hxy]; noncomm_ring
      _ = y * x * l * (y * x * y) := by rw [hl.eq]; noncomm_ring
      _ = y * (x * l * x) * y * x := by rw [← hxy]; noncomm_ring
  have h2 : x * (y * x * y) - y * x * y * x = b • (y * x) - b • (x * y) := by
    rw [← hxy, show x * (x * y * x) = (x * x) * y * x by noncomm_ring,
      show x * y * x * x = x * y * (x * x) by noncomm_ring, hx, Algebra.algebraMap_eq_smul_one]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
    abel
  have h3 : ⅟b • (x * (y * x * y)) - ⅟b • (y * x * y * x) = y * x - x * y := by
    rw [← smul_sub, h2, smul_sub, smul_smul, smul_smul, invOf_mul_self, one_smul, one_smul]
  rw [Commute, SemiconjBy, mul_smul_comm, smul_mul_assoc, mul_add y, add_mul, smul_add, mul_add,
    mul_add, add_mul, add_mul, mul_smul_comm, mul_smul_comm, h1, smul_mul_assoc, smul_mul_assoc,
    add_assoc, add_assoc, add_right_inj]
  rw [sub_eq_sub_iff_add_eq_add] at h3
  rw [h3, add_comm]

/-- Property. A generator commutes with the Jucys–Murphy element of a strand after its two
strands. -/
theorem commute_T_jucysMurphy_of_gt [Invertible b] (i : Fin n) (j : Fin (n + 1))
    (h : i.1 + 1 < j.1) : Commute (T a b (n := n + 1) i) (jucysMurphy a b j) := by
  induction j using Fin.induction with
  | zero => simp at h
  | succ k ih =>
    rw [jucysMurphy_succ]
    rcases Nat.lt_or_ge (i.1 + 1) k.1 with hik | hik
    · have hk : Commute (T a b (n := n + 1) i) (T a b (n := n + 1) k) :=
        T_comm (n := n + 1) a b i k hik
      exact (((hk.mul_right (ih (by simpa using hik))).mul_right hk).add_right hk).smul_right _
    · have hk : k.1 = i.1 + 1 := by simp at h; omega
      have hc : k.castSucc = i.succ := Fin.ext (by simpa using hk)
      rw [hc, jucysMurphy_succ]
      exact (commute_aux a b (T_mul_self (n := n + 1) a b i) (T_braid (n := n + 1) a b i k hk)
        (commute_T_jucysMurphy_of_lt a b k i.castSucc (by simp; omega))).smul_right _

/-- Property. The Jucys–Murphy elements commute with each other. -/
theorem commute_jucysMurphy [Invertible b] (i j : Fin (n + 1)) :
    Commute (jucysMurphy a b i) (jucysMurphy a b j) := by
  have key (i j : Fin (n + 1)) (h : i.1 < j.1) :
      Commute (jucysMurphy a b i) (jucysMurphy a b j) := by
    induction i using Fin.induction with
    | zero => rw [jucysMurphy_zero]; exact Commute.zero_left _
    | succ k ih =>
      have hk := commute_T_jucysMurphy_of_gt a b k j (by simpa using h)
      have := ih (by simp at h ⊢; omega)
      rw [jucysMurphy_succ]
      exact (((hk.mul_left this).mul_left hk).add_left hk).smul_left _
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact key i j h
  · rw [Fin.ext h]
  · exact (key j i h).symm

/-- Value. For the relation `(T - q) (T + 1) = 0`, in the representation where every generator acts
as `q`, the Jucys–Murphy element of the strand `j` acts as `1 + q + ⋯ + q ^ (j - 1)`. -/
theorem map_jucysMurphy_of_T_eq [Invertible b] (f : HeckeAlgebraB R (b - 1) b (n + 1) →ₐ[R] R)
    (hf : ∀ i : Fin n, f (T (b - 1) b (n := n + 1) i) = b) (j : Fin (n + 1)) :
    f (jucysMurphy (b - 1) b j) = ∑ i ∈ Finset.range j, b ^ i := by
  induction j using Fin.induction with
  | zero => simp [jucysMurphy_zero]
  | succ k ih =>
    rw [jucysMurphy_succ, map_smul, map_add, map_mul, map_mul, hf, ih, Fin.val_succ,
      Fin.val_castSucc, Finset.sum_range_succ', Finset.mul_sum, Finset.sum_mul, smul_add,
      Finset.smul_sum, smul_eq_mul, invOf_mul_self, pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, pow_succ', mul_assoc b, invOf_mul_cancel_left', mul_comm]

/-- Value. In the representation where every generator acts as `-1`, the Jucys–Murphy element of the
strand `j` acts as `-(q⁻¹ + ⋯ + q⁻ʲ)`. -/
theorem map_jucysMurphy_of_T_eq_neg_one [Invertible b]
    (f : HeckeAlgebraB R (b - 1) b (n + 1) →ₐ[R] R)
    (hf : ∀ i : Fin n, f (T (b - 1) b (n := n + 1) i) = -1) (j : Fin (n + 1)) :
    f (jucysMurphy (b - 1) b j) = -∑ i ∈ Finset.range j, ⅟b ^ (i + 1) := by
  induction j using Fin.induction with
  | zero => simp [jucysMurphy_zero]
  | succ k ih =>
    rw [jucysMurphy_succ, map_smul, map_add, map_mul, map_mul, hf, ih, Fin.val_succ,
      Fin.val_castSucc, Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul, smul_eq_mul]
    ring

/-- Value. On two strands, with the relation `(T - 2) (T + 1) = 0`, where the generator acts as `2`
the two Jucys–Murphy elements act as `0` and `1`. -/
theorem map_jucysMurphy_two_strands [Invertible (2 : ℚ)] (f : HeckeAlgebraB ℚ 1 2 2 →ₐ[ℚ] ℚ)
    (hf : f (T 1 2 (0 : Fin 1)) = 2) : f (jucysMurphy 1 2 0) = 0 ∧ f (jucysMurphy 1 2 1) = 1 := by
  refine ⟨by rw [jucysMurphy_zero, map_zero], ?_⟩
  have h := congrArg f (jucysMurphy_one (n := 0) (1 : ℚ) 2)
  rw [map_smul, hf, smul_eq_mul, invOf_mul_self] at h
  exact h

/-- Property. For `a = 0` and `b = 1` the Hecke algebra maps to the group algebra of the symmetric
group, and the Jucys–Murphy element of the strand `j` is sent to the sum of the transpositions of
`j` with smaller numbers. -/
theorem map_jucysMurphy_symmetricGroup [Invertible (1 : R)]
    (f : HeckeAlgebraB R 0 1 (n + 1) →ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin (n + 1))))
    (hf : ∀ i : Fin n, f (T 0 1 (n := n + 1) i) =
      MonoidAlgebra.of R _ (Equiv.swap i.castSucc i.succ)) (j : Fin (n + 1)) :
    f (jucysMurphy 0 1 j) = ∑ i ∈ Finset.Iio j, MonoidAlgebra.of R _ (Equiv.swap i j) := by
  induction j using Fin.induction with
  | zero =>
    rw [jucysMurphy_zero, map_zero]
    exact (Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.1 hi) (Fin.not_lt_zero i)).symm
  | succ k ih =>
    rw [jucysMurphy_succ, map_smul, map_add, map_mul, map_mul, hf, ih, Iio_succ,
      Finset.sum_insert (by simp), invOf_one, one_smul, Finset.mul_sum, Finset.sum_mul]
    refine (add_comm _ _).trans (congrArg _ (Finset.sum_congr rfl fun i hi => ?_))
    have hi' : i < k.castSucc := by simpa using hi
    rw [← map_mul, ← map_mul, Equiv.swap_mul_swap_mul_swap hi'.ne
      (hi'.trans Fin.castSucc_lt_succ).ne, Equiv.swap_comm]

end JucysMurphySanity

end Published.Hecke
