import Canon.Other.Proofs.Lemmas.Algebra.PolynomialLevel
import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Basic
import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Chebyshev

/-!
# Reduction of the pretzel skein module to low levels

The monomial `y ^ a * z ^ b` has level `a + b`, and `y ^ a` level `a + 2`. For `n ≥ 3` every
monomial of level at least `n + 2` is a combination of lower ones and of the multiples of the two
trace equations by monomials whose degree leaves room for three, for the cubic, and for `n`, for
the second equation. So relations that lift these multiples without raising the level make the
module finitely generated.

## Main results

* `Canon.PretzelTwoThree.levelSubmodule_le_of_multiples`
* `Canon.PretzelTwoThree.finite_of_relation_lifts`
-/

noncomputable section

open Polynomial
open Canon.Polynomial

namespace Canon.PretzelTwoThree

/-- The level of the monomial `y ^ a * z ^ b`. -/
def level (a b : ℕ) : ℕ := if b = 0 then a + 2 else a + b

variable {F : Type*} [CommRing F]

theorem finite_level_le (m : ℕ) : {e : ℕ × ℕ | level e.1 e.2 ≤ m}.Finite :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).finite_toSet.subset fun e he => by
    simp only [level, Set.mem_ofPred_eq] at he
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    split_ifs at he <;> omega

/-- A coefficient of bounded degree times a power of `z` has bounded level. -/
theorem C_mul_X_pow_mem_levelSubmodule {m b : ℕ} {p : F[X]}
    (h : level p.natDegree b ≤ m) : C p * X ^ b ∈ levelSubmodule level F m := fun i j hij => by
  rw [coeff_C_mul_X_pow]
  split_ifs with hj
  · subst hj
    refine coeff_eq_zero_of_natDegree_lt ?_
    simp only [level] at h hij
    split_ifs at h hij <;> omega
  · simp

theorem natDegree_mul_X_pow_le {p : F[X]} {d : ℕ} (h : p.natDegree ≤ d) (j : ℕ) :
    (p * X ^ j).natDegree ≤ d + j :=
  natDegree_mul_le.trans (Nat.add_le_add h (natDegree_X_pow_le j))

theorem exists_S_eq (k : ℕ) :
    ∃ r : F[X], Chebyshev.S F k = X ^ k + r ∧ r.natDegree ≤ k - 1 := by
  obtain ⟨hd, hc⟩ := Chebyshev.natDegree_S_natCast_le (R := F) k
  refine ⟨Chebyshev.S F k - X ^ k, (add_sub_cancel _ _).symm, natDegree_le_iff_coeff_eq_zero.2 fun i
      hi => ?_⟩
  rcases eq_or_ne i k with rfl | hne
  · simp [hc]
  · simp [coeff_X_pow, hne, coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : k < i))]

/-- The second equation in powers of `z`, with the leading terms of its coefficients. -/
theorem exists_relationPoly_eq {n : ℕ} (hn : 3 ≤ n) (x : F) :
    ∃ a b d : F[X], a.natDegree ≤ n - 3 ∧ b.natDegree ≤ n - 2 ∧ d.natDegree ≤ n - 3 ∧
      relationPoly (n : ℤ) (C (C x)) (C X) X =
        C (-X ^ (n - 2) + a) * X ^ 2 + C (C x * X ^ (n - 1) + b) * X +
          C (C (1 - x ^ 2) * X ^ (n - 2) + d) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 3 - 1 = k + 2 by omega]
  obtain ⟨rp, hp, dp⟩ := exists_S_eq (F := F) (k + 2)
  obtain ⟨rq, hq, dq⟩ := exists_S_eq (F := F) (k + 1)
  obtain ⟨hr, -⟩ := Chebyshev.natDegree_S_natCast_le (R := F) k
  have hs : (Chebyshev.S F ((k : ℤ) - 1)).natDegree ≤ k ∧
      (X * Chebyshev.S F ((k : ℤ) - 1)).natDegree ≤ k := by
    rcases k with - | j
    · simp
    · rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℕ) by push_cast; ring]
      have h := (Chebyshev.natDegree_S_natCast_le (R := F) j).1
      exact ⟨h.trans j.le_succ, natDegree_mul_le.trans (by linarith [natDegree_X_le (R := F), h])⟩
  set p := Chebyshev.S F ((k + 2 : ℕ) : ℤ) with hp'
  set q := Chebyshev.S F ((k + 1 : ℕ) : ℤ) with hq'
  set r := Chebyshev.S F ((k : ℕ) : ℤ) with hr'
  set s := Chebyshev.S F ((k : ℤ) - 1)
  have e₁ : p = X * q - r := by
    rw [hp', hq', hr', show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring]
    exact Chebyshev.S_add_two F k
  have e₂ : q = X * r - s := by
    rw [hq', show ((k + 1 : ℕ) : ℤ) = (k : ℤ) - 1 + 2 by push_cast; ring, Chebyshev.S_add_two,
      show (k : ℤ) - 1 + 1 = k by ring]
  refine ⟨-rq - r, C x * (rp + r + s), -(X * s) - s + C 2 * r + C (1 - x ^ 2) * rq, ?_, ?_, ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_neg]; simpa using dq) hr)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (by omega) (by omega)) (by omega))
  · exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      ((natDegree_sub_le _ _).trans (max_le (by rw [natDegree_neg]; exact hs.2) hs.1))
      ((natDegree_C_mul_le _ _).trans hr)) ((natDegree_C_mul_le _ _).trans (by omega))
  · have hC : ∀ j : ℤ, (Chebyshev.S F[X][X] j).eval (C X) = C (Chebyshev.S F j) := fun j => by
      rw [← map_eval_S (C : F[X] →+* F[X][X]), ← Chebyshev.map_S (C : F →+* F[X]), eval_map,
          eval₂_C_X]
    simp only [relationPoly, relationForm, hC,
      show ((k + 3 : ℕ) : ℤ) - 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((k + 3 : ℕ) : ℤ) - 2 = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [← hp', ← hq']
    have hp₁ : (X : F[X]) ^ (k + 2) = p - rp := by rw [hp]; ring
    have hq₁ : (X : F[X]) ^ (k + 1) = q - rq := by rw [hq]; ring
    rw [hp₁, hq₁, e₁, e₂]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]
    ring

/-- From level `n + 2` on, what holds the lower levels and the multiples of the two equations by
monomials whose degree leaves room holds the level. -/
theorem levelSubmodule_le_of_multiples {n : ℕ} (hn : 3 ≤ n) (x : F) {m : ℕ} (hm : n + 2 ≤ m + 1)
    (K : Submodule F F[X][X]) (hlow : levelSubmodule level F m ≤ K)
    (hP : ∀ a b, a + b + 3 ≤ m + 1 →
      monomialPair F a b * surfacePoly (C (C x)) (C X) X ∈ K)
    (hQ : ∀ a b, a + b + n ≤ m + 1 →
      monomialPair F a b * relationPoly (n : ℤ) (C (C x)) (C X) X ∈ K) :
    levelSubmodule level F (m + 1) ≤ K := by
  obtain ⟨j, rfl⟩ : ∃ j, m = n + 1 + j := ⟨m - (n + 1), by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨a', b', d', ha, hb, hd, hQeq⟩ := exists_relationPoly_eq hn x
  simp only [show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 3 - 1 = k + 2 by omega] at ha hb hd hQeq
  have low : ∀ (c : F) a b, level a b ≤ k + 3 + 1 + j → c • monomialPair F a b ∈ K := fun c a b h =>
    hlow (Submodule.smul_mem _ c (monomialPair_mem h))
  have low' : ∀ {p : F[X]} {d b : ℕ}, p.natDegree ≤ d → b ≠ 0 → d + b ≤ k + 3 + 1 + j →
      C p * X ^ b ∈ K := fun {p d b} hp h0 h => hlow (C_mul_X_pow_mem_levelSubmodule (by
    simp only [level, if_neg h0]; omega))
  have low₀ : ∀ {p : F[X]}, p.natDegree + 2 ≤ k + 3 + 1 + j → C p ∈ K := fun {p} hp => by
    have h := hlow (C_mul_X_pow_mem_levelSubmodule (p := p) (b := 0)
      (m := k + 3 + 1 + j) (by simpa [level] using hp))
    simpa using h
  have sm : ∀ (c : F) (f : F[X][X]), c • f = C (C c) * f := fun c f => by
    rw [Algebra.smul_def]; rfl
  have hsm : ∀ (c : F) {f : F[X][X]}, f ∈ K → C (C c) * f ∈ K := fun c f hf =>
    sm c f ▸ K.smul_mem c hf
  have hC₁ : ∀ (c : F) a b, level a b ≤ k + 3 + 1 + j → C (C c) * monomialPair F a b ∈ K :=
    fun c a b h => sm c _ ▸ low c a b h
  have hA : monomialPair F (k + 3 + j) 2 ∈ K := by
    have e : monomialPair F (k + 3 + j) 2 =
        (monomialPair F (k + 1 + j) 1 * surfacePoly (C (C x)) (C X) X +
          monomialPair F j 2 * relationPoly ((k + 3 : ℕ) : ℤ) (C (C x)) (C X) X) -
        (C (a' * X ^ j) * X ^ 4 + C (b' * X ^ j) * X ^ 3 + C (d' * X ^ j) * X ^ 2 +
          C (C (-2)) * monomialPair F (k + 1 + j) 2 + C (C x) * monomialPair F (k + 1 + j) 1 +
          C (C (-x)) * monomialPair F (k + 2 + j) 1) := by
      rw [hQeq]
      simp only [monomialPair, surfacePoly, map_add, map_sub, map_neg, map_mul, map_pow, map_one,
        map_ofNat]
      ring
    rw [e]
    exact sub_mem (add_mem (hP _ _ (by omega)) (hQ _ _ (by omega)))
      (add_mem (add_mem (add_mem (add_mem (add_mem
        (low' (natDegree_mul_X_pow_le ha j) (by omega) (by omega))
        (low' (natDegree_mul_X_pow_le hb j) (by omega) (by omega)))
        (low' (natDegree_mul_X_pow_le hd j) (by omega) (by omega)))
        (hC₁ _ _ _ (by simp only [level]; split <;> omega)))
                         (hC₁ _ _ _ (by simp only [level]; split <;> omega)))
        (hC₁ _ _ _ (by simp only [level]; split <;> omega)))
  have hB : monomialPair F (k + 4 + j) 1 - C (C x) * monomialPair F (k + 3 + j) 0 ∈ K := by
    have e : monomialPair F (k + 4 + j) 1 - C (C x) * monomialPair F (k + 3 + j) 0 =
        (monomialPair F (k + 2 + j) 0 * surfacePoly (C (C x)) (C X) X +
          monomialPair F (j + 1) 1 * relationPoly ((k + 3 : ℕ) : ℤ) (C (C x)) (C X) X) -
        (C (a' * X ^ (j + 1)) * X ^ 3 + C (b' * X ^ (j + 1)) * X ^ 2 +
          C (d' * X ^ (j + 1)) * X ^ 1 + C (C (-2)) * monomialPair F (k + 2 + j) 1 +
          C (C x) * monomialPair F (k + 2 + j) 0) := by
      rw [hQeq]
      simp only [monomialPair, surfacePoly, map_add, map_sub, map_neg, map_mul, map_pow, map_one,
        map_ofNat]
      ring
    rw [e]
    exact sub_mem (add_mem (hP _ _ (by omega)) (hQ _ _ (by omega)))
      (add_mem (add_mem (add_mem (add_mem
        (low' (natDegree_mul_X_pow_le ha _) (by omega) (by omega))
        (low' (natDegree_mul_X_pow_le hb _) (by omega) (by omega)))
        (low' (natDegree_mul_X_pow_le hd _) (by omega) (by omega)))
        (hC₁ _ _ _ (by simp only [level]; split <;> omega)))
                         (hC₁ _ _ _ (by simp only [level]; split <;> omega)))
  have hC : monomialPair F (k + 3 + j) 0 ∈ K := by
    have e : monomialPair F (k + 3 + j) 0 =
        monomialPair F (j + 2) 0 * relationPoly ((k + 3 : ℕ) : ℤ) (C (C x)) (C X) X +
          monomialPair F (k + 3 + j) 2 -
          C (C x) * (monomialPair F (k + 4 + j) 1 - C (C x) * monomialPair F (k + 3 + j) 0) -
        (C (a' * X ^ (j + 2)) * X ^ 2 + C (b' * X ^ (j + 2)) * X ^ 1 + C (d' * X ^ (j + 2))) := by
      rw [hQeq]
      simp only [monomialPair, map_add, map_sub, map_neg, map_mul, map_pow, map_one]
      ring
    rw [e]
    exact sub_mem (sub_mem (add_mem (hQ _ _ (by omega)) hA) (hsm x hB))
      (add_mem (add_mem (low' (natDegree_mul_X_pow_le ha _) (by omega) (by omega))
        (low' (natDegree_mul_X_pow_le hb _) (by omega) (by omega)))
        (low₀ (by have := natDegree_mul_X_pow_le hd (j + 2); omega)))
  have key : ∀ b a, level a b ≤ k + 3 + 1 + j + 1 → monomialPair F a b ∈ K := by
    intro b
    induction b using Nat.strong_induction_on with | _ b ih => ?_
    intro a hab
    rcases Nat.lt_or_eq_of_le hab with h | h
    · exact hlow (monomialPair_mem (by omega))
    match b, ih with
    | 0, _ =>
      obtain rfl : a = k + 3 + j := by simp [level] at h; omega
      exact hC
    | 1, _ =>
      obtain rfl : a = k + 4 + j := by simp [level] at h; omega
      have := add_mem hB (hsm x hC)
      rwa [sub_add_cancel] at this
    | 2, _ =>
      obtain rfl : a = k + 3 + j := by simp [level] at h; omega
      exact hA
    | b + 3, ih =>
      have h' : a + b + 3 = k + 3 + 1 + j + 1 := by simp [level] at h; omega
      have e : monomialPair F a (b + 3) = monomialPair F a b * surfacePoly (C (C x)) (C X) X +
          C (C x) * monomialPair F (a + 1) (b + 2) - monomialPair F (a + 2) (b + 1) -
          C (C (x ^ 2 - 3)) * monomialPair F a (b + 1) - C (C x) * monomialPair F a b +
          C (C x) * monomialPair F (a + 1) b := by
        simp only [monomialPair, surfacePoly, map_sub, map_pow, map_ofNat]
        ring
      rw [e]
      exact add_mem (sub_mem (sub_mem (sub_mem (add_mem (hP _ _ (by omega))
        (hsm _ (ih _ (by omega) _ (by simp only [level]; split <;> omega))))
        (ih _ (by omega) _ (by simp only [level]; split <;> omega)))
        (hsm _ (ih _ (by omega) _ (by simp only [level]; split <;> omega))))
        (hsm _ (ih _ (by omega) _ (by simp only [level]; split <;> omega))))
        (hsm _ (ih _ (by omega) _ (by simp only [level]; split <;> omega)))
  refine levelSubmodule_le_span.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨⟨a, b⟩, he, rfl⟩
  exact key b a he

/-- For `n ≥ 3`, a module over a local ring onto which polynomials in `y` and `z` map is finitely
generated if the multiples of the two trace equations by monomials have lifts in the kernel whose
level exceeds the degree of the monomial by at most three and `n`. -/
theorem finite_of_relation_lifts {R : Type*} [CommRing R] [IsLocalRing R] {L : Type*} [Field L]
    [Algebra R L] (hL : Function.Surjective (algebraMap R L)) {M : Type*} [AddCommGroup M]
    [Module R M] (θ : R[X][X] →ₗ[R] M) (hθ : Function.Surjective θ) {n : ℕ} (hn : 3 ≤ n) (x : L)
    (hP : ∀ a b, ∃ s ∈ levelSubmodule level R (a + b + 3), θ s = 0 ∧
      mapRingHom (mapRingHom (algebraMap R L)) s =
        monomialPair L a b * surfacePoly (C (C x)) (C X) X)
    (hQ : ∀ a b, ∃ s ∈ levelSubmodule level R (a + b + n), θ s = 0 ∧
      mapRingHom (mapRingHom (algebraMap R L)) s =
        monomialPair L a b * relationPoly (n : ℤ) (C (C x)) (C X) X) :
    Module.Finite R M := by
  refine finite_of_level_reduction hL finite_level_le θ hθ (n + 2) fun m hm =>
    levelSubmodule_le_of_multiples hn x (by omega) _ le_sup_left ?_ ?_
  · intro a b hab
    obtain ⟨s, hs, h0, he⟩ := hP a b
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨s, ⟨levelSubmodule_mono hab hs, h0⟩, he⟩)
  · intro a b hab
    obtain ⟨s, hs, h0, he⟩ := hQ a b
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨s, ⟨levelSubmodule_mono hab hs, h0⟩, he⟩)

end Canon.PretzelTwoThree
