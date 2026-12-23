import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ChebyshevTopTerm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistPeriodicity
import Canon.Other.Proofs.Lemmas.Skein.Torus.ProductFormula
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Powers of a Dehn twist of the torus fix the operators at a root of unity

An algebra map out of the skein algebra of the torus that kills `S_(r-1)` of the meridian, as the
operators of the Kauffman bracket theory do at `A` with `A ^ 4` of order `r` and `A ^ (4r) = 1`,
takes equal values on a threaded curve and on its image under the `4r`-th power of the twist
along the meridian.

## Main results

* `Canon.TwistPeriodicity.apply_threaded_add_mul`: the periodicity on all threaded curves;
* `Canon.TwistPeriodicity.skeinLinearMap_threaded`: linear automorphisms move threaded curves
  linearly.
-/

noncomputable section

open Polynomial

namespace Canon.TwistPeriodicity

open Skein.Torus

/-- The automorphism of a matrix of determinant one moves threaded curves linearly. -/
theorem skeinLinearMap_threaded {R : Type*} [CommRing R] (A : Rˣ) {a b c d : ℤ}
    (h : a * d - b * c = 1) (p q : ℤ) :
    skeinLinearMap A h (threaded A p q) = threaded A (a * p + b * q) (c * p + d * q) := by
  by_cases h0 : Int.gcd p q = 0
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h0
    simp [threaded_zero_zero, map_ofNat]
  obtain ⟨p', q', hcop, hp, hq⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero h0)
  replace hcop : IsCoprime p' q' := Int.isCoprime_iff_gcd_eq_one.2 hcop
  set n : ℤ := (Int.gcd p q : ℤ)
  have hcop' : IsCoprime (a * p' + b * q') (c * p' + d * q') := by
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨u * d - v * c, v * a - u * b, by linear_combination huv + (u * p' + v * q') * h⟩
  rw [hp, hq, mul_comm p', mul_comm q', show a * (n * p') + b * (n * q') = n * (a * p' + b * q') by
    ring, show c * (n * p') + d * (n * q') = n * (c * p' + d * q') by ring,
    threaded_zsmul A _ _ hcop, threaded_zsmul A _ _ hcop', ← aeval_algHom_apply,
    threaded_of_isCoprime A _ _ hcop, threaded_of_isCoprime A _ _ hcop',
    skeinLinearMap_curve A h hcop hcop' rfl rfl]

variable {K : Type*} [Field K] {B : Type*} [Ring B] [Algebra K B] {A : Kˣ} {r : ℕ}

/-- With a primitive `2r`-th root of unity `w` the roots of `S_(r-1)` are the distinct numbers
`-(w ^ i + w ^ (-i))` for `0 < i < r`. -/
theorem chebyshevS_eq_prod [DecidableEq K] {w : Kˣ} (hw : IsPrimitiveRoot (w : K) (2 * r))
    (hr2 : 2 ≤ r) :
    ∃ roots : Finset K, roots.Nonempty ∧
      (∀ t ∈ roots, ∃ a : Kˣ, t = -((a : K) + ((a⁻¹ : Kˣ) : K)) ∧ a ^ (2 * r) = 1) ∧
      Chebyshev.S K ((r - 1 : ℕ) : ℤ) = ∏ t ∈ roots, (X - C t) := by
  let f : ℕ → K := fun i => -(((w ^ i : Kˣ) : K) + (((w ^ i)⁻¹ : Kˣ) : K))
  have hw0 := w.ne_zero
  have hinj : Set.InjOn f (Finset.Ico 1 r) := by
    intro i hi j hj hij
    simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
    simp only [f, neg_inj, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at hij
    have key : ((w : K) ^ i - (w : K) ^ j) * ((w : K) ^ i * (w : K) ^ j - 1) = 0 := by
      field_simp at hij
      linear_combination hij
    rcases mul_eq_zero.1 key with e | e
    · exact hw.pow_inj (by omega) (by omega) (sub_eq_zero.1 e)
    · rw [sub_eq_zero, ← pow_add] at e
      exact absurd e (hw.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  have hroot : ∀ i ∈ Finset.Ico 1 r, (Chebyshev.S K ((r - 1 : ℕ) : ℤ)).IsRoot (f i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hne : ((w ^ i : Kˣ) : K) - (((w ^ i)⁻¹ : Kˣ) : K) ≠ 0 := by
      rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, sub_ne_zero]
      intro h
      field_simp at h
      rw [← pow_mul] at h
      exact hw.pow_ne_one_of_pos_of_lt (by omega) (by omega) h
    have hsq : ((w : K) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm r, hw.pow_eq_one]
    rw [IsRoot, chebyshevS_eval_neg_eq_qInt, show r - 1 + 1 = r by omega]
    refine mul_eq_zero_of_right _ ((mul_eq_zero.1 ?_).resolve_left hne)
    rw [show qInt (w ^ i) (r : ℤ) = qNat (w ^ i) r by simp [qInt], sub_mul_qNat,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, sub_eq_zero,
      mul_comm i r, pow_mul]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← sq, ← pow_mul, mul_comm i, pow_mul, hsq, one_pow]
  refine ⟨(Finset.Ico 1 r).image f, Finset.Nonempty.image ⟨1, by simp; omega⟩ f, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    refine ⟨w ^ i, rfl, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul,
      hw.pow_eq_one, one_pow, Units.val_one]
  · obtain ⟨hmon, hdeg⟩ := chebyshevS_monic_and_natDegree K (r - 1)
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) ?_
      (Finset.prod_dvd_of_coprime ?_ ?_) ?_
    · exact hmon
    · exact (pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
      exact dvd_iff_isRoot.2 (hroot i hi)
    · rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_image_of_injOn hinj, Nat.card_Ico,
        hdeg]

/-- If an algebra map kills `S_(r-1)` of the meridian at `A` with `A ^ (4r) = 1`, its values on
threaded curves are unchanged by the `4r`-th power of the twist along the meridian. -/
theorem apply_threaded_add_mul [DecidableEq K] (hr2 : 2 ≤ r) (hA : A ^ (4 * r) = 1)
    (hA4 : (A : K) ^ 4 ≠ 1) {w : Kˣ} (hw : IsPrimitiveRoot (w : K) (2 * r))
    (φ : SkeinAlgebra orientation K A →ₐ[K] B)
    (hx : φ (aeval (threaded A 0 1) (Chebyshev.S K ((r - 1 : ℕ) : ℤ))) = 0) (p q : ℤ) :
    φ (threaded A p (q + p * (4 * r : ℕ))) = φ (threaded A p q) := by
  obtain ⟨roots, hne, hroots, hprod⟩ := chebyshevS_eq_prod hw hr2
  rw [hprod, ← aeval_algHom_apply] at hx
  have hper := periodic_of_annihilated hA hA4 hroots hne hx (y := fun n => φ (threaded A 1 n))
    (fun n => by
      simp only [← map_mul, threaded_mul_threaded, map_add, map_smul]
      rw [show (0 - 1 : ℤ) = -1 by ring, show 1 - n = -(n - 1) by ring, threaded_neg]
      simp [add_comm])
    (fun n => by
      simp only [← map_mul, threaded_mul_threaded, map_add, map_smul]
      simp [add_comm])
  set N : ℤ := ((4 * r : ℕ) : ℤ)
  -- both sides of the product with the longitude determine the next step
  have key : ∀ p : ℕ, ∀ q : ℤ, φ (threaded A p (q + p * N)) = φ (threaded A p q) := by
    intro p
    induction p using Nat.twoStepInduction with
    | zero => simp
    | one => intro q; simpa using hper q
    | more p ih ih' =>
      intro q
      have hmul : ∀ a b c : ℤ, φ (threaded A 1 c) * φ (threaded A (p + 1 : ℕ) (b + (p + 1) * c)) =
          ((A ^ b : Kˣ) : K) • φ (threaded A (p + 2 : ℕ) (b + (p + 2) * c)) +
            ((A ^ (-b) : Kˣ) : K) • φ (threaded A p (b + p * c)) := by
        intro _ b c
        rw [← map_mul, threaded_mul_threaded, map_add, map_smul, map_smul,
          ← threaded_neg A ((1 : ℤ) - _)]
        congr 3 <;> push_cast <;> ring_nf
      have h₁ := hmul 0 q N
      have h₀ := hmul 0 q 0
      rw [show φ (threaded A 1 N) = φ (threaded A 1 0) by simpa using hper 0,
        show (q + (↑p + 1) * N : ℤ) = q + ((p + 1 : ℕ) : ℤ) * N by push_cast; ring, ih' q,
        ih q] at h₁
      simp only [mul_zero, add_zero] at h₀
      rw [h₀] at h₁
      have := IsUnit.smul_left_cancel ((A ^ q).isUnit) |>.1 (add_right_cancel h₁)
      rw [this]
      push_cast
      ring_nf
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg p
  · exact key n q
  · rw [← threaded_neg A _ (q + _), ← threaded_neg A _ q, neg_neg,
      show -(q + -(n : ℤ) * N) = -q + (n : ℤ) * N by ring, key n]

end Canon.TwistPeriodicity
