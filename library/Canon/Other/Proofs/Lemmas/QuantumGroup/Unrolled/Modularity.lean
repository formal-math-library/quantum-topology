import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DualPair
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyEncircle

/-!
# The modularity relation for the weight modules

Encircled by the Kirby colour of a degree without integers, `V_a ⊗ V_c*` becomes zero when `a`
and `c` are different representatives of their degree, and for `a = c` a multiple of the
evaluation followed by the coevaluation. That multiple is `ζ / d(a)`, with `ζ` independent of
`a` and of the degree of the colour.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {a c b : ℂ}

lemma linearMap_sum_smul {X Y : UnrolledWeightModule r} {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (f : ι → (X ⟶ Y)) :
    linearMap (∑ l ∈ s, w l • f l) = ∑ l ∈ s, w l • linearMap (f l) :=
  map_sum (AddMonoidHom.mk' (fun g : X ⟶ Y => linearMap g) fun _ _ => rfl) _ _

variable (r) in
/-- The parameter `ζ` of the relative modularity. -/
def modularityParameter : ℂ :=
  kirbyConst r * ((-1) ^ (r - 1) * ∏ t ∈ range (r - 1), (qBracket r (t + 1 : ℕ) / qBracket r 1) ^ 2)

lemma modularityParameter_ne_zero : modularityParameter r ≠ 0 :=
  mul_ne_zero kirbyConst_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (prod_ne_zero_iff.2 fun t ht => pow_ne_zero _ (div_ne_zero
      (qBracket_natCast_ne_zero t.succ_pos (by have := mem_range.1 ht; omega))
      qBracket_one_ne_zero)))

/-- The product of `d(a)` with the coefficients of `E` on `V_a` does not depend on `a`. -/
lemma kirbyConst_mul_prod_hwCoeff (ha : a ∈ typicalParameters r) :
    kirbyConst r * ∏ t ∈ range (r - 1), hwCoeff r a (t + 1) =
      modularityParameter r / modifiedDim r a := by
  refine (eq_div_iff (modifiedDim_ne_zero ha)).2 ?_
  rw [modularityParameter, modifiedDim, mul_assoc]
  congr 1
  rw [mul_left_comm]
  congr 1
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun t ht => ?_
  have h : qBracket r (a + r - (t + 1 : ℕ)) ≠ 0 :=
    qBracket_add_sub_ne_zero ha t.succ_pos (by have := mem_range.1 ht; omega)
  have h1 : qBracket r (1 : ℂ) ≠ 0 := qBracket_one_ne_zero
  rw [hwCoeff]
  field_simp

/-- Encircling `V_a ⊗ V_a*` by the Kirby colour of the class of `b`. -/
theorem sum_modifiedDim_encircle_dualPair (ha : a ∈ typicalParameters r) (hb : ∀ n : ℤ, b ≠ n) :
    ∑ l ∈ range (halfOrder r), modifiedDim r (b + 2 * l) •
        encircle (highestWeightModule r (b + 2 * l)) (dualPair r a a) =
      (modularityParameter r / modifiedDim r a) •
        (pivotalEvaluation (highestWeightModule r a) ≫
          η_ (highestWeightModule r a) (highestWeightModule r a)ᘁ) := by
  refine hom_ext_dualPair ha ?_
  have hw : dualPairVector r a a ∈ weightSpace (dualPair r a a).obj (2 * ((0 : ℤ) : ℂ)) := by
    simpa using dualPairVector_mem_weightSpace (r := r) (a := a) (c := a)
  rw [linearMap_sum_smul, LinearMap.sum_apply]
  refine (sum_modifiedDim_encircle_apply _ hb 0 hw).trans ?_
  rw [if_pos (by simp), F_pow_E_pow_dualPairVector, smul_smul]
  refine congrArg (· • _) ?_
  rw [← kirbyConst_mul_prod_hwCoeff ha]
  simp

/-- For representatives in different orbits the encircling vanishes. -/
theorem sum_modifiedDim_encircle_dualPair_of_ne (hc : c ∈ typicalParameters r) (hb : ∀ n : ℤ, b ≠ n)
    {m : ℤ} (hac : a - c = 2 * m) (hm : ¬(r : ℤ) ∣ 2 * m) :
    ∑ l ∈ range (halfOrder r), modifiedDim r (b + 2 * l) •
        encircle (highestWeightModule r (b + 2 * l)) (dualPair r a c) = 0 := by
  refine hom_ext_dualPair hc ?_
  rw [linearMap_sum_smul, LinearMap.sum_apply]
  exact (sum_modifiedDim_encircle_apply _ hb m
    (hac ▸ dualPairVector_mem_weightSpace)).trans (if_neg hm)

omit [r.AtLeastTwo] in
/-- Two representatives of a degree are in one orbit only if they are equal. -/
lemma not_dvd_two_mul_sub {i j : ℕ} (hi : i < halfOrder r) (hj : j < halfOrder r) (h : i ≠ j) :
    ¬(r : ℤ) ∣ 2 * ((i : ℤ) - j) := fun hd => by
  have hd' : (halfOrder r : ℤ) ∣ (i : ℤ) - j := by
    rw [halfOrder] at hi hj ⊢
    split_ifs with hr
    · obtain ⟨s, rfl⟩ := hr
      rw [show (s + s) / 2 = s by omega]
      push_cast at hd
      rw [← two_mul] at hd
      exact (Int.mul_dvd_mul_iff_left two_ne_zero).1 hd
    · exact (Int.isCoprime_iff_nat_coprime.2 (by
        simpa [Int.natAbs_natCast, Nat.coprime_two_right] using
          Nat.not_even_iff_odd.1 hr)).dvd_of_dvd_mul_left hd
  exact h (by
    have := Int.eq_zero_of_abs_lt_dvd hd' (abs_lt.2 ⟨by omega, by omega⟩)
    omega)

/-- The Kirby colour of a degree without integers, with the typical trace as weights. -/
lemma sum_projectiveTrace_encircle (hb : ∀ n : ℤ, b ≠ n)
    (hP : ∀ l : Fin (halfOrder r), Projective (highestWeightModule r (b + 2 * (l : ℕ))))
    (W : UnrolledWeightModule r) :
    ∑ l : Fin (halfOrder r), projectiveTrace r _ (hP l)
        (𝟙 (highestWeightModule r (b + 2 * (l : ℕ)))) •
          encircle (highestWeightModule r (b + 2 * (l : ℕ))) W =
      ∑ l ∈ range (halfOrder r), modifiedDim r (b + 2 * l) •
        encircle (highestWeightModule r (b + 2 * l)) W := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun l => modifiedDim r (b + 2 * l) • encircle (highestWeightModule r (b + 2 * l)) W)]
  refine sum_congr rfl fun l _ => ?_
  rw [projectiveTrace_highestWeightModule (Or.inl fun n hn => hb (n - 2 * (l : ℕ))
    (by push_cast; linear_combination hn))]

end Canon.UnrolledWeightModule
