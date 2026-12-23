import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.FormOnWords
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.IntegralFormMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SerreClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleRestriction
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedSl2Integral
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedTriangular
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralTensorInjective

/-!
# Moving a divided `E` past a divided `F`

The coefficients of `E_i^(a) F_j^(b) 1_ν` on the products `F_j^(b-t) E_i^(a-t) 1_ν`, as elements of
`ℤ[q, q⁻¹]`, and the freeness of `_A f` for every Cartan datum.

## Main statements

* `Canon.RootDatum.residue_straighten`: the rule in `U̇`.
* `Canon.NegativeHalf.free_integralForm`: `_A f` is free.
-/

noncomputable section

namespace Canon

open LaurentPolynomial (T)

universe u

namespace NegativeHalf

/-- The integral form of `f` is free, being the Grothendieck group of KLR algebras over `ℚ`. -/
theorem free_integralForm {I : Type u} (D : CartanDatum I) :
    Module.Free (LaurentPolynomial ℤ) (integralForm D) :=
  Module.Free.of_equiv
    (KLR.integralFormEquiv (KLR.strandsSatisfySerre (KLRParameters.khovanovLauda D ℚ))
      (KLR.formAgreesOnWords fun _ _ s => KLR.isRestriction_shuffleModule _ 0 s)).symm

end NegativeHalf

namespace RootDatum

/-- `[x] [x - 1] ⋯ [x - j + 1] / [j]!` at a power of `q` is an integral Laurent polynomial. -/
lemma qFalling_div_qFactorial_mem (d : ℕ) (hd : d ≠ 0) (x : ℤ) (j : ℕ) :
    (qFalling (qVar ^ d) x j : RatFunc ℚ) / qFactorial (qVar ^ d) j ∈ integralLaurent := by
  obtain ⟨c, hc⟩ := sl2RootDatum.qFalling_div_mem x j
  let u : (LaurentPolynomial ℤ)ˣ :=
    ⟨T 1, T (-1), (LaurentPolynomial.T_add 1 (-1)).symm, (LaurentPolynomial.T_add (-1) 1).symm⟩
  have hu : Units.map (integralLaurentHom : LaurentPolynomial ℤ →* RatFunc ℚ) u = qVar := by
    ext; simp [u]
  have hmap : ∀ {S : Type} [CommRing S] (φ : LaurentPolynomial ℤ →+* S),
      φ (qFalling u x j) = qFalling (Units.map (φ : LaurentPolynomial ℤ →* S) u) x j := by
    intro S _ φ
    simp [qFalling, map_prod, map_qInt]
  have h : c * qFactorial u j = qFalling u x j := integralLaurentHom_injective (by
    rw [map_mul, map_qFactorial, hmap, hu, hc,
      div_mul_cancel₀ _ (sl2RootDatum.qFactorial_qVar_ne_zero j)])
  let e : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
    LaurentPolynomial.eval₂ (Int.castRingHom _) (u ^ d)
  have he : Units.map ((integralLaurentHom.comp e : LaurentPolynomial ℤ →+* RatFunc ℚ) :
      LaurentPolynomial ℤ →* RatFunc ℚ) u = qVar ^ d := by
    ext; simp [u, e]
  refine ⟨e c, ?_⟩
  have h' := congrArg (integralLaurentHom.comp e) h
  rw [map_mul, map_qFactorial, hmap, he, RingHom.comp_apply] at h'
  have hne : (qFactorial (qVar ^ d) j : RatFunc ℚ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun s _ => ?_
    rw [qInt_natCast]
    exact qNat_ne_zero _ (fun n hn => qVar_pow_zpow_ne_one hd hn) (Nat.succ_ne_zero s)
  rw [← h', mul_div_cancel_right₀ _ hne]

open SignedIndex

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X)

open scoped Classical in
/-- The coefficient of `F_j^(b-t) E_i^(a-t) 1_ν` in `E_i^(a) F_j^(b) 1_ν`: zero for `b < t`, the
Kronecker delta for `i ≠ j`, and `[a - b + ⟨h_i, ν⟩, t]` at `q_i` for `i = j`. -/
def straighteningCoeff (ν : X) (i j : I) (a b t : ℕ) : integralLaurent :=
  if b < t then 0 else if i = j then
    ⟨qFalling (qVar ^ D.d i) ((a : ℤ) - b + R.coroot i ν) t / qFactorial (qVar ^ D.d i) t,
      qFalling_div_qFactorial_mem _ (D.d_pos i).ne' _ t⟩
  else if t = 0 then 1 else 0

lemma straighteningCoeff_self (ν : X) (i : I) {a b t : ℕ} (ht : t ≤ b) :
    (R.straighteningCoeff ν i i a b t : RatFunc ℚ) =
      qFalling (qVar ^ D.d i) ((a : ℤ) - b + R.coroot i ν) t / qFactorial (qVar ^ D.d i) t := by
  simp [straighteningCoeff, Nat.not_lt.2 ht]

/-- The scalar that clears the factorials of a list of divided letters. -/
def factorialInv (D : CartanDatum I) (s : List (SignedIndex I × ℕ)) : RatFunc ℚ :=
  (s.map fun p => (qFactorial (qVar ^ D.d p.1.index) p.2 : RatFunc ℚ)⁻¹).prod

/-- The rule for moving `E_i^(a)` past `F_j^(b)` on `1_ν`. -/
theorem residue_straighten (lam : X) (i j : I) (a b : ℕ) :
    factorialInv D [(pos i, a), (neg j, b)] •
        R.residue lam (word (expandDivided [(pos i, a), (neg j, b)])) =
      ∑ t ∈ Finset.range (a + 1), (R.straighteningCoeff lam i j a b t : RatFunc ℚ) •
        (factorialInv D [(neg j, b - t), (pos i, a - t)] •
          R.residue lam (word (expandDivided [(neg j, b - t), (pos i, a - t)]))) := by
  simp only [expandDivided_cons, expandDivided_nil, List.append_nil, word_append, word_replicate,
    factorialInv, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    SignedIndex.index]
  by_cases hij : i = j
  · subst hij
    have h := R.residue_pos_pow_mul_neg_pow (lam := lam) i a b []
    simp only [word_nil, mul_one, seqWeight_nil, add_zero] at h
    rw [h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hta := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    rw [smul_smul, smul_smul]
    congr 1
    rcases le_or_gt t b with htb | htb
    · rw [straighteningCoeff_self R lam i htb, commutationCoeff]
      set Q := qVar ^ D.d i
      have hq : ∀ n, (qFactorial Q n : RatFunc ℚ) ≠ 0 := fun n =>
        Finset.prod_ne_zero_iff.2 fun s _ => by
          rw [qInt_natCast]
          exact qNat_ne_zero _ (fun m hm => qVar_pow_zpow_ne_one (D.d_pos i).ne' hm)
            (Nat.succ_ne_zero s)
      have ha := qBinom_mul_qFactorial Q t (a - t)
      have hb := qBinom_mul_qFactorial Q t (b - t)
      rw [show t + (a - t) = a by omega] at ha
      rw [show t + (b - t) = b by omega] at hb
      have hf : (qFalling Q (b : ℤ) t : RatFunc ℚ) = qFactorial Q t * qBinom Q b t := by
        refine mul_right_cancel₀ (hq (b - t)) ?_
        rw [mul_comm (qFactorial Q t), hb]
        have hsplit : ∀ n : ℕ, n ≤ b →
            (qFalling Q (b : ℤ) n : RatFunc ℚ) * qFactorial Q (b - n) = qFactorial Q b := by
          intro n hn
          induction n with
          | zero => simp [qFalling]
          | succ n ih =>
            rw [← ih (by omega), qFalling_succ, show b - n = (b - (n + 1)) + 1 by omega,
              qFactorial_succ, ← qInt_natCast, show ((b - (n + 1) + 1 : ℕ) : ℤ) = (b : ℤ) - n by
                omega]
            ring
        exact hsplit t htb
      rw [hf]
      have h1 := hq a; have h2 := hq b; have h3 := hq t; have h4 := hq (a - t)
      have h5 := hq (b - t)
      field_simp
      linear_combination (qFalling Q ((a : ℤ) - b + R.coroot i lam) t) *
        (qBinom Q b t * qFactorial Q (b - t) * qFactorial Q t) * ha +
          (qFalling Q ((a : ℤ) - b + R.coroot i lam) t) * qFactorial Q a * hb
    · simp [commutationCoeff, straighteningCoeff, htb, qFalling_natCast_eq_zero _ htb]
  · have hc : Commute (R.leftMul lam (word [pos i])) (R.leftMul lam (word [neg j])) := by
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, ← word_append, ← word_append]
      refine sub_eq_zero.1 ?_
      rw [← map_sub]
      exact R.leftMul_eq_zero lam fun ν => .commute i j hij
    have h := DFunLike.congr_fun (hc.pow_pow a b).eq (R.residue lam 1)
    simp only [← map_pow, ← map_mul, leftMul_residue, mul_one] at h
    rw [Finset.sum_eq_single 0]
    · simp [straighteningCoeff, hij, h, mul_comm]
    · intro t _ ht
      simp [straighteningCoeff, hij, ht]
    · simp

end RootDatum

end Canon

end
