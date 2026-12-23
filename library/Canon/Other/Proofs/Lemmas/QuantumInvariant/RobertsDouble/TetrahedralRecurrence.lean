import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.RacahContiguous

/-!
# The strand recursion of the tetrahedral coefficient

The tetrahedral coefficient satisfies the relations by which a coloured tetrahedral network loses
one strand: a two-term recursion at a corner where the first two colours share a strand and, where
they share none, a one-term recursion down to a trihedral coefficient.

## Main results

* `Canon.RobertsDouble.tetrahedralCoefficient_recurrence`
* `Canon.RobertsDouble.tetrahedralCoefficient_move`
* `Canon.RobertsDouble.tetrahedralCoefficient_eq_theta`
* `Canon.RobertsDouble.eq_tetrahedralCoefficient`
-/

namespace Canon.RobertsDouble

open Finset

variable {K : Type*} [Field K] (q : Kˣ)

/-- The quantum factorial of a successor. -/
theorem qFactorial_add_one (n : ℕ) :
    qFactorial q (n + 1) = qFactorial q n * qInt q ((n : ℤ) + 1) := by
  rw [qFactorial, prod_range_succ, qFactorial, Nat.cast_succ]

/-- Quantum factorials below the first vanishing quantum integer are non-zero. -/
theorem qFactorial_ne_zero_of_lt {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) {n : ℕ}
    (hn : n < r) : qFactorial q n ≠ 0 :=
  prod_ne_zero_iff.2 fun j hj => hq _ (Nat.succ_pos j) (by rw [mem_range] at hj; omega)

/-- The face sums as integers. -/
def intFaceSums (i j k l m n : ℕ) : Fin 4 → ℤ :=
  ![(((i + j + k) / 2 : ℕ) : ℤ), (((i + m + n) / 2 : ℕ) : ℤ), (((j + l + n) / 2 : ℕ) : ℤ),
    (((k + l + m) / 2 : ℕ) : ℤ)]

/-- The quadrilateral sums as integers. -/
def intQuadSums (i j k l m n : ℕ) : Fin 3 → ℤ :=
  ![(((i + j + l + m) / 2 : ℕ) : ℤ), (((i + k + l + n) / 2 : ℕ) : ℤ),
    (((j + k + m + n) / 2 : ℕ) : ℤ)]

/-- The quantum 6j-symbol is the Racah sum over any range beyond a quadrilateral sum. -/
theorem quantumSixJ_eq_sum_range (i j k l m n : ℕ) {M : ℕ} (hM : (i + j + l + m) / 2 < M) :
    quantumSixJ q i j k l m n =
      ∑ z ∈ range M, racahTerm q (intFaceSums i j k l m n) (intQuadSums i j k l m n) z := by
  have hcast : ∀ a, intFaceSums i j k l m n a = (faceSums i j k l m n a : ℤ) := fun a => by
    fin_cases a <;> rfl
  have hcast' : ∀ b, intQuadSums i j k l m n b = (quadSums i j k l m n b : ℤ) := fun b => by
    fin_cases b <;> rfl
  rw [quantumSixJ]
  refine (sum_congr rfl fun z hz => ?_).trans (sum_subset (fun z hz => ?_) fun z _ hz => ?_)
  · rw [mem_Icc, Finset.sup_le_iff, Finset.le_inf'_iff] at hz
    have ha : ∀ a, invFactorial q ((z : ℤ) - intFaceSums i j k l m n a) =
        (qFactorial q (z - faceSums i j k l m n a))⁻¹ := fun a => by
      rw [hcast, ← Nat.cast_sub (hz.1 a (mem_univ a)), invFactorial_natCast]
    have hb : ∀ b, invFactorial q (intQuadSums i j k l m n b - z) =
        (qFactorial q (quadSums i j k l m n b - z))⁻¹ := fun b => by
      rw [hcast', ← Nat.cast_sub (hz.2 b (mem_univ b)), invFactorial_natCast]
    simp only [racahTerm, ha, hb, prod_inv_distrib, div_eq_mul_inv, mul_inv]
  · rw [mem_Icc, Finset.le_inf'_iff] at hz
    have h0 : z ≤ (i + j + l + m) / 2 := hz.2 0 (mem_univ _)
    exact mem_range.2 (by omega)
  · rw [mem_Icc, not_and_or, Finset.sup_le_iff, Finset.le_inf'_iff] at hz
    refine racahTerm_eq_zero_of_lt q ?_
    simp only [mem_univ, forall_true_left, not_forall, not_le] at hz
    rcases hz with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨a, by rw [hcast]; omega⟩
    · exact Or.inr ⟨b, by rw [hcast']; omega⟩

/-- The quantum 6j-symbol vanishes when a face sum exceeds a quadrilateral sum. -/
theorem quantumSixJ_eq_zero {i j k l m n : ℕ} (a : Fin 4) (b : Fin 3)
    (h : quadSums i j k l m n b < faceSums i j k l m n a) : quantumSixJ q i j k l m n = 0 := by
  rw [quantumSixJ, Icc_eq_empty, sum_empty]
  exact fun hle => absurd (((le_sup (mem_univ a)).trans hle).trans (inf'_le _ (mem_univ b)))
    (not_le.2 h)

/-- The contiguous relation for the quantum 6j-symbol at the corner of the first two colours. -/
theorem quantumSixJ_contiguous {r i j k l m n : ℕ}
    (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) (h : IsAdmissibleSextuple r i j k l m n)
    (hk : k < i + j) :
    qInt q ((n : ℤ) + 1) * qInt q (((i + j - k) / 2 : ℕ) : ℤ) * quantumSixJ q i j k l m n =
      qInt q ((((l + n - j) / 2 : ℕ) : ℤ) + 1) * qInt q ((((m + n - i) / 2 : ℕ) : ℤ) + 1) *
          quantumSixJ q (i - 1) (j - 1) k l m (n + 1) -
        qInt q ((((i + m + n) / 2 : ℕ) : ℤ) + 1) * qInt q ((((j + l + n) / 2 : ℕ) : ℤ) + 1) *
          quantumSixJ q (i - 1) (j - 1) k l m (n - 1) := by
  obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨x₁, p₁⟩, s₁⟩, ⟨⟨-, hl, hn⟩, t₂, ⟨x₂, p₂⟩, s₂⟩,
    ⟨⟨-, hm, -⟩, t₃, ⟨x₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨x₄, p₄⟩, s₄⟩⟩ := h
  have hkey := racahSum_contiguous q hq (T₀ := ((i + j + k) / 2 : ℕ))
      (T₁ := ((i + m + n) / 2 : ℕ)) (T₂ := ((j + l + n) / 2 : ℕ)) (T₃ := ((k + l + m) / 2 : ℕ))
      (Q₀ := ((i + j + l + m) / 2 : ℕ)) (Q₁ := ((i + k + l + n) / 2 : ℕ))
      (Q₂ := ((j + k + m + n) / 2 : ℕ)) (by omega)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega)
      (by omega) (M := (i + j + l + m) / 2 + 1) (by omega)
  have eT : ∀ n', intFaceSums (i - 1) (j - 1) k l m n' =
      ![(((i + j + k) / 2 : ℕ) : ℤ) - 1, (((i - 1 + m + n') / 2 : ℕ) : ℤ),
        (((j - 1 + l + n') / 2 : ℕ) : ℤ), (((k + l + m) / 2 : ℕ) : ℤ)] := fun n' => by
    rw [intFaceSums, show (((i - 1 + (j - 1) + k) / 2 : ℕ) : ℤ) =
      (((i + j + k) / 2 : ℕ) : ℤ) - 1 by omega]
  have eTp : intFaceSums (i - 1) (j - 1) k l m (n + 1) =
      ![(((i + j + k) / 2 : ℕ) : ℤ) - 1, (((i + m + n) / 2 : ℕ) : ℤ),
        (((j + l + n) / 2 : ℕ) : ℤ), (((k + l + m) / 2 : ℕ) : ℤ)] := by
    rw [eT, show i - 1 + m + (n + 1) = i + m + n by omega,
      show j - 1 + l + (n + 1) = j + l + n by omega]
  have eQp : intQuadSums (i - 1) (j - 1) k l m (n + 1) =
      ![(((i + j + l + m) / 2 : ℕ) : ℤ) - 1, (((i + k + l + n) / 2 : ℕ) : ℤ),
        (((j + k + m + n) / 2 : ℕ) : ℤ)] := by
    rw [intQuadSums, show i - 1 + k + l + (n + 1) = i + k + l + n by omega,
      show j - 1 + k + m + (n + 1) = j + k + m + n by omega,
      show (((i - 1 + (j - 1) + l + m) / 2 : ℕ) : ℤ) =
        (((i + j + l + m) / 2 : ℕ) : ℤ) - 1 by omega]
  -- for `n = 0` the last term is empty: its window ends below the fourth face sum
  have hthird : quantumSixJ q (i - 1) (j - 1) k l m (n - 1) =
      ∑ z ∈ range ((i + j + l + m) / 2 + 1),
        racahTerm q ![(((i + j + k) / 2 : ℕ) : ℤ) - 1, (((i + m + n) / 2 : ℕ) : ℤ) - 1,
          (((j + l + n) / 2 : ℕ) : ℤ) - 1, (((k + l + m) / 2 : ℕ) : ℤ)]
          ![(((i + j + l + m) / 2 : ℕ) : ℤ) - 1, (((i + k + l + n) / 2 : ℕ) : ℤ) - 1,
            (((j + k + m + n) / 2 : ℕ) : ℤ) - 1] z := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [sum_eq_zero fun z _ => racahTerm_eq_zero_of_lt q ?_, quantumSixJ_eq_zero q 3 1]
      · simp only [faceSums, quadSums, Matrix.cons_val, Matrix.cons_val_one]
        omega
      · by_cases hz : (z : ℤ) < (((k + l + m) / 2 : ℕ) : ℤ)
        · exact Or.inl ⟨3, hz⟩
        · exact Or.inr ⟨1, by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega⟩
    have eTm : intFaceSums (i - 1) (j - 1) k l m (n - 1) =
        ![(((i + j + k) / 2 : ℕ) : ℤ) - 1, (((i + m + n) / 2 : ℕ) : ℤ) - 1,
          (((j + l + n) / 2 : ℕ) : ℤ) - 1, (((k + l + m) / 2 : ℕ) : ℤ)] := by
      rw [eT, show (((i - 1 + m + (n - 1)) / 2 : ℕ) : ℤ) = (((i + m + n) / 2 : ℕ) : ℤ) - 1 by omega,
        show (((j - 1 + l + (n - 1)) / 2 : ℕ) : ℤ) = (((j + l + n) / 2 : ℕ) : ℤ) - 1 by omega]
    have eQm : intQuadSums (i - 1) (j - 1) k l m (n - 1) =
        ![(((i + j + l + m) / 2 : ℕ) : ℤ) - 1, (((i + k + l + n) / 2 : ℕ) : ℤ) - 1,
          (((j + k + m + n) / 2 : ℕ) : ℤ) - 1] := by
      rw [intQuadSums, show (((i - 1 + k + l + (n - 1)) / 2 : ℕ) : ℤ) =
          (((i + k + l + n) / 2 : ℕ) : ℤ) - 1 by omega,
        show (((j - 1 + k + m + (n - 1)) / 2 : ℕ) : ℤ) =
          (((j + k + m + n) / 2 : ℕ) : ℤ) - 1 by omega,
        show (((i - 1 + (j - 1) + l + m) / 2 : ℕ) : ℤ) =
          (((i + j + l + m) / 2 : ℕ) : ℤ) - 1 by omega]
    rw [quantumSixJ_eq_sum_range q (i - 1) (j - 1) k l m (n - 1)
      (M := (i + j + l + m) / 2 + 1) (by omega), eTm, eQm]
  rw [quantumSixJ_eq_sum_range q i j k l m n (M := (i + j + l + m) / 2 + 1) (by omega),
    quantumSixJ_eq_sum_range q (i - 1) (j - 1) k l m (n + 1) (M := (i + j + l + m) / 2 + 1)
      (by omega), hthird, eTp, eQp, intFaceSums, intQuadSums]
  convert hkey using 4 <;> first | omega | (congr 1; omega)

/-- When the first two colours share no strand the Racah sum has a single term. -/
theorem quantumSixJ_of_eq {r i j k l m n : ℕ} (h : IsAdmissibleSextuple r i j k l m n)
    (hk : k = i + j) :
    quantumSixJ q i j k l m n =
      (-1) ^ ((k + l + m) / 2) * qFactorial q ((k + l + m) / 2 + 1) /
        ((qFactorial q ((l + m - k) / 2) * qFactorial q ((j + l - n) / 2) *
          qFactorial q ((i + m - n) / 2)) *
        (qFactorial q ((n + i - m) / 2) * qFactorial q ((n + j - l) / 2))) := by
  obtain ⟨⟨-, t₁, ⟨x₁, p₁⟩, s₁⟩, ⟨-, t₂, ⟨x₂, p₂⟩, s₂⟩, ⟨-, t₃, ⟨x₃, p₃⟩, s₃⟩,
    ⟨-, t₄, ⟨x₄, p₄⟩, s₄⟩⟩ := h
  have hw : Icc (univ.sup (faceSums i j k l m n))
      (univ.inf' univ_nonempty (quadSums i j k l m n)) = {(k + l + m) / 2} := by
    ext z
    simp only [mem_Icc, mem_singleton, Finset.sup_le_iff, Finset.le_inf'_iff, mem_univ,
      forall_true_left, Fin.forall_fin_succ, Fin.forall_fin_zero, faceSums, quadSums,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    refine ⟨fun hz => by omega, fun hz => ⟨⟨?_, ?_, ?_, ?_, trivial⟩, ?_, ?_, ?_, trivial⟩⟩ <;>
      omega
  rw [quantumSixJ, hw, sum_singleton]
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, faceSums, quadSums, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [show (k + l + m) / 2 - (i + j + k) / 2 = (l + m - k) / 2 by omega,
    show (k + l + m) / 2 - (i + m + n) / 2 = (j + l - n) / 2 by omega,
    show (k + l + m) / 2 - (j + l + n) / 2 = (i + m - n) / 2 by omega,
    show (k + l + m) / 2 - (k + l + m) / 2 = 0 by omega,
    show (i + j + l + m) / 2 - (k + l + m) / 2 = 0 by omega,
    show (i + k + l + n) / 2 - (k + l + m) / 2 = (n + i - m) / 2 by omega,
    show (j + k + m + n) / 2 - (k + l + m) / 2 = (n + j - l) / 2 by omega]
  simp [qFactorial]

/-- A non-empty quantum factorial as a product. -/
theorem qFactorial_eq_pred {x : ℕ} (hx : 0 < x) :
    qFactorial q x = qFactorial q (x - 1) * qInt q (x : ℤ) := by
  conv_lhs => rw [show x = x - 1 + 1 by omega, qFactorial_add_one]
  rw [show ((x - 1 : ℕ) : ℤ) + 1 = x by omega]

/-- The factor common to the three terms of the recursion. -/
noncomputable def commonFactor (i j k l m n : ℕ) : K :=
  (∏ b, ∏ a, qFactorial q (quadSums i j k l m n b - faceSums i j k l m n a)) /
      (qFactorial q i * qFactorial q j * qFactorial q k *
        qFactorial q l * qFactorial q m * qFactorial q n) /
    (qInt q ((n : ℤ) + 1) * qInt q ((i + j - k) / 2 : ℕ))

/-- The term of the recursion in which the last colour rises. -/
theorem recurrence_raise {r i j k l m n : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
    (h : IsAdmissibleSextuple r i j k l m n) (hk : k < i + j) :
    qInt q ((i + m - n) / 2 : ℕ) * qInt q ((j + l - n) / 2 : ℕ) /
        (qInt q i * qInt q j) * tetrahedralCoefficient q (i - 1) (j - 1) k l m (n + 1) =
      commonFactor q i j k l m n * (qInt q ((((l + n - j) / 2 : ℕ) : ℤ) + 1) *
        qInt q ((((m + n - i) / 2 : ℕ) : ℤ) + 1) *
        quantumSixJ q (i - 1) (j - 1) k l m (n + 1)) := by
  obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨x₁, p₁⟩, s₁⟩, ⟨⟨-, hl, hn⟩, t₂, ⟨x₂, p₂⟩, s₂⟩,
    ⟨⟨-, hm, -⟩, t₃, ⟨x₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨x₄, p₄⟩, s₄⟩⟩ := id h
  have hx : qInt q ((i + j - k) / 2 : ℕ) ≠ 0 := hq _ (by omega) (by omega)
  have hi0 := qFactorial_eq_pred q (x := i) (by omega)
  have hj0 := qFactorial_eq_pred q (x := j) (by omega)
  by_cases hzero : (i + m - n) / 2 = 0 ∨ (j + l - n) / 2 = 0
  · have hS : quantumSixJ q (i - 1) (j - 1) k l m (n + 1) = 0 := by
      rcases hzero with h0 | h0
      · refine quantumSixJ_eq_zero q 2 0 ?_
        simp only [faceSums, quadSums, Matrix.cons_val, Matrix.cons_val_zero]
        omega
      · refine quantumSixJ_eq_zero q 1 0 ?_
        simp only [faceSums, quadSums, Matrix.cons_val_one, Matrix.cons_val_zero]
        omega
    simp only [tetrahedralCoefficient, hS, mul_zero]
  rw [not_or] at hzero
  have hadm : IsAdmissibleSextuple r (i - 1) (j - 1) k l m (n + 1) := by
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
      ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;> first | omega | (rw [Nat.even_iff]; omega)
  rw [commonFactor, tetrahedralCoefficient, quadSums_sub_faceSums_prod h,
    quadSums_sub_faceSums_prod hadm,
    show (i - 1 + (j - 1) - k) / 2 = (i + j - k) / 2 - 1 by omega,
    show (j - 1 + k - (i - 1)) / 2 = (j + k - i) / 2 by omega,
    show (k + (i - 1) - (j - 1)) / 2 = (k + i - j) / 2 by omega,
    show (j - 1 + l - (n + 1)) / 2 = (j + l - n) / 2 - 1 by omega,
    show (l + (n + 1) - (j - 1)) / 2 = (l + n - j) / 2 + 1 by omega,
    show (n + 1 + (j - 1) - l) / 2 = (n + j - l) / 2 by omega,
    show (i - 1 + m - (n + 1)) / 2 = (i + m - n) / 2 - 1 by omega,
    show (m + (n + 1) - (i - 1)) / 2 = (m + n - i) / 2 + 1 by omega,
    show (n + 1 + (i - 1) - m) / 2 = (n + i - m) / 2 by omega,
    qFactorial_add_one q ((l + n - j) / 2), qFactorial_add_one q ((m + n - i) / 2),
    qFactorial_add_one q n, qFactorial_eq_pred q (x := (i + j - k) / 2) (by omega),
    qFactorial_eq_pred q (x := (j + l - n) / 2) (by omega),
    qFactorial_eq_pred q (x := (i + m - n) / 2) (by omega), hi0, hj0]
  refine (mul_one _).symm.trans ((congrArg (_ * ·) (mul_inv_cancel₀ hx).symm).trans ?_)
  ring

/-- The term of the recursion in which the last colour falls. -/
theorem recurrence_lower {r i j k l m n : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
    (h : IsAdmissibleSextuple r i j k l m n) (hk : k < i + j) :
    qInt q ((n + i - m) / 2 : ℕ) * qInt q ((n + j - l) / 2 : ℕ) *
          qInt q (((i + m + n) / 2 : ℕ) + 1) * qInt q (((j + l + n) / 2 : ℕ) + 1) /
        (qInt q i * qInt q j * qInt q n * qInt q ((n : ℤ) + 1)) *
        tetrahedralCoefficient q (i - 1) (j - 1) k l m (n - 1) =
      commonFactor q i j k l m n * (qInt q ((((i + m + n) / 2 : ℕ) : ℤ) + 1) *
        qInt q ((((j + l + n) / 2 : ℕ) : ℤ) + 1) *
        quantumSixJ q (i - 1) (j - 1) k l m (n - 1)) := by
  obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨x₁, p₁⟩, s₁⟩, ⟨⟨-, hl, hn⟩, t₂, ⟨x₂, p₂⟩, s₂⟩,
    ⟨⟨-, hm, -⟩, t₃, ⟨x₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨x₄, p₄⟩, s₄⟩⟩ := id h
  have hx : qInt q ((i + j - k) / 2 : ℕ) ≠ 0 := hq _ (by omega) (by omega)
  have hi0 := qFactorial_eq_pred q (x := i) (by omega)
  have hj0 := qFactorial_eq_pred q (x := j) (by omega)
  by_cases hzero : (n + i - m) / 2 = 0 ∨ (n + j - l) / 2 = 0
  · have hS : quantumSixJ q (i - 1) (j - 1) k l m (n - 1) = 0 := by
      rcases hzero with h0 | h0
      · refine quantumSixJ_eq_zero q 3 1 ?_
        simp only [faceSums, quadSums, Matrix.cons_val, Matrix.cons_val_one]
        omega
      · refine quantumSixJ_eq_zero q 3 2 ?_
        simp only [faceSums, quadSums, Matrix.cons_val]
        omega
    simp only [tetrahedralCoefficient, hS, mul_zero]
  rw [not_or] at hzero
  have hadm : IsAdmissibleSextuple r (i - 1) (j - 1) k l m (n - 1) := by
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
      ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;> first | omega | (rw [Nat.even_iff]; omega)
  rw [commonFactor, tetrahedralCoefficient, quadSums_sub_faceSums_prod h,
    quadSums_sub_faceSums_prod hadm,
    show (i - 1 + (j - 1) - k) / 2 = (i + j - k) / 2 - 1 by omega,
    show (j - 1 + k - (i - 1)) / 2 = (j + k - i) / 2 by omega,
    show (k + (i - 1) - (j - 1)) / 2 = (k + i - j) / 2 by omega,
    show (j - 1 + l - (n - 1)) / 2 = (j + l - n) / 2 by omega,
    show (l + (n - 1) - (j - 1)) / 2 = (l + n - j) / 2 by omega,
    show (n - 1 + (j - 1) - l) / 2 = (n + j - l) / 2 - 1 by omega,
    show (i - 1 + m - (n - 1)) / 2 = (i + m - n) / 2 by omega,
    show (m + (n - 1) - (i - 1)) / 2 = (m + n - i) / 2 by omega,
    show (n - 1 + (i - 1) - m) / 2 = (n + i - m) / 2 - 1 by omega,
    qFactorial_eq_pred q (x := n) (by omega),
    qFactorial_eq_pred q (x := (i + j - k) / 2) (by omega),
    qFactorial_eq_pred q (x := (n + j - l) / 2) (by omega),
    qFactorial_eq_pred q (x := (n + i - m) / 2) (by omega), hi0, hj0]
  refine (mul_one _).symm.trans ((congrArg (_ * ·) (mul_inv_cancel₀ hx).symm).trans ?_)
  ring

/-- The tetrahedral coefficient loses a strand at a corner where the first two colours share
one. -/
theorem tetrahedralCoefficient_recurrence {r i j k l m n : ℕ}
    (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) (h : IsAdmissibleSextuple r i j k l m n)
    (hk : k < i + j) :
    tetrahedralCoefficient q i j k l m n =
      qInt q ((i + m - n) / 2 : ℕ) * qInt q ((j + l - n) / 2 : ℕ) / (qInt q i * qInt q j) *
          tetrahedralCoefficient q (i - 1) (j - 1) k l m (n + 1) -
        qInt q ((n + i - m) / 2 : ℕ) * qInt q ((n + j - l) / 2 : ℕ) *
              qInt q (((i + m + n) / 2 : ℕ) + 1) * qInt q (((j + l + n) / 2 : ℕ) + 1) /
            (qInt q i * qInt q j * qInt q n * qInt q ((n : ℤ) + 1)) *
          tetrahedralCoefficient q (i - 1) (j - 1) k l m (n - 1) := by
  obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨x₁, p₁⟩, s₁⟩, ⟨⟨-, hl, hn⟩, t₂, ⟨x₂, p₂⟩, s₂⟩,
    ⟨⟨-, hm, -⟩, t₃, ⟨x₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨x₄, p₄⟩, s₄⟩⟩ := id h
  have hnz : qInt q ((n : ℤ) + 1) * qInt q ((i + j - k) / 2 : ℕ) ≠ 0 :=
    mul_ne_zero (by simpa using hq (n + 1) (Nat.succ_pos n) (by omega))
      (hq _ (by omega) (by omega))
  have h₀ : tetrahedralCoefficient q i j k l m n = commonFactor q i j k l m n *
      (qInt q ((n : ℤ) + 1) * qInt q ((i + j - k) / 2 : ℕ) * quantumSixJ q i j k l m n) := by
    rw [commonFactor, ← mul_assoc, div_mul_cancel₀ _ hnz, tetrahedralCoefficient]
  rw [h₀, quantumSixJ_contiguous q hq h hk, recurrence_raise q hq h hk,
    recurrence_lower q hq h hk, mul_sub]

/-- With no strand shared by the first two colours, a strand moves from the second colour to the
first across the last one. -/
theorem tetrahedralCoefficient_move {r i j k l m n : ℕ}
    (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) (h : IsAdmissibleSextuple r i j k l m n)
    (hk : k = i + j) (hl : l < j + n) :
    tetrahedralCoefficient q i j k l m n =
      qInt q ((m + n - i) / 2 : ℕ) / qInt q n *
        tetrahedralCoefficient q (i + 1) (j - 1) k l m (n - 1) := by
  obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨x₁, p₁⟩, s₁⟩, ⟨⟨-, hl', hn⟩, t₂, ⟨x₂, p₂⟩, s₂⟩,
    ⟨⟨-, hm, -⟩, t₃, ⟨x₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨x₄, p₄⟩, s₄⟩⟩ := id h
  subst hk
  have hz : ∀ {d : ℕ}, 0 < d → d < r → qInt q (d : ℤ) ≠ 0 := fun h0 hd => hq _ h0 hd
  have hadm : IsAdmissibleSextuple r (i + 1) (j - 1) (i + j) l m (n - 1) := by
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
      ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;> first | omega | (rw [Nat.even_iff]; omega)
  rw [tetrahedralCoefficient, tetrahedralCoefficient, quadSums_sub_faceSums_prod h,
    quadSums_sub_faceSums_prod hadm, quantumSixJ_of_eq q h rfl,
    quantumSixJ_of_eq q hadm (by omega),
    show (i + 1 + (j - 1) - (i + j)) / 2 = (i + j - (i + j)) / 2 by omega,
    show (j - 1 + (i + j) - (i + 1)) / 2 = (j + (i + j) - i) / 2 - 1 by omega,
    show (i + j + (i + 1) - (j - 1)) / 2 = (i + j + i - j) / 2 + 1 by omega,
    show (j - 1 + l - (n - 1)) / 2 = (j + l - n) / 2 by omega,
    show (l + (n - 1) - (j - 1)) / 2 = (l + n - j) / 2 by omega,
    show (n - 1 + (j - 1) - l) / 2 = (n + j - l) / 2 - 1 by omega,
    show (i + 1 + m - (n - 1)) / 2 = (i + m - n) / 2 + 1 by omega,
    show (m + (n - 1) - (i + 1)) / 2 = (m + n - i) / 2 - 1 by omega,
    show (n - 1 + (i + 1) - m) / 2 = (n + i - m) / 2 by omega,
    show (j + (i + j) - i) / 2 = j by omega, show (i + j + i - j) / 2 = i by omega,
    qFactorial_add_one q i, qFactorial_add_one q ((i + m - n) / 2),
    qFactorial_eq_pred q (x := j) (by omega), qFactorial_eq_pred q (x := n) (by omega),
    qFactorial_eq_pred q (x := (n + j - l) / 2) (by omega),
    qFactorial_eq_pred q (x := (m + n - i) / 2) (by omega)]
  have hij : qInt q ((i : ℤ) + 1) * (qInt q ((i : ℤ) + 1))⁻¹ *
      (qInt q (((i + m - n) / 2 : ℕ) + 1) * (qInt q (((i + m - n) / 2 : ℕ) + 1))⁻¹) = 1 := by
    rw [mul_inv_cancel₀, mul_inv_cancel₀, mul_one]
    · simpa using hz (d := (i + m - n) / 2 + 1) (by omega) (by omega)
    · simpa using hz (d := i + 1) (by omega) (by omega)
  have hjb : qInt q (j : ℤ) * (qInt q (j : ℤ))⁻¹ *
      (qInt q ((n + j - l) / 2 : ℕ) * (qInt q ((n + j - l) / 2 : ℕ))⁻¹) = 1 := by
    rw [mul_inv_cancel₀ (hz (d := j) (by omega) (by omega)),
      mul_inv_cancel₀ (hz (by omega) (by omega)), mul_one]
  refine (mul_one _).symm.trans (Eq.trans ?_ (mul_one _))
  refine (congrArg (_ * ·) hij.symm).trans (Eq.trans ?_ (congrArg (_ * ·) hjb))
  ring

/-- With no strand shared by the first two colours, nor by the second and the last, the
tetrahedral coefficient is the trihedral one of the last face. -/
theorem tetrahedralCoefficient_eq_theta {r i j k l m n : ℕ}
    (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) (h : IsAdmissibleSextuple r i j k l m n)
    (hk : k = i + j) (hl : l = j + n) :
    tetrahedralCoefficient q i j k l m n = thetaCoefficient q k l m := by
  obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨x₁, p₁⟩, s₁⟩, ⟨⟨-, hl', hn⟩, t₂, ⟨x₂, p₂⟩, s₂⟩,
    ⟨⟨-, hm, -⟩, t₃, ⟨x₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨x₄, p₄⟩, s₄⟩⟩ := id h
  subst hk hl
  have hf : ∀ {d : ℕ}, d ≤ r - 2 → qFactorial q d ≠ 0 := fun {d} hd => by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp [qFactorial]
    · exact qFactorial_ne_zero_of_lt q hq (by omega)
  rw [tetrahedralCoefficient, quadSums_sub_faceSums_prod h, quantumSixJ_of_eq q h rfl,
    thetaCoefficient, show (i + j - (i + j)) / 2 = 0 by omega,
    show (j + (i + j) - i) / 2 = j by omega, show (i + j + i - j) / 2 = i by omega,
    show (j + (j + n) - n) / 2 = j by omega, show (j + n + n - j) / 2 = n by omega,
    show (n + j - (j + n)) / 2 = 0 by omega,
    show (i + j + (j + n) - m) / 2 = j + (n + i - m) / 2 by omega,
    show (j + n + m - (i + j)) / 2 = (m + n - i) / 2 by omega,
    show (m + (i + j) - (j + n)) / 2 = (i + m - n) / 2 by omega]
  have := hf (d := i) (by omega)
  have := hf (d := j) (by omega)
  have := hf (d := n) (by omega)
  have := hf (d := (i + m - n) / 2) (by omega)
  have := hf (d := (n + i - m) / 2) (by omega)
  have := hf (d := (m + n - i) / 2) (by omega)
  have h0 : qFactorial q 0 = 1 := by simp [qFactorial]
  simp only [h0]
  field_simp

/-- A function of six colours with the two-term recursion and the values of the tetrahedral
coefficient where the first two colours share no strand is the tetrahedral coefficient. -/
theorem eq_tetrahedralCoefficient {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
    (N : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K)
    (hrec : ∀ i j k l m n, IsAdmissibleSextuple r i j k l m n → k < i + j →
      N i j k l m n =
        qInt q ((i + m - n) / 2 : ℕ) * qInt q ((j + l - n) / 2 : ℕ) / (qInt q i * qInt q j) *
            N (i - 1) (j - 1) k l m (n + 1) -
          qInt q ((n + i - m) / 2 : ℕ) * qInt q ((n + j - l) / 2 : ℕ) *
                qInt q (((i + m + n) / 2 : ℕ) + 1) * qInt q (((j + l + n) / 2 : ℕ) + 1) /
              (qInt q i * qInt q j * qInt q n * qInt q ((n : ℤ) + 1)) *
            N (i - 1) (j - 1) k l m (n - 1))
    (hbase : ∀ i j k l m n, IsAdmissibleSextuple r i j k l m n → k = i + j →
      N i j k l m n = tetrahedralCoefficient q i j k l m n) :
    ∀ i j k l m n, IsAdmissibleSextuple r i j k l m n →
      N i j k l m n = tetrahedralCoefficient q i j k l m n := by
  suffices H : ∀ s i j k l m n, i + j = s → IsAdmissibleSextuple r i j k l m n →
      N i j k l m n = tetrahedralCoefficient q i j k l m n from
    fun i j k l m n => H _ i j k l m n rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i j k l m n hs h
    rcases eq_or_lt_of_le h.1.2.1.1 with hk | hk
    · exact hbase i j k l m n h hk
    rw [hrec i j k l m n h hk, tetrahedralCoefficient_recurrence q hq h hk]
    -- a term whose six colours are not admissible has coefficient zero
    have hzero : ∀ {x : ℕ}, x = 0 → qInt q (x : ℤ) = 0 := fun hx => by simp [hx, qInt, qNat]
    obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨x₁, p₁⟩, s₁⟩, ⟨⟨-, hl, hn⟩, t₂, ⟨x₂, p₂⟩, s₂⟩,
      ⟨⟨-, hm, -⟩, t₃, ⟨x₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨x₄, p₄⟩, s₄⟩⟩ := id h
    congr 1
    · by_cases hA : (i + m - n) / 2 = 0
      · simp only [hzero hA, zero_mul, zero_div]
      by_cases hB : (j + l - n) / 2 = 0
      · simp only [hzero hB, zero_mul, mul_zero, zero_div]
      congr 1
      refine ih _ (by omega) _ _ _ _ _ _ rfl ?_
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
        ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;> first | omega | (rw [Nat.even_iff]; omega)
    · by_cases hA : (n + i - m) / 2 = 0
      · simp only [hzero hA, zero_mul, zero_div]
      by_cases hB : (n + j - l) / 2 = 0
      · simp only [hzero hB, zero_mul, mul_zero, zero_div]
      congr 1
      refine ih _ (by omega) _ _ _ _ _ _ rfl ?_
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
        ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;> first | omega | (rw [Nat.even_iff]; omega)

/-- A function of six colours with the one-term recursion and trihedral values at its end has the
values of the tetrahedral coefficient where the first two colours share no strand. -/
theorem eq_tetrahedralCoefficient_of_eq {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
    (N : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K)
    (hmove : ∀ i j k l m n, IsAdmissibleSextuple r i j k l m n → k = i + j → l < j + n →
      N i j k l m n =
        qInt q ((m + n - i) / 2 : ℕ) / qInt q n * N (i + 1) (j - 1) k l m (n - 1))
    (htheta : ∀ i j k l m n, IsAdmissibleSextuple r i j k l m n → k = i + j → l = j + n →
      N i j k l m n = thetaCoefficient q k l m) :
    ∀ i j k l m n, IsAdmissibleSextuple r i j k l m n → k = i + j →
      N i j k l m n = tetrahedralCoefficient q i j k l m n := by
  intro i j
  induction j generalizing i with
  | zero =>
    intro k l m n h hk
    have hl : l = 0 + n := by
      obtain ⟨-, ⟨-, t₂, -⟩, -, -⟩ := h
      omega
    rw [htheta i 0 k l m n h hk hl, tetrahedralCoefficient_eq_theta q hq h hk hl]
  | succ j ih =>
    intro k l m n h hk
    obtain ⟨⟨⟨hi, hj, hk'⟩, t₁, ⟨x₁, p₁⟩, s₁⟩, ⟨⟨-, hl', hn⟩, t₂, ⟨x₂, p₂⟩, s₂⟩,
      ⟨⟨-, hm, -⟩, t₃, ⟨x₃, p₃⟩, s₃⟩, ⟨-, t₄, ⟨x₄, p₄⟩, s₄⟩⟩ := id h
    rcases lt_or_ge l (j + 1 + n) with hl | hl
    · rw [hmove i (j + 1) k l m n h hk hl, tetrahedralCoefficient_move q hq h hk hl,
        Nat.add_sub_cancel]
      congr 1
      refine ih (i + 1) k l m (n - 1) ?_ (by omega)
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
        ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;> first | omega | (rw [Nat.even_iff]; omega)
    · rw [htheta i (j + 1) k l m n h hk (by omega),
        tetrahedralCoefficient_eq_theta q hq h hk (by omega)]

end Canon.RobertsDouble
