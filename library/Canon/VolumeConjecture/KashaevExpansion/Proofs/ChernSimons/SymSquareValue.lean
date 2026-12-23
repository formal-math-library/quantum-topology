/-
The regulator of four cosets of symmetric squares as the Rogers dilogarithm of one flattening.
-/
import Canon.Lemmas.ExtendedBloch.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Rogers
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SymSquareCosets

/-!
# The regulator of the cosets of symmetric squares

For four vectors with logarithms of the squares of their determinants, the four subsimplices of
the symmetric squares have flattenings differing from the flattening of the tetrahedron by
multiples of `π i`. So the regulator of their class is four times the Rogers dilogarithm of this
flattening, up to a function of the cosets and the logarithms on the four faces.

Route: parities of the shifts and the shapes follow from `exp w₀ + exp w₁ = 1`, so no cross ratio
is computed.

## Main definitions

* `VolumeConjecture.Expansion.faceTerm`: the function of the faces.

## Main results

* `VolumeConjecture.Expansion.faceTerm_smul`: it is invariant under translations.
* `VolumeConjecture.Expansion.regulatorHom_cosetClass_symSquare`: the value of the class.
* `VolumeConjecture.Expansion.exists_flattening`: the flattening exists.
-/

noncomputable section

open Complex Matrix Ptolemy
open scoped Real MatrixGroups

namespace VolumeConjecture.Expansion

/-- The correction of a face from the integer `n` of its triple logarithm, the integers `k` of its
pair logarithms and the three logarithms `u`. -/
def faceFormula (n : ℤ) (k : Fin 3 → ℤ) (u : Fin 3 → ℂ) : ℂ :=
  2 * (π : ℂ) ^ 2 * (((n + 1) / 2 + (k 0 * k 1 + k 0 * k 2 + k 1 * k 2) : ℤ) : ℂ) +
    2 * π * I * ((k 1 * u 0 - k 0 * u 1) + (k 0 * u 2 - k 2 * u 0) + (k 2 * u 1 - k 1 * u 2))

/-- The function of the cosets and the logarithms on a face. -/
def faceTerm (y : Fin 3 → Coset 3) (u : Fin 3 → ℂ) :
    ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2) :=
  QuotientAddGroup.mk (faceFormula
    (round ((faceLog (cosetTripleLog y) ![1, 1, 1] - (u 0 + u 1 + u 2)).im / π))
    (fun i => round ((faceLog (cosetTripleLog y) (![![2, 1, 0], ![2, 0, 1], ![0, 2, 1]] i) -
      2 * u i).im / (2 * π))) u)

/-- The function of the faces is invariant under translations. -/
theorem faceTerm_smul (g : SpecialLinearGroup (Fin 3) ℂ) (y : Fin 3 → Coset 3) (u : Fin 3 → ℂ) :
    faceTerm (fun i => g • y i) u = faceTerm y u := by
  rw [faceTerm, faceTerm, cosetTripleLog_smul]

/-- The three pairs of a face. -/
def facePairs {A : Type*} (l : Fin 4 → Fin 4 → A) (a : Fin 4) : Fin 3 → A :=
  ![l (a.succAbove 0) (a.succAbove 1), l (a.succAbove 0) (a.succAbove 2),
    l (a.succAbove 1) (a.succAbove 2)]

/-- The arithmetic of the integers of four faces and of six edges. -/
theorem even_shift (n : Fin 4 → ℤ) (k : Fin 4 → Fin 4 → ℤ) (p q : ℤ)
    (h₀ : Even (p + (2 * (k 0 3 - k 0 2) + (n 3 - n 2))))
    (h₁ : Even (q + (2 * (k 0 1 - k 0 2) + (n 1 - n 2))))
    (h₂ : Even (q + (2 * (k 0 1 - k 1 3) + (n 0 - n 3)))) :
    ∃ j : ℤ,
      (2 * (k 0 3 - k 0 2) + (n 3 - n 2)) * (2 * (k 0 1 - k 0 2) + (n 1 - n 2)) +
      (2 * (k 1 2 - k 1 3) + (n 2 - n 3)) * (2 * (k 0 1 - k 1 3) + (n 0 - n 3)) +
      (2 * (k 1 2 - k 0 2) + (n 1 - n 0)) * (2 * (k 2 3 - k 0 2) + (n 3 - n 0)) +
      (2 * (k 0 3 - k 1 3) + (n 0 - n 1)) * (2 * (k 2 3 - k 1 3) + (n 2 - n 1)) -
      4 * (p * q) - 4 * ∑ a : Fin 4, (-1) ^ (a : ℕ) * ((n a + 1) / 2 +
        (facePairs k a 0 * facePairs k a 1 + facePairs k a 0 * facePairs k a 2 +
          facePairs k a 1 * facePairs k a 2)) = 8 * j := by
  obtain ⟨M, hM⟩ : ∃ M, n 0 - n 1 + n 2 - n 3 = 2 * M := by
    rw [Int.even_iff] at h₀ h₁ h₂
    exact ⟨(n 0 - n 1 + n 2 - n 3) / 2, by omega⟩
  have hMpq : Even (M + p * q - ∑ a : Fin 4, (-1) ^ (a : ℕ) * ((n a + 1) / 2)) := by
    rw [Fin.sum_univ_four]
    rcases Int.even_or_odd p with ⟨p', rfl⟩ | ⟨p', rfl⟩ <;>
      rcases Int.even_or_odd q with ⟨q', rfl⟩ | ⟨q', rfl⟩ <;>
      simp [Int.even_iff, add_mul, mul_add, mul_assoc] at h₀ h₁ h₂ ⊢ <;>
      omega
  -- the products of two edges at a face, modulo two
  have hk : Even ((k 0 3 - k 0 2) * (k 0 1 - k 0 2) + (k 1 2 - k 1 3) * (k 0 1 - k 1 3) +
      (k 1 2 - k 0 2) * (k 2 3 - k 0 2) + (k 0 3 - k 1 3) * (k 2 3 - k 1 3) -
      ∑ a : Fin 4, (-1) ^ (a : ℕ) * (facePairs k a 0 * facePairs k a 1 +
        facePairs k a 0 * facePairs k a 2 + facePairs k a 1 * facePairs k a 2)) := by
    have key : ∀ a b c d e f : ZMod 2, (c - b) * (a - b) + (d - e) * (a - e) +
        (d - b) * (f - b) + (c - e) * (f - e) - ((d * e + d * f + e * f) -
          (b * c + b * f + c * f) + (a * c + a * e + c * e) - (a * b + a * d + b * d)) = 0 := by
      decide
    refine even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_)
    rw [Fin.sum_univ_four]
    simp only [facePairs, Fin.succAbove, Fin.isValue, Fin.reduceCastSucc, Fin.reduceSucc,
      Fin.reduceLT, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod]
    push_cast
    refine Eq.trans ?_ (key (k 0 1) (k 0 2) (k 0 3) (k 1 2) (k 1 3) (k 2 3))
    ring
  obtain ⟨i₁, hi₁⟩ := hMpq
  obtain ⟨i₂, hi₂⟩ := hk
  obtain ⟨i₃, hi₃⟩ : Even (M ^ 2 - M) := by
    simp [Int.even_sub, Int.even_pow' two_ne_zero]
  refine ⟨i₁ + i₂ + i₃ - p * q - M * (k 1 3 - k 0 2), ?_⟩
  simp only [Fin.sum_univ_four] at hi₁ hi₂ ⊢
  linear_combination 4 * hi₁ + 4 * hi₂ + 4 * hi₃ +
    (n 0 - n 1 + n 2 - n 3 + 2 * M - 4 * (k 1 3 - k 0 2)) * hM

variable (F : FlattenedBloch.Flattening)

/-- A point of the curve shifted from a flattening lies over its shape, and its shifts have the
parities of the flattening. -/
theorem proj_of_shift {W₀ W₁ : ℂ} {d e : ℤ} (h₀ : F.logParam 0 = W₀) (h₁ : F.logParam 1 = -W₁)
    (hc : exp (W₀ + d * π * I) + exp (W₁ + e * π * I) = 1) :
    exp (W₀ + d * π * I) = F.z.1 ∧ Even (F.p + d) ∧ Even (F.q + e) := by
  simp only [FlattenedBloch.Flattening.logParam, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  have e₀ : exp (W₀ + d * π * I) = (-1) ^ (F.p + d) * F.z.1 := by
    rw [← h₀, ← RogersSheets.exp_int_mul_pi_mul_I]
    conv_rhs => rw [← exp_log F.z.2.1, ← exp_add]
    push_cast
    congr 1
    ring
  have hz1 : (1 : ℂ) - F.z.1 ≠ 0 := sub_ne_zero.2 F.z.2.2.symm
  have e₁ : exp (W₁ + e * π * I) = (-1) ^ (-F.q + e) * (1 - F.z.1) := by
    rw [show W₁ = Complex.log (1 - F.z.1) - F.q * π * I by linear_combination h₁,
      ← RogersSheets.exp_int_mul_pi_mul_I]
    conv_rhs => rw [← exp_log hz1, ← exp_add]
    push_cast
    congr 1
    ring
  rw [e₀, e₁] at hc
  rcases Int.even_or_odd (F.p + d) with hp | hp <;>
    rcases Int.even_or_odd (-F.q + e) with hq | hq <;>
    rw [hp.neg_one_zpow, hq.neg_one_zpow] at hc
  · exact ⟨by rw [e₀, hp.neg_one_zpow, one_mul], hp,
      (show F.q + e = (-F.q + e) + 2 * F.q by ring) ▸ hq.add (even_two_mul _)⟩
  · exact absurd (show F.z.1 = 1 by linear_combination hc / 2) F.z.2.2
  · exact absurd (show F.z.1 = 0 by linear_combination -hc / 2) F.z.2.1
  · exact absurd (show (-1 : ℂ) = 1 by linear_combination hc) (by norm_num)

/-- The regulators of the four shifted flattenings. -/
theorem sum_value_shift (l : Fin 4 → Fin 4 → ℂ) (n : Fin 4 → ℤ) (k : Fin 4 → Fin 4 → ℤ)
    (h₀ : F.logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3)
    (h₁ : F.logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3)
    (w : Fin 4 → ℂ × ℂ)
    (hw : w = fun m => (l 0 3 + l 1 2 - l 0 2 - l 1 3 +
        ((![2 * (k 0 3 - k 0 2) + (n 3 - n 2), 2 * (k 1 2 - k 1 3) + (n 2 - n 3),
          2 * (k 1 2 - k 0 2) + (n 1 - n 0), 2 * (k 0 3 - k 1 3) + (n 0 - n 1)] m : ℤ) : ℂ) * π * I,
      l 0 1 + l 2 3 - l 0 2 - l 1 3 +
        ((![2 * (k 0 1 - k 0 2) + (n 1 - n 2), 2 * (k 0 1 - k 1 3) + (n 0 - n 3),
          2 * (k 2 3 - k 0 2) + (n 3 - n 0), 2 * (k 2 3 - k 1 3) + (n 2 - n 1)] m : ℤ) : ℂ) *
            π * I))
    (hc : ∀ m, w m ∈ RogersSheets.curve) :
    ∑ m, RogersSheets.value (w m) =
      ((4 * rogersTerm F : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) +
        ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) •
          ((faceFormula (n a) (facePairs k a) (facePairs l a) : ℂ) :
            ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) := by
  subst hw
  have hm := fun m => proj_of_shift F h₀
    (by rw [h₁]; ring) (show exp _ + exp _ = 1 from hc m)
  obtain ⟨j, hj⟩ := even_shift n k F.p F.q (by simpa using (hm 0).2.1) (by simpa using (hm 0).2.2)
    (by simpa using (hm 1).2.2)
  simp only [fun m => RogersSheets.value_eq_mk_sheet (hc m), ← QuotientAddGroup.mk_sum,
    ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
  refine RogersSheets.mk_eq_mk (j - F.q * (k 0 3 + k 1 2 - k 0 2 - k 1 3)) ?_
  simp only [RogersSheets.sheet, fun m => (hm m).1]
  simp only [Fin.sum_univ_four, zsmul_eq_mul] at hj ⊢
  simp only [facePairs, faceFormula, rogersTerm, Fin.succAbove, Fin.isValue, Fin.reduceCastSucc,
    Fin.reduceSucc, Fin.reduceLT, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hj ⊢
  simp only [FlattenedBloch.Flattening.logParam, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  have hj' := congrArg (Int.cast : ℤ → ℂ) hj
  push_cast at hj' ⊢
  rw [show Complex.log F.z.1 = l 0 3 + l 1 2 - l 0 2 - l 1 3 - F.p * π * I by
      linear_combination h₀,
    show Complex.log (1 - F.z.1) = l 0 1 + l 2 3 - l 0 2 - l 1 3 + F.q * π * I by
      linear_combination -h₁]
  linear_combination (π : ℂ) ^ 2 / 2 * hj' + (π : ℂ) ^ 2 *
    (4 * F.q * ((k 0 3 : ℂ) + k 1 2 - k 0 2 - k 1 3) + 2 * F.p * F.q -
      ((2 * ((k 0 3 : ℂ) - k 0 2) + (n 3 - n 2)) * (2 * ((k 0 1 : ℂ) - k 0 2) + (n 1 - n 2)) +
        (2 * ((k 1 2 : ℂ) - k 1 3) + (n 2 - n 3)) * (2 * ((k 0 1 : ℂ) - k 1 3) + (n 0 - n 3)) +
        (2 * ((k 1 2 : ℂ) - k 0 2) + (n 1 - n 0)) * (2 * ((k 2 3 : ℂ) - k 0 2) + (n 3 - n 0)) +
        (2 * ((k 0 3 : ℂ) - k 1 3) + (n 0 - n 1)) * (2 * ((k 2 3 : ℂ) - k 1 3) + (n 2 - n 1))) /
      2) * I_sq

variable {h : Fin 4 → SL(2, ℂ)} {l : Fin 4 → Fin 4 → ℂ}

/-- The tuple of a face is a sum of three unit tuples. -/
theorem faceTuple_eq : ∀ c : Fin 4, (fun x => if x = c then 0 else 1 : Fin 4 → ℕ) =
    Pi.single (c.succAbove 0) 1 + Pi.single (c.succAbove 1) 1 + Pi.single (c.succAbove 2) 1 := by
  decide

/-- The logarithm of a coordinate at an edge is twice the chosen one up to periods. -/
theorem exists_log_pair (hd : ∀ a b, a < b → columnDet (h a) (h b) ≠ 0)
    (hl : ∀ a b, a < b → exp (2 * l a b) = columnDet (h a) (h b) ^ 2) {i j : Fin 4} (hij : i < j) :
    ∃ k : ℤ,
      Complex.log (cosetDet (symSquareCoset ∘ h) (Pi.single i 2 + Pi.single j 1)) =
        2 * l i j + 2 * k * π * I ∧
      Complex.log (cosetDet (symSquareCoset ∘ h) (Pi.single j 2 + Pi.single i 1)) =
        2 * l i j + 2 * k * π * I := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1
    ((exp_log (pow_ne_zero 2 (hd i j hij))).trans (hl i j hij).symm)
  rw [cosetDet_symSquare_pair h hij.ne, cosetDet_symSquare_pair h hij.ne',
    show columnDet (h j) (h i) ^ 2 = columnDet (h i) (h j) ^ 2 by rw [columnDet, columnDet]; ring]
  exact ⟨k, by rw [hk]; ring, by rw [hk]; ring⟩

/-- The logarithm of a coordinate at a face is the sum of the chosen ones and `log 2`, up to
half periods. -/
theorem exists_log_triple (hd : ∀ a b, a < b → columnDet (h a) (h b) ≠ 0)
    (hl : ∀ a b, a < b → exp (2 * l a b) = columnDet (h a) (h b) ^ 2) (c : Fin 4) :
    ∃ n : ℤ, Complex.log (cosetDet (symSquareCoset ∘ h) fun x => if x = c then 0 else 1) =
      facePairs l c 0 + facePairs l c 1 + facePairs l c 2 + (Real.log 2 : ℂ) + n * π * I := by
  have h01 := Fin.strictMono_succAbove c (show (0 : Fin 3) < 1 by decide)
  have h12 := Fin.strictMono_succAbove c (show (1 : Fin 3) < 2 by decide)
  rw [faceTuple_eq, cosetDet_symSquare_triple h h01 h12]
  have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero (α := ℂ)) (hd _ _ h01))
    (hd _ _ (h01.trans h12))) (hd _ _ h12)
  have h2 : exp (Real.log 2 : ℂ) = 2 := by
    rw [← ofReal_exp, Real.exp_log two_pos]
    norm_num
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (show
      exp (2 * Complex.log (2 * columnDet (h (c.succAbove 0)) (h (c.succAbove 1)) *
          columnDet (h (c.succAbove 0)) (h (c.succAbove 2)) *
          columnDet (h (c.succAbove 1)) (h (c.succAbove 2)))) =
        exp (2 * (facePairs l c 0 + facePairs l c 1 + facePairs l c 2 + (Real.log 2 : ℂ))) by
    simp only [facePairs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_add,
      exp_add, hl _ _ h01, hl _ _ h12, hl _ _ (h01.trans h12)]
    rw [two_mul (Complex.log _), two_mul ((Real.log 2 : ℂ)), exp_add, exp_add, exp_log hne, h2]
    ring)
  exact ⟨n, by linear_combination hn / 2⟩

/-- The function of a face at the integers of its logarithms. -/
theorem faceTerm_symSquare (c : Fin 4) (n : ℤ) (k : Fin 4 → Fin 4 → ℤ)
    (hT : Complex.log (cosetDet (symSquareCoset ∘ h) fun x => if x = c then 0 else 1) =
      facePairs l c 0 + facePairs l c 1 + facePairs l c 2 + (Real.log 2 : ℂ) + n * π * I)
    (hA : ∀ i j, i < j → Complex.log (cosetDet (symSquareCoset ∘ h)
      (Pi.single i 2 + Pi.single j 1)) = 2 * l i j + 2 * k i j * π * I ∧
      Complex.log (cosetDet (symSquareCoset ∘ h) (Pi.single j 2 + Pi.single i 1)) =
        2 * l i j + 2 * k i j * π * I) :
    faceTerm ((symSquareCoset ∘ h) ∘ c.succAbove) (facePairs l c) =
      ((faceFormula n (facePairs k c) (facePairs l c) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) := by
  have h01 := Fin.strictMono_succAbove c (show (0 : Fin 3) < 1 by decide)
  have h12 := Fin.strictMono_succAbove c (show (1 : Fin 3) < 2 by decide)
  have hlog : ∀ t : Fin 3 → ℕ, ∑ i, t i = 3 →
      faceLog (cosetTripleLog ((symSquareCoset ∘ h) ∘ c.succAbove)) t =
        Complex.log (cosetDet (symSquareCoset ∘ h) (Pi.single (c.succAbove 0) (t 0) +
          Pi.single (c.succAbove 1) (t 1) + Pi.single (c.succAbove 2) (t 2))) := fun t ht => by
    rw [faceLog_cosetTripleLog _ ht,
      ← tripleDet_cosetCols h01 h12 ((Fin.sum_univ_three t).symm.trans ht)]
    rfl
  have hn : round ((faceLog (cosetTripleLog ((symSquareCoset ∘ h) ∘ c.succAbove)) ![1, 1, 1] -
      (facePairs l c 0 + facePairs l c 1 + facePairs l c 2)).im / π) = n := by
    rw [hlog _ (by simp [Fin.sum_univ_three])]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← faceTuple_eq, hT, add_assoc _ (Real.log 2 : ℂ), add_sub_cancel_left, add_im, ofReal_im,
      zero_add]
    simp [Real.pi_ne_zero]
  rw [faceTerm, hn]
  congr 2
  funext i
  rw [hlog _ (by fin_cases i <;> simp [Fin.sum_univ_three])]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, facePairs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.single_zero, add_zero, zero_add] <;>
    first
      | rw [(hA _ _ h01).1]
      | rw [(hA _ _ (h01.trans h12)).1]
      | rw [(hA _ _ h12).1]
  all_goals simp [Real.pi_ne_zero, mul_div_mul_right]

/-- **The regulator of the class of four cosets of symmetric squares** is four times the Rogers
dilogarithm of the flattening of their logarithms, up to the faces. -/
theorem regulatorHom_cosetClass_symSquare (hd : ∀ a b, a < b → columnDet (h a) (h b) ≠ 0)
    (hl : ∀ a b, a < b → exp (2 * l a b) = columnDet (h a) (h b) ^ 2)
    (h₀ : F.logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3)
    (h₁ : F.logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3) :
    ExtendedBloch.regulatorHom (cosetClass (symSquareCoset ∘ h)) =
      ((4 * rogersTerm F : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) +
        ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) •
          faceTerm ((symSquareCoset ∘ h) ∘ a.succAbove) (facePairs l a) := by
  have hk : ∀ i j, ∃ k : ℤ, i < j →
      Complex.log (cosetDet (symSquareCoset ∘ h) (Pi.single i 2 + Pi.single j 1)) =
        2 * l i j + 2 * k * π * I ∧
      Complex.log (cosetDet (symSquareCoset ∘ h) (Pi.single j 2 + Pi.single i 1)) =
        2 * l i j + 2 * k * π * I := fun i j => by
    by_cases hij : i < j
    · obtain ⟨k, hk⟩ := exists_log_pair hd hl hij
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hij' => absurd hij' hij⟩
  choose k hA using hk
  choose n hT using exists_log_triple hd hl
  simp only [faceTerm_symSquare _ _ k (hT _) hA]
  set L : (Fin 4 → ℕ) → ℂ := fun t => Complex.log (cosetDet (symSquareCoset ∘ h) t) with hL
  have hflat : ∀ m : Fin 4, IsFlat (pointFlattening L id (Pi.single m 1)) := fun m =>
    isFlat_quad (fun t ht => cosetDet_symSquare_ne_zero hd ht) (by simp)
  have hP : ∀ (i j : Fin 4) (t : Fin 4 → ℕ), i < j →
      (t = Pi.single i 2 + Pi.single j 1 ∨ t = Pi.single j 2 + Pi.single i 1) →
      L t = 2 * l i j + 2 * k i j * π * I := fun i j t hij ht => by
    rcases ht with rfl | rfl
    exacts [(hA i j hij).1, (hA i j hij).2]
  have hF : ∀ (c : Fin 4) (t : Fin 4 → ℕ), t = (fun x => if x = c then 0 else 1) →
      L t = facePairs l c 0 + facePairs l c 1 + facePairs l c 2 + (Real.log 2 : ℂ) +
        n c * π * I := fun c t ht => ht ▸ hT c
  have hsum : cosetClass (symSquareCoset ∘ h) =
      ∑ m : Fin 4, flatClass (pointFlattening L id (Pi.single m 1)) := by
    rw [cosetClass, show Finset.Nat.antidiagonalTuple 4 (3 - 2) =
      Finset.univ.map ⟨fun m : Fin 4 => Pi.single m 1, fun a b hab => by
        revert a b; decide⟩ from by decide, Finset.sum_map]
    rfl
  rw [hsum, map_sum, ← sum_value_shift F l n k h₀ h₁ (fun m => pointFlattening L id (Pi.single m 1))
    ?_ hflat]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [flatClass_eq (hflat m), ExtendedBloch.regulatorHom_mk,
      Finsupp.sum_single_index (zero_zsmul _), one_zsmul, ExtendedBloch.regulator_eq_value]
  funext m
  simp only [pointFlattening, pairFlattening, pairValue, id_eq]
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [hP 0 3 _ (by decide) (by decide), hF 3 _ (by decide), hP 0 2 _ (by decide) (by decide),
      hF 2 _ (by decide), hP 0 1 _ (by decide) (by decide), hF 1 _ (by decide)]
    simp [facePairs, Fin.succAbove]
    constructor <;> ring
  · rw [hF 2 _ (by decide), hP 1 2 _ (by decide) (by decide), hF 3 _ (by decide),
      hP 1 3 _ (by decide) (by decide), hP 0 1 _ (by decide) (by decide), hF 0 _ (by decide)]
    simp [facePairs, Fin.succAbove]
    constructor <;> ring
  · rw [hF 1 _ (by decide), hP 1 2 _ (by decide) (by decide), hP 0 2 _ (by decide) (by decide),
      hF 0 _ (by decide), hF 3 _ (by decide), hP 2 3 _ (by decide) (by decide)]
    simp [facePairs, Fin.succAbove]
    constructor <;> ring
  · rw [hP 0 3 _ (by decide) (by decide), hF 0 _ (by decide), hF 1 _ (by decide),
      hP 1 3 _ (by decide) (by decide), hF 2 _ (by decide), hP 2 3 _ (by decide) (by decide)]
    simp [facePairs, Fin.succAbove]
    constructor <;> ring

/-- **Distinct points give a member of the generic tuples.** -/
theorem symSquareCoset_mem_cosetTuples {G : Type*} [Group G]
    [MulAction G (Coset 3)]
    {hG : ∀ g : G, ∃ a : SpecialLinearGroup (Fin 3) ℂ, ∀ y : Coset 3, g • y = a • y}
    (hd : ∀ a b, a < b → columnDet (h a) (h b) ≠ 0) :
    (cosetTuples hG).mem 3 (symSquareCoset ∘ h) :=
  (cosetTuples_mem_three_iff _).2 fun _ ht => cosetDet_symSquare_ne_zero hd ht

/-- Logarithms of the squares of the six determinants give a flattening of the cross ratio. -/
theorem exists_flattening (hd : ∀ a b, a < b → columnDet (h a) (h b) ≠ 0)
    (hl : ∀ a b, a < b → exp (2 * l a b) = columnDet (h a) (h b) ^ 2) :
    ∃ F : FlattenedBloch.Flattening,
      F.logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧
      F.logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3 ∧
      F.z.1 = columnDet (h 0) (h 3) * columnDet (h 1) (h 2) /
        (columnDet (h 0) (h 2) * columnDet (h 1) (h 3)) := by
  set d := fun a b => columnDet (h a) (h b) with hdef
  have h01 : d 0 1 ≠ 0 := hd 0 1 (by decide)
  have h02 : d 0 2 ≠ 0 := hd 0 2 (by decide)
  have h03 : d 0 3 ≠ 0 := hd 0 3 (by decide)
  have h12 : d 1 2 ≠ 0 := hd 1 2 (by decide)
  have h13 : d 1 3 ≠ 0 := hd 1 3 (by decide)
  have h23 : d 2 3 ≠ 0 := hd 2 3 (by decide)
  set z := d 0 3 * d 1 2 / (d 0 2 * d 1 3) with hz
  have hz1 : 1 - z = d 0 1 * d 2 3 / (d 0 2 * d 1 3) := by
    rw [hz]
    field_simp
    simp only [hdef, columnDet]
    ring
  have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero h03 h12) (mul_ne_zero h02 h13)
  have hz1' : 1 - z ≠ 0 := hz1 ▸ div_ne_zero (mul_ne_zero h01 h23) (mul_ne_zero h02 h13)
  have key : ∀ {w u : ℂ}, u ≠ 0 → exp (2 * w) = u ^ 2 →
      ∃ p : ℤ, w = Complex.log u + p * π * I := by
    intro w u hu hwu
    rw [← exp_log hu, ← exp_nat_mul] at hwu
    obtain ⟨p, hp⟩ := exp_eq_exp_iff_exists_int.1 hwu
    refine ⟨p, ?_⟩
    push_cast at hp
    linear_combination hp / 2
  obtain ⟨p, hp⟩ := key hz0 (w := l 0 3 + l 1 2 - l 0 2 - l 1 3) (by
    simp only [mul_sub, mul_add, exp_sub, exp_add, hz, hdef, hl 0 3 (by decide),
      hl 1 2 (by decide), hl 0 2 (by decide), hl 1 3 (by decide)]
    ring)
  obtain ⟨q, hq⟩ := key hz1' (w := l 0 1 + l 2 3 - l 0 2 - l 1 3) (by
    simp only [mul_sub, mul_add, exp_sub, exp_add, hz1, hdef, hl 0 1 (by decide),
      hl 2 3 (by decide), hl 0 2 (by decide), hl 1 3 (by decide)]
    ring)
  refine ⟨⟨⟨z, hz0, fun e => hz1' (by rw [e, sub_self])⟩, p, -q⟩, ?_, ?_, rfl⟩
  · simp [FlattenedBloch.Flattening.logParam, hp]
  · simp only [FlattenedBloch.Flattening.logParam, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    linear_combination hq

end VolumeConjecture.Expansion

end
