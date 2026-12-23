import Canon.Other.Proofs.KnotPolynomial.ConwayPotential
import Canon.Other.Proofs.Lemmas.LinearAlgebra.StateMinor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Parameter
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ADO

/-!
# The coloured Alexander invariant at `r = 2`

At `r = 2` a crossing of standard vectors is a scalar times the action on minors of a matrix that
mixes two neighbouring columns, so a coloured braid acts through the minors of one matrix, which
is the coloured Burau matrix of the word turned upside down, up to a diagonal change of basis. The
partial trace is then a principal minor of the identity less that matrix, and the framed invariant
is `-2i` times a power of `i` times the numerator of the Alexander–Conway function over
`t₀ - t₀⁻¹`.

## Main results

* `Canon.ADO.adoInvariant_two`

## See more

* J. Murakami, *A state model for the multi-variable Alexander polynomial*, Pacific J. Math. 157
  (1993).
* O. Viro, *Quantum relatives of the Alexander polynomial*, St. Petersburg Math. J. 18 (2007).
-/

noncomputable section

open Matrix Complex

namespace Canon.ADO

open UnrolledQuantumGroup

variable {n : ℕ}

/-- The variable `i ^ (1 - α)` of a strand coloured `α`. -/
def alexanderVar (α : ℂ) : ℂ := qPow 2 (1 - α)

/-- The logarithm `π i (1 - α) / 2` of the variable of a strand coloured `α`. -/
def alexanderLog (α : ℂ) : ℂ := Real.pi * I / 2 * (1 - α)

/-- The value of a positive crossing at the highest weights of both strands. -/
def crossingScale (α β : ℂ) : ℂ := qPow 2 ((α + 1) * (β + 1) / 2)

lemma alexanderVar_ne_zero (α : ℂ) : alexanderVar α ≠ 0 := qPow_ne_zero _ _

lemma exp_alexanderLog (α : ℂ) : exp (alexanderLog α) = alexanderVar α := by
  rw [alexanderVar, qPow, alexanderLog]
  push_cast
  ring_nf

lemma qPow_two_one : qPow 2 1 = I := by
  rw [qPow, show (Real.pi : ℂ) * I * 1 / ((2 : ℕ) : ℂ) = Real.pi / 2 * I by push_cast; ring,
    exp_pi_div_two_mul_I]

lemma qPow_two_two : qPow 2 2 = -1 := by simpa using qPow_self (r := 2)

lemma qPow_neg_add_one (α : ℂ) : qPow 2 (-(α + 1)) = -alexanderVar α := by
  rw [alexanderVar, show -(α + 1) = 1 - α + -2 by ring, qPow_add, qPow_neg, qPow_two_two]
  ring

lemma qBracket_two_one : qBracket 2 1 = 2 * I := by
  rw [qBracket, qPow_neg, qPow_two_one, inv_I]
  ring

lemma qBracket_two_add_one (α : ℂ) :
    qBracket 2 (α + 1) = alexanderVar α - (alexanderVar α)⁻¹ := by
  have h : qPow 2 (α + 1) = (-alexanderVar α)⁻¹ := by
    rw [← qPow_neg_add_one, qPow_neg, inv_inv]
  rw [qBracket, qPow_neg_add_one, h, inv_neg]
  ring

/-- A crossing at `r = 2`. -/
theorem crossingMatrix_two (c : Fin (n + 1) → ℂ) (p : Fin n) :
    crossingMatrix 2 c p = crossingScale (c p.castSucc) (c p.succ) •
      pairMixState p (1 - alexanderVar (c p.castSucc) ^ 2) (-alexanderVar (c p.castSucc))
        (-alexanderVar (c p.succ)) := by
  have hne : p.castSucc ≠ p.succ := by simp [Fin.ext_iff]
  ext g f
  rw [crossingMatrix_apply, Matrix.smul_apply, pairMixState, of_apply, smul_eq_mul]
  by_cases hs : ∀ s, s ≠ p.castSucc → s ≠ p.succ → g s = f s
  swap
  · have h₁ : g ≠ f := fun e => hs fun s _ _ => congrFun e s
    have h₂ : g ≠ f ∘ Equiv.swap p.castSucc p.succ := fun e => hs fun s a b => by
      rw [e, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne a b]
    simp [hs, h₁, h₂]
  have h₁ : g = f ↔ g p.castSucc = f p.castSucc ∧ g p.succ = f p.succ :=
    ⟨fun e => by simp [e], fun e => funext fun s => by
      by_cases a : s = p.castSucc
      · rw [a, e.1]
      by_cases b : s = p.succ
      · rw [b, e.2]
      exact hs s a b⟩
  have h₂ : g = f ∘ Equiv.swap p.castSucc p.succ ↔
      g p.castSucc = f p.succ ∧ g p.succ = f p.castSucc :=
    ⟨fun e => by simp [e], fun e => funext fun s => by
      by_cases a : s = p.castSucc
      · simp [a, e.1]
      by_cases b : s = p.succ
      · simp [b, e.2]
      simpa [Equiv.swap_apply_of_ne_of_ne a b] using hs s a b⟩
  rw [if_pos hs]
  simp only [h₁, h₂]
  generalize c p.castSucc = α, c p.succ = β, g p.castSucc = k, g p.succ = l,
    f p.castSucc = i, f p.succ = j
  have e10 : qPow 2 ((α + 1) * (β + 1) / 2 - (β + 1)) = -(crossingScale α β * alexanderVar β) := by
    rw [sub_eq_add_neg, qPow_add, qPow_neg_add_one, crossingScale, mul_neg]
  have e01 : qPow 2 ((α + 1) * (β + 1) / 2 - (α + 1)) = -(crossingScale α β * alexanderVar α) := by
    rw [sub_eq_add_neg, qPow_add, qPow_neg_add_one, crossingScale, mul_neg]
  have e11 : qPow 2 ((α - 1) * (β - 1) / 2) =
      -(crossingScale α β * (alexanderVar α * alexanderVar β)) := by
    rw [show (α - 1) * (β - 1) / 2 = (α + 1) * (β + 1) / 2 + (-(α + 1) + (-(β + 1) + 2)) by ring,
      qPow_add, qPow_add, qPow_add, qPow_two_two, qPow_neg_add_one, qPow_neg_add_one,
      crossingScale]
    ring
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pairEntry, crossingCoeff, rMatrixCoeff, hwWeight, crossingScale]
  all_goals simp only [crossingScale] at e10 e01 e11
  · ring_nf
  · rw [← e01]; ring_nf
  · rw [← e10]; ring_nf
  · rw [hwCoeff, show (α : ℂ) + (2 : ℕ) - (1 : ℕ) = α + 1 by push_cast; ring,
      show (α + 2 - 1) * (β + 2 - 1 - 2) / 2 = (α + 1) * (β + 1) / 2 + -(α + 1) by ring,
      qPow_add, qPow_neg_add_one, Nat.cast_one, qBracket_two_one, qBracket_two_add_one]
    field_simp [alexanderVar_ne_zero α, I_ne_zero]
    ring
  · rw [← e11]; ring_nf

open BraidWord in
/-- A letter and its inverse: the two coloured Burau matrices multiply to the identity. -/
lemma _root_.Canon.BraidWord.burauLetter_false_mul_true {R : Type*} [CommRing R] {m : ℕ}
    (T : Fin m → Rˣ)    (i : Fin (m - 1)) :
    burauLetter (labelBelow (i, true) T) (i, false) * burauLetter T (i, true) = 1 := by
  have hne := left_ne_right i
  ext p q
  rw [mul_apply]
  by_cases h₁ : p = BraidGroup.left i
  · subst h₁
    simp [burauLetter, labelBelow, Pi.single_apply, one_apply, add_mul, Finset.sum_add_distrib,
      hne.symm, eq_comm (a := q)]
    split_ifs <;> simp_all <;> ring_nf
  by_cases h₂ : p = BraidGroup.right i
  · subst h₂
    simp [burauLetter, labelBelow, Pi.single_apply, one_apply, hne.symm, eq_comm (a := q)]
  · simp [burauLetter, labelBelow, Pi.single_apply, one_apply, h₁, h₂, eq_comm (a := q)]

/-- The units `t ^ 2` of the positions read from the right. -/
def squareVars (c : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂˣ :=
  fun p => Units.mk0 (exp (2 * alexanderLog (c p.rev))) (exp_ne_zero _)

lemma val_squareVars (c : Fin (n + 1) → ℂ) (p : Fin (n + 1)) :
    (squareVars c p : ℂ) = alexanderVar (c p.rev) ^ 2 := by
  rw [squareVars, Units.val_mk0, ← exp_alexanderLog, ← exp_nat_mul]
  norm_num

lemma left_rev (p : Fin n) : BraidGroup.left (n := n + 1) p.rev = p.succ.rev := by
  ext; simp [BraidGroup.left, Fin.val_rev]

lemma right_rev (p : Fin n) : BraidGroup.right (n := n + 1) p.rev = p.castSucc.rev := by
  ext; simp [BraidGroup.right, Fin.val_rev]; omega

lemma labelBelow_squareVars (c : Fin (n + 1) → ℂ) (p : Fin n) (b : Bool) :
    BraidWord.labelBelow (n := n + 1) (p.rev, b) (squareVars c) =
      squareVars (BraidWord.coloursAbove c p) := by
  funext k
  simp only [BraidWord.labelBelow, squareVars, Function.comp_apply, BraidWord.coloursAbove,
    left_rev, right_rev]
  congr 3
  simp only [Equiv.swap_apply_def, Fin.rev_eq_iff (i := k)]
  split_ifs <;> simp_all [Fin.rev_rev]

/-- The coloured Burau matrix of a letter in the positions read from the right. -/
def turnedLetter (c : Fin (n + 1) → ℂ) (l : Fin n × Bool) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (BraidWord.burauLetter (n := n + 1) (squareVars c) (l.1.rev, l.2)).submatrix Fin.rev Fin.rev

/-- The word read from the other side: position `p` becomes the one `p` places from the right. -/
def turnedWord (w : BraidWord (n + 1)) : BraidWord (n + 1) := w.map (Prod.map Fin.rev id)

/-- The coloured Burau matrix of the turned word in the positions read from the right. -/
def turnedBurau (c : Fin (n + 1) → ℂ) (w : BraidWord (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (BraidWord.burauMatrix (turnedWord w) (squareVars c)).submatrix Fin.rev Fin.rev

lemma turnedBurau_cons (c : Fin (n + 1) → ℂ) (l : Fin n × Bool) (w : BraidWord (n + 1)) :
    turnedBurau c (l :: w) = turnedBurau (BraidWord.coloursAbove c l.1) w * turnedLetter c l := by
  rw [turnedBurau, turnedWord, List.map_cons, BraidWord.burauMatrix, turnedBurau, turnedLetter,
    ← labelBelow_squareVars c l.1 l.2]
  exact (submatrix_mul_equiv _ _ _ Fin.revPerm _).symm

lemma turnedLetter_false_mul_true (c : Fin (n + 1) → ℂ) (p : Fin n) :
    turnedLetter c (p, false) * turnedLetter (BraidWord.coloursAbove c p) (p, true) = 1 := by
  have h := BraidWord.burauLetter_false_mul_true (m := n + 1)
    (squareVars (BraidWord.coloursAbove c p)) p.rev
  rw [labelBelow_squareVars, coloursAbove_coloursAbove] at h
  rw [turnedLetter, turnedLetter]
  refine (submatrix_mul_equiv _ _ _ Fin.revPerm _).trans ?_
  rw [h]
  exact submatrix_one _ Fin.rev_injective

/-- The scaling of the positions that turns Burau matrices into the matrices of the state sum. -/
def basisScale (c : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  (1 - alexanderVar (c k) ^ 2) / ∏ i ∈ Finset.Iio k, -alexanderVar (c i)

lemma basisScale_ne_zero {c : Fin (n + 1) → ℂ} (hc : ∀ k, alexanderVar (c k) ^ 2 ≠ 1)
    (k : Fin (n + 1)) : basisScale c k ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 (hc k).symm)
    (Finset.prod_ne_zero_iff.2 fun _ _ => neg_ne_zero.2 (alexanderVar_ne_zero _))

lemma basisScale_coloursAbove (c : Fin (n + 1) → ℂ) (p : Fin n) :
    (∀ k, k ≠ p.castSucc → k ≠ p.succ →
        basisScale (BraidWord.coloursAbove c p) k = basisScale c k) ∧
      basisScale (BraidWord.coloursAbove c p) p.castSucc =
        (1 - alexanderVar (c p.succ) ^ 2) / ∏ i ∈ Finset.Iio p.castSucc, -alexanderVar (c i) ∧
      basisScale (BraidWord.coloursAbove c p) p.succ =
        (1 - alexanderVar (c p.castSucc) ^ 2) /
          ((∏ i ∈ Finset.Iio p.castSucc, -alexanderVar (c i)) * -alexanderVar (c p.succ)) ∧
      basisScale c p.succ = (1 - alexanderVar (c p.succ) ^ 2) /
          ((∏ i ∈ Finset.Iio p.castSucc, -alexanderVar (c i)) * -alexanderVar (c p.castSucc)) := by
  have hI : Finset.Iio p.succ = insert p.castSucc (Finset.Iio p.castSucc) := by
    ext s
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  have hlow : ∏ i ∈ Finset.Iio p.castSucc, -alexanderVar (BraidWord.coloursAbove c p i) =
      ∏ i ∈ Finset.Iio p.castSucc, -alexanderVar (c i) :=
    Finset.prod_congr rfl fun s hs => by
      rw [BraidWord.coloursAbove, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
      · exact (Finset.mem_Iio.1 hs).ne
      · exact ((Finset.mem_Iio.1 hs).trans Fin.castSucc_lt_succ).ne
  refine ⟨fun k h₁ h₂ => ?_, ?_, ?_, ?_⟩
  · rw [basisScale, basisScale, BraidWord.coloursAbove, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    congr 1
    refine Finset.prod_equiv (Equiv.swap p.castSucc p.succ) (fun s => ?_) fun s _ => rfl
    have hk₁ := Fin.val_ne_of_ne h₁
    have hk₂ := Fin.val_ne_of_ne h₂
    simp only [Fin.val_succ, Fin.val_castSucc] at hk₁ hk₂
    simp only [Finset.mem_Iio, Fin.lt_def, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> omega
  · rw [basisScale, hlow]; simp [BraidWord.coloursAbove]
  · rw [basisScale, hI, Finset.prod_insert (by simp), hlow]
    simp [BraidWord.coloursAbove, mul_comm]
  · rw [basisScale, hI, Finset.prod_insert (by simp), mul_comm]

/-- The Burau matrix of a positive letter, rescaled, is the mixing of the state sum. -/
lemma turnedLetter_mul_diagonal (c : Fin (n + 1) → ℂ) (p : Fin n)
    (hc : ∀ k, alexanderVar (c k) ^ 2 ≠ 1) :
    turnedLetter c (p, true) * diagonal (basisScale c) =
      diagonal (basisScale (BraidWord.coloursAbove c p)) *
        pairMix p (1 - alexanderVar (c p.castSucc) ^ 2) (-alexanderVar (c p.castSucc))
          (-alexanderVar (c p.succ)) := by
  obtain ⟨hk, hl, hr, hs⟩ := basisScale_coloursAbove c p
  have hne : p.castSucc ≠ p.succ := by simp [Fin.ext_iff]
  have hP : (∏ i ∈ Finset.Iio p.castSucc, -alexanderVar (c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => neg_ne_zero.2 (alexanderVar_ne_zero _)
  have hα := alexanderVar_ne_zero (c p.castSucc)
  have hβ := alexanderVar_ne_zero (c p.succ)
  have h1 := sub_ne_zero.2 (hc p.castSucc).symm
  have h2 := sub_ne_zero.2 (hc p.succ).symm
  have hc₀ : basisScale c p.castSucc =
      (1 - alexanderVar (c p.castSucc) ^ 2) / ∏ i ∈ Finset.Iio p.castSucc,
          -alexanderVar (c i) := rfl
  ext i j
  rw [mul_diagonal, diagonal_mul, turnedLetter, submatrix_apply]
  simp only [BraidWord.burauLetter, of_apply, left_rev, right_rev, Fin.rev_inj, val_squareVars,
    pairMix]
  by_cases hi : i = p.castSucc
  · subst hi
    by_cases hj : j = p.castSucc
    · subst hj
      simp [hne, hl, hc₀]
      field_simp
    by_cases hj' : j = p.succ
    · subst hj'
      simp [hne, hne.symm, hl, hs]
      field_simp
    · simp [hne, hj, hj', Ne.symm hj]
  by_cases hi' : i = p.succ
  · subst hi'
    by_cases hj : j = p.castSucc
    · subst hj
      simp [hne.symm, hr, hc₀]
      field_simp
    by_cases hj' : j = p.succ
    · subst hj'
      simp [hne.symm]
    · simp [hj, hj', Ne.symm hj']
  · by_cases hij : i = j
    · subst hij
      simp [hi, hi', hk i hi hi']
    · by_cases hj : j = p.castSucc
      · subst hj; simp [hi, hi']
      by_cases hj' : j = p.succ
      · subst hj'; simp [hi, hi', hne.symm]
      simp [hi, hi', hj, hj', hij, Ne.symm hij]

/-- The coloured Burau matrix of the turned word, rescaled at both ends: the matrix whose minors
are the state sum. -/
def mixMatrix (c : Fin (n + 1) → ℂ) (w : BraidWord (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  diagonal (fun k => (basisScale (BraidWord.topColours c w) k)⁻¹) * turnedBurau c w *
    diagonal (basisScale c)

/-- The product of the values of the crossings at the highest weights. -/
def wordScale : (Fin (n + 1) → ℂ) → BraidWord (n + 1) → ℂ
  | _, [] => 1
  | c, l :: w => wordScale (BraidWord.coloursAbove c l.1) w *
      if l.2 then crossingScale (c l.1.castSucc) (c l.1.succ)
      else (crossingScale (c l.1.castSucc) (c l.1.succ))⁻¹

variable {c : Fin (n + 1) → ℂ}

lemma inv_scale_mul_scale (hc : ∀ k, alexanderVar (c k) ^ 2 ≠ 1) :
    diagonal (fun k => (basisScale c k)⁻¹) * diagonal (basisScale c) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun k => inv_mul_cancel₀ (basisScale_ne_zero hc k))

lemma scale_mul_inv_scale (hc : ∀ k, alexanderVar (c k) ^ 2 ≠ 1) :
    diagonal (basisScale c) * diagonal (fun k => (basisScale c k)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun k => mul_inv_cancel₀ (basisScale_ne_zero hc k))

/-- The rescaled matrix of one letter. -/
def mixLetter (c : Fin (n + 1) → ℂ) (l : Fin n × Bool) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  diagonal (fun k => (basisScale (BraidWord.coloursAbove c l.1) k)⁻¹) * turnedLetter c l *
    diagonal (basisScale c)

lemma mixLetter_true (hc : ∀ k, alexanderVar (c k) ^ 2 ≠ 1) (p : Fin n) :
    mixLetter c (p, true) = pairMix p (1 - alexanderVar (c p.castSucc) ^ 2)
      (-alexanderVar (c p.castSucc)) (-alexanderVar (c p.succ)) := by
  rw [mixLetter, mul_assoc, turnedLetter_mul_diagonal c p hc, ← mul_assoc,
    inv_scale_mul_scale (c := BraidWord.coloursAbove c p) fun k => hc _, one_mul]

lemma mixLetter_false_mul_true (hc : ∀ k, alexanderVar (c k) ^ 2 ≠ 1) (p : Fin n) :
    mixLetter c (p, false) * mixLetter (BraidWord.coloursAbove c p) (p, true) = 1 := by
  have hc' : ∀ k, alexanderVar (BraidWord.coloursAbove c p k) ^ 2 ≠ 1 := fun k => hc _
  simp only [mixLetter, coloursAbove_coloursAbove, mul_assoc]
  rw [← mul_assoc (diagonal (basisScale c)), scale_mul_inv_scale hc, one_mul,
    ← mul_assoc (turnedLetter c (p, false)), turnedLetter_false_mul_true, one_mul,
    inv_scale_mul_scale hc']

/-- A coloured braid acts by a scalar times the minors of the rescaled Burau matrix. -/
theorem braidMatrix_two : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → ℂ),
    (∀ k, alexanderVar (c k) ^ 2 ≠ 1) →
      braidMatrix 2 c w = wordScale c w • stateMinor (mixMatrix c w)
  | [], c, hc => by
    rw [braidMatrix, wordScale, one_smul, mixMatrix, turnedBurau, turnedWord, List.map_nil,
      BraidWord.burauMatrix, submatrix_one _ Fin.rev_injective, mul_one, BraidWord.topColours_nil,
      inv_scale_mul_scale hc, stateMinor_one]
  | l :: w, c, hc => by
    obtain ⟨p, b⟩ := l
    have hc' : ∀ k, alexanderVar (BraidWord.coloursAbove c p k) ^ 2 ≠ 1 := fun k => hc _
    have hmix : mixMatrix c ((p, b) :: w) =
        mixMatrix (BraidWord.coloursAbove c p) w * mixLetter c (p, b) := by
      simp only [mixMatrix, mixLetter, turnedBurau_cons, BraidWord.topColours_cons, mul_assoc]
      rw [← mul_assoc (diagonal (basisScale (BraidWord.coloursAbove c p))),
        scale_mul_inv_scale hc', one_mul]
    have hpos : ∀ d : Fin (n + 1) → ℂ, (∀ k, alexanderVar (d k) ^ 2 ≠ 1) → ∀ M,
        stateMinor M * crossingMatrix 2 d p =
          crossingScale (d p.castSucc) (d p.succ) • stateMinor (M * mixLetter d (p, true)) :=
      fun d hd M => by
        rw [crossingMatrix_two, Matrix.mul_smul, mixLetter_true hd, stateMinor_mul_pairMix]
    rw [braidMatrix, braidMatrix_two w _ hc', hmix, wordScale, smul_mul_assoc, mul_smul]
    refine congrArg _ ?_
    cases b with
    | true => exact hpos c hc _
    | false =>
      have hd := hpos _ hc' (mixMatrix (BraidWord.coloursAbove c p) w * mixLetter c (p, false))
      rw [mul_assoc, mixLetter_false_mul_true hc, mul_one] at hd
      have hs : crossingScale (BraidWord.coloursAbove c p p.castSucc)
          (BraidWord.coloursAbove c p p.succ) = crossingScale (c p.castSucc) (c p.succ) := by
        simp [BraidWord.coloursAbove, crossingScale, mul_comm]
      rw [hs] at hd
      have hu := (isUnit_crossingMatrix (r := 2) (BraidWord.coloursAbove c p) p).map detMonoidHom
      rw [letterMatrix, if_neg Bool.false_ne_true]
      calc stateMinor (mixMatrix (BraidWord.coloursAbove c p) w) *
            (crossingMatrix 2 (BraidWord.coloursAbove c p) p)⁻¹
          = ((crossingScale (c p.castSucc) (c p.succ))⁻¹ •
              (stateMinor (mixMatrix (BraidWord.coloursAbove c p) w * mixLetter c (p, false)) *
                crossingMatrix 2 (BraidWord.coloursAbove c p) p)) *
            (crossingMatrix 2 (BraidWord.coloursAbove c p) p)⁻¹ := by
              rw [hd, smul_smul, inv_mul_cancel₀ (by exact qPow_ne_zero _ _), one_smul]
        _ = _ := by rw [smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ hu]

lemma occupied_cons (h : Fin n → Fin 2) :
    occupied (Fin.cons 0 h : Fin (n + 1) → Fin 2) =
      (occupied h).map (Fin.succEmb n) := by
  ext i
  induction i using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ i => simp

/-- The braid closed up except for its first strand, at the highest weight of that strand. -/
theorem openTrace_two (hc : ∀ k, alexanderVar (c k) ^ 2 ≠ 1) (w : BraidWord (n + 1)) :
    openTrace 2 c w 0 0 = wordScale c w * (∏ s : Fin n, -alexanderVar (c s.succ)) *
      (1 - (mixMatrix c w).submatrix Fin.succ Fin.succ).det := by
  rw [openTrace, of_apply, ← sum_neg_one_pow_mul_stateMinor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hw : ∀ s, qPow 2 ((1 - ((2 : ℕ) : ℂ)) * hwWeight 2 (c s.succ) (h s)) =
      -alexanderVar (c s.succ) * if h s = 1 then -1 else 1 := fun s => by
    generalize h s = i
    fin_cases i
    · simp only [hwWeight, Fin.zero_eta, zero_ne_one, if_false, mul_one,
        ← qPow_neg_add_one]
      push_cast
      ring_nf
    · simp only [hwWeight, Fin.mk_one, if_true, mul_neg, mul_one, neg_neg,
        alexanderVar]
      push_cast
      ring_nf
  have hminor : stateMinor (mixMatrix c w) (Fin.cons 0 h) (Fin.cons 0 h) =
      stateMinor ((mixMatrix c w).submatrix Fin.succ Fin.succ) h h := by
    have hcard : (occupied (Fin.cons 0 h : Fin (n + 1) → Fin 2)).card = (occupied h).card := by
      rw [occupied_cons, Finset.card_map]
    have he : (occupied (Fin.cons 0 h : Fin (n + 1) → Fin 2)).orderEmbOfFin hcard =
        Fin.succ ∘ (occupied h).orderEmbOfFin rfl :=
      (Finset.orderEmbOfFin_unique hcard
        (fun k => by
          rw [occupied_cons, Finset.mem_map]
          exact ⟨_, Finset.orderEmbOfFin_mem _ _ k, rfl⟩)
        ((Fin.strictMono_succ).comp (OrderEmbedding.strictMono _))).symm
    rw [stateMinor_apply _ hcard hcard, stateMinor_apply _ rfl rfl, he, submatrix_submatrix]
  rw [braidMatrix_two w c hc, Matrix.smul_apply, smul_eq_mul, hminor,
    Finset.prod_congr rfl (fun s _ => hw s), Finset.prod_mul_distrib,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, occupied]
  ring

/-- The determinant of the reduced rescaled matrix is that of the reduced Burau matrix. -/
lemma det_one_sub_mixMatrix (hc : ∀ k, alexanderVar (c k) ^ 2 ≠ 1) {w : BraidWord (n + 1)}
    (hw : BraidWord.topColours c w = c) :
    (1 - (mixMatrix c w).submatrix Fin.succ Fin.succ).det = (-1) ^ n *
      ((BraidWord.burauMatrix (turnedWord w) (squareVars c) - 1).submatrix Fin.castSucc
        Fin.castSucc).det := by
  set B := BraidWord.burauMatrix (turnedWord w) (squareVars c)
  have e : (1 - (mixMatrix c w).submatrix Fin.succ Fin.succ) =
      diagonal (fun k : Fin n => (basisScale c k.succ)⁻¹) *
        ((1 - B).submatrix Fin.castSucc Fin.castSucc).submatrix Fin.rev Fin.rev *
          diagonal (fun k : Fin n => basisScale c k.succ) := by
    ext i j
    rw [mixMatrix, hw, Matrix.sub_apply, submatrix_apply, mul_diagonal, diagonal_mul,
      mul_diagonal, diagonal_mul, turnedBurau, submatrix_apply, submatrix_apply, submatrix_apply,
      Matrix.sub_apply, Fin.rev_succ, Fin.rev_succ]
    by_cases hij : i = j
    · subst hij
      rw [one_apply_eq, one_apply_eq]
      have := basisScale_ne_zero hc i.succ
      field_simp
      rfl
    · rw [one_apply_ne hij, one_apply_ne (by simpa using hij)]
      ring
  rw [e, det_mul, det_mul, det_diagonal, det_diagonal, mul_comm (∏ i, _) (det _), mul_assoc,
    ← Finset.prod_mul_distrib, Finset.prod_eq_one fun k _ =>
      inv_mul_cancel₀ (basisScale_ne_zero hc k.succ), mul_one]
  refine (det_submatrix_equiv_self Fin.revPerm _).trans ?_
  rw [show (1 - B).submatrix Fin.castSucc Fin.castSucc =
    -((B - 1).submatrix Fin.castSucc Fin.castSucc) by ext; simp, det_neg, Fintype.card_fin]

/-- The sum over the crossings of the sign times `(α β - 1) / 2`, `α` and `β` the colours of the
strands that meet: at a crossing of one strand with itself the framing enters. -/
def crossingPhase : (Fin (n + 1) → ℂ) → BraidWord (n + 1) → ℂ
  | _, [] => 0
  | c, l :: w => crossingPhase (BraidWord.coloursAbove c l.1) w +
      (if l.2 then 1 else -1) * ((c l.1.castSucc * c l.1.succ - 1) / 2)

/-- The product of the values of the crossings, in terms of the numerator of the Alexander–Conway
function. -/
lemma wordScale_eq : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → ℂ),
    wordScale c w = qPow 2 (crossingPhase c w) * (-1) ^ w.length *
      exp (-(BraidWord.crossingSum (turnedWord w) fun p => alexanderLog (c p.rev)))
  | [], c => by simp [wordScale, crossingPhase, turnedWord, BraidWord.crossingSum]
  | (p, b) :: w, c => by
    have hlb : BraidWord.labelBelow (n := n + 1) (p.rev, b) (fun q => alexanderLog (c q.rev)) =
        fun q => alexanderLog (BraidWord.coloursAbove c p q.rev) := by
      funext q
      simp only [BraidWord.labelBelow, Function.comp_apply, BraidWord.coloursAbove, left_rev,
        right_rev, Equiv.swap_apply_def, Fin.rev_eq_iff (i := q)]
      split_ifs <;> simp_all [Fin.rev_rev]
    have key : ∀ α β : ℂ, crossingScale α β = qPow 2 ((α * β - 1) / 2) * (-1) *
        exp (-((alexanderLog β + alexanderLog α) / 2)) := fun α β => by
      rw [← qPow_two_two, crossingScale, qPow, qPow, qPow, alexanderLog, alexanderLog,
        ← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    rw [wordScale, wordScale_eq w, crossingPhase,
      show turnedWord ((p, b) :: w) = (p.rev, b) :: turnedWord w from rfl,
      BraidWord.crossingSum, hlb, List.length_cons, qPow_add,
      left_rev, right_rev, Fin.rev_rev, Fin.rev_rev, key, neg_add, exp_add, pow_succ]
    cases b
    · simp only [Bool.false_eq_true, if_false, mul_inv, neg_one_mul, inv_neg, inv_one, qPow_neg,
        exp_neg, inv_inv, neg_neg]
      ring
    · simp only [if_true, one_mul]
      ring

/-- **The coloured Alexander invariant at `r = 2`.** On a closed braid whose colours `α` are no
odd integers the framed invariant is `-2i` times `i` to the sum over the crossings of the sign
times `(α β - 1) / 2`, times the numerator of the Alexander–Conway function of the word read from
the other side at `t = i ^ (1 - α)`, over `t₀ - t₀⁻¹`. -/
theorem adoInvariant_two {w : BraidWord (n + 1)} (hw : BraidWord.topColours c w = c)
    (hc : ∀ k, alexanderVar (c k) ^ 2 ≠ 1) :
    adoInvariant 2 c w = -2 * I * qPow 2 (crossingPhase c w) *
      ((turnedWord w).potentialNumerator fun p => alexanderLog (c p.rev)) /
        (alexanderVar (c 0) - (alexanderVar (c 0))⁻¹) := by
  have hd : UnrolledWeightModule.modifiedDim 2 (c 0) =
      -2 * I / (alexanderVar (c 0) - (alexanderVar (c 0))⁻¹) := by
    rw [UnrolledWeightModule.modifiedDim, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Finset.prod_range_one, zero_add, Nat.cast_one,
      show c 0 + ((2 : ℕ) : ℂ) - 1 = c 0 + 1 by push_cast; ring, qBracket_two_one,
      qBracket_two_add_one]
    ring
  have hlen : (turnedWord w).length = w.length := List.length_map _
  have hsum : ∏ s : Fin n, alexanderVar (c s.succ) =
      exp (∑ p : Fin n, alexanderLog (c p.castSucc.rev)) := by
    rw [exp_sum, ← Equiv.prod_comp Fin.revPerm fun s : Fin n => alexanderVar (c s.succ)]
    exact Finset.prod_congr rfl fun p _ => by
      rw [Fin.revPerm_apply, exp_alexanderLog, ← Fin.rev_castSucc]
  rw [adoInvariant, show (⟨0, NeZero.pos 2⟩ : Fin 2) = 0 from rfl, openTrace_two hc, hd,
    det_one_sub_mixMatrix hc hw, wordScale_eq, BraidWord.potentialNumerator, exp_sub, ← hsum,
    exp_neg, hlen, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (norm := (unfold squareVars; ring)) (qPow 2 (crossingPhase c w) *
    (-1) ^ w.length * (exp ((turnedWord w).crossingSum fun p => alexanderLog (c p.rev)))⁻¹ *
    (∏ s : Fin n, alexanderVar (c s.succ)) *
    ((BraidWord.burauMatrix (turnedWord w) (squareVars c) - 1).submatrix Fin.castSucc
      Fin.castSucc).det * (-2 * I / (alexanderVar (c 0) - (alexanderVar (c 0))⁻¹))) * h1

end Canon.ADO
