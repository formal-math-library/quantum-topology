import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneBound

/-!
# The packed data of a compiled plane

Packing is linear, and its digits are read back while they stay below `2 ^ 96`.  So the sweep of a
compiled plane over the coordinates of a box hands on packed vectors with explicit digits, and the
range of an argument read from them holds the argument on the box.

## Main results

* `digitAt_packWide`, `lastDigit_packWide`, `dropDigit_packWide`: reading digits back.
* `PlaneProgram.scanColumns_compile`: the packed vectors of a box.
* `PlaneProgram.argDigit_lt`, `PlaneProgram.arg_mem_digits`: the range of an argument.
-/

open Finset VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

variable {n : ℕ}

theorem packWide_zero : packWide (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [packWide, ih]

theorem packWide_add (f g : Fin n → ℕ) :
    packWide (fun i => f i + g i) = packWide f + packWide g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [packWide, ih]; ring

theorem mul_packWide (c : ℕ) (f : Fin n → ℕ) : c * packWide f = packWide fun i => c * f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [packWide, ← ih]; ring

theorem sum_mul_packWide {ι : Type*} (s : Finset ι) (w : ι → ℕ) (F : ι → Fin n → ℕ) :
    ∑ i ∈ s, w i * packWide (F i) = packWide fun j => ∑ i ∈ s, w i * F i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [packWide_zero]
  | insert a s ha ih =>
    simp only [sum_insert ha, ih]
    rw [mul_packWide, ← packWide_add]

theorem lastDigit_eq (G : ℕ) : lastDigit G = G % 2 ^ 96 :=
  Nat.and_two_pow_sub_one_eq_mod G 96

theorem dropDigit_eq (G : ℕ) : dropDigit G = G / 2 ^ 96 :=
  Nat.shiftRight_eq_div_pow G 96

theorem lastDigit_packWide {f : Fin (n + 1) → ℕ} (h : f 0 < 2 ^ 96) :
    lastDigit (packWide f) = f 0 := by
  rw [lastDigit_eq, packWide, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h]

theorem dropDigit_packWide {f : Fin (n + 1) → ℕ} (h : f 0 < 2 ^ 96) :
    dropDigit (packWide f) = packWide fun i => f i.succ := by
  rw [dropDigit_eq, packWide, add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt h, zero_add]

theorem digitAt_packWide : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < 2 ^ 96) →
    ∀ j : Fin n, digitAt (96 * j) (packWide f) = f j
  | 0, _, _, j => j.elim0
  | n + 1, f, h, j => by
    induction j using Fin.cases with
    | zero => exact lastDigit_packWide (h 0)
    | succ j =>
      have e : 96 * ((j.succ : Fin (n + 1)) : ℕ) = 96 + 96 * (j : ℕ) := by
        rw [Fin.val_succ]; ring
      rw [digitAt, e, show Nat.shiftRight (packWide f) (96 + 96 * (j : ℕ)) =
          Nat.shiftRight (dropDigit (packWide f)) (96 * (j : ℕ)) from Nat.shiftRight_add _ _ _,
        dropDigit_packWide (h 0)]
      exact digitAt_packWide (fun i => h i.succ) j

namespace GridBox

/-- The lower end of the side `i`. -/
def lo (b : GridBox) (i : ℕ) : ℕ := (b.getD i (0, 0)).1

/-- The upper end of the side `i`. -/
def hi (b : GridBox) (i : ℕ) : ℕ := (b.getD i (0, 0)).2

/-- The centre of the side `i`, rounded down. -/
def mid (b : GridBox) (i : ℕ) : ℕ := (lo b i + hi b i) / 2

/-- The half width of the side `i`, rounded up. -/
def half (b : GridBox) (i : ℕ) : ℕ := hi b i - mid b i

theorem hi_le {b : GridBox} {B : ℕ} (h : ∀ I ∈ b, I.2 ≤ B) (i : ℕ) : hi b i ≤ B := by
  rcases lt_or_ge i b.length with hi' | hi'
  · simpa [hi, List.getD_eq_getElem?_getD, hi'] using h _ (List.getElem_mem hi')
  · simp [hi, List.getElem?_eq_none hi']

end GridBox

namespace PlaneProgram

/-- The sweep over the coordinates adds the multiples of the packed constants of the columns. -/
theorem scanColumns_ofFn : ∀ {n : ℕ} (cols : Fin n → ColumnData) (b : GridBox), b.length = n →
    ∀ (k : ColumnCont) (loP loN hiP hiN midP midN yP yN yW : ℕ),
      scanColumns (List.ofFn cols) b k loP loN hiP hiN midP midN yP yN yW =
        k (loP + ∑ i : Fin n, b.lo i * (cols i).argPos) (loN + ∑ i : Fin n, b.hi i * (cols i).argNeg)
          (hiP + ∑ i : Fin n, b.hi i * (cols i).argPos) (hiN + ∑ i : Fin n, b.lo i * (cols i).argNeg)
          (midP + ∑ i : Fin n, b.mid i * (cols i).argPos) (midN + ∑ i : Fin n, b.mid i * (cols i).argNeg)
          (yP + ∑ i : Fin n, b.mid i * (cols i).dirPos) (yN + ∑ i : Fin n, b.mid i * (cols i).dirNeg)
          (yW + ∑ i : Fin n, b.half i * ((cols i).dirPos + (cols i).dirNeg))
  | 0, cols, b, hb, k, _, _, _, _, _, _, _, _, _ => by
    simp [scanColumns]
  | n + 1, cols, b, hb, k, loP, loN, hiP, hiN, midP, midN, yP, yN, yW => by
    obtain ⟨I, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one hb
    have hr : rest.length = n := by simpa using hb
    have ih := scanColumns_ofFn (fun i => cols i.succ) rest hr k
    rw [List.ofFn_succ]
    simp only [scanColumns, natForce_eq] at ih ⊢
    rw [ih]
    simp only [Fin.sum_univ_succ, GridBox.lo, GridBox.hi, GridBox.mid, GridBox.half, Fin.val_zero,
      Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, ← add_assoc]
    rfl

variable {D : DilogData n} {P : PlaneData n} {R b : GridBox}

/-- The packed vectors of a box on a compiled plane, from packed starting values. -/
theorem scanColumns_compile (hb : b.length = n) (k : ColumnCont)
    (loP loN hiP hiN midP midN yP yN yW : Fin D.numTerms → ℕ) :
    scanColumns (compile D P R).columns b k (packWide loP) (packWide loN) (packWide hiP)
        (packWide hiN) (packWide midP) (packWide midN) (packWide yP) (packWide yN) (packWide yW) =
      k (packWide fun j => loP j + ∑ i : Fin n, b.lo i * ((D.term j).coeff i).toNat)
        (packWide fun j => loN j + ∑ i : Fin n, b.hi i * (-(D.term j).coeff i).toNat)
        (packWide fun j => hiP j + ∑ i : Fin n, b.hi i * ((D.term j).coeff i).toNat)
        (packWide fun j => hiN j + ∑ i : Fin n, b.lo i * (-(D.term j).coeff i).toNat)
        (packWide fun j => midP j + ∑ i : Fin n, b.mid i * ((D.term j).coeff i).toNat)
        (packWide fun j => midN j + ∑ i : Fin n, b.mid i * (-(D.term j).coeff i).toNat)
        (packWide fun j => yP j + ∑ i : Fin n, b.mid i * (P.dirSlope (D.term j).coeff i).toNat)
        (packWide fun j => yN j + ∑ i : Fin n, b.mid i * (-P.dirSlope (D.term j).coeff i).toNat)
        (packWide fun j => yW j + ∑ i : Fin n, b.half i * ((P.dirSlope (D.term j).coeff i).toNat +
          (-P.dirSlope (D.term j).coeff i).toNat)) := by
  simp only [compile]
  rw [scanColumns_ofFn _ b hb]
  simp only [← packWide_add, sum_mul_packWide]

/-! ### The range of an argument -/

/-- The positive part of `256` times an argument at grid steps `w`. -/
def argDigitPos (D : DilogData n) (w : ℕ → ℕ) (j : Fin D.numTerms) : ℕ :=
  (256 * (D.term j).atN).toNat + ∑ i : Fin n, w i * ((D.term j).coeff i).toNat

/-- The negative part of `256` times an argument at grid steps `w`. -/
def argDigitNeg (D : DilogData n) (w : ℕ → ℕ) (j : Fin D.numTerms) : ℕ :=
  (-256 * (D.term j).atN).toNat + ∑ i : Fin n, w i * (-(D.term j).coeff i).toNat

theorem fits_dim (h : fits D P = true) : n ≤ 8 ∧ D.numTerms ≤ 16 ∧ D.phaseIntegral = true := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.1.1.1⟩

theorem fits_term (h : fits D P = true) (j : Fin D.numTerms) :
    (D.term j).atN.natAbs ≤ 16 ∧ ∀ i, ((D.term j).coeff i).natAbs ≤ 8 := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨(h.1.2 j (List.mem_finRange j)).1, fun i =>
    (h.1.2 j (List.mem_finRange j)).2 i (List.mem_finRange i)⟩

/-- The parts of an argument are small. -/
theorem argDigit_lt (h : fits D P = true) {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 256) (j : Fin D.numTerms) :
    argDigitPos D w j ≤ 20480 ∧ argDigitNeg D w j ≤ 20480 := by
  obtain ⟨ha, hc⟩ := fits_term h j
  have hn := (fits_dim h).1
  have hs : ∀ f : Fin n → ℕ, (∀ i, f i ≤ 8) → ∑ i : Fin n, w i * f i ≤ 8 * (256 * 8) := fun f hf =>
    calc ∑ i : Fin n, w i * f i ≤ ∑ _i : Fin n, 256 * 8 :=
          sum_le_sum fun i _ => Nat.mul_le_mul (hw i) (hf i)
      _ ≤ 8 * (256 * 8) := by simpa using Nat.mul_le_mul_right _ hn
  have h1 := hs (fun i => ((D.term j).coeff i).toNat) fun i => by have := hc i; omega
  have h2 := hs (fun i => (-(D.term j).coeff i).toNat) fun i => by have := hc i; omega
  simp only [argDigitPos, argDigitNeg]
  omega

/-- On the box `256` times an argument lies between the ends read from the digits. -/
theorem arg_mem_digits {x : Fin n → ℝ} (hx : b.Mem x) (j : Fin D.numTerms) :
    (argDigitPos D b.lo j : ℝ) - argDigitNeg D b.hi j ≤ (D.term j).realArg x * 256 ∧
      (D.term j).realArg x * 256 ≤ (argDigitPos D b.hi j : ℝ) - argDigitNeg D b.lo j := by
  have hcast : ∀ z : ℤ, (z : ℝ) = ((z.toNat : ℕ) : ℝ) - ((-z).toNat : ℕ) := fun z => by
    exact_mod_cast (Int.toNat_sub_toNat_neg z).symm
  have hat := hcast (256 * (D.term j).atN)
  rw [← neg_mul] at hat
  push_cast at hat
  have e : (D.term j).realArg x * 256 = 256 * ((D.term j).atN : ℝ) + ∑ i,
      ((((D.term j).coeff i).toNat : ℝ) * (x i * 256) -
        (((-(D.term j).coeff i).toNat : ℕ) : ℝ) * (x i * 256)) := by
    simp only [← sub_mul, ← hcast, DilogTerm.realArg, add_mul, sum_mul]
    rw [add_comm, mul_comm (256 : ℝ)]
    simp only [mul_assoc]
  simp only [argDigitPos, argDigitNeg, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, e, sum_sub_distrib]
  constructor
  · have h1 : ∑ i : Fin n, (b.lo i : ℝ) * ((D.term j).coeff i).toNat ≤
        ∑ i, (((D.term j).coeff i).toNat : ℝ) * (x i * 256) := sum_le_sum fun i _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hx i).1 (Nat.cast_nonneg _)
    have h2 : ∑ i, (((-(D.term j).coeff i).toNat : ℕ) : ℝ) * (x i * 256) ≤
        ∑ i : Fin n, (b.hi i : ℝ) * (-(D.term j).coeff i).toNat := sum_le_sum fun i _ => by
      rw [mul_comm (b.hi i : ℝ)]; exact mul_le_mul_of_nonneg_left (hx i).2 (Nat.cast_nonneg _)
    linarith
  · have h1 : ∑ i, (((D.term j).coeff i).toNat : ℝ) * (x i * 256) ≤
        ∑ i : Fin n, (b.hi i : ℝ) * ((D.term j).coeff i).toNat := sum_le_sum fun i _ => by
      rw [mul_comm (b.hi i : ℝ)]; exact mul_le_mul_of_nonneg_left (hx i).2 (Nat.cast_nonneg _)
    have h2 : ∑ i : Fin n, (b.lo i : ℝ) * (-(D.term j).coeff i).toNat ≤
        ∑ i, (((-(D.term j).coeff i).toNat : ℕ) : ℝ) * (x i * 256) := sum_le_sum fun i _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hx i).1 (Nat.cast_nonneg _)
    linarith

end PlaneProgram

end VolumeConjecture.ModularityAux
