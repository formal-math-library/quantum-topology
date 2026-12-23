import Canon.VolumeConjecture.Modularity.Proofs.Effective.PhaseSound

/-!
# The evaluation of a compiled plane is sound

A passing evaluation bounds the potential on the box: the digits of the packed data of a box are
those of each symbol and coordinate, the sweep over the symbols bounds their parts by an affine
function of the grid steps, and the test compares it, with the phase, with the level.

## Main results

* `PlaneProgram.realValue_le_of_below`: the value on the real line.
* `PlaneProgram.upperRate_le_of_below`: the potential on the plane.
* `PlaneProgram.majorRate_le_of_below`: the majorant on the plane.
-/

open Finset VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

namespace PlaneProgram

variable {n : ℕ} {D : DilogData n} {P : PlaneData n} {R b : GridBox} {x x₀ v : Fin n → ℝ}
  {level : ℕ}

/-- The sweep over the coordinates from the constants of the program. -/
theorem scanColumns_start (hn : b.length = n) (k : ColumnCont) :
    scanColumns (compile D P R).columns b k (compile D P R).basePos (compile D P R).baseNeg
        (compile D P R).basePos (compile D P R).baseNeg (compile D P R).basePos
        (compile D P R).baseNeg (compile D P R).offsetPos (compile D P R).offsetNeg 0 =
      k (packWide (argDigitPos D b.lo)) (packWide (argDigitNeg D b.hi))
        (packWide (argDigitPos D b.hi)) (packWide (argDigitNeg D b.lo))
        (packWide (argDigitPos D b.mid)) (packWide (argDigitNeg D b.mid))
        (packWide fun j => (lowerForm (D.term j).coeff P.offsetBox).toNat +
          ∑ i : Fin n, b.mid i * (P.dirSlope (D.term j).coeff i).toNat)
        (packWide fun j => (-lowerForm (D.term j).coeff P.offsetBox).toNat +
          ∑ i : Fin n, b.mid i * (-P.dirSlope (D.term j).coeff i).toNat)
        (packWide fun j => 0 + ∑ i : Fin n, b.half i * ((P.dirSlope (D.term j).coeff i).toNat +
          (-P.dirSlope (D.term j).coeff i).toNat)) := by
  conv_lhs => rw [← packWide_zero (n := D.numTerms)]
  exact scanColumns_compile hn k _ _ _ _ _ _ _ _ _

theorem arg_eq_mid (j : Fin D.numTerms) :
    (D.term j).realArg x * 256 = (argDigitPos D b.mid j : ℝ) - argDigitNeg D b.mid j +
      formAt (D.term j).coeff (boxShift b x) := by
  have hat := cast_toNat_sub (256 * (D.term j).atN)
  rw [← neg_mul] at hat
  push_cast at hat
  have e : ∑ i, ((D.term j).coeff i : ℝ) * x i * 256 =
      ∑ i : Fin n, (b.mid i : ℝ) * ((D.term j).coeff i).toNat -
        ∑ i : Fin n, (b.mid i : ℝ) * (-(D.term j).coeff i).toNat +
          formAt (D.term j).coeff (boxShift b x) := by
    rw [formAt, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [boxShift, cast_toNat_sub ((D.term j).coeff i)]
    ring
  simp only [argDigitPos, argDigitNeg, DilogTerm.realArg, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    add_mul, sum_mul]
  linarith

/-- The constants of the symbol `j`. -/
theorem packs_compile (hfit : fits D P = true) (j : Fin D.numTerms) :
    Packs
      { weight := (D.term j).sign.natAbs
        positive := decide ((D.term j).sign ≤ 0)
        lo := (R.getD j (0, 0)).1
        hi := (R.getD j (0, 0)).2
        argPos := packWide fun i => ((D.term j).coeff i).toNat
        argNeg := packWide fun i => (-(D.term j).coeff i).toNat
        dirPos := packWide fun i => (P.dirSlope (D.term j).coeff i).toNat
        dirNeg := packWide fun i => (-P.dirSlope (D.term j).coeff i).toNat }
      (D.term j).coeff (P.dirSlope (D.term j).coeff) :=
  ⟨rfl, rfl, rfl, rfl, fun i =>
    ⟨((fits_term hfit j).2 i).trans (by norm_num), natAbs_dirSlope_le hfit j i⟩⟩

theorem natAbs_cast_eq_abs (σ : ℤ) : (σ.natAbs : ℝ) = |(σ : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem weight_mul_termTarget {σ : ℤ} {A B : ℝ}
    (h : 0 < σ → scaledHeight (256 - A) B = -scaledHeight A B) :
    (σ.natAbs : ℝ) * termTarget false (decide (σ ≤ 0)) A B = -((σ : ℝ) * scaledHeight A B) := by
  rw [natAbs_cast_eq_abs]
  rcases le_or_gt σ 0 with hσ | hσ
  · simp [termTarget, hσ, abs_of_nonpos (Int.cast_nonpos.2 hσ)]
  · simp [termTarget, not_le.2 hσ, h hσ, abs_of_pos (Int.cast_pos.2 hσ : (0 : ℝ) < σ)]

theorem weight_mul_termTarget_major (σ : ℤ) (a c : ℝ) :
    (σ.natAbs : ℝ) * termTarget true (decide (σ ≤ 0)) (a * 256) (c * 2 ^ 20) =
      |(σ : ℝ)| * majorHeight (if σ ≤ 0 then a else 1 - a) c * 2 ^ 46 := by
  rw [natAbs_cast_eq_abs, mul_assoc]
  congr 1
  have key : ∀ u : ℝ, scaledHeight (u * 256) (if 128 < u * 256 then 0 else c * 2 ^ 20) =
      majorHeight u c * 2 ^ 46 := fun u => by
    rw [majorHeight]
    rcases le_or_gt u (1 / 2) with hu | hu
    · rw [if_pos hu, if_neg (by linarith : ¬128 < u * 256)]
      simp [scaledHeight]
    · rw [if_neg hu.not_ge, if_pos (by linarith : 128 < u * 256)]
      simp [scaledHeight]
  split_ifs with hσ
  · simpa [termTarget, hσ] using key a
  · have := key (1 - a)
    rw [sub_mul, one_mul] at this
    simpa [termTarget, hσ] using this

theorem totalAt_zero (E : Fin n → ℝ) : totalAt E 0 0 (fun _ => 0) (fun _ => 0) = 0 := by
  simp [totalAt]

/-- The digits that the symbols add stay below `2 ^ 96`. -/
theorem digits_lt (hfit : fits D P = true) {cP cN : Fin n → ℕ}
    (h : ∀ i, cP i ≤ 0 + D.numTerms * 2 ^ 90 ∧ cN i ≤ 0 + D.numTerms * 2 ^ 90) (i : Fin n) :
    cP i < 2 ^ 96 ∧ cN i < 2 ^ 96 := by
  have := Nat.mul_le_mul_right (2 ^ 90) (fits_dim hfit).2.1
  have := h i
  omega

/-- A passing evaluation on the plane leaves totals over the parts of the symbols that pass the
test of the phase. -/
theorem exists_totals_of_below {major : Bool} (hfit : fits D P = true) (hP : P.Fits x₀ v)
    (hb : b.Mem x) (hn : b.length = n) (hw : ∀ I ∈ b, I.2 ≤ 256)
    (hR : R.Mem fun j : Fin D.numTerms => (D.term j).realArg x) {F : Fin D.numTerms → ℝ}
    (hF : ∀ j, ((D.term j).sign = 0 ∨ (D.term j).realArg x * 256 ∈ Set.Icc (0 : ℝ) 256) →
      F j = (D.term j).sign.natAbs * termTarget major (decide ((D.term j).sign ≤ 0))
        ((D.term j).realArg x * 256) ((D.term j).dir (P.height x₀ v x) * 2 ^ 20))
    (h : (compile D P R).below false major b level = true) :
    (∑ j, F j) + D.slope x (P.height x₀ v x) * 2 ^ 46 ≤ level := by
  have hside := box_sides_le hn hw hb
  have hlo := fun i => (hside i).1
  have hhi := fun i => (hside i).2.1
  have hmid := fun i => (hside i).2.2.1
  have hn8 := (fits_dim hfit).1
  rw [below, scanColumns_start hn] at h
  conv at h => lhs; rw [show (compile D P R).terms = List.ofFn _ from rfl,
    show (compile D P R).offsetWidth = packWide _ from rfl]
  conv at h => lhs; arg 18; rw [← packWide_zero (n := n)]
  conv at h => lhs; arg 19; rw [← packWide_zero (n := n)]
  obtain ⟨tP, tN, cP, cN, h', hd, hsum⟩ := scanTerms_adds (E := boxShift b x) _ F 0
    (fun j tP tN cP cN k hj => by
      have hwide : ∀ (w : Fin n → ℕ) (f : Fin n → ℕ), (∀ i, w i ≤ 256) →
          (∀ i, f i ≤ 2 ^ 21) → ∑ i, w i * f i ≤ 2 ^ 33 := fun w f h₁ h₂ =>
        (sum_mul_le_eight_mul hn8 h₁ h₂).trans (by norm_num)
      simp only [scanTerms, natForce_eq, zero_add] at hj
      rw [digitAt_packWide fun j => (argDigit_lt hfit hlo j).1.trans_lt (by norm_num),
        digitAt_packWide fun j => (argDigit_lt hfit hhi j).2.trans_lt (by norm_num),
        digitAt_packWide fun j => (argDigit_lt hfit hhi j).1.trans_lt (by norm_num),
        digitAt_packWide fun j => (argDigit_lt hfit hlo j).2.trans_lt (by norm_num),
        digitAt_packWide fun j => (argDigit_lt hfit hmid j).1.trans_lt (by norm_num),
        digitAt_packWide fun j => (argDigit_lt hfit hmid j).2.trans_lt (by norm_num),
        digitAt_packWide fun j => by
          have := (natAbs_offsetForm_le hfit j).1
          have := hwide (fun i => b.mid i) (fun i => (P.dirSlope (D.term j).coeff i).toNat)
            (fun i => (hside i).2.2.1) (fun i => by have := natAbs_dirSlope_le hfit j i; omega)
          omega,
        digitAt_packWide fun j => by
          have := (natAbs_offsetForm_le hfit j).1
          have := hwide (fun i => b.mid i) (fun i => (-P.dirSlope (D.term j).coeff i).toNat)
            (fun i => (hside i).2.2.1) (fun i => by have := natAbs_dirSlope_le hfit j i; omega)
          omega,
        digitAt_packWide fun j => by
          have := hwide (fun i => b.half i) (fun i => (P.dirSlope (D.term j).coeff i).toNat +
            (-P.dirSlope (D.term j).coeff i).toNat)
            (fun i => (hside i).2.2.2) (fun i => by have := natAbs_dirSlope_le hfit j i; omega)
          omega,
        digitAt_packWide fun j => by
          have := natAbs_offsetForm_le hfit j
          omega] at hj
      obtain ⟨h₁, h₂⟩ := arg_mem_digits (D := D) hb j
      obtain ⟨o₁, o₂⟩ := PlaneData.dir_height_mem hP x (D.term j).coeff
      obtain ⟨hadd, hA⟩ := addTerm_adds (packs_compile hfit j) (hR j).1 (hR j).2 h₁ h₂
        (arg_eq_mid j) (E := boxShift b x) (B := (D.term j).dir (P.height x₀ v x) * 2 ^ 20)
        (o := (D.term j).dir (P.height x₀ v x) * 2 ^ 20 -
          ∑ k, (P.dirSlope (D.term j).coeff k : ℝ) * (x k * 256) -
            (lowerForm (D.term j).coeff P.offsetBox : ℝ))
        (by
          rw [formAt, Nat.cast_sum]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
          rw [abs_mul, mul_comm, Nat.cast_mul, Nat.cast_add, cast_toNat_sub]
          refine mul_le_mul (abs_boxShift_le hb i) ((abs_sub _ _).trans ?_) (abs_nonneg _)
            (Nat.cast_nonneg _)
          rw [Nat.abs_cast, Nat.abs_cast])
        (by simp only [DilogTerm.dir]; linarith)
        (by
          refine le_trans ?_ (Int.cast_le.2 (Int.self_le_toNat _))
          simp only [DilogTerm.dir]; push_cast; linarith)
        (by
          have e : ∑ k, (P.dirSlope (D.term j).coeff k : ℝ) * (x k * 256) =
              ∑ i : Fin n, (b.mid i : ℝ) * (P.dirSlope (D.term j).coeff i).toNat -
                ∑ i : Fin n, (b.mid i : ℝ) * (-P.dirSlope (D.term j).coeff i).toNat +
                formAt (P.dirSlope (D.term j).coeff) (boxShift b x) := by
            rw [formAt, ← sum_sub_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            simp only [boxShift, cast_toNat_sub (P.dirSlope (D.term j).coeff i)]
            ring
          have := cast_toNat_sub (lowerForm (D.term j).coeff P.offsetBox)
          simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
          linarith)
        hj
      rw [hF j (hA.imp (fun h0 => Int.natAbs_eq_zero.1 h0) fun h0 =>
        ⟨(Nat.cast_nonneg _).trans (hR j).1, h0⟩)]
      exact hadd) 0 0 (fun _ => 0) (fun _ => 0) _ h
  have := phase_le hfit hP hb hn hw (digits_lt hfit hd) h'
  rw [totalAt_zero] at hsum
  linarith

/-- The bound on the plane. -/
theorem upperRate_le_of_below (hfit : fits D P = true) (hP : P.Fits x₀ v)
    (hb : b.Mem x) (hn : b.length = n) (hw : ∀ I ∈ b, I.2 ≤ 256)
    (hR : R.Mem fun j : Fin D.numTerms => (D.term j).realArg x)
    (h : (compile D P R).below false false b level = true) :
    D.upperRate (complexPoint x (P.height x₀ v x)) * 2 ^ 46 ≤ level := by
  refine le_of_eq_of_le ?_ (exists_totals_of_below hfit hP hb hn hw hR
    (F := fun j => -(((D.term j).sign : ℝ) * scaledHeight ((D.term j).realArg x * 256)
      ((D.term j).dir (P.height x₀ v x) * 2 ^ 20))) (fun j hj => ?_) h)
  · simp [DilogData.upperRate, DilogTerm.arg_complexPoint, scaledHeight, add_mul, sum_mul,
      mul_assoc]
  · refine (weight_mul_termTarget fun hσ => ?_).symm
    obtain ⟨h₀, h₁⟩ := hj.resolve_left hσ.ne'
    exact scaledHeight_reflect h₀ h₁ _

/-- The bound of the majorant on the plane. -/
theorem majorRate_le_of_below (hfit : fits D P = true) (hP : P.Fits x₀ v)
    (hb : b.Mem x) (hn : b.length = n) (hw : ∀ I ∈ b, I.2 ≤ 256)
    (hR : R.Mem fun j : Fin D.numTerms => (D.term j).realArg x)
    (h : (compile D P R).below false true b level = true) :
    majorRate D x (P.height x₀ v x) * 2 ^ 46 ≤ level := by
  refine le_of_eq_of_le ?_ (exists_totals_of_below hfit hP hb hn hw hR (major := true)
    (fun j _ => rfl) h)
  simp only [majorRate, add_mul, sum_mul, weight_mul_termTarget_major]

/-- The bound on the real line, at every point. -/
theorem realValue_le_of_below (hfit : fits D P = true) (hb : b.Mem x)
    (hn : b.length = n) (hw : ∀ I ∈ b, I.2 ≤ 256)
    (h : (compile D P R).below true false b level = true) :
    D.realValue x * 2 ^ 46 ≤ level := by
  have hside := box_sides_le hn hw hb
  have hlo := fun i => (hside i).1
  have hhi := fun i => (hside i).2.1
  have hmid := fun i => (hside i).2.2.1
  rw [below, scanColumns_start hn] at h
  conv at h => lhs; rw [show (compile D P R).terms = List.ofFn _ from rfl]
  conv at h => lhs; arg 18; rw [← packWide_zero (n := n)]
  conv at h => lhs; arg 19; rw [← packWide_zero (n := n)]
  obtain ⟨tP, tN, cP, cN, h', hd, hsum⟩ := scanTerms_adds (E := boxShift b x) _
    (fun j => -(((D.term j).sign : ℝ) * scaledHeight ((D.term j).realArg x * 256) 0)) 0
    (fun j tP tN cP cN k hj => by
      simp only [scanTerms, natForce_eq, zero_add] at hj
      rw [digitAt_packWide fun j => (argDigit_lt hfit hlo j).1.trans_lt (by norm_num),
        digitAt_packWide fun j => (argDigit_lt hfit hhi j).2.trans_lt (by norm_num),
        digitAt_packWide fun j => (argDigit_lt hfit hhi j).1.trans_lt (by norm_num),
        digitAt_packWide fun j => (argDigit_lt hfit hlo j).2.trans_lt (by norm_num),
        digitAt_packWide fun j => (argDigit_lt hfit hmid j).1.trans_lt (by norm_num),
        digitAt_packWide fun j => (argDigit_lt hfit hmid j).2.trans_lt (by norm_num)] at hj
      obtain ⟨h₁, h₂⟩ := arg_mem_digits (D := D) hb j
      rw [← weight_mul_termTarget fun _ => ?_]
      · exact addReal_adds (packs_compile hfit j) h₁ h₂ (arg_eq_mid j) hj
      · have e := scaledHeight_add_int (-((D.term j).realArg x * 256)) 1
        rw [scaledHeight_neg_left] at e
        rw [← e]
        congr 1
        push_cast
        ring) 0 0 (fun _ => 0) (fun _ => 0) _ h
  have hdig := digits_lt hfit hd
  simp only [natForce_eq] at h'
  rw [← packWide_zero (n := n), finishBound_packWide b hn fun i =>
    ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _, hdig i⟩, Nat.add_eq] at h'
  have hlt' := (Nat.cast_lt (α := ℝ)).2 (show _ < _ from Nat.le_of_ble_eq_true h')
  push_cast at hlt'
  have hcorner : ∑ i, ((cP i : ℝ) - cN i) * boxShift b x i ≤
      ∑ i : Fin n, (cornerBound (b.mid i - b.lo i) (b.half i) 0 0 0 (cP i) (cN i) : ℝ) :=
    sum_le_sum fun i _ => mul_boxShift_le hb i (P := cP i) (N := cN i) (ε := 0)
      (by simp) (by simp) (by simp) (by simp)
  rw [totalAt_zero] at hsum
  simp only [totalAt, sub_zero] at hsum
  refine le_trans (le_of_eq_of_le ?_ hsum) (by linarith)
  simp [DilogData.realValue, scaledHeight, termHeight_zero_right, sum_mul, mul_assoc]

end PlaneProgram

end VolumeConjecture.ModularityAux
