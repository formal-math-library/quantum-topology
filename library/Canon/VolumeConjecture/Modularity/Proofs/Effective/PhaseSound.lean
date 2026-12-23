import Canon.VolumeConjecture.Modularity.Proofs.Effective.TermSound

/-!
# The phase in the evaluation of a compiled plane

On a plane the phase is quadratic in the grid steps, up to the width of the offsets.  The test
expands it at the centre of the box and bounds the gradient, together with the coefficients of the
symbols, and the second order by their greatest values at a corner.

## Main results

* `PlaneProgram.slope_height_le`: the phase in grid steps.
* `PlaneProgram.phase_le`: a passing test bounds totals and phase by the level.
-/

open Finset VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

namespace PlaneProgram

variable {n : ℕ}

theorem scanPhase_ofFn : ∀ {n : ℕ} (cols : Fin n → ColumnData) (b : GridBox), b.length = n →
    ∀ (k : ℕ → ℕ → ℕ → Bool) (gP gN hs : ℕ),
      scanPhase (List.ofFn cols) b k gP gN hs =
        k (gP + ∑ i : Fin n, b.mid i * (cols i).gradPos)
          (gN + ∑ i : Fin n, b.mid i * (cols i).gradNeg)
          (hs + ∑ i : Fin n, b.half i * (cols i).hess)
  | 0, cols, b, hb, k, _, _, _ => by simp [scanPhase]
  | n + 1, cols, b, hb, k, gP, gN, hs => by
    obtain ⟨I, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one hb
    have ih := scanPhase_ofFn (fun i => cols i.succ) rest (by simpa using hb) k
    rw [List.ofFn_succ]
    simp only [scanPhase, natForce_eq] at ih ⊢
    rw [ih]
    simp only [Fin.sum_univ_succ, GridBox.lo, GridBox.hi, GridBox.mid, GridBox.half, Fin.val_zero,
      Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, ← add_assoc]
    rfl

theorem centrePhase_packWide : ∀ {n : ℕ} {sP sN : Fin n → ℕ} (b : GridBox), b.length = n →
    (∀ i, sP i < 2 ^ 96 ∧ sN i < 2 ^ 96) → ∀ (pos neg : ℕ) (k : ℕ → ℕ → Bool),
      centrePhase b (packWide sP) (packWide sN) pos neg k =
        k (pos + ∑ i : Fin n, b.mid i * sP i) (neg + ∑ i : Fin n, b.mid i * sN i)
  | 0, _, _, b, hb, _, pos, neg, k => by
    rw [List.length_eq_zero_iff.1 hb]
    simp [centrePhase]
  | n + 1, sP, sN, b, hb, hd, pos, neg, k => by
    obtain ⟨I, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one hb
    have ih := centrePhase_packWide (sP := fun i => sP i.succ) (sN := fun i => sN i.succ) rest
      (by simpa using hb) (fun i => hd i.succ)
    simp only [centrePhase, natForce_eq] at ih ⊢
    rw [lastDigit_packWide (hd 0).1, lastDigit_packWide (hd 0).2, dropDigit_packWide (hd 0).1,
      dropDigit_packWide (hd 0).2, ih]
    simp only [Fin.sum_univ_succ, GridBox.lo, GridBox.hi, GridBox.mid, Fin.val_zero,
      Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, ← add_assoc]
    rfl

/-- The bound of the linear form in one coordinate, `down` and `up` steps from the centre to the
ends of the side. -/
def cornerBound (down up gP gN hs cP cN : ℕ) : ℕ :=
  down * (cN + 823549 * gN - (cP + 823549 * gP)) +
    up * (cP + 823549 * gP - (cN + 823549 * gN) + ((gP + gN) + 823550 * hs))

theorem finishBound_packWide : ∀ {n : ℕ} {gP gN hs cP cN : Fin n → ℕ} (b : GridBox),
    b.length = n → (∀ i, gP i < 2 ^ 96 ∧ gN i < 2 ^ 96 ∧ hs i < 2 ^ 96 ∧ cP i < 2 ^ 96 ∧
      cN i < 2 ^ 96) → ∀ (pos : ℕ) (k : ℕ → Bool),
      finishBound b (packWide gP) (packWide gN) (packWide hs) (packWide cP) (packWide cN) pos k =
        k (pos + ∑ i : Fin n,
          cornerBound (b.mid i - b.lo i) (b.half i) (gP i) (gN i) (hs i) (cP i) (cN i))
  | 0, _, _, _, _, _, b, hb, _, pos, k => by
    rw [List.length_eq_zero_iff.1 hb]
    simp [finishBound]
  | n + 1, gP, gN, hs, cP, cN, b, hb, hd, pos, k => by
    obtain ⟨I, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one hb
    have ih := finishBound_packWide (gP := fun i => gP i.succ) (gN := fun i => gN i.succ)
      (hs := fun i => hs i.succ) (cP := fun i => cP i.succ) (cN := fun i => cN i.succ) rest
      (by simpa using hb) (fun i => hd i.succ)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hd 0
    simp only [finishBound, natForce_eq] at ih ⊢
    simp only [lastDigit_packWide h1, lastDigit_packWide h2, lastDigit_packWide h3,
      lastDigit_packWide h4, lastDigit_packWide h5, dropDigit_packWide h1, dropDigit_packWide h2,
      dropDigit_packWide h3, dropDigit_packWide h4, dropDigit_packWide h5]
    rw [ih]
    simp only [Fin.sum_univ_succ, GridBox.mid, GridBox.half, GridBox.lo, GridBox.hi, Fin.val_zero,
      Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, cornerBound, Nat.add_eq, Nat.mul_eq,
      Nat.sub_eq, natDiv_eq, add_assoc]

/-- A quadratic function about a centre. -/
theorem quad_expand (Q : Fin n → Fin n → ℝ) (L c d : Fin n → ℝ) :
    ∑ i, ∑ j, Q i j * ((c i + d i) * (c j + d j)) + ∑ i, L i * (c i + d i) =
      ∑ i, ∑ j, Q i j * (c i * c j) + ∑ i, L i * c i +
        ∑ i, d i * (∑ j, (Q i j + Q j i) * c j + L i) + ∑ i, ∑ j, Q i j * (d i * d j) := by
  have e : ∑ i, ∑ j, Q i j * (c i * d j) = ∑ i, ∑ j, d i * (Q j i * c j) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e' : ∑ i, ∑ j, Q i j * (d i * c j) = ∑ i, ∑ j, d i * (Q i j * c j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [add_mul, mul_add, sum_add_distrib, mul_sum, e, e']
  simp only [mul_comm (L _)]
  ring

/-- The displacement from the centre of the box. -/
noncomputable def boxShift (b : GridBox) (x : Fin n → ℝ) (i : Fin n) : ℝ := x i * 256 - b.mid i

variable {D : DilogData n} {P : PlaneData n} {R b : GridBox} {x x₀ v : Fin n → ℝ} {level : ℕ}

theorem abs_boxShift_le (hb : b.Mem x) (i : Fin n) : |boxShift b x i| ≤ b.half i := by
  obtain ⟨h₁, h₂⟩ := hb i
  have hle : b.lo i ≤ b.hi i := Nat.cast_le.1 (h₁.trans h₂)
  have e1 : b.mid i ≤ b.hi i := by simp only [GridBox.mid]; omega
  have e2 : b.mid i ≤ b.half i + b.lo i := by simp only [GridBox.half, GridBox.mid]; omega
  have e2' : (b.mid i : ℝ) ≤ b.half i + b.lo i := by exact_mod_cast e2
  have e3 : (b.half i : ℝ) = b.hi i - b.mid i := by rw [GridBox.half, Nat.cast_sub e1]
  simp only [GridBox.lo, GridBox.hi] at e2' e3 h₁ h₂
  rw [abs_le, boxShift]
  constructor <;> linarith

theorem boxShift_mem (hb : b.Mem x) (i : Fin n) :
    -((b.mid i - b.lo i : ℕ) : ℝ) ≤ boxShift b x i ∧ boxShift b x i ≤ b.half i := by
  obtain ⟨h₁, h₂⟩ := hb i
  have hle : b.lo i ≤ b.hi i := Nat.cast_le.1 (h₁.trans h₂)
  have e1 : b.lo i ≤ b.mid i := by simp only [GridBox.mid]; omega
  refine ⟨?_, (abs_le.1 (abs_boxShift_le hb i)).2⟩
  rw [Nat.cast_sub e1, boxShift]
  simp only [GridBox.lo] at h₁ ⊢
  linarith

/-- A linear form in the displacement is below the corner bound. -/
theorem mul_boxShift_le (hb : b.Mem x) (i : Fin n) {a ε : ℝ} {P N gP gN hs cP cN : ℕ}
    (hP : (P : ℝ) = cP + 823549 * gP) (hN : (N : ℝ) = cN + 823549 * gN)
    (ha : a = (P : ℝ) - N + ε) (hε : |ε| ≤ (gP : ℝ) + gN + 823550 * hs) :
    a * boxShift b x i ≤ cornerBound (b.mid i - b.lo i) (b.half i) gP gN hs cP cN := by
  obtain ⟨hlo, hhi⟩ := boxShift_mem hb i
  have hP' : P = cP + 823549 * gP := by exact_mod_cast hP
  have hN' : N = cN + 823549 * gN := by exact_mod_cast hN
  have h₁ : ε * boxShift b x i ≤ (b.half i : ℝ) * ((gP : ℝ) + gN + 823550 * hs) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul (abs_boxShift_le hb i) hε (abs_nonneg _) (Nat.cast_nonneg _)
  have h₂ : ((P : ℝ) - N) * boxShift b x i ≤
      ((b.mid i - b.lo i : ℕ) : ℝ) * (N - P : ℕ) + (b.half i : ℝ) * (P - N : ℕ) := by
    rcases le_total N P with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, zero_add, Nat.cast_sub h, mul_comm]
      exact mul_le_mul_of_nonneg_right hhi (sub_nonneg.2 (Nat.cast_le.2 h))
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, add_zero, Nat.cast_sub h]
      nlinarith [mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 ((Nat.cast_le (α := ℝ)).2 h))]
  rw [ha, add_mul, cornerBound, ← hP', ← hN']
  push_cast
  linarith

theorem fits_plane (h : fits D P = true) (l : Fin n) :
    (D.slopeRow l).natAbs ≤ 2 ^ 12 ∧ (P.offset l).1.natAbs ≤ 2 ^ 32 ∧
      (P.offset l).2.natAbs ≤ 2 ^ 32 ∧
      ∀ k, (P.slant l k).natAbs ≤ 2 ^ 14 ∧ (D.slopeMatrix l k).natAbs ≤ 2 ^ 12 := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h.2 l (List.mem_finRange l)
  exact ⟨h₁, h₂, h₃, fun k => h₄ k (List.mem_finRange k)⟩

theorem natAbs_sum_le_eight_mul (hn : n ≤ 8) {f : Fin n → ℤ} {B : ℕ} (h : ∀ i, (f i).natAbs ≤ B) :
    (∑ i, f i).natAbs ≤ 8 * B :=
  (Int.natAbs_sum_le _ _).trans ((sum_le_sum fun i _ => h i).trans
    (by simpa using Nat.mul_le_mul_right B hn))

theorem natAbs_dirSlope_le (h : fits D P = true) (j : Fin D.numTerms) (k : Fin n) :
    (P.dirSlope (D.term j).coeff k).natAbs ≤ 2 ^ 20 :=
  (natAbs_sum_le_eight_mul (B := 8 * 2 ^ 14) (fits_dim h).1 fun l => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ((fits_term h j).2 l) ((fits_plane h l).2.2.2 k).1).trans (by norm_num)

theorem natAbs_phaseQuad_le (h : fits D P = true) (i k : Fin n) :
    (phaseQuad D P i k).natAbs ≤ 2 ^ 29 :=
  (natAbs_sum_le_eight_mul (B := 2 ^ 12 * 2 ^ 14) (fits_dim h).1 fun l => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ((fits_plane h i).2.2.2 l).2 ((fits_plane h l).2.2.2 k).1).trans
    (by norm_num)

theorem natAbs_phaseLin_le (h : fits D P = true) (i : Fin n) :
    (phaseLin D P i).natAbs ≤ 2 ^ 48 :=
  (natAbs_sum_le_eight_mul (B := 128 * 2 ^ 12 * 2 ^ 14 + 2 ^ 12 * 2 ^ 32) (fits_dim h).1 fun l => by
    refine (Int.natAbs_add_le _ _).trans (add_le_add ?_ ?_) <;> simp only [Int.natAbs_mul]
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left 128 (fits_plane h l).1)
        ((fits_plane h l).2.2.2 i).1
    · exact Nat.mul_le_mul ((fits_plane h i).2.2.2 l).2 (fits_plane h l).2.1).trans (by norm_num)

theorem natAbs_offsetForm_le (h : fits D P = true) (j : Fin D.numTerms) :
    (lowerForm (D.term j).coeff P.offsetBox).natAbs ≤ 2 ^ 38 ∧
      (upperForm (D.term j).coeff P.offsetBox).natAbs ≤ 2 ^ 38 := by
  have hr : ∀ l : Fin n, P.offsetBox.range l = P.offset l := fun l => by
    simp [PlaneData.offsetBox, IntBox.range, List.getD_eq_getElem?_getD, l.isLt]
  constructor <;>
    (first | rw [lowerForm] | rw [upperForm]) <;>
    rw [sparseSum_eq fun i hi => by simp [hi]] <;>
    refine (natAbs_sum_le_eight_mul (B := 8 * 2 ^ 32) (fits_dim h).1 fun l => ?_).trans
      (by norm_num) <;>
    rw [hr] <;> split_ifs <;> rw [Int.natAbs_mul] <;>
    first
    | exact Nat.mul_le_mul ((fits_term h j).2 l) (fits_plane h l).2.1
    | exact Nat.mul_le_mul ((fits_term h j).2 l) (fits_plane h l).2.2.1

theorem sum_mul_le_eight_mul (hn : n ≤ 8) {w f : Fin n → ℕ} {B : ℕ} (hw : ∀ i, w i ≤ 256)
    (hf : ∀ i, f i ≤ B) : ∑ i, w i * f i ≤ 8 * (256 * B) :=
  (sum_le_sum fun i _ => Nat.mul_le_mul (hw i) (hf i)).trans
    (by simpa using Nat.mul_le_mul_right (256 * B) hn)

/-- On a box with a point, all grid steps of the evaluation are at most `256`. -/
theorem box_sides_le (hn : b.length = n) (hw : ∀ I ∈ b, I.2 ≤ 256) (hb : b.Mem x) (i : ℕ) :
    b.lo i ≤ 256 ∧ b.hi i ≤ 256 ∧ b.mid i ≤ 256 ∧ b.half i ≤ 256 := by
  have hhi := GridBox.hi_le hw i
  have hlo : b.lo i ≤ b.hi i := by
    rcases lt_or_ge i n with hi | hi
    · exact Nat.cast_le.1 ((hb ⟨i, hi⟩).1.trans (hb ⟨i, hi⟩).2)
    · simp [GridBox.lo, List.getElem?_eq_none (hn.trans_le hi)]
  simp only [GridBox.half, GridBox.mid]
  omega

theorem coord_mem (hw : ∀ I ∈ b, I.2 ≤ 256) (hb : b.Mem x) (i : Fin n) :
    0 ≤ x i * 256 ∧ x i * 256 ≤ 256 :=
  ⟨(Nat.cast_nonneg _).trans (hb i).1,
    (hb i).2.trans (Nat.cast_le_ofNat.2 (GridBox.hi_le hw i))⟩

/-- The phase on the plane, in grid units. -/
theorem slope_height_le (hfit : fits D P = true) (hP : P.Fits x₀ v)
    (hx : ∀ i, 0 ≤ x i * 256 ∧ x i * 256 ≤ 256) :
    D.slope x (P.height x₀ v x) * 2 ^ 46 ≤
      π * 2 ^ 18 * (∑ i, ∑ k, (phaseQuad D P i k : ℝ) * (x i * 256 * (x k * 256)) +
        ∑ i, (phaseLin D P i : ℝ) * (x i * 256) + (phaseConst D P : ℝ)) +
      (compile D P R).offsetError := by
  set o : Fin n → ℝ := fun l => P.height x₀ v x l * 2 ^ 20 - ∑ k, (P.slant l k : ℝ) * (x k * 256) -
    (P.offset l).1 with ho
  set G : Fin n → ℝ := fun l => ∑ i, (D.slopeMatrix i l : ℝ) * (x i * 256) + 128 * D.slopeRow l
  have e : D.slope x (P.height x₀ v x) * 2 ^ 46 = π * 2 ^ 18 *
      (∑ i, ∑ k, (phaseQuad D P i k : ℝ) * (x i * 256 * (x k * 256)) +
        ∑ i, (phaseLin D P i : ℝ) * (x i * 256) + (phaseConst D P : ℝ) + ∑ l, o l * G l) := by
    have hy : ∀ l, P.height x₀ v x l * 2 ^ 20 =
        ∑ k, (P.slant l k : ℝ) * (x k * 256) + ((P.offset l).1 + o l) := fun l => by
      simp only [ho]; ring
    have e0 : D.slope x (P.height x₀ v x) * 2 ^ 46 =
        π * 2 ^ 18 * ∑ l, P.height x₀ v x l * 2 ^ 20 * G l := by
      rw [D.slope_eq (fits_dim hfit).2.2]
      simp only [G, mul_add, add_mul, mul_sum, sum_mul, sum_div, sum_add_distrib]
      rw [sum_comm]
      congr 1
      · exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
      · exact sum_congr rfl fun l _ => by ring
    rw [e0]
    congr 1
    simp only [hy, G, phaseQuad, phaseLin, phaseConst, Int.cast_sum, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, add_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
    have q1 : ∀ f : Fin n → Fin n → Fin n → ℝ,
        ∑ l, ∑ i, ∑ k, f l i k = ∑ i, ∑ k, ∑ l, f l i k := fun f => by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    rw [q1, sum_comm (f := fun l k => (P.slant l k : ℝ) * (x k * 256) * (128 * D.slopeRow l)),
      sum_comm (f := fun l i => ((P.offset l).1 : ℝ) * ((D.slopeMatrix i l : ℝ) * (x i * 256)))]
    simp only [mul_comm, mul_assoc, mul_left_comm]
    ring
  rw [e, mul_add]
  refine add_le_add le_rfl ?_
  have hK : π * 2 ^ 18 ≤ 823550 := by
    have := Real.pi_lt_d20
    linarith
  have herr : (∑ l, o l * G l) ≤
      ((∑ l, phaseFactorMax D l * ((P.offset l).2 - (P.offset l).1).toNat : ℕ) : ℝ) := by
    push_cast
    refine sum_le_sum fun l _ => ?_
    obtain ⟨h₁, h₂⟩ := PlaneData.height_mem hP x l
    have ho₀ : 0 ≤ o l := by simp only [ho]; linarith
    have ho₁ : o l ≤ (((P.offset l).2 - (P.offset l).1).toNat : ℝ) := by
      refine le_trans ?_ (Int.cast_le.2 (Int.self_le_toNat _))
      simp only [ho]; push_cast; linarith
    have hG : G l ≤ phaseFactorMax D l := by
      simp only [G, phaseFactorMax, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
        Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_ofNat, mul_sum]
      rw [add_comm]
      refine add_le_add (le_abs_self _) (sum_le_sum fun i _ => ?_)
      calc (D.slopeMatrix i l : ℝ) * (x i * 256) ≤ |(D.slopeMatrix i l : ℝ)| * (x i * 256) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hx i).1
        _ ≤ |(D.slopeMatrix i l : ℝ)| * 256 :=
            mul_le_mul_of_nonneg_left (hx i).2 (abs_nonneg _)
        _ = _ := mul_comm _ _
    exact (mul_le_mul_of_nonneg_left hG ho₀).trans
      (by rw [mul_comm (phaseFactorMax D l : ℝ)]; gcongr)
  simp only [compile, Nat.cast_mul, Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left herr (by positivity)).trans
    (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))

/-- The test of the phase closes the bound. -/
theorem phase_le (hfit : fits D P = true) (hP : P.Fits x₀ v) (hb : b.Mem x) (hn : b.length = n)
    (hw : ∀ I ∈ b, I.2 ≤ 256) {tP tN : ℕ} {cP cN : Fin n → ℕ}
    (hd : ∀ i, cP i < 2 ^ 96 ∧ cN i < 2 ^ 96)
    (h : scanPhase (compile D P R).columns b
      (closePhase (compile D P R) b level tP tN (packWide cP) (packWide cN)) 0 0 0 = true) :
    totalAt (boxShift b x) tP tN cP cN + D.slope x (P.height x₀ v x) * 2 ^ 46 ≤ level := by
  have hside := box_sides_le hn hw hb
  have hx := coord_mem hw hb
  have hn8 := (fits_dim hfit).1
  set gP : Fin n → ℕ := fun i => (∑ k : Fin n,
    b.mid k * (phaseQuad D P i k + phaseQuad D P k i).toNat) + (phaseLin D P i).toNat
  set gN : Fin n → ℕ := fun i => (∑ k : Fin n,
    b.mid k * (-(phaseQuad D P i k + phaseQuad D P k i)).toNat) + (-phaseLin D P i).toNat
  set hs : Fin n → ℕ := fun i => ∑ k : Fin n, b.half k * (phaseQuad D P i k).natAbs
  set sP : Fin n → ℕ := fun i => gP i + (phaseLin D P i).toNat
  set sN : Fin n → ℕ := fun i => gN i + (-phaseLin D P i).toNat
  have hbound : ∀ i, gP i ≤ 2 ^ 49 ∧ gN i ≤ 2 ^ 49 ∧ hs i ≤ 2 ^ 40 ∧
      sP i ≤ 2 ^ 50 ∧ sN i ≤ 2 ^ 50 := fun i => by
    have hl := natAbs_phaseLin_le hfit i
    have hq : ∀ k, (phaseQuad D P i k + phaseQuad D P k i).natAbs ≤ 2 ^ 30 := fun k =>
      (Int.natAbs_add_le _ _).trans
        (add_le_add (natAbs_phaseQuad_le hfit i k) (natAbs_phaseQuad_le hfit k i) |>.trans
          (by norm_num))
    have := sum_mul_le_eight_mul hn8 (fun k => (hside k).2.2.1) (B := 2 ^ 30)
      (f := fun k => (phaseQuad D P i k + phaseQuad D P k i).toNat) (fun k => by
        have := hq k; omega)
    have := sum_mul_le_eight_mul hn8 (fun k => (hside k).2.2.1) (B := 2 ^ 30)
      (f := fun k => (-(phaseQuad D P i k + phaseQuad D P k i)).toNat) (fun k => by
        have := hq k; omega)
    have := sum_mul_le_eight_mul hn8 (fun k => (hside k).2.2.2) (B := 2 ^ 29)
      (f := fun k => (phaseQuad D P i k).natAbs) (natAbs_phaseQuad_le hfit i)
    simp only [sP, sN, gP, gN, hs] at *
    omega
  have e1 : (compile D P R).linPos = packWide fun i => (phaseLin D P i).toNat := rfl
  have e2 : (compile D P R).linNeg = packWide fun i => (-phaseLin D P i).toNat := rfl
  rw [show (compile D P R).columns = List.ofFn _ from rfl,
    scanPhase_ofFn _ b hn, zero_add, zero_add, zero_add] at h
  simp only [sum_mul_packWide] at h
  simp only [closePhase, natForce_eq, Nat.add_eq, Nat.mul_eq, e1, e2, ← packWide_add] at h
  rw [centrePhase_packWide b hn fun i => ⟨(hbound i).2.2.2.1.trans_lt (by norm_num),
    (hbound i).2.2.2.2.trans_lt (by norm_num)⟩] at h
  rw [finishBound_packWide b hn fun i => ⟨(hbound i).1.trans_lt (by norm_num),
    (hbound i).2.1.trans_lt (by norm_num), (hbound i).2.2.1.trans_lt (by norm_num), hd i⟩] at h
  set SP := (compile D P R).constPos + ∑ i : Fin n, b.mid i * sP i
  set SN := (compile D P R).constNeg + ∑ i : Fin n, b.mid i * sN i
  have hlt : tP + 411774 * SP + (SP + SN + (compile D P R).offsetError) +
      ∑ i : Fin n, cornerBound (b.mid i - b.lo i) (b.half i) (gP i) (gN i) (hs i) (cP i) (cN i) <
      tN + 411774 * SN + level := Nat.le_of_ble_eq_true h
  have hlt' := (Nat.cast_lt (α := ℝ)).2 hlt
  push_cast at hlt'
  set Φ : ℝ := ∑ i, ∑ k, (phaseQuad D P i k : ℝ) * ((b.mid i : ℝ) * b.mid k) +
    ∑ i, (phaseLin D P i : ℝ) * b.mid i + phaseConst D P
  have hg : ∀ i, (gP i : ℝ) - gN i =
      ∑ k, ((phaseQuad D P i k : ℝ) + phaseQuad D P k i) * b.mid k + phaseLin D P i := fun i => by
    simp only [gP, gN, ← Int.cast_add, cast_toNat_sub (phaseLin D P i),
      cast_toNat_sub (phaseQuad D P i _ + _), sub_mul, sum_sub_distrib, Nat.cast_add, Nat.cast_sum,
      Nat.cast_mul, mul_comm (b.mid _ : ℝ)]
    ring
  have hS : (SP : ℝ) - SN = 2 * Φ := by
    have hc : ((compile D P R).constPos : ℝ) - (compile D P R).constNeg = 2 * phaseConst D P := by
      simpa [compile] using (cast_toNat_sub (2 * phaseConst D P)).symm
    have hsum : ∑ i : Fin n, (b.mid i : ℝ) * sP i - ∑ i : Fin n, (b.mid i : ℝ) * sN i =
        ∑ i : Fin n, (b.mid i : ℝ) * ((gP i : ℝ) - gN i + phaseLin D P i) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [sP, sN, cast_toNat_sub (phaseLin D P i), Nat.cast_add]
      ring
    have hex : ∑ i : Fin n, (b.mid i : ℝ) * ((gP i : ℝ) - gN i + phaseLin D P i) =
        2 * (∑ i, ∑ k, (phaseQuad D P i k : ℝ) * ((b.mid i : ℝ) * b.mid k) +
          ∑ i, (phaseLin D P i : ℝ) * b.mid i) := by
      simp only [hg, mul_add, add_mul, mul_sum, sum_add_distrib]
      rw [sum_comm (f := fun i k : Fin n => (b.mid i : ℝ) * ((phaseQuad D P k i : ℝ) * b.mid k))]
      simp only [two_mul, sum_add_distrib, mul_comm, mul_left_comm]
      ring_nf
    simp only [SP, SN, Φ, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    linarith
  have hK₁ : (823549 : ℝ) ≤ π * 2 ^ 18 := by
    have := Real.pi_gt_d20
    linarith
  have hK₂ : π * 2 ^ 18 ≤ (823550 : ℝ) := by
    have := Real.pi_lt_d20
    linarith
  set K : ℝ := π * 2 ^ 18 with hKdef
  have hcentre : K * Φ ≤ 411774 * (SP : ℝ) - 411774 * SN + (SP + SN) := by
    have h₁ : (SP : ℝ) * (K / 2 - 411774) ≤ SP * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h₂ : 0 ≤ (SN : ℝ) * (K / 2 - 411774) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have h₃ : (0 : ℝ) ≤ SN := Nat.cast_nonneg _
    have h₄ : K * Φ = (SP : ℝ) * (K / 2) - SN * (K / 2) := by
      rw [← sub_mul, hS]; ring
    linarith
  have hcorner : ∀ i, ((cP i : ℝ) - cN i + K * ((gP i : ℝ) - gN i)) * boxShift b x i +
      K * ∑ k, (phaseQuad D P i k : ℝ) * (boxShift b x i * boxShift b x k) ≤
      (cornerBound (b.mid i - b.lo i) (b.half i) (gP i) (gN i) (hs i) (cP i) (cN i) : ℕ) :=
      fun i => by
    have h₂ : |∑ k, (phaseQuad D P i k : ℝ) * boxShift b x k| ≤ hs i := by
      simp only [hs, Nat.cast_sum, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_boxShift_le hb k) (abs_nonneg _)
    rw [show K * ∑ k, (phaseQuad D P i k : ℝ) * (boxShift b x i * boxShift b x k) =
        K * (∑ k, (phaseQuad D P i k : ℝ) * boxShift b x k) * boxShift b x i by
      simp only [mul_sum, sum_mul]; exact sum_congr rfl fun k _ => by ring, ← add_mul]
    refine mul_boxShift_le hb i (P := cP i + 823549 * gP i) (N := cN i + 823549 * gN i)
      (ε := (K - 823549) * ((gP i : ℝ) - gN i) +
        K * ∑ k, (phaseQuad D P i k : ℝ) * boxShift b x k)
      (by push_cast; rfl) (by push_cast; rfl) (by push_cast; ring) ?_
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩ :
        |K - 823549| ≤ 1) (abs_nonneg _)).trans ?_
      rw [one_mul]
      exact (abs_sub _ _).trans (by rw [Nat.abs_cast, Nat.abs_cast])
    · rw [abs_mul, abs_of_pos (show 0 < K by linarith)]
      exact mul_le_mul hK₂ h₂ (abs_nonneg _) (by norm_num)
  have hcorner' := sum_le_sum fun i (_ : i ∈ univ) => hcorner i
  have hslope := slope_height_le (R := R) hfit hP hx
  have hquad := quad_expand (fun i k => (phaseQuad D P i k : ℝ))
    (fun i => (phaseLin D P i : ℝ)) (fun i => (b.mid i : ℝ)) (boxShift b x)
  have hX : ∀ i : Fin n, (b.mid i : ℝ) + boxShift b x i = x i * 256 := fun i => by
    simp [boxShift]
  simp only [hX, ← hg] at hquad
  have hsplit : ∑ i, (((cP i : ℝ) - cN i + K * ((gP i : ℝ) - gN i)) * boxShift b x i +
      K * ∑ k, (phaseQuad D P i k : ℝ) * (boxShift b x i * boxShift b x k)) =
      ∑ i, ((cP i : ℝ) - cN i) * boxShift b x i + K * (∑ i, boxShift b x i * ((gP i : ℝ) - gN i) +
        ∑ i, ∑ k, (phaseQuad D P i k : ℝ) * (boxShift b x i * boxShift b x k)) := by
    simp only [mul_add, add_mul, mul_sum, sum_add_distrib]
    rw [add_assoc]
    exact congrArg _ (congrArg (· + _) (sum_congr rfl fun i _ => by ring))
  have hphase : ∑ i, ∑ k, (phaseQuad D P i k : ℝ) * (x i * 256 * (x k * 256)) +
      ∑ i, (phaseLin D P i : ℝ) * (x i * 256) + (phaseConst D P : ℝ) = Φ +
      (∑ i, boxShift b x i * ((gP i : ℝ) - gN i) +
        ∑ i, ∑ k, (phaseQuad D P i k : ℝ) * (boxShift b x i * boxShift b x k)) := by
    simp only [Φ]; linarith
  rw [hphase, mul_add] at hslope
  rw [hsplit] at hcorner'
  simp only [totalAt]
  linarith

end PlaneProgram

end VolumeConjecture.ModularityAux
