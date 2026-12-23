import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Majorant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Segment

/-!
# Integer bounds of the real data of a q-Pochhammer sum on boxes

On a box of grid steps, with directions in integer boxes, affine functions bound the real value
and the slope, step bounds the curvature form on imaginary segments, and weights the form below.
Grid positions are in units of `1/256`, directions of `2⁻²⁰`, values of `2⁻³⁰`.

## Main definitions

* `DilogData.realBound`, `DilogData.endBound`, `DilogData.startBound`: the bounds.
* `DilogData.formTest`: the test of positivity of the form.

## Main results

* `DilogData.realValue_le_realBound`, `DilogData.exists_segment_le`, `DilogData.le_potential`,
  `DilogData.le_form`.
-/

open Finset
open scoped Real
open Canon.FiveTwo (curvature)

namespace VolumeConjecture.Expansion

open GridTable

/-- Continues with the value of `a`, computed first. -/
def forceInt {α : Type*} : ℤ → (ℤ → α) → α
  | .ofNat k, f => forceNat k fun k => f (.ofNat k)
  | .negSucc k, f => forceNat k fun k => f (.negSucc k)

theorem forceInt_eq {α : Type*} (a : ℤ) (f : ℤ → α) : forceInt a f = f a := by
  rcases a with (- | k) | (- | k) <;> rfl

/-- A box: per coordinate the lower and upper end. -/
abbrev IntBox := List (ℤ × ℤ)

/-- The range of the coordinate `i`. -/
def IntBox.range (b : IntBox) (i : ℕ) : ℤ × ℤ := b.getD i (0, 0)

/-- A point lies in the box, coordinates measured in units of `1 / S`. -/
def IntBox.Mem {n : ℕ} (b : IntBox) (S : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ((b.range i).1 : ℝ) ≤ x i * S ∧ x i * S ≤ ((b.range i).2 : ℝ)

/-- The sum of the terms whose coefficient is not zero, computed by recursion, so that the kernel
skips the others. -/
def sparseSum {n : ℕ} (c f : Fin n → ℤ) : ℤ :=
  (List.finRange n).foldr (fun i s => if c i = 0 then s else f i + s) 0

theorem sparseSum_eq {n : ℕ} {c f : Fin n → ℤ} (h : ∀ i, c i = 0 → f i = 0) :
    sparseSum c f = ∑ i, f i := by
  have e : (fun (i : Fin n) (s : ℤ) => if c i = 0 then s else f i + s) = fun i s => f i + s := by
    funext i s
    split_ifs with hi <;> simp [h i, hi]
  rw [sparseSum, e, Fin.sum_univ_def, List.sum_eq_foldr, List.foldr_map]

/-- An upper bound of a linear form on a box. -/
def upperForm {n : ℕ} (c : Fin n → ℤ) (b : IntBox) : ℤ :=
  sparseSum c fun i => if 0 < c i then c i * (b.range i).2 else c i * (b.range i).1

/-- A lower bound of a linear form on a box. -/
def lowerForm {n : ℕ} (c : Fin n → ℤ) (b : IntBox) : ℤ :=
  sparseSum c fun i => if 0 < c i then c i * (b.range i).1 else c i * (b.range i).2

theorem linearForm_mem {n : ℕ} {c : Fin n → ℤ} {b : IntBox} {S : ℝ} {x : Fin n → ℝ}
    (h : b.Mem S x) :
    (lowerForm c b : ℝ) ≤ ∑ i, (c i : ℝ) * (x i * S) ∧
      ∑ i, (c i : ℝ) * (x i * S) ≤ upperForm c b := by
  rw [upperForm, lowerForm, sparseSum_eq (fun i hi => by simp [hi]),
    sparseSum_eq (fun i hi => by simp [hi]), Int.cast_sum, Int.cast_sum]
  constructor <;> refine sum_le_sum fun i _ => ?_ <;> obtain ⟨h1, h2⟩ := h i <;>
    split_ifs with hc <;> push_cast
  · exact mul_le_mul_of_nonneg_left h1 (Int.cast_nonneg hc.le)
  · exact mul_le_mul_of_nonpos_left h2 (Int.cast_nonpos.2 (le_of_not_gt hc))
  · exact mul_le_mul_of_nonneg_left h2 (Int.cast_nonneg hc.le)
  · exact mul_le_mul_of_nonpos_left h1 (Int.cast_nonpos.2 (le_of_not_gt hc))

/-- An upper bound of `π A · 2³⁰ / 2²⁰`, rounded up. -/
def piScale (A : ℤ) : ℤ :=
  -(-(A * if 0 ≤ A then 3373259427 else 3373259426) / 2 ^ 20)

theorem le_piScale (A : ℤ) : π * A / 2 ^ 20 * (unit : ℕ) ≤ piScale A := by
  have hl : (3373259426 : ℝ) ≤ π * 2 ^ 30 := by
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith
  have hu : π * 2 ^ 30 ≤ (3373259427 : ℝ) := by
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith
  set a : ℤ := A * if 0 ≤ A then 3373259427 else 3373259426 with ha
  have hA : π * 2 ^ 30 * A ≤ (a : ℝ) := by
    rw [ha]
    split_ifs with h
    · push_cast; nlinarith [(Int.cast_nonneg h : (0 : ℝ) ≤ A)]
    · have hA' : (A : ℝ) ≤ 0 := Int.cast_nonpos.2 (le_of_not_ge h)
      push_cast; nlinarith
  have hfl : ((-a / 2 ^ 20 : ℤ) : ℝ) * 2 ^ 20 ≤ -(a : ℝ) := by
    have := Int.ediv_mul_le (-a) (show (2 : ℤ) ^ 20 ≠ 0 by norm_num)
    exact_mod_cast this
  rw [piScale, ← ha, Int.cast_neg, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    show ((unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [unit]]
  nlinarith

namespace DilogData

variable {n : ℕ} (D : DilogData n)

/-- The range of `256` times an argument on a box, cut down to `[0, 256]`. -/
def argRange (j : Fin D.numTerms) (b : IntBox) : ℕ × ℕ :=
  ((256 * (D.term j).atN + lowerForm (D.term j).coeff b).toNat,
    (min 256 (256 * (D.term j).atN + upperForm (D.term j).coeff b)).toNat)

/-- Some argument leaves `[0, 1]` all over the box. -/
def infeasible (b : IntBox) : Bool :=
  (List.finRange D.numTerms).any fun j =>
    decide (256 * (D.term j).atN + upperForm (D.term j).coeff b < 0) ||
      decide (256 < 256 * (D.term j).atN + lowerForm (D.term j).coeff b)

theorem sum_coeff_mul (j : Fin D.numTerms) (x : Fin n → ℝ) (S : ℝ) :
    ∑ i, ((D.term j).coeff i : ℝ) * (x i * S) = ((D.term j).realArg x - (D.term j).atN) * S := by
  simp only [DilogTerm.realArg, add_sub_cancel_right, sum_mul, mul_assoc]

theorem infeasible_spec {b : IntBox} (h : D.infeasible b = true) {x : Fin n → ℝ}
    (hx : b.Mem 256 x) : ∃ j, (D.term j).realArg x ∉ Set.Icc (0 : ℝ) 1 := by
  simp only [infeasible, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, -, h⟩ := h
  refine ⟨j, fun hj => ?_⟩
  obtain ⟨h1, h2⟩ := linearForm_mem (c := (D.term j).coeff) hx
  rw [D.sum_coeff_mul] at h1 h2
  rcases h with h | h <;> have h' := (Int.cast_lt (R := ℝ)).2 h <;> push_cast at h' <;>
    nlinarith [hj.1, hj.2]

theorem argRange_mem {b : IntBox} {x : Fin n → ℝ} (hx : b.Mem 256 x) (j : Fin D.numTerms)
    (hj : (D.term j).realArg x ∈ Set.Icc (0 : ℝ) 1) :
    ((D.argRange j b).1 : ℝ) ≤ (D.term j).realArg x * 256 ∧
      (D.term j).realArg x * 256 ≤ (D.argRange j b).2 ∧ (D.argRange j b).2 ≤ 256 := by
  obtain ⟨h1, h2⟩ := linearForm_mem (c := (D.term j).coeff) hx
  rw [D.sum_coeff_mul] at h1 h2
  set l := 256 * (D.term j).atN + lowerForm (D.term j).coeff b with hl
  set u := 256 * (D.term j).atN + upperForm (D.term j).coeff b with hu
  have hl' : (l : ℝ) ≤ (D.term j).realArg x * 256 := by rw [hl]; push_cast; linarith
  have hu' : (D.term j).realArg x * 256 ≤ u := by rw [hu]; push_cast; linarith
  refine ⟨?_, ?_, by simp only [argRange, ← hu]; omega⟩
  · simp only [argRange, ← hl]
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_eq_max, Int.cast_max, Int.cast_zero]
    exact max_le hl' (by nlinarith [hj.1])
  · simp only [argRange, ← hu]
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_eq_max, Int.cast_max, Int.cast_zero, Int.cast_min,
      Int.cast_ofNat]
    exact le_max_of_le_left (le_min (by nlinarith [hj.2]) hu')

/-- The affine bound of one term, if found; the ends of the range are computed first. -/
def lineOpt (σ : ℤ) (b : IntBox) (j : Fin D.numTerms) : Option (ℤ × ℤ) :=
  forceNat (D.argRange j b).1 fun p => forceNat (D.argRange j b).2 fun q =>
    lobLine (-σ * (D.term j).sign) p q

/-- The affine bounds of the Lobachevsky functions are found. -/
def linesFound (σ : ℤ) (b : IntBox) : Bool :=
  (List.finRange D.numTerms).all fun j => (D.lineOpt σ b j).isSome

/-- The affine bound of one term. -/
def termLine (σ : ℤ) (b : IntBox) (j : Fin D.numTerms) : ℤ × ℤ :=
  let gm := (D.lineOpt σ b j).getD (0, 0)
  forceInt gm.1 fun g => forceInt gm.2 fun m => (g, m)

/-- The constant and the coefficient in `256 x i` of the bound of the real value. -/
def valueConst (σ : ℤ) (b : IntBox) : ℤ :=
  ∑ j, ((D.termLine σ b j).1 + 256 * (D.termLine σ b j).2 * (D.term j).atN)

/-- The coefficient of the bound of the real value. -/
def valueCoeff (σ : ℤ) (b : IntBox) (i : Fin n) : ℤ :=
  sparseSum (fun j => (D.term j).coeff i) fun j => (D.termLine σ b j).2 * (D.term j).coeff i

theorem realValue_le {σ : ℤ} {b : IntBox} (h : D.linesFound σ b = true) {x : Fin n → ℝ}
    (hx : b.Mem 256 x) (hj : ∀ j, (D.term j).realArg x ∈ Set.Icc (0 : ℝ) 1) :
    σ * D.realValue x * (unit : ℕ) ≤
      D.valueConst σ b + ∑ i, (D.valueCoeff σ b i : ℝ) * (x i * 256) := by
  have hterm : ∀ j, -(σ : ℝ) * (D.term j).sign *
      (Canon.lobachevsky (π * (D.term j).realArg x) / π) * (unit : ℕ) ≤
        (D.termLine σ b j).1 + (D.termLine σ b j).2 * ((D.term j).realArg x * 256) := fun j => by
    have hj' := List.all_eq_true.1 h j (List.mem_finRange j)
    obtain ⟨gm, hgm⟩ := Option.isSome_iff_exists.1 hj'
    obtain ⟨h1, h2, h3⟩ := D.argRange_mem hx j (hj j)
    have hgm' := hgm
    simp only [lineOpt, forceNat_eq] at hgm'
    have := lobLine_spec hgm' h3 h1 h2
    simp only [termLine, forceInt_eq, hgm, Option.getD_some, lobFun] at this ⊢
    rw [show π * ((D.term j).realArg x * 256) / 256 = π * (D.term j).realArg x by ring] at this
    push_cast at this
    exact this
  have hL : σ * D.realValue x * (unit : ℕ) = ∑ j, -(σ : ℝ) * (D.term j).sign *
      (Canon.lobachevsky (π * (D.term j).realArg x) / π) * (unit : ℕ) := by
    simp only [realValue, mul_neg, neg_mul, mul_sum, sum_mul, sum_neg_distrib, mul_assoc]
  rw [hL]
  refine (sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_)
  have hco : ∀ i, D.valueCoeff σ b i = ∑ j, (D.termLine σ b j).2 * (D.term j).coeff i := fun i =>
    sparseSum_eq fun j hj => by rw [hj, mul_zero]
  simp only [valueConst, hco, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← mul_sum, D.sum_coeff_mul]
  ring

/-- The doubled symmetrised quadratic phase and four times the linear one are integers. -/
def phaseIntegral : Bool :=
  (List.finRange n).all fun i =>
    decide ((⌊4 * D.linN i⌋ : ℚ) = 4 * D.linN i) &&
      (List.finRange n).all fun l =>
        decide ((⌊2 * (D.quad i l + D.quad l i)⌋ : ℚ) = 2 * (D.quad i l + D.quad l i))

/-- The matrix of the slope in position and direction, divided by `π`. -/
def slopeMatrix (i l : Fin n) : ℤ :=
  -(∑ j, (D.term j).sign * (D.term j).coeff i * (D.term j).coeff l +
    ⌊2 * (D.quad i l + D.quad l i)⌋)

/-- Twice the constant row of the slope, divided by `π`. -/
def slopeRow (l : Fin n) : ℤ :=
  -(∑ j, (D.term j).sign * (2 * (D.term j).atN - 1) * (D.term j).coeff l + ⌊4 * D.linN l⌋)

theorem slope_eq (h : D.phaseIntegral = true) (x v : Fin n → ℝ) :
    D.slope x v = π * (∑ i, x i * (∑ l, (D.slopeMatrix i l : ℝ) * v l) +
      (∑ l, (D.slopeRow l : ℝ) * v l) / 2) := by
  simp only [phaseIntegral, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hL : ∀ l, ((⌊4 * D.linN l⌋ : ℤ) : ℝ) = 4 * (D.linN l : ℝ) := fun l => by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) (h l (List.mem_finRange l)).1
  have hP : ∀ i l, ((⌊2 * (D.quad i l + D.quad l i)⌋ : ℤ) : ℝ) =
      2 * ((D.quad i l : ℝ) + (D.quad l i : ℝ)) := fun i l => by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ))
      ((h i (List.mem_finRange i)).2 l (List.mem_finRange l))
  have e1 : ∑ i, x i * (∑ l, (D.slopeMatrix i l : ℝ) * v l) =
      -∑ j, ((D.term j).sign : ℝ) * ((D.term j).realArg x - (D.term j).atN) * (D.term j).dir v -
        2 * ∑ i, ∑ l, (D.quad i l : ℝ) * (x i * v l + v i * x l) := by
    have hsym : ∑ i, ∑ l, (D.quad i l : ℝ) * (x i * v l + v i * x l) =
        ∑ i, ∑ l, ((D.quad i l : ℝ) + (D.quad l i : ℝ)) * (x i * v l) := by
      simp only [mul_add, add_mul, sum_add_distrib]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    rw [hsym]
    simp only [slopeMatrix, Int.cast_neg, Int.cast_add, Int.cast_sum, Int.cast_mul, hP]
    simp only [DilogTerm.realArg, DilogTerm.dir, add_sub_cancel_right, neg_mul, add_mul, mul_neg,
      mul_add, sum_neg_distrib, sum_add_distrib, sum_mul, mul_sum]
    rw [neg_add, sub_eq_add_neg]
    congr 1
    · congr 1
      rw [sum_comm]
      simp only [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin D.numTerms)))]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    · refine congrArg Neg.neg (congrArg₂ (· + ·) ?_ ?_) <;>
        exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  have e2 : ∑ l, (D.slopeRow l : ℝ) * v l =
      -∑ j, ((D.term j).sign : ℝ) * (2 * (D.term j).atN - 1) * (D.term j).dir v -
        4 * ∑ l, (D.linN l : ℝ) * v l := by
    simp only [slopeRow, Int.cast_neg, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_sub,
      Int.cast_ofNat, Int.cast_one, hL, DilogTerm.dir, neg_mul, add_mul, sum_neg_distrib,
      sum_add_distrib, sum_mul, mul_sum]
    rw [neg_add, sub_eq_add_neg, sum_comm]
    simp only [mul_assoc]
  rw [e1, e2, slope]
  have key : ∀ (A : Fin D.numTerms → ℝ) (Q L : ℝ),
      -∑ j, ((D.term j).sign : ℝ) * (π * ((D.term j).realArg x - 1 / 2) * A j) -
        2 * π * (Q + L) =
      π * ((-∑ j, ((D.term j).sign : ℝ) * ((D.term j).realArg x - (D.term j).atN) * A j - 2 * Q) +
        (-∑ j, ((D.term j).sign : ℝ) * (2 * (D.term j).atN - 1) * A j - 4 * L) / 2) :=
      fun A Q L => by
    rw [← sum_neg_distrib, ← sum_neg_distrib, ← sum_neg_distrib]
    have : ∀ j, -(((D.term j).sign : ℝ) * (π * ((D.term j).realArg x - 1 / 2) * A j)) =
        π * -(((D.term j).sign : ℝ) * ((D.term j).realArg x - (D.term j).atN) * A j) +
          π / 2 * -(((D.term j).sign : ℝ) * (2 * (D.term j).atN - 1) * A j) := fun j => by ring
    simp only [this, sum_add_distrib, ← mul_sum]
    ring
  exact key _ _ _

/-- The constant of the bound of `256` times value and slope. -/
def affineConst (σ : ℤ) (b v : IntBox) : ℤ :=
  256 * D.valueConst σ b + 128 * piScale (upperForm (fun l => σ * D.slopeRow l) v)

/-- The coefficient of the bound of `256` times value and slope. -/
def affineCoeff (σ : ℤ) (b v : IntBox) (i : Fin n) : ℤ :=
  256 * D.valueCoeff σ b i + piScale (upperForm (fun l => σ * D.slopeMatrix i l) v)

theorem affine_le {σ : ℤ} {b vb : IntBox} (h : D.linesFound σ b = true)
    (hP : D.phaseIntegral = true) {x v : Fin n → ℝ}
    (hx : b.Mem 256 x) (hv : vb.Mem (2 ^ 20) v) (hx0 : ∀ i, 0 ≤ x i)
    (hj : ∀ j, (D.term j).realArg x ∈ Set.Icc (0 : ℝ) 1) :
    σ * (D.realValue x + D.slope x v) * (unit : ℕ) * 256 ≤
      D.affineConst σ b vb + ∑ i, (D.affineCoeff σ b vb i : ℝ) * (x i * 256) := by
  have h1 := mul_le_mul_of_nonneg_right (D.realValue_le h hx hj) (show (0 : ℝ) ≤ 256 by norm_num)
  have hpi : ∀ c : Fin n → ℤ,
      π * (∑ l, (σ : ℝ) * c l * v l) * (unit : ℕ) ≤ piScale (upperForm (fun l => σ * c l) vb) :=
      fun c => by
    refine le_trans ?_ (le_piScale _)
    have := (linearForm_mem (c := fun l => σ * c l) hv).2
    simp only [Int.cast_mul, ← mul_assoc, ← sum_mul] at this
    rw [show π * ((upperForm (fun l => σ * c l) vb : ℤ) : ℝ) / 2 ^ 20 * (unit : ℕ) =
      π * (unit : ℕ) * ((upperForm (fun l => σ * c l) vb : ℤ) / 2 ^ 20) by ring,
      show ∀ s : ℝ, π * s * (unit : ℕ) = π * (unit : ℕ) * s from fun s => by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [le_div_iff₀ (by positivity)]
  have hA := fun i => mul_le_mul_of_nonneg_left (hpi fun l => D.slopeMatrix i l)
    (mul_nonneg (hx0 i) (show (0 : ℝ) ≤ 256 by norm_num))
  have hB := hpi fun l => D.slopeRow l
  have e : (σ : ℝ) * D.slope x v * (unit : ℕ) * 256 =
      ∑ i, x i * 256 * (π * (∑ l, (σ : ℝ) * D.slopeMatrix i l * v l) * (unit : ℕ)) +
        128 * (π * (∑ l, (σ : ℝ) * D.slopeRow l * v l) * (unit : ℕ)) := by
    have eA : ∀ i, ∑ l, (σ : ℝ) * D.slopeMatrix i l * v l =
        σ * ∑ l, (D.slopeMatrix i l : ℝ) * v l := fun i => by simp only [mul_sum, mul_assoc]
    have eB : ∑ l, (σ : ℝ) * D.slopeRow l * v l = σ * ∑ l, (D.slopeRow l : ℝ) * v l := by
      simp only [mul_sum, mul_assoc]
    have eS : ∑ i, x i * 256 * (π * ((σ : ℝ) * ∑ l, (D.slopeMatrix i l : ℝ) * v l) * (unit : ℕ)) =
        256 * π * σ * (unit : ℕ) * ∑ i, x i * ∑ l, (D.slopeMatrix i l : ℝ) * v l := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp only [eA, eB]
    rw [eS, D.slope_eq hP]
    ring
  have h2 : (σ : ℝ) * D.slope x v * (unit : ℕ) * 256 ≤
      ∑ i, x i * 256 * (piScale (upperForm (fun l => σ * D.slopeMatrix i l) vb) : ℤ) +
        128 * (piScale (upperForm (fun l => σ * D.slopeRow l) vb) : ℤ) := by
    rw [e]
    exact add_le_add (sum_le_sum fun i _ => hA i) (mul_le_mul_of_nonneg_left hB (by norm_num))
  simp only [affineConst, affineCoeff]
  push_cast
  simp only [add_mul, sum_add_distrib]
  have e2 : ∑ i, 256 * (D.valueCoeff σ b i : ℝ) * (x i * 256) =
      256 * ∑ i, (D.valueCoeff σ b i : ℝ) * (x i * 256) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, x i * 256 *
        ((piScale (upperForm (fun l => σ * D.slopeMatrix i l) vb) : ℤ) : ℝ) =
      ∑ i, ((piScale (upperForm (fun l => σ * D.slopeMatrix i l) vb) : ℤ) : ℝ) * (x i * 256) :=
    sum_congr rfl fun i _ => mul_comm _ _
  linarith

/-! ### The form on segments -/

/-- The range of the absolute value of a direction. -/
def dirRange (j : Fin D.numTerms) (v : IntBox) : ℕ × ℕ :=
  let l := lowerForm (D.term j).coeff v
  let u := upperForm (D.term j).coeff v
  ((max 0 (max l (-u))).toNat, (max (-l) u).toNat)

theorem dirRange_mem {vb : IntBox} {v : Fin n → ℝ} (hv : vb.Mem (2 ^ 20) v)
    (j : Fin D.numTerms) :
    ((D.dirRange j vb).1 : ℝ) ≤ |(D.term j).dir v| * 2 ^ 20 ∧
      |(D.term j).dir v| * 2 ^ 20 ≤ ((D.dirRange j vb).2 : ℝ) := by
  obtain ⟨h1, h2⟩ := linearForm_mem (c := (D.term j).coeff) hv
  simp only [← mul_assoc, ← sum_mul] at h1 h2
  rw [← DilogTerm.dir] at h1 h2
  rw [show |(D.term j).dir v| * 2 ^ 20 = |(D.term j).dir v * 2 ^ 20| by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20)]]
  set t := (D.term j).dir v * 2 ^ 20
  simp only [dirRange]
  constructor
  · rw [← Int.cast_natCast (R := ℝ), Int.toNat_eq_max]
    push_cast
    refine max_le (max_le (abs_nonneg t) (max_le ?_ ?_)) (abs_nonneg t)
    · exact h1.trans (le_abs_self t)
    · exact (neg_le_neg h2).trans (neg_le_abs t)
  · rw [← Int.cast_natCast (R := ℝ), Int.toNat_eq_max]
    push_cast
    refine le_max_of_le_left (abs_le'.2 ⟨h2.trans (le_max_right _ _), ?_⟩)
    exact (neg_le_neg h1).trans (le_max_left _ _)

/-- The bound of the term `j` of `σ` times the form on the piece `m` of `2 ^ μ`. -/
def formTerm (σ : ℤ) (b v : IntBox) (μ m : ℕ) (j : Fin D.numTerms) : Option ℤ :=
  let w := D.dirRange j v
  if w.2 = 0 then some 0
  else (heightBounds (m * w.1 * 2 ^ (3 - μ)) ((m + 1) * w.2 * 2 ^ (3 - μ))).bind fun e =>
    (forceNat (D.argRange j b).1 fun p => forceNat (D.argRange j b).2 fun q =>
      curvatureBound (-σ * (D.term j).sign) p q e).map fun B =>
      -(-(B * (if 0 ≤ B then (w.2 : ℤ) else w.1) ^ 2) / 2 ^ 40)

/-- The form bounds are found on all pieces. -/
def formFound (σ : ℤ) (b v : IntBox) (μ : ℕ) : Bool :=
  decide (μ ≤ 3) && (List.range (2 ^ μ)).all fun m =>
    (List.finRange D.numTerms).all fun j => (D.formTerm σ b v μ m j).isSome

/-- The bound of `σ` times the form on the piece `m`. -/
def formBound (σ : ℤ) (b v : IntBox) (μ m : ℕ) : ℤ :=
  ∑ j, (D.formTerm σ b v μ m j).getD 0

theorem mul_form_le {σ : ℤ} {b vb : IntBox} {μ m : ℕ} (h : D.formFound σ b vb μ = true)
    (hm : m < 2 ^ μ) {x v : Fin n → ℝ} (hx : b.Mem 256 x) (hv : vb.Mem (2 ^ 20) v)
    (hj : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Set.Icc ((m : ℝ) / (2 ^ μ : ℕ)) (((m : ℝ) + 1) / (2 ^ μ : ℕ))) :
    σ * D.form x (s • v) v * (unit : ℕ) ≤ D.formBound σ b vb μ m := by
  simp only [formFound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hμ, h⟩ := h
  have hterm : ∀ j, -(σ : ℝ) * (D.term j).sign *
      curvature ((D.term j).realArg x) ((D.term j).dir (s • v)) * (D.term j).dir v ^ 2 *
        (unit : ℕ) ≤ ((D.formTerm σ b vb μ m j).getD 0 : ℤ) := fun j => by
    obtain ⟨d1, d2⟩ := D.dirRange_mem hv j
    obtain ⟨B', hB'⟩ := Option.isSome_iff_exists.1 (h m (List.mem_range.2 hm) j
      (List.mem_finRange j))
    rw [hB', Option.getD_some]
    simp only [formTerm, forceNat_eq] at hB'
    set w := D.dirRange j vb
    set d := (D.term j).dir v with hd
    split_ifs at hB' with hw
    · obtain rfl := Option.some_inj.1 hB'
      have : |d| = 0 := le_antisymm (by
        rw [hw, Nat.cast_zero] at d2
        nlinarith) (abs_nonneg d)
      rw [abs_eq_zero] at this
      simp [this]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hB'
    obtain ⟨e, he, B, hB, rfl⟩ := hB'
    have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
    have hpow : (2 : ℝ) ^ (3 - μ) * (2 ^ μ : ℕ) = 8 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hμ]
      norm_num
    have hM : (0 : ℝ) < (2 ^ μ : ℕ) := Nat.cast_pos.2 (by positivity)
    have hH : ((heightUnit : ℕ) : ℝ) = 2 ^ 20 * 8 := by norm_num [heightUnit]
    obtain ⟨hE, he0⟩ := heightBounds_mem he (y := (D.term j).dir (s • v))
      (by
        rw [DilogTerm.dir_smul, abs_mul, abs_of_nonneg hs0, hH]
        push_cast
        have h1 : (m : ℝ) ≤ s * (2 ^ μ : ℕ) := (div_le_iff₀ hM).1 hs.1
        calc (m : ℝ) * w.1 * 2 ^ (3 - μ) ≤ s * (2 ^ μ : ℕ) * (|d| * 2 ^ 20) * 2 ^ (3 - μ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 d1 (Nat.cast_nonneg _) (by positivity))
                (by positivity)
          _ = s * |d| * (2 ^ 20 * 8) := by rw [← hpow]; ring)
      (by
        rw [DilogTerm.dir_smul, abs_mul, abs_of_nonneg hs0, hH]
        push_cast
        have h1 : s * (2 ^ μ : ℕ) ≤ (m : ℝ) + 1 := (le_div_iff₀ hM).1 hs.2
        calc s * |d| * (2 ^ 20 * 8) = s * (2 ^ μ : ℕ) * (|d| * 2 ^ 20) * 2 ^ (3 - μ) := by
              rw [← hpow]; ring
          _ ≤ ((m : ℝ) + 1) * w.2 * 2 ^ (3 - μ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 d2 (by positivity) (by positivity))
                (by positivity))
    obtain ⟨a1, a2, a3⟩ := D.argRange_mem hx j ⟨(hj j).1.le, (hj j).2.le⟩
    have hc := mul_curvature_le hB a3 hE he0 (hj j).1 (hj j).2 a1 a2
    push_cast at hc
    have hfl : ((-(B * (if 0 ≤ B then (w.2 : ℤ) else w.1) ^ 2) / 2 ^ 40 : ℤ) : ℝ) * 2 ^ 40 ≤
        -((B : ℝ) * (((if 0 ≤ B then (w.2 : ℤ) else w.1) : ℤ) : ℝ) ^ 2) := by
      have := Int.ediv_mul_le (-(B * (if 0 ≤ B then (w.2 : ℤ) else w.1) ^ 2))
        (show (2 : ℤ) ^ 40 ≠ 0 by norm_num)
      exact_mod_cast this
    have hd2 : d ^ 2 * 2 ^ 40 = (|d| * 2 ^ 20) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    have hB2 : (B : ℝ) * (d ^ 2 * 2 ^ 40) ≤
        (B : ℝ) * (((if 0 ≤ B then (w.2 : ℤ) else w.1) : ℤ) : ℝ) ^ 2 := by
      rw [hd2]
      split_ifs with hB0
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by simpa using d2) 2)
          (Int.cast_nonneg hB0)
      · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by simp) (by simpa using d1) 2)
          (Int.cast_nonpos.2 (le_of_not_ge hB0))
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg d)
    push_cast
    nlinarith
  simp only [form, formBound, Int.cast_sum, mul_neg, mul_sum, neg_mul, sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun j _ => le_of_eq_of_le ?_ (hterm j)
  ring

/-- The rounded excess over the tangent line at the end of the piece `k`, per unit of length. -/
def excessStep (U : ℕ → ℤ) (M k : ℕ) : ℤ :=
  -(-(∑ m ∈ range (k + 1), max 0 (U m) * (2 * ((k + 1 : ℕ) - (m : ℤ)) - 1)) / (2 * M * (k + 1)))

/-- The rounded excess over the tangent line at the end, for bounds that are not negative. -/
def excessUp (U : ℕ → ℤ) (M : ℕ) : ℤ :=
  (List.range M).foldl (fun T k => max T (excessStep U M k)) 0

/-- A left fold of maxima bounds its entries. -/
theorem le_foldl_max (L : List ℕ) (f : ℕ → ℤ) (T : ℤ) :
    T ≤ L.foldl (fun T k => max T (f k)) T ∧
      ∀ a ∈ L, f a ≤ L.foldl (fun T k => max T (f k)) T := by
  induction L generalizing T with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih (max T (f a))
    refine ⟨(le_max_left _ _).trans h1, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact (le_max_right _ _).trans h1
    · exact h2 c hc

theorem stepExcess_le_excessUp (U : ℕ → ℤ) {M k : ℕ} (hk : k ≤ M) :
    stepExcess (fun m => ((max 0 (U m) : ℤ) : ℝ)) k ≤ 2 * M * k * (excessUp U M : ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [stepExcess]
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h : excessStep U M l ≤ excessUp U M :=
    (le_foldl_max (List.range M) (excessStep U M) 0).2 l (List.mem_range.2 (by omega))
  have hfl := Int.ediv_mul_le (-(∑ m ∈ range (l + 1),
    max 0 (U m) * (2 * ((l + 1 : ℕ) - (m : ℤ)) - 1)))
    (mul_ne_zero (mul_ne_zero two_ne_zero (by omega)) (by omega) : (2 * M * (l + 1) : ℤ) ≠ 0)
  have hpos : (0 : ℤ) ≤ 2 * M * (l + 1) := by positivity
  have key : ∑ m ∈ range (l + 1), max 0 (U m) * (2 * ((l + 1 : ℕ) - (m : ℤ)) - 1) ≤
      2 * M * (l + 1) * excessUp U M := by
    have := mul_le_mul_of_nonneg_left h hpos
    rw [excessStep] at this
    nlinarith
  have key' := (Int.cast_le (R := ℝ)).2 key
  simp only [stepExcess]
  push_cast at key' ⊢
  exact key'

/-- The bound of the real value on a box, in units of `2⁻³⁰ / 256`. -/
def realBound (b : IntBox) : Option ℤ :=
  if D.linesFound 1 b then some (256 * (D.valueConst 1 b + upperForm (D.valueCoeff 1 b) b))
  else none

theorem realValue_le_realBound {b : IntBox} {B : ℤ} (h : D.realBound b = some B)
    {x : Fin n → ℝ} (hx : b.Mem 256 x) (hj : ∀ j, (D.term j).realArg x ∈ Set.Icc (0 : ℝ) 1) :
    D.realValue x * (unit : ℕ) * 256 ≤ B := by
  simp only [realBound] at h
  split_ifs at h with hl
  obtain rfl := Option.some_inj.1 h
  have h1 := D.realValue_le hl hx hj
  have h2 := (linearForm_mem (c := D.valueCoeff 1 b) hx).2
  push_cast at h1 ⊢
  linarith

/-- The bound of the end of the segment towards `v` on a box, in units of `2⁻³⁰ / 256`. -/
def endBound (b v : IntBox) (μ : ℕ) : Option ℤ :=
  if D.linesFound 1 b && D.formFound 1 b v μ then
    some (D.affineConst 1 b v + upperForm (D.affineCoeff 1 b v) b +
      256 * excessUp (D.formBound 1 b v μ) (2 ^ μ))
  else none

/-- The bound holds along the segment. -/
theorem exists_segment_le {b vb : IntBox} {μ : ℕ} {B : ℤ} (h : D.endBound b vb μ = some B)
    (hP : D.phaseIntegral = true) {x v : Fin n → ℝ} (hx : b.Mem 256 x) (hv : vb.Mem (2 ^ 20) v)
    (hx0 : ∀ i, 0 ≤ x i) (hj : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ e : ℝ, e * (unit : ℕ) * 256 ≤ B ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (D.potential (complexPoint x (s • v))).re ≤ (1 - s) * D.realValue x + s * e := by
  simp only [endBound, Bool.and_eq_true] at h
  split_ifs at h with hf
  obtain rfl := Option.some_inj.1 h
  obtain ⟨hl, hf⟩ := hf
  have hU := cast_unit_pos
  set U := fun m => ((max 0 (D.formBound 1 b vb μ m) : ℤ) : ℝ) / (unit : ℕ)
  set T : ℝ := (excessUp (D.formBound 1 b vb μ) (2 ^ μ) : ℤ) / ((unit : ℕ) : ℝ)
  refine ⟨D.realValue x + D.slope x v + T, ?_, fun s hs => D.re_potential_segment_le hj
    (U := U) (fun m hm t ht => ?_) (fun m _ => by positivity) (fun k hk => ?_)
    (by positivity : 0 < 2 ^ μ) hs⟩
  · have h1 := D.affine_le hl hP hx hv hx0 fun j => Set.Ioo_subset_Icc_self (hj j)
    have h2 := (linearForm_mem (c := D.affineCoeff 1 b vb) hx).2
    have hT : T * (unit : ℕ) = (excessUp (D.formBound 1 b vb μ) (2 ^ μ) : ℤ) :=
      div_mul_cancel₀ _ hU.ne'
    push_cast at h1 ⊢
    linarith
  · have := D.mul_form_le hf hm hx hv hj ht
    rw [le_div_iff₀ hU]
    push_cast at this ⊢
    exact le_max_of_le_right (by linarith)
  · have := stepExcess_le_excessUp (D.formBound 1 b vb μ) hk
    simp only [stepExcess, U, T, div_mul_eq_mul_div, ← sum_div] at this ⊢
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right this hU.le

/-- Minus the bound of the potential above the point, in units of `2⁻³⁰ / (256 · 2ᵏ)`, the point
in a box `p` of units `1 / (256 · 2ᵏ)` inside the grid box `b`. -/
def startBound (k : ℕ) (p b v : IntBox) (μ : ℕ) : Option ℤ :=
  if D.linesFound (-1) b && D.formFound (-1) b v μ then
    some (2 ^ k * D.affineConst (-1) b v + upperForm (D.affineCoeff (-1) b v) p +
      2 ^ k * 256 * (-(-(∑ m ∈ range (2 ^ μ),
        D.formBound (-1) b v μ m * (2 * ((2 ^ μ : ℕ) - (m : ℤ)) - 1)) /
          (2 * (2 ^ μ : ℕ) ^ 2))))
  else none

/-- The potential above a point is at least the bound. -/
theorem le_potential {k : ℕ} {p b vb : IntBox} {μ : ℕ} {B : ℤ}
    (h : D.startBound k p b vb μ = some B) (hP : D.phaseIntegral = true) {x v : Fin n → ℝ}
    (hx : b.Mem 256 x) (hp : p.Mem (256 * 2 ^ k) x) (hv : vb.Mem (2 ^ 20) v) (hx0 : ∀ i, 0 ≤ x i)
    (hj : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) :
    -(B : ℝ) ≤ (D.potential (complexPoint x v)).re * (unit : ℕ) * 256 * 2 ^ k := by
  simp only [startBound, Bool.and_eq_true] at h
  split_ifs at h with hf
  obtain rfl := Option.some_inj.1 h
  obtain ⟨hl, hf⟩ := hf
  have hU := cast_unit_pos
  have h1 := D.affine_le hl hP hx hv hx0 fun j => Set.Ioo_subset_Icc_self (hj j)
  have h2 := (linearForm_mem (c := D.affineCoeff (-1) b vb) hp).2
  simp only [← mul_assoc, ← sum_mul] at h1 h2
  set U := fun m => ((D.formBound (-1) b vb μ m : ℤ) : ℝ) / (unit : ℕ)
  have h3 := D.le_re_potential_end hj (U := U) (M := 2 ^ μ) (by positivity) fun m hm t ht => by
    have := D.mul_form_le hf hm hx hv hj ht
    rw [neg_le, le_div_iff₀ hU]
    push_cast at this ⊢
    linarith
  set E := ∑ m ∈ range (2 ^ μ), D.formBound (-1) b vb μ m * (2 * ((2 ^ μ : ℕ) - (m : ℤ)) - 1)
    with hE
  have hM : (0 : ℤ) < 2 * (2 ^ μ : ℕ) ^ 2 := by positivity
  set Q : ℤ := -E / (2 * (2 ^ μ : ℕ) ^ 2)
  have hex : stepExcess U (2 ^ μ) / (2 * ((2 ^ μ : ℕ) : ℝ) ^ 2) * (unit : ℕ) ≤ -(Q : ℝ) := by
    have hfl : (Q : ℝ) * (2 * ((2 ^ μ : ℕ) : ℝ) ^ 2) ≤ -(E : ℝ) := by
      exact_mod_cast Int.ediv_mul_le (-E) hM.ne'
    have e : stepExcess U (2 ^ μ) * (unit : ℕ) = (E : ℝ) := by
      simp only [stepExcess, U, hE, sum_mul]
      push_cast
      exact sum_congr rfl fun m _ => by field_simp
    rw [div_mul_eq_mul_div, e, div_le_iff₀ (by positivity)]
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hU.le
  have h5 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ k by positivity)
  have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((sub_le_sub_left hex ((D.realValue x + D.slope x v) * (unit : ℕ))).trans
      (le_of_eq_of_le (by ring) h4)) (show (0 : ℝ) ≤ 256 by norm_num))
    (show (0 : ℝ) ≤ 2 ^ k by positivity)
  push_cast at h5 ⊢
  nlinarith

/-! ### Positivity of the form -/

/-- A symmetric integer matrix passes the test of positivity by Schur complements. -/
def schurPos : (k : ℕ) → (Fin k → Fin k → ℤ) → Bool
  | 0, _ => true
  | k + 1, Q => decide (0 < Q 0 0) && schurPos k fun a b =>
      Q 0 0 * Q a.succ b.succ - Q 0 a.succ * Q 0 b.succ

theorem quad_nonneg_of_schurPos : ∀ (k : ℕ) (Q : Fin k → Fin k → ℤ), schurPos k Q = true →
    (∀ a b, Q a b = Q b a) → ∀ h : Fin k → ℝ, 0 ≤ ∑ a, ∑ b, (Q a b : ℝ) * (h a * h b)
  | 0, _, _, _, _ => by simp
  | k + 1, Q, hQ, hsym, h => by
    simp only [schurPos, Bool.and_eq_true, decide_eq_true_eq] at hQ
    have hq : (0 : ℝ) < Q 0 0 := Int.cast_pos.2 hQ.1
    have ih := quad_nonneg_of_schurPos k _ hQ.2
      (fun a b => by rw [hsym a.succ b.succ]; ring) fun a => h a.succ
    set r : ℝ := ∑ a : Fin k, (Q 0 a.succ : ℝ) * h a.succ
    refine nonneg_of_mul_nonneg_right (a := (Q 0 0 : ℝ)) ?_ hq
    have e : (Q 0 0 : ℝ) * ∑ a, ∑ b, (Q a b : ℝ) * (h a * h b) =
        ((Q 0 0 : ℝ) * h 0 + r) ^ 2 + ∑ a : Fin k, ∑ b : Fin k,
          ((Q 0 0 * Q a.succ b.succ - Q 0 a.succ * Q 0 b.succ : ℤ) : ℝ) *
            (h a.succ * h b.succ) := by
      have hr : r ^ 2 = ∑ a : Fin k, ∑ b : Fin k,
          (Q 0 a.succ : ℝ) * Q 0 b.succ * (h a.succ * h b.succ) := by
        rw [sq, Finset.sum_mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      have hleft : ∑ a : Fin k, (Q a.succ 0 : ℝ) * (h a.succ * h 0) = h 0 * r := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by rw [hsym a.succ 0]; ring
      have hright : ∑ b : Fin k, (Q 0 b.succ : ℝ) * (h 0 * h b.succ) = h 0 * r := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring
      simp only [Fin.sum_univ_succ, sum_add_distrib, hleft, hright, Int.cast_sub, Int.cast_mul,
        sub_mul, sum_sub_distrib, ← hr]
      simp only [mul_assoc, ← mul_sum]
      ring
    rw [e]
    positivity

/-- The bound of the curvature behind a weight, if found. -/
def weightOpt (b v : IntBox) (j : Fin D.numTerms) : Option ℤ :=
  (heightBounds 0 ((D.dirRange j v).2 * 8)).bind fun e =>
    forceNat (D.argRange j b).1 fun p => forceNat (D.argRange j b).2 fun q =>
      curvatureBound (D.term j).sign p q e

/-- The weights of the lower bound of the form are found. -/
def weightsFound (b v : IntBox) : Bool :=
  (List.finRange D.numTerms).all fun j =>
    (D.weightOpt b v j).isSome

/-- The weight of a term in the lower bound of the form. -/
def weight (b v : IntBox) (j : Fin D.numTerms) : ℤ :=
  -forceInt ((D.weightOpt b v j).getD 0) id

/-- The form exceeds `c` times the squared norm on the box, `c` in units of `2⁻³⁰`. -/
def formTest (b v : IntBox) (c : ℤ) : Bool :=
  D.weightsFound b v && schurPos n fun a i =>
    ∑ j, D.weight b v j * ((D.term j).coeff a * (D.term j).coeff i) - if a = i then c else 0

theorem le_form {b vb : IntBox} {c : ℤ} (h : D.formTest b vb c = true) (hc : 0 ≤ c)
    {x v : Fin n → ℝ} (hx : b.Mem 256 x) (hv : vb.Mem (2 ^ 20) v)
    (hj : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h' : Fin n → ℝ) : (c : ℝ) / (unit : ℕ) * ‖h'‖ ^ 2 ≤ D.form x (s • v) h' := by
  simp only [formTest, Bool.and_eq_true, weightsFound, List.all_eq_true] at h
  obtain ⟨hw, hQ⟩ := h
  have hU := cast_unit_pos
  have hterm : ∀ j, (D.weight b vb j : ℝ) ≤
      -((D.term j).sign : ℝ) * curvature ((D.term j).realArg x) ((D.term j).dir (s • v)) *
        (unit : ℕ) := fun j => by
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 (hw j (List.mem_finRange j))
    simp only [weight, hB, Option.getD_some, Int.cast_neg, forceInt_eq, id_eq]
    simp only [weightOpt, forceNat_eq] at hB
    obtain ⟨e, he, hB⟩ := Option.bind_eq_some_iff.1 hB
    obtain ⟨-, d2⟩ := D.dirRange_mem hv j
    obtain ⟨hE, he0⟩ := heightBounds_mem he (y := (D.term j).dir (s • v))
      (by rw [Nat.cast_zero]; positivity) (by
      rw [DilogTerm.dir_smul, abs_mul, abs_of_nonneg hs.1,
        show ((heightUnit : ℕ) : ℝ) = 2 ^ 20 * 8 by norm_num [heightUnit]]
      push_cast
      have := mul_le_mul hs.2 d2 (by positivity) zero_le_one
      linarith)
    obtain ⟨a1, a2, a3⟩ := D.argRange_mem hx j ⟨(hj j).1.le, (hj j).2.le⟩
    have := mul_curvature_le hB a3 hE he0 (hj j).1 (hj j).2 a1 a2
    linarith
  have hpos := quad_nonneg_of_schurPos n _ hQ (fun a i => by
    rw [if_congr (eq_comm (a := a) (b := i)) rfl rfl]
    exact congrArg (· - _) (sum_congr rfl fun j _ => by ring)) h'
  have e : ∑ a, ∑ i, ((∑ j, D.weight b vb j * ((D.term j).coeff a * (D.term j).coeff i) -
      if a = i then c else 0 : ℤ) : ℝ) * (h' a * h' i) =
      ∑ j, (D.weight b vb j : ℝ) * (D.term j).dir h' ^ 2 - c * ∑ a, h' a ^ 2 := by
    have e1 : ∀ j, (D.term j).dir h' ^ 2 =
        ∑ a, ∑ i, ((D.term j).coeff a : ℝ) * (D.term j).coeff i * (h' a * h' i) := fun j => by
      rw [DilogTerm.dir, sq, Finset.sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
    simp only [e1, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_zero, sub_mul,
      sum_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, mul_sum]
    congr 1
    · rw [sum_comm (s := (univ : Finset (Fin D.numTerms)))]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun a _ => by ring
  rw [e] at hpos
  have hnorm : ‖h'‖ ^ 2 ≤ ∑ a, h' a ^ 2 := by
    have h0 : 0 ≤ ∑ a, h' a ^ 2 := sum_nonneg fun a _ => sq_nonneg _
    rw [← Real.sq_sqrt h0]
    refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      fun a => ?_) 2
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun a => h' a ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a))
  rw [div_mul_eq_mul_div, div_le_iff₀ hU, form, neg_mul, sum_mul, ← sum_neg_distrib]
  refine le_trans ?_ (sum_le_sum (f := fun j => (D.weight b vb j : ℝ) * (D.term j).dir h' ^ 2)
    fun j _ => ?_)
  · nlinarith [mul_le_mul_of_nonneg_left hnorm (Int.cast_nonneg hc (R := ℝ))]
  · have := mul_le_mul_of_nonneg_right (hterm j) (sq_nonneg ((D.term j).dir h'))
    linarith

end DilogData

end VolumeConjecture.Expansion
