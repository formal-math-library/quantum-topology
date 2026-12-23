import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.BoxBounds
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Expansion

/-!
# The box certificate of a saddle of a q-Pochhammer sum

The data are integer boxes: the region, with bounds of the arguments, the core on which the form
is positive, the saddle, and the height, the level and the bound of the form.  The test halves
boxes until the integer bounds decide; when it passes, the bounds at the saddle hold, which give
the expansion of the sum.

## Main definitions

* `VolumeConjecture.Expansion.BoxCertificate`: the data; `BoxCertificate.check`: the test.

## Main results

* `VolumeConjecture.Expansion.BoxCertificate.saddleBounds`
* `VolumeConjecture.Expansion.IntBox.covers_of_halves`: splits a large certificate.
-/

open Finset
open scoped Real

namespace VolumeConjecture.Expansion

open GridTable

namespace IntBox

/-- The index of a widest side of width at least `2`. -/
def widest (b : IntBox) : Option ℕ :=
  (List.range b.length).foldl (fun best i =>
    if (match best with
        | none => 1
        | some j => (b.range j).2 - (b.range j).1) < (b.range i).2 - (b.range i).1
    then some i else best) none

/-- Continues with the value of the box, computed first, so that the kernel does not carry the
unevaluated history of the halvings. -/
def force {α : Type*} : IntBox → (IntBox → α) → α
  | [], f => f []
  | (a, c) :: l, f => forceInt a fun a => forceInt c fun c => force l fun l => f ((a, c) :: l)

theorem force_eq {α : Type*} : ∀ (b : IntBox) (f : IntBox → α), force b f = f b
  | [], f => rfl
  | (a, c) :: l, f => by simp [force, forceInt_eq, force_eq l]

/-- The lower or the upper half of the box at a widest side; the box itself if all sides are
shorter than `2`. -/
def half (b : IntBox) (upper : Bool) : IntBox :=
  match b.widest with
  | none => b
  | some i => b.set i (bif upper then (((b.range i).1 + (b.range i).2) / 2, (b.range i).2)
      else ((b.range i).1, ((b.range i).1 + (b.range i).2) / 2))

/-- The test holds on the pieces of some subdivision by halving. -/
def covers (P : IntBox → Bool) : ℕ → IntBox → Bool
  | 0, b => P b
  | k + 1, b => P b || b.widest.isSome &&
      force (b.half false) (covers P k) && force (b.half true) (covers P k)

/-- A cover of each half covers the box. -/
theorem covers_of_halves {P : IntBox → Bool} {k : ℕ} {b : IntBox}
    (h₁ : covers P k (b.half false) = true) (h₂ : covers P k (b.half true) = true) :
    covers P (k + 1) b = true := by
  rcases hw : b.widest with - | i
  · rw [half, hw] at h₁
    cases k <;> simp_all [covers, force_eq]
  · simp [covers, hw, force_eq, h₁, h₂]

theorem exists_of_covers {n : ℕ} {S : ℝ} {P : IntBox → Bool} : ∀ {k : ℕ} {b : IntBox},
    covers P k b = true → ∀ {x : Fin n → ℝ}, b.Mem S x → ∃ c, P c = true ∧ c.Mem S x
  | 0, b, h, x, hx => ⟨b, h, hx⟩
  | k + 1, b, h, x, hx => by
    rw [covers, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨b, h, hx⟩
    rcases hw : b.widest with - | i
    · simp [hw] at h
    simp only [hw, force_eq, half, Option.isSome_some, Bool.true_and, Bool.and_eq_true, cond_false,
      cond_true] at h
    set m := ((b.range i).1 + (b.range i).2) / 2
    have hset : ∀ (p : ℤ × ℤ) (j : ℕ),
        IntBox.range (b.set i p) j = if i = j ∧ i < b.length then p else b.range j := fun p j => by
      simp only [IntBox.range, List.getD_eq_getElem?_getD, List.getElem?_set]
      rcases eq_or_ne i j with rfl | hij
      · by_cases hl : i < b.length <;> simp [hl]
      · simp [hij]
    by_cases hside : ∀ l : Fin n, (l : ℕ) = i → x l * S ≤ m
    · refine exists_of_covers h.1 fun l => ?_
      rw [hset]
      split_ifs with hl
      · exact ⟨hl.1 ▸ (hx l).1, hside l hl.1.symm⟩
      · exact hx l
    · obtain ⟨l₀, hl₀, hlt⟩ : ∃ l : Fin n, (l : ℕ) = i ∧ (m : ℝ) < x l * S := by
        by_contra hne
        exact hside fun l hl => le_of_not_gt fun hgt => hne ⟨l, hl, hgt⟩
      refine exists_of_covers h.2 fun l => ?_
      rw [hset]
      split_ifs with hl
      · obtain rfl : l = l₀ := Fin.ext (by omega)
        exact ⟨hlt.le, hl.1 ▸ (hx l).2⟩
      · exact hx l

end IntBox

/-- The data of the certificate.  Positions are in units of `1/256`, the saddle's real parts of
`2⁻¹⁷`, heights and imaginary parts of `2⁻²⁰`, the level and the bound of the form of `2⁻³⁰`. -/
structure BoxCertificate (n : ℕ) where
  /-- The bounds of the coordinates on the region. -/
  region : IntBox
  /-- The bounds of the arguments on the region. -/
  argRegion : IntBox
  /-- The box that cuts out of the region the part on which the form is positive. -/
  core : IntBox
  /-- The box of the real parts of the saddle. -/
  saddleRe : IntBox
  /-- The box of the imaginary parts of the saddle. -/
  saddleIm : IntBox
  /-- The height of the shifted lines. -/
  height : ℕ
  /-- The level below the value at the saddle. -/
  level : ℤ
  /-- The lower bound of the form on the core. -/
  formLower : ℕ
  /-- The binary logarithm of the number of pieces of the segments. -/
  pieces : ℕ
  /-- The number of halvings allowed. -/
  fuel : ℕ

namespace BoxCertificate

variable {n : ℕ} (C : BoxCertificate n) (D : DilogData n)

/-- The region of the certificate. -/
def regionSet : Set (Fin n → ℝ) :=
  {x | C.region.Mem 256 x ∧ ∀ j : Fin D.numTerms,
    (D.term j).realArg x * 256 ∈
      Set.Icc ((C.argRegion.range j).1 : ℝ) ((C.argRegion.range j).2 : ℝ)}

/-- The core of the certificate: the part of the region in the core's box. -/
def coreSet : Set (Fin n → ℝ) := {x | x ∈ C.regionSet D ∧ C.core.Mem 256 x}

/-- The box lies strictly inside the region. -/
def inRegion (b : IntBox) : Bool :=
  ((List.finRange n).all fun i => decide ((C.region.range i).1 < (b.range i).1) &&
    decide ((b.range i).2 < (C.region.range i).2)) &&
  (List.finRange D.numTerms).all fun j =>
    decide ((C.argRegion.range j).1 < 256 * (D.term j).atN + lowerForm (D.term j).coeff b) &&
      decide (256 * (D.term j).atN + upperForm (D.term j).coeff b < (C.argRegion.range j).2)

/-- The box misses the region. -/
def offRegion (b : IntBox) : Bool :=
  ((List.finRange n).any fun i => decide ((b.range i).2 < (C.region.range i).1) ||
    decide ((C.region.range i).2 < (b.range i).1)) ||
  (List.finRange D.numTerms).any fun j =>
    decide (256 * (D.term j).atN + upperForm (D.term j).coeff b < (C.argRegion.range j).1) ||
      decide ((C.argRegion.range j).2 < 256 * (D.term j).atN + lowerForm (D.term j).coeff b)

/-- The box lies in the core. -/
def inCore (b : IntBox) : Bool :=
  (List.finRange n).all fun i => decide ((C.core.range i).1 ≤ (b.range i).1) &&
    decide ((b.range i).2 ≤ (C.core.range i).2)

/-- A bound of the end of the segments is below the level raised by `extra`. -/
def belowLevel (b v : IntBox) (extra : ℤ) : Bool :=
  ((D.endBound b v 0).any fun B => decide (B < 256 * C.level + extra)) ||
    (D.endBound b v C.pieces).any fun B => decide (B < 256 * C.level + extra)

/-- The direction of an imaginary axis. -/
def axisBox (i : Fin n) (σ : ℤ) : IntBox :=
  (List.finRange n).map fun l => if l = i then (σ * C.height, σ * C.height) else (0, 0)

/-- The test of the shape of the data. -/
def checkShape : Bool :=
  D.phaseIntegral && decide (0 < C.height) && decide (0 < C.formLower) &&
    ((List.finRange n).all fun i => decide (0 < (C.region.range i).1) &&
      decide ((C.region.range i).2 < 256) &&
      decide (2 ^ 9 * (C.core.range i).1 < (C.saddleRe.range i).1) &&
      decide ((C.saddleRe.range i).2 < 2 ^ 9 * (C.core.range i).2) &&
      decide ((C.region.range i).1 ≤ (C.core.range i).1) &&
      decide ((C.core.range i).2 ≤ (C.region.range i).2)) &&
    (List.finRange D.numTerms).all fun j => decide (0 < (C.argRegion.range j).1) &&
      decide ((C.argRegion.range j).2 < 256) &&
      decide (2 ^ 9 * (C.argRegion.range j).1 <
        2 ^ 17 * (D.term j).atN + lowerForm (D.term j).coeff C.saddleRe) &&
      decide (2 ^ 17 * (D.term j).atN + upperForm (D.term j).coeff C.saddleRe <
        2 ^ 9 * (C.argRegion.range j).2)

/-- The test that the real value is below the level outside the region. -/
def checkOutside : Bool :=
  IntBox.covers (fun b => D.infeasible b || C.inRegion D b ||
    (D.realBound b).any fun B => decide (B < 256 * C.level))
    C.fuel (List.replicate n (0, 256))

/-- The test on the shifted lines. -/
def checkLines : Bool :=
  IntBox.covers (fun b => C.offRegion D b || (List.finRange n).all fun i =>
    C.belowLevel D b (C.axisBox i 1) (3373259426 * (C.height : ℤ) / 2 ^ 11) &&
      C.belowLevel D b (C.axisBox i (-1)) (3373259426 * (C.height : ℤ) / 2 ^ 11))
    C.fuel C.region

/-- The test on the plane through the saddle off the core. -/
def checkPlane : Bool :=
  IntBox.covers (fun b => C.offRegion D b || C.inCore b || C.belowLevel D b C.saddleIm 0)
    C.fuel C.region

/-- The test of the form on the core. -/
def checkConcave : Bool :=
  IntBox.covers (fun b => C.offRegion D b || D.formTest b C.saddleIm C.formLower) C.fuel C.core

/-- The grid box of the saddle. -/
def saddleGrid : IntBox :=
  (List.finRange n).map fun i : Fin n =>
    ((C.saddleRe.range i).1 / 2 ^ 9, -(-(C.saddleRe.range i).2 / 2 ^ 9))

/-- The test of the value at the saddle. -/
def checkValue : Bool :=
  (D.startBound 9 C.saddleRe C.saddleGrid C.saddleIm C.pieces).any fun B =>
    decide (B ≤ -(2 ^ 9 * 256 * C.level))

/-- The whole test. -/
def check : Bool :=
  C.checkShape D && C.checkValue D && C.checkConcave D && C.checkOutside D && C.checkLines D &&
    C.checkPlane D

variable {C D} in
/-- The parts of the test give the test; the covers may be proved piece by piece. -/
theorem check_of_parts (h : (C.checkShape D && C.checkValue D) = true)
    (hconc : C.checkConcave D = true) (hout : C.checkOutside D = true)
    (hlines : C.checkLines D = true) (hplane : C.checkPlane D = true) : C.check D = true := by
  simp [check, h, hconc, hout, hlines, hplane]

theorem range_map_finRange (f : Fin n → ℤ × ℤ) (i : Fin n) :
    IntBox.range ((List.finRange n).map f) i = f i := by
  simp [IntBox.range, List.getD_eq_getElem?_getD, i.isLt]

variable {C D}

theorem mem_region {x : Fin n → ℝ} (h : C.checkShape D = true) (hx : x ∈ C.regionSet D) :
    (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [checkShape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  constructor
  · intro i
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, -⟩, -⟩, -⟩, -⟩ := h.1.2 i (List.mem_finRange i)
    have h0' : (0 : ℝ) < ((C.region.range i).1 : ℤ) := Int.cast_pos.2 h0
    have h1' : ((C.region.range i).2 : ℝ) < 256 := by exact_mod_cast h1
    obtain ⟨a, b⟩ := hx.1 i
    constructor <;> linarith
  · intro j
    obtain ⟨⟨⟨h0, h1⟩, -⟩, -⟩ := h.2 j (List.mem_finRange j)
    have h0' : (0 : ℝ) < ((C.argRegion.range j).1 : ℤ) := Int.cast_pos.2 h0
    have h1' : ((C.argRegion.range j).2 : ℝ) < 256 := by exact_mod_cast h1
    obtain ⟨a, b⟩ := hx.2 j
    constructor <;> linarith

theorem not_mem_of_offRegion {b : IntBox} {x : Fin n → ℝ} (h : C.offRegion D b = true)
    (hb : b.Mem 256 x) : x ∉ C.regionSet D := by
  intro hx
  simp only [offRegion, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨i, -, h⟩ | ⟨j, -, h⟩
  · obtain ⟨a, a'⟩ := hx.1 i
    obtain ⟨c, c'⟩ := hb i
    rcases h with h | h <;> have h' := (Int.cast_lt (R := ℝ)).2 h <;> linarith
  · obtain ⟨a, a'⟩ := hx.2 j
    obtain ⟨c, c'⟩ := linearForm_mem (c := (D.term j).coeff) hb
    rw [D.sum_coeff_mul] at c c'
    rcases h with h | h <;> have h' := (Int.cast_lt (R := ℝ)).2 h <;> push_cast at h' <;> linarith

theorem mem_interior_of_inRegion {b : IntBox} {x : Fin n → ℝ} (h : C.inRegion D b = true)
    (hb : b.Mem 256 x) : x ∈ interior (C.regionSet D) := by
  simp only [inRegion, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  set W : Set (Fin n → ℝ) := (⋂ i : Fin n, {y | ((C.region.range i).1 : ℝ) < y i * 256} ∩
      {y | y i * 256 < ((C.region.range i).2 : ℝ)}) ∩
    ⋂ j : Fin D.numTerms, {y | ((C.argRegion.range j).1 : ℝ) < (D.term j).realArg y * 256} ∩
      {y | (D.term j).realArg y * 256 < ((C.argRegion.range j).2 : ℝ)}
  have hW : IsOpen W := (isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter
    (isOpen_iInter_of_finite fun j => (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const))
  refine interior_maximal (fun y hy => ?_) hW ?_
  · simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hy
    exact ⟨fun i => ⟨(hy.1 i).1.le, (hy.1 i).2.le⟩, fun j => ⟨(hy.2 j).1.le, (hy.2 j).2.le⟩⟩
  · simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · obtain ⟨h1, h2⟩ := h.1 i (List.mem_finRange i)
      exact ⟨((Int.cast_lt (R := ℝ)).2 h1).trans_le (hb i).1,
        (hb i).2.trans_lt ((Int.cast_lt (R := ℝ)).2 h2)⟩
    · obtain ⟨h1, h2⟩ := h.2 j (List.mem_finRange j)
      obtain ⟨c, c'⟩ := linearForm_mem (c := (D.term j).coeff) hb
      rw [D.sum_coeff_mul] at c c'
      have h1' := (Int.cast_lt (R := ℝ)).2 h1
      have h2' := (Int.cast_lt (R := ℝ)).2 h2
      push_cast at h1' h2'
      constructor <;> linarith

theorem mem_core_of_inCore {b : IntBox} {x : Fin n → ℝ} (h : C.inCore b = true)
    (hb : b.Mem 256 x) (hx : x ∈ C.regionSet D) : x ∈ C.coreSet D := ⟨hx, fun i => by
  simp only [inCore, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i (List.mem_finRange i)
  exact ⟨((Int.cast_le (R := ℝ)).2 h1).trans (hb i).1,
    (hb i).2.trans ((Int.cast_le (R := ℝ)).2 h2)⟩⟩

theorem convex_regionSet : Convex ℝ (C.regionSet D) := by
  intro x hx y hy a b ha hb hab
  have key : ∀ {p q lo hi : ℝ}, p ∈ Set.Icc lo hi → q ∈ Set.Icc lo hi →
      a * p + b * q ∈ Set.Icc lo hi := fun hp hq => by
    simpa using convex_Icc _ _ hp hq ha hb hab
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [show (a • x + b • y) i * 256 = a * (x i * 256) + b * (y i * 256) by simp; ring]
    exact key (hx.1 i) (hy.1 i)
  · rw [show (D.term j).realArg (a • x + b • y) * 256 =
        a * ((D.term j).realArg x * 256) + b * ((D.term j).realArg y * 256) by
      simp only [DilogTerm.realArg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        sum_add_distrib,
        mul_left_comm _ a, mul_left_comm _ b, ← mul_sum]
      linear_combination (-((D.term j).atN : ℝ) * 256) * hab]
    exact key (hx.2 j) (hy.2 j)

theorem exists_segment_of_belowLevel {b vb : IntBox} {extra : ℤ}
    (h : C.belowLevel D b vb extra = true) (hP : D.phaseIntegral = true) {x v : Fin n → ℝ}
    (hx : b.Mem 256 x) (hv : vb.Mem (2 ^ 20) v) (hx0 : ∀ i, 0 ≤ x i)
    (hj : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ e : ℝ, e < ((C.level : ℝ) + (extra : ℝ) / 256) / (unit : ℕ) ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (D.potential (complexPoint x (s • v))).re ≤ (1 - s) * D.realValue x + s * e := by
  simp only [belowLevel, Bool.or_eq_true, Option.any_eq_true_iff_get, decide_eq_true_eq] at h
  rcases h with ⟨hs, h⟩ | ⟨hs, h⟩
  all_goals
    obtain ⟨e, he, hle⟩ := D.exists_segment_le (Option.some_get hs).symm hP hx hv hx0 hj
    refine ⟨e, ?_, hle⟩
    have h' := (Int.cast_lt (R := ℝ)).2 h
    push_cast at h'
    rw [lt_div_iff₀ cast_unit_pos]
    linarith

/-- A passed outside test bounds the real value outside the region. -/
theorem realValue_lt_of_checkOutside (h : C.checkOutside D = true) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hargs : ∀ j, (D.term j).realArg x ∈ Set.Icc (0 : ℝ) 1)
    (hK : x ∉ interior (C.regionSet D)) : D.realValue x < (C.level : ℝ) / (unit : ℕ) := by
  have hroot : IntBox.Mem (List.replicate n (0, 256)) 256 x := fun i => by
    have : IntBox.range (List.replicate n ((0 : ℤ), (256 : ℤ))) i = (0, 256) := by
      simp [IntBox.range, List.getD_eq_getElem?_getD, i.isLt]
    rw [this]
    push_cast
    constructor <;> linarith [(hx i).1, (hx i).2]
  obtain ⟨b, hb, hxb⟩ := IntBox.exists_of_covers h hroot
  simp only [Bool.or_eq_true, Option.any_eq_true_iff_get, decide_eq_true_eq] at hb
  rcases hb with (hb | hb) | ⟨hs, hB⟩
  · obtain ⟨j, hj⟩ := D.infeasible_spec hb hxb
    exact absurd (hargs j) hj
  · exact absurd (mem_interior_of_inRegion hb hxb) hK
  · have h1 := D.realValue_le_realBound (Option.some_get hs).symm hxb hargs
    have hB' := (Int.cast_lt (R := ℝ)).2 hB
    push_cast at hB'
    rw [lt_div_iff₀ cast_unit_pos]
    linarith

/-- The tests other than the outside one, with the bound outside, give the bounds at the
saddle. -/
theorem saddleBounds_of_outside (hshape : C.checkShape D = true) (hval : C.checkValue D = true)
    (hconc : C.checkConcave D = true) (hlines : C.checkLines D = true)
    (hplane : C.checkPlane D = true)
    (hout : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ j, (D.term j).realArg x ∈ Set.Icc (0 : ℝ) 1) → x ∉ interior (C.regionSet D) →
      D.realValue x < (C.level : ℝ) / (unit : ℕ))
    {x₀ v : Fin n → ℝ}
    (hre : C.saddleRe.Mem (2 ^ 17) x₀) (him : C.saddleIm.Mem (2 ^ 20) v)
    (hcrit : ∀ i, D.gradient (complexPoint x₀ v) i = 0) :
    D.SaddleBounds x₀ v (C.regionSet D) (C.coreSet D) ((C.height : ℝ) / 2 ^ 20)
      ((C.formLower : ℝ) / (unit : ℕ)) ((C.level : ℝ) / (unit : ℕ)) := by
  have hS := hshape
  simp only [checkShape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨hP, hY⟩, hc⟩, hbox⟩, harg⟩ := hS
  have hsub : C.coreSet D ⊆ C.regionSet D := fun x hx => hx.1
  have hint : x₀ ∈ interior (C.coreSet D) := by
    set W : Set (Fin n → ℝ) := (⋂ i : Fin n,
        {y | ((C.core.range i).1 : ℝ) < y i * 256} ∩ {y | y i * 256 < ((C.core.range i).2 : ℝ)}) ∩
      ⋂ j : Fin D.numTerms, {y | ((C.argRegion.range j).1 : ℝ) < (D.term j).realArg y * 256} ∩
        {y | (D.term j).realArg y * 256 < ((C.argRegion.range j).2 : ℝ)}
    have hW : IsOpen W := (isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt (by fun_prop) continuous_const)).inter
      (isOpen_iInter_of_finite fun j => (isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt (by fun_prop) continuous_const))
    refine interior_maximal (fun y hy => ?_) hW ?_
    · simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hy
      refine ⟨⟨fun i => ?_, fun j => ⟨(hy.2 j).1.le, (hy.2 j).2.le⟩⟩,
        fun i => ⟨(hy.1 i).1.le, (hy.1 i).2.le⟩⟩
      obtain ⟨⟨-, h1⟩, h2⟩ := hbox i (List.mem_finRange i)
      exact ⟨((Int.cast_le (R := ℝ)).2 h1).trans (hy.1 i).1.le,
        (hy.1 i).2.le.trans ((Int.cast_le (R := ℝ)).2 h2)⟩
    · simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩ := hbox i (List.mem_finRange i)
        have h1' := (Int.cast_lt (R := ℝ)).2 h1
        have h2' := (Int.cast_lt (R := ℝ)).2 h2
        obtain ⟨a, a'⟩ := hre i
        push_cast at h1' h2'
        constructor <;> nlinarith
      · obtain ⟨⟨-, h1⟩, h2⟩ := harg j (List.mem_finRange j)
        obtain ⟨c, c'⟩ := linearForm_mem (c := (D.term j).coeff) hre
        rw [D.sum_coeff_mul] at c c'
        have h1' := (Int.cast_lt (R := ℝ)).2 h1
        have h2' := (Int.cast_lt (R := ℝ)).2 h2
        push_cast at h1' h2'
        constructor <;> linarith
  refine
    { isCompact := ?_, box := fun x hx => (mem_region hshape hx).1,
      inner := fun x hx => (mem_region hshape hx).2, height_pos := by positivity,
      form_pos := div_pos (Nat.cast_pos.2 hc) cast_unit_pos, critical := hcrit, le_value := ?_,
      subset := hsub, convex := ?_, mem_interior := hint, outside := hout, lines := ?_,
      plane := ?_, concave := ?_ }
  · refine Metric.isCompact_of_isClosed_isBounded ?_
      ((isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).isBounded.subset fun x hx =>
        ⟨fun i => ((mem_region hshape hx).1 i).1.le, fun i => ((mem_region hshape hx).1 i).2.le⟩)
    simp only [regionSet, IntBox.Mem, Set.mem_Icc, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)).inter
        (isClosed_iInter fun j => (isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le (by fun_prop) continuous_const))
  · simp only [checkValue, Option.any_eq_true_iff_get, decide_eq_true_eq] at hval
    obtain ⟨hs, hB⟩ := hval
    have hx₀ := hsub (interior_subset hint)
    have hgrid : C.saddleGrid.Mem 256 x₀ := fun i => by
      rw [saddleGrid, range_map_finRange]
      obtain ⟨a, a'⟩ := hre i
      have f1 : (((C.saddleRe.range i).1 / 2 ^ 9 : ℤ) : ℝ) * 2 ^ 9 ≤ (C.saddleRe.range i).1 := by
        exact_mod_cast Int.ediv_mul_le _ (show (2 : ℤ) ^ 9 ≠ 0 by norm_num)
      have f2 : ((-(C.saddleRe.range i).2 / 2 ^ 9 : ℤ) : ℝ) * 2 ^ 9 ≤
          -((C.saddleRe.range i).2 : ℝ) := by
        exact_mod_cast Int.ediv_mul_le (-(C.saddleRe.range i).2)
          (show (2 : ℤ) ^ 9 ≠ 0 by norm_num)
      push_cast
      constructor <;> linarith
    have h1 := D.le_potential (k := 9) (Option.some_get hs).symm hP hgrid
      (by rwa [show (256 : ℝ) * 2 ^ 9 = 2 ^ 17 by norm_num]) him
      (fun i => ((mem_region hshape hx₀).1 i).1.le) (mem_region hshape hx₀).2
    have hB' := (Int.cast_le (R := ℝ)).2 hB
    push_cast at hB'
    rw [div_le_iff₀ cast_unit_pos]
    linarith
  · refine (C.convex_regionSet (D := D)).inter (fun x hx y hy a b ha hb hab i => ?_)
    simpa [mul_assoc, add_mul] using
      convex_Icc ((C.core.range i).1 : ℝ) (C.core.range i).2 (hx i) (hy i) ha hb hab
  · intro x hx i y hy
    obtain ⟨b, hb, hxb⟩ := IntBox.exists_of_covers hlines hx.1
    simp only [Bool.or_eq_true, List.all_eq_true, Bool.and_eq_true] at hb
    rcases hb with hb | hb
    · exact absurd hx (not_mem_of_offRegion hb hxb)
    obtain ⟨σ, hσ, hyσ⟩ : ∃ σ : ℤ, C.belowLevel D b (C.axisBox i σ)
        (3373259426 * (C.height : ℤ) / 2 ^ 11) = true ∧ y = σ * ((C.height : ℝ) / 2 ^ 20) := by
      rcases (abs_eq (by positivity)).1 hy with h | h
      · exact ⟨1, (hb i (List.mem_finRange i)).1, by simpa using h⟩
      · exact ⟨-1, (hb i (List.mem_finRange i)).2, by simpa using h⟩
    have hmem : (C.axisBox i σ).Mem (2 ^ 20) (Pi.single i y) := fun l => by
      rw [axisBox, range_map_finRange]
      rcases eq_or_ne l i with rfl | hl
      · have : y * 2 ^ 20 = ((σ * C.height : ℤ) : ℝ) := by rw [hyσ]; push_cast; ring
        rw [if_pos rfl, Pi.single_eq_same, this]
        exact ⟨le_rfl, le_rfl⟩
      · simp [hl]
    obtain ⟨e, he, hle⟩ := exists_segment_of_belowLevel hσ hP hxb hmem
      (fun i => ((mem_region hshape hx).1 i).1.le) (mem_region hshape hx).2
    refine ⟨e, ?_, hle⟩
    have hfl : ((3373259426 * (C.height : ℤ) / 2 ^ 11 : ℤ) : ℝ) * 2 ^ 11 ≤
        3373259426 * (C.height : ℝ) := by
      exact_mod_cast Int.ediv_mul_le (3373259426 * (C.height : ℤ))
        (show (2 : ℤ) ^ 11 ≠ 0 by norm_num)
    have hpi : 3373259426 * (C.height : ℝ) ≤ π * 2 ^ 30 * C.height := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have := Real.pi_gt_d20
      norm_num at this ⊢
      linarith
    rw [lt_div_iff₀ cast_unit_pos] at he ⊢
    have hU : ((unit : ℕ) : ℝ) = 2 ^ 30 := by norm_num [unit]
    rw [hU] at he ⊢
    linarith
  · intro x hx hcore
    obtain ⟨b, hb, hxb⟩ := IntBox.exists_of_covers hplane hx.1
    simp only [Bool.or_eq_true] at hb
    rcases hb with (hb | hb) | hb
    · exact absurd hx (not_mem_of_offRegion hb hxb)
    · exact absurd (mem_core_of_inCore hb hxb hx) hcore
    · obtain ⟨e, he, hle⟩ := exists_segment_of_belowLevel hb hP hxb him
        (fun i => ((mem_region hshape hx).1 i).1.le) (mem_region hshape hx).2
      exact ⟨e, by simpa using he, hle⟩
  · intro x hx s hs h'
    obtain ⟨b, hb, hxb⟩ := IntBox.exists_of_covers hconc hx.2
    rw [Bool.or_eq_true] at hb
    replace hb := hb.resolve_left fun hb => not_mem_of_offRegion hb hxb hx.1
    have := D.le_form hb (Int.natCast_nonneg _) hxb him (mem_region hshape (hsub hx)).2 hs h'
    simpa using this

/-- A passed test gives the bounds at the saddle. -/
theorem saddleBounds (h : C.check D = true) {x₀ v : Fin n → ℝ}
    (hre : C.saddleRe.Mem (2 ^ 17) x₀) (him : C.saddleIm.Mem (2 ^ 20) v)
    (hcrit : ∀ i, D.gradient (complexPoint x₀ v) i = 0) :
    D.SaddleBounds x₀ v (C.regionSet D) (C.coreSet D) ((C.height : ℝ) / 2 ^ 20)
      ((C.formLower : ℝ) / (unit : ℕ)) ((C.level : ℝ) / (unit : ℕ)) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hshape, hval⟩, hconc⟩, hout⟩, hlines⟩, hplane⟩ := h
  exact saddleBounds_of_outside hshape hval hconc hlines hplane
    (fun _ => realValue_lt_of_checkOutside hout) hre him hcrit

end BoxCertificate

end VolumeConjecture.Expansion
