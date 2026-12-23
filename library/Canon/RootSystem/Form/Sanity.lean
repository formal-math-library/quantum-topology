/-
Tests of the denominator of the invariant form on weights.
-/
import Canon.RootSystem.Form
import Canon.RootSystem.Datum.Sanity
import Canon.RootSystem.Witnesses.SmallRank
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.TypeD4
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests of `Canon.RootSystem.Form`

For every Cartan datum the denominator of the form on weights is attained, so it is a positive
integer that clears the denominators of the form, and it divides every other such integer; if
the least symmetrizer divides all symmetrizers it divides the determinant of the Cartan matrix.

The values on the data `typeA 1`, `typeA 2`, `typeA 3`, `typeB2`, `typeG2` of
`Canon.Lemmas.QuantumGroup.CartanExamples` are `2, 3, 4, 1, 1`, as in the table of the source.
In rank three the datum `Witness.typeB3` has the denominator `2` of the types `B` of odd rank,
and its transpose `Witness.typeC3` the denominator `1`.
Type `D₄` has the denominator `2`, although all its weights have an integral square length.
The datum `scaledA1` of type `A₁` with symmetrizer `2`, of the tests of
`Canon.RootSystem.Datum`, has the denominator `2` of `typeA 1`,
and the affine datum `affineA1`, whose form on weights is zero, has the denominator `1`, as has
every datum with a singular Cartan matrix.
-/

namespace QuantumGroup

namespace CartanDatum

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The denominator is attained: it is positive and clears the denominators of the form. -/
theorem formDenominator_mem :
    C.formDenominator ∈
      {n : ℕ | 0 < n ∧ ∀ x y : I → ℤ, ∃ m : ℤ, n * C.weightForm x y = m} := by
  refine Nat.sInf_mem ?_
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = C.index * ((⨅ i, C.d i : ℕ) : ℤ) := ⟨_, rfl⟩
  have hw : ∀ x y : I → ℤ, C.weightForm x y = (C.scaledWeightForm x y : ℚ) / (z : ℚ) := by
    intro x y
    rw [weightForm, hz]
    push_cast
    rfl
  by_cases h : z = 0
  · exact ⟨1, one_pos, fun x y => ⟨0, by rw [hw, h]; simp⟩⟩
  · have hq : (z : ℚ) ≠ 0 := by exact_mod_cast h
    refine ⟨z.natAbs, Int.natAbs_pos.2 h, fun x y => ?_⟩
    rcases Int.natAbs_eq z with he | he
    · refine ⟨C.scaledWeightForm x y, ?_⟩
      have hn : ((z.natAbs : ℕ) : ℚ) = (z : ℚ) := by
        rw [← Int.cast_natCast, ← he]
      rw [hn, hw]
      field_simp
    · refine ⟨-C.scaledWeightForm x y, ?_⟩
      have hn : ((z.natAbs : ℕ) : ℚ) = -(z : ℚ) := by
        rw [← Int.cast_natCast, ← neg_eq_iff_eq_neg.2 he, Int.cast_neg]
      rw [hn, hw]
      push_cast
      field_simp

/-- The denominator is positive. -/
theorem formDenominator_pos : 0 < C.formDenominator :=
  C.formDenominator_mem.1

/-- The denominator times a value of the form on weights is an integer. -/
theorem exists_formDenominator_mul_weightForm (x y : I → ℤ) :
    ∃ m : ℤ, (C.formDenominator : ℚ) * C.weightForm x y = m :=
  C.formDenominator_mem.2 x y

/-- The denominator divides every integer that clears the denominators of the form. -/
theorem formDenominator_dvd {n : ℕ}
    (hn : ∀ x y : I → ℤ, ∃ m : ℤ, (n : ℚ) * C.weightForm x y = m) : C.formDenominator ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact dvd_zero _
  set L := C.formDenominator with hL
  have hg : Nat.gcd L n ∈
      {n : ℕ | 0 < n ∧ ∀ x y : I → ℤ, ∃ m : ℤ, n * C.weightForm x y = m} := by
    refine ⟨Nat.gcd_pos_of_pos_right _ hpos, fun x y => ?_⟩
    obtain ⟨a, ha⟩ := C.exists_formDenominator_mul_weightForm x y
    obtain ⟨b, hb⟩ := hn x y
    refine ⟨Nat.gcdA L n * a + Nat.gcdB L n * b, ?_⟩
    have hbez := congrArg (Int.cast : ℤ → ℚ) (Nat.gcd_eq_gcd_ab L n)
    push_cast at hbez ⊢
    rw [hbez, ← ha, ← hb]
    ring
  have hle : L ≤ Nat.gcd L n := Nat.sInf_le hg
  have hdvd : Nat.gcd L n ∣ L := Nat.gcd_dvd_left L n
  have heq : Nat.gcd L n = L :=
    le_antisymm (Nat.le_of_dvd C.formDenominator_pos hdvd) hle
  rw [← heq]
  exact Nat.gcd_dvd_right L n

/-- If the least symmetrizer divides all symmetrizers, as it does for the datum of a simple Lie
algebra, the denominator divides the determinant of the Cartan matrix, the index of the root
lattice in the weight lattice. -/
theorem formDenominator_dvd_index (hd : ∀ i, (⨅ j, C.d j) ∣ C.d i) :
    C.formDenominator ∣ C.index.natAbs := by
  refine C.formDenominator_dvd fun x y => ?_
  have hdiv : ((⨅ j, C.d j : ℕ) : ℤ) ∣ C.scaledWeightForm x y := by
    rw [scaledWeightForm_eq_sum]
    refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => ?_
    have : ((⨅ j, C.d j : ℕ) : ℤ) ∣ (C.d i : ℤ) := by exact_mod_cast hd i
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_right this _) _) _
  obtain ⟨c, hc⟩ := hdiv
  by_cases hm : ((⨅ j, C.d j : ℕ) : ℚ) = 0
  · exact ⟨0, by simp [weightForm, hm]⟩
  by_cases h : (C.index : ℚ) = 0
  · exact ⟨0, by simp [weightForm, h]⟩
  have hcast : (C.scaledWeightForm x y : ℚ) = ((⨅ j, C.d j : ℕ) : ℚ) * c := by
    rw [hc]
    push_cast
    ring
  rcases Int.natAbs_eq C.index with he | he
  · refine ⟨c, ?_⟩
    have hn : ((C.index.natAbs : ℕ) : ℚ) = (C.index : ℚ) := by
      rw [← Int.cast_natCast, ← he]
    rw [hn, weightForm, hcast]
    field_simp
  · refine ⟨-c, ?_⟩
    have hn : ((C.index.natAbs : ℕ) : ℚ) = -(C.index : ℚ) := by
      rw [← Int.cast_natCast, ← neg_eq_iff_eq_neg.2 he, Int.cast_neg]
    rw [hn, weightForm, hcast]
    push_cast
    field_simp

/-- The value of the denominator: it is `n` when `n` clears the denominators of the form and
no smaller positive integer does. -/
theorem formDenominator_eq {n : ℕ} (hn : 0 < n)
    (h1 : ∀ x y : I → ℤ, ∃ m : ℤ, (n : ℚ) * C.weightForm x y = m)
    (h2 : ∀ k : ℕ, 0 < k → k < n → ∃ x y : I → ℤ, ∀ m : ℤ, (k : ℚ) * C.weightForm x y ≠ m) :
    C.formDenominator = n := by
  refine le_antisymm (Nat.sInf_le ⟨hn, h1⟩) ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, y, hxy⟩ := h2 _ C.formDenominator_pos hlt
  obtain ⟨m, hm⟩ := C.exists_formDenominator_mul_weightForm x y
  exact hxy m hm

/-- The denominator is `1` exactly when all values of the form on weights are integers. -/
theorem formDenominator_eq_one_iff :
    C.formDenominator = 1 ↔ ∀ x y : I → ℤ, ∃ m : ℤ, C.weightForm x y = m := by
  constructor
  · intro h x y
    obtain ⟨m, hm⟩ := C.exists_formDenominator_mul_weightForm x y
    exact ⟨m, by rw [← hm, h, Nat.cast_one, one_mul]⟩
  · intro h
    refine C.formDenominator_eq one_pos (fun x y => ?_) fun k hk hk1 => by omega
    obtain ⟨m, hm⟩ := h x y
    exact ⟨m, by rw [Nat.cast_one, one_mul, hm]⟩

/-- **The value outside finite type.** For a datum with a singular Cartan matrix the form on
weights is zero and the denominator is `1`. -/
theorem formDenominator_eq_one_of_index_eq_zero (h : C.index = 0) : C.formDenominator = 1 :=
  C.formDenominator_eq_one_iff.2 fun x y => ⟨0, by simp [weightForm, h]⟩

end General

section Examples

/-- The denominator of the form of `A₁` is `2`: the fundamental weight has square length
`1 / 2`. -/
theorem formDenominator_typeA1 : (typeA 1).formDenominator = 2 := by
  have hw : ∀ x y : Fin 1 → ℤ, (typeA 1).weightForm x y = (x 0 : ℚ) * y 0 / 2 := by
    intro x y
    have hc : (typeA 1).cartan = !![2] := by decide
    have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
    have hs : (typeA 1).scaledWeightForm x y = x 0 * y 0 := by
      simp [scaledWeightForm_eq_sum, hc, hd, Matrix.adjugate_fin_one]
    have hi : (typeA 1).index = 2 := by simp [index, hc]
    rw [(typeA 1).weightForm_eq_div ⟨0, rfl⟩, hs, hi]
    push_cast
    ring
  refine (typeA 1).formDenominator_eq two_pos (fun x y => ⟨x 0 * y 0, ?_⟩) fun k hk hk2 => ?_
  · rw [hw]
    push_cast
    ring
  · obtain rfl : k = 1 := by omega
    refine ⟨![1], ![1], fun m hm => ?_⟩
    rw [hw] at hm
    have h : (2 * m : ℤ) = 1 := by
      have : ((2 * m : ℤ) : ℚ) = 1 := by
        push_cast
        simp at hm
        linarith
      exact_mod_cast this
    omega

/-- **Independence of the scale of the symmetrizers.** The datum of type `A₁` with symmetrizer
`2` has the denominator `2` of the datum with symmetrizer `1`; for the form of the datum itself,
in which the simple root has square length `4`, the denominator would be `1`. -/
theorem formDenominator_scaledA1 : scaledA1.formDenominator = 2 := by
  have hw : ∀ x y : Fin 1 → ℤ, scaledA1.weightForm x y = (x 0 : ℚ) * y 0 / 2 := by
    intro x y
    have hc : scaledA1.cartan = !![2] := rfl
    have hd : ∀ i, scaledA1.d i = 2 := fun i => by fin_cases i; rfl
    have hm : ⨅ i, scaledA1.d i = 2 :=
      le_antisymm (scaledA1.iInf_d_le 0) (le_ciInf fun j => (hd j).ge)
    have hs : scaledA1.scaledWeightForm x y = 2 * (x 0 * y 0) := by
      simp [scaledWeightForm_eq_sum, hc, hd, Matrix.adjugate_fin_one]
      ring
    have hi : scaledA1.index = 2 := by simp [index, hc]
    rw [weightForm, hs, hi, hm]
    push_cast
    ring
  refine scaledA1.formDenominator_eq two_pos (fun x y => ⟨x 0 * y 0, ?_⟩) fun k hk hk2 => ?_
  · rw [hw]
    push_cast
    ring
  · obtain rfl : k = 1 := by omega
    refine ⟨![1], ![1], fun m hm => ?_⟩
    rw [hw] at hm
    have h : (2 * m : ℤ) = 1 := by
      have : ((2 * m : ℤ) : ℚ) = 1 := by
        push_cast
        simp at hm
        linarith
      exact_mod_cast this
    omega

/-- The denominator of the form of `A₂` is `3`: the Gram matrix of the fundamental weights is
`(2, 1; 1, 2) / 3`. -/
theorem formDenominator_typeA2 : (typeA 2).formDenominator = 3 := by
  have hw : ∀ x y : Fin 2 → ℤ, (typeA 2).weightForm x y =
      (2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 : ℚ) / 3 := by
    intro x y
    have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
    have hd : ∀ i, (typeA 2).d i = 1 := fun _ => rfl
    have hs : (typeA 2).scaledWeightForm x y =
        2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 := by
      simp [scaledWeightForm_eq_sum, hc, hd, Matrix.adjugate_fin_two, Fin.sum_univ_two]
      ring
    have hi : (typeA 2).index = 3 := by simp [index, hc, Matrix.det_fin_two]
    rw [(typeA 2).weightForm_eq_div ⟨0, rfl⟩, hs, hi]
    push_cast
    ring
  refine (typeA 2).formDenominator_eq (by norm_num)
    (fun x y => ⟨2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1, ?_⟩) fun k hk hk3 => ?_
  · rw [hw]
    push_cast
    ring
  · refine ⟨![1, 0], ![1, 0], fun m hm => ?_⟩
    rw [hw] at hm
    have h : (3 * m : ℤ) = 2 * k := by
      have : ((3 * m : ℤ) : ℚ) = ((2 * k : ℕ) : ℚ) := by
        push_cast
        simp at hm
        linarith
      exact_mod_cast this
    omega

/-- The denominator of the form of `A₃` is `4`: the first fundamental weight has square length
`3 / 4`. -/
theorem formDenominator_typeA3 : (typeA 3).formDenominator = 4 := by
  have hw : ∀ x y : Fin 3 → ℤ, (typeA 3).weightForm x y =
      (3 * x 0 * y 0 + 2 * x 0 * y 1 + x 0 * y 2 + 2 * x 1 * y 0 + 4 * x 1 * y 1 +
        2 * x 1 * y 2 + x 2 * y 0 + 2 * x 2 * y 1 + 3 * x 2 * y 2 : ℚ) / 4 := by
    intro x y
    have hc : (typeA 3).cartan = !![2, -1, 0; -1, 2, -1; 0, -1, 2] := by decide
    have hd : ∀ i, (typeA 3).d i = 1 := fun _ => rfl
    have hs : (typeA 3).scaledWeightForm x y =
        3 * x 0 * y 0 + 2 * x 0 * y 1 + x 0 * y 2 + 2 * x 1 * y 0 + 4 * x 1 * y 1 +
          2 * x 1 * y 2 + x 2 * y 0 + 2 * x 2 * y 1 + 3 * x 2 * y 2 := by
      simp [scaledWeightForm_eq_sum, hc, hd, Matrix.adjugate_fin_three, Fin.sum_univ_three]
      ring
    have hi : (typeA 3).index = 4 := by simp [index, hc, Matrix.det_fin_three]
    rw [(typeA 3).weightForm_eq_div ⟨0, rfl⟩, hs, hi]
    push_cast
    ring
  refine (typeA 3).formDenominator_eq (by norm_num)
    (fun x y => ⟨3 * x 0 * y 0 + 2 * x 0 * y 1 + x 0 * y 2 + 2 * x 1 * y 0 + 4 * x 1 * y 1 +
      2 * x 1 * y 2 + x 2 * y 0 + 2 * x 2 * y 1 + 3 * x 2 * y 2, ?_⟩) fun k hk hk4 => ?_
  · rw [hw]
    push_cast
    ring
  · refine ⟨![1, 0, 0], ![1, 0, 0], fun m hm => ?_⟩
    rw [hw] at hm
    have h : (4 * m : ℤ) = 3 * k := by
      have : ((4 * m : ℤ) : ℚ) = ((3 * k : ℕ) : ℚ) := by
        push_cast
        simp at hm
        linarith
      exact_mod_cast this
    omega

/-- The denominator of the form of `B₂` is `1`: with the first simple root short, the Gram
matrix of the fundamental weights is `(1, 1; 1, 2)`. -/
theorem formDenominator_typeB2 : typeB2.formDenominator = 1 := by
  refine typeB2.formDenominator_eq_one_iff.2 fun x y =>
    ⟨x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1, ?_⟩
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : typeB2.d = ![1, 2] := rfl
  have hs : typeB2.scaledWeightForm x y =
      2 * x 0 * y 0 + 2 * x 0 * y 1 + 2 * x 1 * y 0 + 4 * x 1 * y 1 := by
    simp [scaledWeightForm_eq_sum, hc, hd, Matrix.adjugate_fin_two, Fin.sum_univ_two]
    ring
  have hi : typeB2.index = 2 := by simp [index, hc, Matrix.det_fin_two]
  rw [typeB2.weightForm_eq_div ⟨0, rfl⟩, hs, hi]
  push_cast
  ring

/-- The denominator of the form of `G₂` is `1`: with the first simple root short, the Gram
matrix of the fundamental weights is `(2, 3; 3, 6)`. -/
theorem formDenominator_typeG2 : typeG2.formDenominator = 1 := by
  refine typeG2.formDenominator_eq_one_iff.2 fun x y =>
    ⟨2 * x 0 * y 0 + 3 * x 0 * y 1 + 3 * x 1 * y 0 + 6 * x 1 * y 1, ?_⟩
  have hc : typeG2.cartan = !![2, -3; -1, 2] := rfl
  have hd : typeG2.d = ![1, 3] := rfl
  have hs : typeG2.scaledWeightForm x y =
      2 * x 0 * y 0 + 3 * x 0 * y 1 + 3 * x 1 * y 0 + 6 * x 1 * y 1 := by
    simp [scaledWeightForm_eq_sum, hc, hd, Matrix.adjugate_fin_two, Fin.sum_univ_two]
    ring
  have hi : typeG2.index = 1 := by simp [index, hc, Matrix.det_fin_two]
  rw [typeG2.weightForm_eq_div ⟨0, rfl⟩, hs, hi]
  push_cast
  ring

/-- **Odd rank in type `B`.** The denominator of the form of `B₃` is `2`, the entry of
`B_{2n+1}` in the table of the source, where `B₂` has `1`: the fundamental weight of the short
simple root has square length `3 / 2`. -/
theorem formDenominator_typeB3 : Witness.typeB3.formDenominator = 2 := by
  have hw : ∀ x y : Fin 3 → ℤ, Witness.typeB3.weightForm x y =
      (4 * x 0 * y 0 + 4 * x 0 * y 1 + 2 * x 0 * y 2 + 4 * x 1 * y 0 + 8 * x 1 * y 1 +
        4 * x 1 * y 2 + 2 * x 2 * y 0 + 4 * x 2 * y 1 + 3 * x 2 * y 2 : ℚ) / 2 := by
    intro x y
    have hc : Witness.typeB3.cartan = !![2, -1, 0; -1, 2, -1; 0, -2, 2] := rfl
    have hd : Witness.typeB3.d = ![2, 2, 1] := rfl
    have hs : Witness.typeB3.scaledWeightForm x y =
        4 * x 0 * y 0 + 4 * x 0 * y 1 + 2 * x 0 * y 2 + 4 * x 1 * y 0 + 8 * x 1 * y 1 +
          4 * x 1 * y 2 + 2 * x 2 * y 0 + 4 * x 2 * y 1 + 3 * x 2 * y 2 := by
      simp [scaledWeightForm_eq_sum, hc, hd, Matrix.adjugate_fin_three, Fin.sum_univ_three]
      ring
    have hi : Witness.typeB3.index = 2 := by simp [index, hc, Matrix.det_fin_three]
    rw [Witness.typeB3.weightForm_eq_div ⟨2, rfl⟩, hs, hi]
    push_cast
    ring
  refine Witness.typeB3.formDenominator_eq two_pos
    (fun x y => ⟨4 * x 0 * y 0 + 4 * x 0 * y 1 + 2 * x 0 * y 2 + 4 * x 1 * y 0 +
      8 * x 1 * y 1 + 4 * x 1 * y 2 + 2 * x 2 * y 0 + 4 * x 2 * y 1 + 3 * x 2 * y 2, ?_⟩)
    fun k hk hk2 => ?_
  · rw [hw]
    push_cast
    ring
  · obtain rfl : k = 1 := by omega
    refine ⟨![0, 0, 1], ![0, 0, 1], fun m hm => ?_⟩
    rw [hw] at hm
    have h : (2 * m : ℤ) = 3 := by
      have : ((2 * m : ℤ) : ℚ) = 3 := by
        push_cast
        simp at hm
        linarith
      exact_mod_cast this
    omega

/-- **The transposed datum.** The denominator of the form of `C₃`, whose Cartan matrix is the
transpose of that of `B₃`, is `1`, the entry of `C_n` in the table of the source: the Gram
matrix of the fundamental weights is `(1, 1, 1; 1, 2, 2; 1, 2, 3)`. -/
theorem formDenominator_typeC3 : Witness.typeC3.formDenominator = 1 := by
  refine Witness.typeC3.formDenominator_eq_one_iff.2 fun x y =>
    ⟨x 0 * y 0 + x 0 * y 1 + x 0 * y 2 + x 1 * y 0 + 2 * x 1 * y 1 + 2 * x 1 * y 2 +
      x 2 * y 0 + 2 * x 2 * y 1 + 3 * x 2 * y 2, ?_⟩
  have hc : Witness.typeC3.cartan = !![2, -1, 0; -1, 2, -2; 0, -1, 2] := rfl
  have hd : Witness.typeC3.d = ![1, 1, 2] := rfl
  have hs : Witness.typeC3.scaledWeightForm x y =
      2 * x 0 * y 0 + 2 * x 0 * y 1 + 2 * x 0 * y 2 + 2 * x 1 * y 0 + 4 * x 1 * y 1 +
        4 * x 1 * y 2 + 2 * x 2 * y 0 + 4 * x 2 * y 1 + 6 * x 2 * y 2 := by
    simp [scaledWeightForm_eq_sum, hc, hd, Matrix.adjugate_fin_three, Fin.sum_univ_three]
    ring
  have hi : Witness.typeC3.index = 2 := by simp [index, hc, Matrix.det_fin_three]
  rw [Witness.typeC3.weightForm_eq_div ⟨0, rfl⟩, hs, hi]
  push_cast
  ring

/-- **Even rank in type `D`.** The denominator of the form of `D₄` is `2`, the entry of `D_{2n}` in
the table of the source. All weights have an integral square length; the denominator comes from
the products of two different ones, as of the fundamental weights of two legs of the diagram. -/
theorem formDenominator_typeD4 : typeD4.formDenominator = 2 := by
  have hw : ∀ x y : Fin 4 → ℤ, typeD4.weightForm x y =
      ((2 * x 0 * y 0 + 2 * x 0 * y 1 + x 0 * y 2 + x 0 * y 3 + 2 * x 1 * y 0 + 4 * x 1 * y 1 +
        2 * x 1 * y 2 + 2 * x 1 * y 3 + x 2 * y 0 + 2 * x 2 * y 1 + 2 * x 2 * y 2 + x 2 * y 3 +
        x 3 * y 0 + 2 * x 3 * y 1 + x 3 * y 2 + 2 * x 3 * y 3 : ℤ) : ℚ) / 2 := by
    intro x y
    have hc : typeD4.cartan.adjugate = !![4, 4, 2, 2; 4, 8, 4, 4; 2, 4, 4, 2; 2, 4, 2, 4] := by
      decide +kernel
    have hd : ∀ i, typeD4.d i = 1 := fun _ => rfl
    rw [typeD4.weightForm_eq_div ⟨0, rfl⟩, typeD4_index, scaledWeightForm_eq_sum]
    simp [hc, hd, Fin.sum_univ_four]
    ring
  refine typeD4.formDenominator_eq two_pos
    (fun x y => ⟨_, by rw [hw]; exact mul_div_cancel₀ _ two_ne_zero⟩) fun k hk hk2 => ?_
  obtain rfl : k = 1 := by omega
  refine ⟨![1, 0, 0, 0], ![0, 0, 1, 0], fun m hm => ?_⟩
  rw [hw] at hm
  have h : (2 * m : ℤ) = 1 := by
    have : ((2 * m : ℤ) : ℚ) = 1 := by
      push_cast
      simp at hm
      linarith
    exact_mod_cast this
  omega

/-- The Cartan matrix of the affine datum `A₁⁽¹⁾` is singular, the form on weights is zero, and
the denominator is `1`. -/
theorem formDenominator_affineA1 : affineA1.formDenominator = 1 := by
  refine affineA1.formDenominator_eq_one_iff.2 fun x y => ⟨0, ?_⟩
  have hc : affineA1.cartan = !![2, -2; -2, 2] := rfl
  have hi : affineA1.index = 0 := by simp [index, hc, Matrix.det_fin_two]
  simp [weightForm, hi]

/-- In the types `A₁`, `A₂`, `B₂`, `G₂` the denominator divides the determinant of the Cartan
matrix, which is `2`, `3`, `2`, `1`; in type `B₂` it is smaller. -/
theorem formDenominator_dvd_index_examples :
    (typeA 1).formDenominator ∣ (typeA 1).index.natAbs ∧
      (typeA 2).formDenominator ∣ (typeA 2).index.natAbs ∧
      typeB2.formDenominator ∣ typeB2.index.natAbs ∧
      typeB2.formDenominator < typeB2.index.natAbs ∧
      typeG2.formDenominator ∣ typeG2.index.natAbs := by
  have h1 : (typeA 1).index = 2 := by
    have hc : (typeA 1).cartan = !![2] := by decide
    simp [index, hc]
  have h2 : (typeA 2).index = 3 := by
    have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
    simp [index, hc, Matrix.det_fin_two]
  have h3 : typeB2.index = 2 := by
    have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
    simp [index, hc, Matrix.det_fin_two]
  rw [formDenominator_typeA1, formDenominator_typeA2, formDenominator_typeB2,
    formDenominator_typeG2, h1, h2, h3]
  decide

end Examples

end CartanDatum

end QuantumGroup
