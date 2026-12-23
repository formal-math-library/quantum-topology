/-
Tests for the roots of the exceptional Lie superalgebras in coordinates.
-/
import Canon.Published2.ExceptionalRoots
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Finite.G2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Tests for the roots of the exceptional Lie superalgebras

The roots in frames of numbers.  The roots of the summand `G₂` of `G(3)` are those of Mathlib's root
systems of type `G₂`.  The distinguished simple roots are roots, each root is a sum of simple roots
or the negative of such a sum, and the invariant form has the Cartan matrices of `G(3)` and `F(4)`
on them; the odd roots are isotropic, except `±d` in `G(3)`.
-/

namespace Published2.ExceptionalRootsSanity

open ClassicalRoots ExceptionalRoots Set

/-- A property of one of the two signs. -/
private theorem exists_sign {P : ℤˣ → Prop} : (∃ s, P s) ↔ P 1 ∨ P (-1) :=
  ⟨fun ⟨s, hs⟩ => by rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hs],
    fun h => h.elim (fun h => ⟨1, h⟩) fun h => ⟨-1, h⟩⟩

/-! ### The Lie superalgebra `G(3)` -/

/-- Value. The even roots of `G(3)` for the numbers `1`, `3`, `-4` and `50`. -/
theorem gThreeEven_value : gThreeEven ![(1 : ℤ), 3, -4] 50 =
    {1, -1, 3, -3, 4, -4, 2, -2, 5, -5, 7, -7, 100, -100} := by
  ext x
  simp [gThreeEven, typeA, Fin.exists_fin_succ, exists_sign, Units.smul_def]
  omega

/-- Value. The odd roots of `G(3)` for the numbers `1`, `3`, `-4` and `50`. -/
theorem gThreeOdd_value : gThreeOdd ![(1 : ℤ), 3, -4] 50 =
    {50, -50, 51, -51, 49, -49, 53, -53, 47, -47, 54, -54, 46, -46} := by
  ext x
  simp [gThreeOdd, Fin.exists_fin_succ, exists_sign, Units.smul_def]
  omega

/-- Value. The distinguished simple roots of `G(3)` for the numbers `1`, `3`, `-4` and `50`. -/
theorem gThreeSimple_value : gThreeSimple ![(1 : ℤ), 3, -4] 50 = ![51, 3, -7] := by
  simp [gThreeSimple]

section GThree

variable {M : Type*} [AddCommGroup M]

private theorem gThreeEven_eq (e : Fin 3 → M) (d : M) : gThreeEven e d =
    {e 0, -e 0, e 1, -e 1, e 2, -e 2, e 0 - e 1, e 0 - e 2, e 1 - e 0, e 1 - e 2, e 2 - e 0,
      e 2 - e 1} ∪ {2 • d, -(2 • d)} := by
  ext x
  simp [gThreeEven, typeA, Fin.exists_fin_succ, exists_sign]
  tauto

private theorem gThreeOdd_eq (e : Fin 3 → M) (d : M) : gThreeOdd e d =
    {d, -d, e 0 + d, e 0 - d, -e 0 + d, -e 0 - d, e 1 + d, e 1 - d, -e 1 + d, -e 1 - d,
      e 2 + d, e 2 - d, -e 2 + d, -e 2 - d} := by
  ext x
  simp [gThreeOdd, Fin.exists_fin_succ, exists_sign, sub_eq_add_neg]
  tauto

/-- Value. The roots of the summand `G₂` are the roots of Mathlib's root systems of type `G₂`: for a
short simple root `a` and a long simple root `b` the three vectors are `a`, `a + b` and
`-(2a + b)`. -/
theorem gThreeEven_eq_range_root {ι R N : Type*} [Finite ι] [CommRing R] [IsDomain R] [CharZero R]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [P.EmbeddedG2]
    [P.IsIrreducible] (d : M) :
    gThreeEven ![RootPairing.EmbeddedG2.shortRoot P, RootPairing.EmbeddedG2.shortAddLongRoot P,
      -RootPairing.EmbeddedG2.twoShortAddLongRoot P] d = range P.root ∪ {2 • d, -(2 • d)} := by
  classical
  rw [gThreeEven_eq]
  congr 1
  trans {x | x ∈ RootPairing.EmbeddedG2.allRoots P}
  · have h1 := RootPairing.EmbeddedG2.shortAddLongRoot_eq P
    have h2 := RootPairing.EmbeddedG2.twoShortAddLongRoot_eq P
    have h3 := RootPairing.EmbeddedG2.threeShortAddLongRoot_eq P
    have h4 := RootPairing.EmbeddedG2.threeShortAddTwoLongRoot_eq P
    ext x
    simp only [Matrix.cons_val, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false, neg_neg]
    rw [h1, h2, h3, h4]
    generalize RootPairing.EmbeddedG2.shortRoot P = a
    generalize RootPairing.EmbeddedG2.longRoot P = b
    rw [show a - (a + b) = -b by abel, show a - -((2 : R) • a + b) = (3 : R) • a + b by module,
      show a + b - a = b by abel,
      show a + b - -((2 : R) • a + b) = (3 : R) • a + (2 : R) • b by module,
      show -((2 : R) • a + b) - a = -((3 : R) • a + b) by module,
      show -((2 : R) • a + b) - (a + b) = -((3 : R) • a + (2 : R) • b) by module]
    tauto
  · refine Subset.antisymm (fun x hx => RootPairing.EmbeddedG2.allRoots_subset_range_root P
      (by simpa using hx)) ?_
    rintro _ ⟨i, rfl⟩
    exact RootPairing.EmbeddedG2.mem_allRoots P i

/-- Property. The distinguished simple roots of `G(3)` form a base: each root is a sum of simple
roots or the negative of such a sum. -/
theorem gThreeSimple_base {e : Fin 3 → M} (he : e 0 + e 1 + e 2 = 0) {d x : M}
    (hx : x ∈ gThreeEven e d ∪ gThreeOdd e d) :
    ∃ c : Fin 3 → ℕ, x = ∑ i, c i • gThreeSimple e d i ∨ x = -∑ i, c i • gThreeSimple e d i := by
  obtain ⟨a, b, ha, hb⟩ : ∃ a b, e 1 = a ∧ e 2 = b := ⟨_, _, rfl, rfl⟩
  have h0 : e 0 = -(a + b) := by rw [← ha, ← hb, eq_neg_iff_add_eq_zero, ← he]; abel
  simp only [gThreeEven_eq, gThreeOdd_eq, Fin.sum_univ_three, gThreeSimple, h0, ha, hb,
    Matrix.cons_val, mem_union, mem_insert_iff, mem_singleton_iff] at hx ⊢
  rcases hx with ((h | h | h | h | h | h | h | h | h | h | h | h) | h | h) |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [⟨![0, 2, 1], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 2, 1], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 1, 0], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 1, 0], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 1, 1], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 1, 1], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 3, 1], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 3, 2], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 3, 1], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 0, 1], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 3, 2], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![0, 0, 1], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![2, 4, 2], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![2, 4, 2], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 2, 1], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 2, 1], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 0, 0], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 4, 2], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 4, 2], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 0, 0], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 3, 1], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 1, 1], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 1, 1], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 3, 1], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 3, 2], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 1, 0], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 1, 0], .inl (h.trans (by simp only [Matrix.cons_val]; module))⟩,
    ⟨![1, 3, 2], .inr (h.trans (by simp only [Matrix.cons_val]; module))⟩]
/-- Property. The distinguished simple roots of `G(3)` are roots, the first an odd one and the
others even ones. -/
theorem gThreeSimple_mem (e : Fin 3 → M) (d : M) :
    gThreeSimple e d 0 ∈ gThreeOdd e d ∧ gThreeSimple e d 1 ∈ gThreeEven e d ∧
      gThreeSimple e d 2 ∈ gThreeEven e d := by
  simp [gThreeEven_eq, gThreeOdd_eq, gThreeSimple, add_comm d]

variable {B : M →+ M →+ ℤ} {e : Fin 3 → M} {d : M}

/-- Property. The products of the distinguished simple roots of `G(3)` under its invariant form, in
which `d` has the square length `2` and the vectors `e_i` have the square length `-2`. -/
theorem gThreeSimple_form (he : ∀ i j, B (e i) (e j) = if i = j then -2 else 1) (hd : B d d = 2)
    (hed : ∀ i, B (e i) d = 0) (hde : ∀ i, B d (e i) = 0) :
    Matrix.of (fun i j => B (gThreeSimple e d i) (gThreeSimple e d j)) =
      !![0, 1, 0; 1, -2, 3; 0, 3, -6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gThreeSimple, he, hd, hed, hde]

/-- Property. The odd roots of `G(3)` other than `±d` are isotropic. -/
theorem gThreeOdd_isotropic (he : ∀ i, B (e i) (e i) = -2) (hd : B d d = 2)
    (hed : ∀ i, B (e i) d = 0) (hde : ∀ i, B d (e i) = 0) {x : M} (hx : x ∈ gThreeOdd e d) :
    x = d ∨ x = -d ∨ B x x = 0 := by
  rw [gThreeOdd_eq] at hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [h, he, hd, hed, hde]

end GThree

/-! ### The Lie superalgebra `F(4)` -/

/-- Value. The even roots of `F(4)` for the numbers `2`, `20`, `200` and `2000`. -/
theorem fFourEven_value : fFourEven ![(2 : ℤ), 20, 200] 2000 =
    {2, -2, 20, -20, 200, -200, 18, -18, 22, -22, 180, -180, 220, -220, 198, -198, 202, -202,
      2000, -2000} := by
  ext x
  simp [fFourEven, typeB, typeD, Fin.exists_fin_succ, exists_sign, Units.smul_def]
  omega

/-- Value. The odd roots of `F(4)` for the numbers `2`, `20`, `200` and `2000`. -/
theorem fFourOdd_value : fFourOdd ![(2 : ℚ), 20, 200] 2000 =
    {1111, 1109, 1091, 1089, 911, 909, 891, 889, -1111, -1109, -1091, -1089, -911, -909, -891,
      -889} := by
  ext x
  simp only [fFourOdd, Fin.sum_univ_three, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi,
    exists_sign, Units.smul_def, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  simp [← Matrix.vecCons.eq_def]
  norm_num
  tauto

/-- Value. The distinguished simple roots of `F(4)` for the numbers `2`, `20`, `200` and `2000`. -/
theorem fFourSimple_value :
    fFourSimple ![(2 : ℚ), 20, 200] 2000 = ![1111, -2, -18, -180] := by
  simp [fFourSimple, Fin.sum_univ_three]
  norm_num

section FFour

variable {M : Type*} [AddCommGroup M]

variable (e : Fin 3 → M) (d : M)

/-- The vectors `-e_i` are sums of distinguished simple roots of `F(4)`. -/
private theorem neg_mem_closure [Module ℚ M] (i : Fin 3) :
    -e i ∈ AddSubmonoid.closure (range (fFourSimple e d)) := by
  have h (i) := AddSubmonoid.subset_closure (mem_range_self (f := fFourSimple e d) i)
  have h0 : -e 0 ∈ AddSubmonoid.closure (range (fFourSimple e d)) := h 1
  have h1 : -e 1 ∈ AddSubmonoid.closure (range (fFourSimple e d)) := by
    convert add_mem h0 (h 2) using 1
    simp [fFourSimple, sub_eq_add_neg]
  have h2 : -e 2 ∈ AddSubmonoid.closure (range (fFourSimple e d)) := by
    convert add_mem h1 (h 3) using 1
    simp [fFourSimple, sub_eq_add_neg]
  fin_cases i
  exacts [h0, h1, h2]

/-- The differences `e_i - e_j` with `i < j` are sums of distinguished simple roots of `F(4)`. -/
private theorem sub_mem_closure [Module ℚ M] {i j : Fin 3} (hij : i < j) :
    e i - e j ∈ AddSubmonoid.closure (range (fFourSimple e d)) := by
  have h (i) := AddSubmonoid.subset_closure (mem_range_self (f := fFourSimple e d) i)
  fin_cases i <;> fin_cases j <;> simp at hij
  exacts [h 2, by simpa [fFourSimple] using add_mem (h 2) (h 3), h 3]

/-- Property. The distinguished simple roots of `F(4)` form a base: each root is a sum of simple
roots or the negative of such a sum. -/
theorem fFourSimple_base [Module ℚ M] {x : M} (hx : x ∈ fFourEven e d ∪ fFourOdd e d) :
    x ∈ AddSubmonoid.closure (range (fFourSimple e d)) ∨
      -x ∈ AddSubmonoid.closure (range (fFourSimple e d)) := by
  have hn := neg_mem_closure e d
  have h0 : (1 / 2 : ℚ) • (∑ i, e i + d) ∈ AddSubmonoid.closure (range (fFourSimple e d)) :=
    AddSubmonoid.subset_closure (mem_range_self (f := fFourSimple e d) 0)
  have ho (s : Fin 3 → ℤˣ) : (1 / 2 : ℚ) • (∑ i, s i • e i + d) ∈
      AddSubmonoid.closure (range (fFourSimple e d)) := by
    have h : ∑ i, (if s i = 1 then 0 else -e i) ∈
        AddSubmonoid.closure (range (fFourSimple e d)) :=
      sum_mem fun i _ => by
        split_ifs
        exacts [zero_mem _, hn i]
    convert add_mem h0 h using 1
    have hs (i) : s i • e i = e i + (2 : ℚ) • (if s i = 1 then 0 else -e i) := by
      rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
      module
    simp only [hs, Finset.sum_add_distrib, ← Finset.smul_sum]
    module
  rcases hx with ((⟨i, j, hij, s, t, rfl⟩ | ⟨i, s, rfl⟩) | ⟨s, rfl⟩) | ⟨s, t, rfl⟩
  · rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    · exact Or.inr (by simpa [add_comm] using add_mem (hn i) (hn j))
    · rcases hij.lt_or_gt with h | h
      · exact Or.inl (by simpa [← sub_eq_add_neg] using sub_mem_closure e d h)
      · exact Or.inr (by simpa [← sub_eq_add_neg] using sub_mem_closure e d h)
    · rcases hij.lt_or_gt with h | h
      · exact Or.inr (by simpa [add_comm, ← sub_eq_add_neg] using sub_mem_closure e d h)
      · exact Or.inl (by simpa [add_comm, ← sub_eq_add_neg] using sub_mem_closure e d h)
    · exact Or.inl (by simpa using add_mem (hn i) (hn j))
  · rcases Int.units_eq_one_or s with rfl | rfl
    exacts [Or.inr (by simpa using hn i), Or.inl (by simpa using hn i)]
  · have hd : d ∈ AddSubmonoid.closure (range (fFourSimple e d)) := by
      convert add_mem h0 (ho fun _ => -1) using 1
      simp
      module
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [Or.inl (by simpa using hd), Or.inr (by simpa using hd)]
  · rcases Int.units_eq_one_or t with rfl | rfl
    · exact Or.inl (by simpa using ho s)
    · refine Or.inr ?_
      convert ho (-s) using 1
      rw [show ∑ i, (-s) i • e i = -∑ i, s i • e i by
        simp [← Finset.sum_neg_distrib, Units.smul_def], Units.neg_smul, one_smul]
      module

/-- Property. The distinguished simple roots of `F(4)` are roots, the first an odd one and the
others even ones. -/
theorem fFourSimple_mem [Module ℚ M] : fFourSimple e d 0 ∈ fFourOdd e d ∧
    fFourSimple e d 1 ∈ fFourEven e d ∧ fFourSimple e d 2 ∈ fFourEven e d ∧
      fFourSimple e d 3 ∈ fFourEven e d :=
  ⟨⟨1, 1, by simp [fFourSimple]⟩, .inl (.inr ⟨0, -1, by simp [fFourSimple]⟩),
    .inl (.inl ⟨0, 1, by decide, 1, -1, by simp [fFourSimple, sub_eq_add_neg]⟩),
    .inl (.inl ⟨1, 2, by decide, 1, -1, by simp [fFourSimple, sub_eq_add_neg]⟩)⟩

variable {e d} [Module ℚ M] {B : LinearMap.BilinForm ℚ M}

/-- Property. The products of the distinguished simple roots of `F(4)` under its invariant form, in
which the vectors `e_i` are orthonormal and `d` has the square length `-3`. -/
theorem fFourSimple_form (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (hd : B d d = -3)
    (hed : ∀ i, B (e i) d = 0) (hde : ∀ i, B d (e i) = 0) :
    Matrix.of (fun i j => B (fFourSimple e d i) (fFourSimple e d j)) =
      !![0, -1 / 2, 0, 0; -1 / 2, 1, -1, 0; 0, -1, 2, -1; 0, 0, -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fFourSimple, Fin.sum_univ_three, he, hd, hed, hde] <;> norm_num

/-- Property. The odd roots of `F(4)` are isotropic. -/
theorem fFourOdd_isotropic (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (hd : B d d = -3)
    (hed : ∀ i, B (e i) d = 0) (hde : ∀ i, B d (e i) = 0) {x : M} (hx : x ∈ fFourOdd e d) :
    B x x = 0 := by
  obtain ⟨s, t, rfl⟩ := hx
  rcases Int.units_eq_one_or t with rfl | rfl <;>
    rcases Int.units_eq_one_or (s 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (s 1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (s 2) with h2 | h2 <;>
    simp [Fin.sum_univ_three, he, hd, hed, hde, h0, h1, h2] <;> norm_num

end FFour

end Published2.ExceptionalRootsSanity
