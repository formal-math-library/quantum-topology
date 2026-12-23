import Canon.Topology.Knot.Braid.Burau

namespace BraidGroup

/-- On the printed range the value of `lkbBasis` is the printed basis vector. The source indexes
its basis vectors by pairs of indices in its range. For 0-based natural indices `a < b < n`,
`lkbBasis R a b` is the standard basis vector `Finsupp.single (a, b) 1` of the free module on
`LKBIndex n`, the printed `e_{a+1,b+1}`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 18,
unnumbered within exercise. -/
theorem lkbBasis_of_lt (R : Type*) [CommRing R] {n a b : ℕ} (hab : a < b) (hb : b < n) :
    lkbBasis (n := n) R a b =
      Finsupp.single (⟨(⟨a, hab.trans hb⟩, ⟨b, hb⟩), hab⟩ : LKBIndex n) (1 : R) := by
  rw [lkbBasis, dif_pos ⟨hab, hb⟩]

/-- Off the printed range `lkbBasis` takes its fallback value `0`. The source prints basis vectors
only for indices in its range. When the 0-based natural indices fail `a < b < n`,
`lkbBasis R a b` is `0`, which the source does not print.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 18,
unnumbered within exercise. -/
theorem lkbBasis_of_not_lt (R : Type*) [CommRing R] {n a b : ℕ} (h : ¬(a < b ∧ b < n)) :
    lkbBasis (n := n) R a b = 0 := by
  rw [lkbBasis, dif_neg h]

/-- For `k < n - 1` and `i < j < n` every basis vector called in `lkbImage` is in range. In each
of the seven cases each `lkbBasis R a b` takes its `Finsupp.single` branch, so `lkbImage` equals
the same seven cases written with the standard basis vectors `Finsupp.single (a, b) 1`, and the
fallback `0` is never reached. In the last case, `k = j`, the call at `(i, j + 1)` is in range
because `j + 1 = k + 1 < n`. Only the range is compared, not the coefficients: the source writes
all seven cases with its printed basis vectors `e_{i,j}`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 18,
unnumbered within exercise. -/
theorem lkbImage_eq_single_of_lt {R : Type*} [CommRing R] {n : ℕ} (q t : R) {k i j : ℕ}
    (hk : k < n - 1) (hij : i < j) (hj : j < n) :
    let s := fun (a b : ℕ) (hab : a < b) (hb : b < n) =>
      Finsupp.single (⟨(⟨a, hab.trans hb⟩, ⟨b, hb⟩), hab⟩ : LKBIndex n) (1 : R)
    lkbImage (n := n) q t k i j =
      if h1 : k + 1 < i ∨ j < k then s i j hij hj
      else if h2 : k + 1 = i then s (i - 1) j (by omega) hj + (1 - q) • s i j hij hj
      else if h3 : k = i ∧ k + 1 < j then
        (t * q * (q - 1)) • s i (i + 1) (by omega) (by omega) + q • s (i + 1) j (by omega) hj
      else if h4 : k = i then (t * q ^ 2) • s i j hij hj
      else if h5 : k + 1 < j then
        s i j hij hj + (t * q ^ (k - i) * (q - 1) ^ 2) • s k (k + 1) (by omega) (by omega)
      else if h6 : k + 1 = j then
        s i (j - 1) (by omega) (by omega) + (t * q ^ (j - i) * (q - 1)) • s (j - 1) j (by omega) hj
      else (1 - q) • s i j hij hj + q • s i (j + 1) (by omega) (by omega) := by
  intro s
  simp only [lkbImage, s]
  split_ifs <;> simp only [lkbBasis] <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- `lkbGenerator` respects the range. For `k < n - 1` (as the type `Fin (n - 1)` gives) and
`i < j < n`, the generator matrix sends the basis vector `lkbBasis R i j`, the printed
`e_{i+1,j+1}`, to `lkbImage q t k i j`, the source's image of that basis vector under `σ_{k+1}`.
By `lkbImage_eq_single_of_lt` that image is written with in-range basis vectors only.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 18,
unnumbered within exercise. -/
theorem lkbGenerator_lkbBasis {R : Type*} [CommRing R] {n : ℕ} (q t : R) (k : Fin (n - 1))
    {i j : ℕ} (hij : i < j) (hj : j < n) :
    lkbGenerator q t k (lkbBasis R i j) = lkbImage (n := n) q t k.val i j := by
  rw [lkbBasis_of_lt R hij hj, lkbGenerator, Finsupp.linearCombination_single, one_smul]

/-- The case `k = j` of the range check. This is the last of the source's seven cases, and its
image `(1 - q) e_{i,j} + q e_{i,j+1}` uses a basis vector with second index `j + 1`. When
`k < n - 1`, `i < j < n` and `k = j`, that index is still below `n`, so `e_{i,j+1}` is one of the
printed basis vectors, and `lkbImage` is `(1 - q) • e_{i,j} + q • e_{i,j+1}` with both basis
vectors in range.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 18,
unnumbered within exercise. -/
theorem lkbImage_of_eq_right {R : Type*} [CommRing R] {n : ℕ} (q t : R) {k i j : ℕ}
    (hk : k < n - 1) (hij : i < j) (hj : j < n) (hkj : k = j) :
    ∃ hj1 : j + 1 < n, lkbImage (n := n) q t k i j =
      (1 - q) • Finsupp.single (⟨(⟨i, hij.trans hj⟩, ⟨j, hj⟩), hij⟩ : LKBIndex n) (1 : R) +
        q • Finsupp.single (⟨(⟨i, by omega⟩, ⟨j + 1, hj1⟩), by simp only [Fin.mk_lt_mk]; omega⟩ :
          LKBIndex n) (1 : R) := by
  refine ⟨by omega, ?_⟩
  rw [lkbImage_eq_single_of_lt q t hk hij hj]
  subst hkj
  simp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
    dif_neg (by omega), dif_neg (by omega)]

end BraidGroup
