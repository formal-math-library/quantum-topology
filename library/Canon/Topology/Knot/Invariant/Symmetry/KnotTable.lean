import Canon.Topology.Knot.Invariant.Symmetry

open Set Function Matrix

/-- Auxiliary: a knot table (specification of a census): `knot c n` (`c_n`, `1 ≤ n ≤ count c`)
lists, once each up to inverse and mirror image, the prime knots of crossing number `c`, with the
unknot as `0_1`. The order within a row is not fixed: `knot 5 2` need not be the printed `5_2`.
See more: Gukov, Three-dimensional quantum gravity, Chern–Simons theory, and the A-polynomial,
Fig. 4 caption.
Catalogue: qt-not-rolfsen-style-knot-table-notation. -/
structure KnotTable where
  /-- The number of table entries with `c` crossings. -/
  count : ℕ → ℕ
  /-- The entry `c_n`. -/
  knot : ℕ → ℕ → KnotType
  crossingNumber_knot : ∀ c, ∀ n ∈ Icc 1 (count c),
    (⨅ (D : KnotDiagram) (_ : D.IsDiagramOf (knot c n)), D.over.encard) = c
  isPrime_knot : ∀ c, ∀ n ∈ Icc 1 (count c), (knot c n).IsPrime ∨ knot c n = .unknot
  exists_knot : ∀ (K : KnotType) (c : ℕ), K.IsPrime ∨ K = .unknot →
    (⨅ (D : KnotDiagram) (_ : D.IsDiagramOf K), D.over.encard) = c →
    ∃ n ∈ Icc 1 (count c), K.IsSymmetryRelated (knot c n)
  eq_of_related : ∀ c, ∀ n ∈ Icc 1 (count c), ∀ m ∈ Icc 1 (count c),
    (knot c n).IsSymmetryRelated (knot c m) → n = m

/-- A standard knot table (specification of a census): a `KnotTable`, so prime knots only, the
unknot as `0_1`, mirror image and reversal identified (the handedness of `3_1` is not fixed), one
row for every crossing number `c`, also beyond 10; and for each of its entries `5_2` and `6_1`
there is a twist knot `K_p` to which that entry is symmetry-related (see Fig. 4).
Not claimed: the sign of `p`; the order of `6_2`, `6_3` and of rows from 7 on; `2 ≤ count 5` or
`1 ≤ count 6`.
See more: Gukov, Three-dimensional quantum gravity, Chern–Simons theory, and the A-polynomial,
Fig. 4 caption.
Catalogue: qt-not-rolfsen-style-knot-table-notation. -/
structure StandardKnotTable extends KnotTable where
  /-- The entry `5_2` is symmetry-related to a twist knot. -/
  knot_five_two : ∃ p : ℤ, ∃ K : KnotType, (∃ D : KnotDiagram, D.IsDiagramOf K ∧
    D.HasGaussCode (twistKnotGaussCode p) {0, 2 * p.natAbs + 1}) ∧ (knot 5 2).IsSymmetryRelated K
  /-- The entry `6_1` is symmetry-related to a twist knot. -/
  knot_six_one : ∃ p : ℤ, ∃ K : KnotType, (∃ D : KnotDiagram, D.IsDiagramOf K ∧
    D.HasGaussCode (twistKnotGaussCode p) {0, 2 * p.natAbs + 1}) ∧ (knot 6 1).IsSymmetryRelated K
