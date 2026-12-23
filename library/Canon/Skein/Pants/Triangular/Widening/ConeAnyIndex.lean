import Canon.Skein.Pants.Triangular

noncomputable section

namespace SkeinPantsTriangular.ConeAnyIndex

/-- Two cone vectors have the same class iff one is a positive multiple of the other.

See more: fkl-unicity, §3.5, unnumbered (p. 22, prose, proof of Theorem 3.19).
Catalogue: qt-def-projectivization-of-a-cone. -/
theorem mk_eq_mk_iff {ι : Type*} {x y : {x : ι → ℝ // 0 ≤ x ∧ x ≠ 0}} :
    ConeProjectivization.mk x = ConeProjectivization.mk y ↔ ∃ c : ℝ, 0 < c ∧ c • x.1 = y.1 := by
  refine Subtype.ext_iff.trans ?_
  exact (ray_eq_iff x.2.2 y.2.2).trans (exists_pos_left_iff_sameRay x.2.2 y.2.2).symm

/-- The `n`-th coordinate axis `eₙ` of `ℝ₊^ι`, a nonzero non-negative vector.

See more: fkl-unicity, §3.5, unnumbered (p. 22, prose, proof of Theorem 3.19).
Catalogue: qt-def-projectivization-of-a-cone. -/
def axis {ι : Type*} [DecidableEq ι] (n : ι) : {x : ι → ℝ // 0 ≤ x ∧ x ≠ 0} :=
  ⟨Pi.single n 1, Pi.single_nonneg.2 zero_le_one, fun h ↦ by simpa using congrFun h n⟩

/-- Distinct coordinate axes have distinct classes in `P(ℝ₊^ι)`.

See more: fkl-unicity, §3.5, unnumbered (p. 22, prose, proof of Theorem 3.19).
Catalogue: qt-def-projectivization-of-a-cone. -/
theorem mk_axis_ne {ι : Type*} [DecidableEq ι] {m n : ι} (hmn : m ≠ n) :
    ConeProjectivization.mk (axis m) ≠ ConeProjectivization.mk (axis n) := by
  intro h
  obtain ⟨c, -, e⟩ := mk_eq_mk_iff.1 h
  have := congrFun e n
  simp [axis, hmn.symm] at this

/-- The witness, first fact: at the index type `ℕ` the declared space `P(ℝ₊^ℕ)` has two distinct
points, the classes of the axes `e₀` and `e₁`, and its quotient map is continuous, which holds by
definition of the topology. Not degenerate: the space is neither empty nor a point.
See more: fkl-unicity, §3.5, unnumbered (p. 22, prose, proof of Theorem 3.19).
Catalogue: qt-def-projectivization-of-a-cone. -/
theorem nat_mk_axis_zero_ne_one :
    ConeProjectivization.mk (axis (0 : ℕ)) ≠ ConeProjectivization.mk (axis 1) ∧
      Continuous (@ConeProjectivization.mk ℕ) :=
  ⟨mk_axis_ne zero_ne_one, continuous_coinduced_rng⟩

/-- The witness, second fact: the index type `ℕ` is equivalent to no `Fin k`, so FKL's standing
assumption (the cone is `ℝ₊^k` for a positive integer `k`) fails of it.
See more: fkl-unicity, §3.5, unnumbered (p. 22, prose, proof of Theorem 3.19).
Catalogue: qt-def-projectivization-of-a-cone. -/
theorem nat_not_equiv_fin : ¬ ∃ k : ℕ, Nonempty (ℕ ≃ Fin k) := by
  rintro ⟨k, ⟨e⟩⟩
  have : Finite ℕ := Finite.of_equiv _ e.symm
  exact not_finite ℕ

/-- Inside the assumed case: in `P(ℝ₊²)` (`k = 2 > 0`) the two axes are distinct points.
See more: fkl-unicity, §3.5, unnumbered (p. 22, prose, proof of Theorem 3.19).
Catalogue: qt-def-projectivization-of-a-cone. -/
theorem fin_two_mk_axis_zero_ne_one :
    ConeProjectivization.mk (axis (0 : Fin 2)) ≠ ConeProjectivization.mk (axis 1) :=
  mk_axis_ne (by decide)

end SkeinPantsTriangular.ConeAnyIndex
