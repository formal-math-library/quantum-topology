/-
Lusztig's skew derivations of the two halves of a quantum group.
-/
import Canon.QuantumGroup.LusztigAlgebra

/-!
# Lusztig's skew derivations `r_i` and `r'_i`

Let `U` be the quantum group of a Cartan datum over the field of rational functions in an
indeterminate `v`.  Its positive part `U⁺` and its negative part `U⁻` are both copies of
Lusztig's algebra `f`: the generator `θ_j` of `f` stands for `E_j` in `U⁺` and for `F_j` in `U⁻`,
and `f` is graded by `ℕ[I]` with `θ_j` of degree `j`.  For each index `i` there are two linear
maps `r_i`, `r'_i` of `f`, twisted derivations for the grading, which are determined by their
product rules and their values on the powers of the generators.

## Main definition

* `QuantumGroup.LusztigAlgebraB.SkewDerivations C i`: a pair of linear maps `(r, r')` of `f`
  with the two conditions that define `r_i` and `r'_i`.  There is exactly one such pair.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

open Classical in
/-- Lusztig's skew derivations `r_i`, `r'_i` of the quantum group of a Cartan datum, for an
index `i`: two linear maps `r`, `r'` of Lusztig's algebra `f` such that, for `x` homogeneous of
degree `|x|` and `y` homogeneous of degree `|y|`,

`r (x y) = r (x) y + v ^ (i·|x|) x r (y)`,  `r' (x y) = x r' (y) + v ^ (i·|y|) r' (x) y`,

and, for every index `j` and every `n ≥ 1`,

`r (θ_j ^ n) = r' (θ_j ^ n) = δ_ij ((1 - v_i ^ (2 n)) / (1 - v_i ^ 2)) θ_i ^ (n - 1)`,

where `v_i = v ^ (i·i / 2)`.  These conditions determine the two maps.  The algebra `f` is the
positive part `U⁺` of the quantum group, with `θ_j` for `E_j`, and its negative part `U⁻`, with
`θ_j` for `F_j`; the maps are the same on both.

See more: standard textbooks
Convention: the source's `v` is `q⁻¹` (`q = RatFunc.X`, as for `LusztigAlgebraB`); `U⁺` and `U⁻` are both Lusztig's algebra `f`, with `θ_j` for `E_j`, resp. `F_j`; `i·ν = ∑ j, ν_j (i·j)` and `i·i / 2 = d_i`. -/
structure SkewDerivations (i : I) where
  /-- The map `r_i`. -/
  r : Module.End (RatFunc ℚ) (LusztigAlgebraB C)
  /-- The map `r'_i`. -/
  r' : Module.End (RatFunc ℚ) (LusztigAlgebraB C)
  r_mul : ∀ (μ : I →₀ ℕ) (x y : LusztigAlgebraB C), x ∈ weightSpace C μ →
    r (x * y) = r x * y +
      ((RatFunc.X : RatFunc ℚ)⁻¹ ^ (μ.sum fun j n => (n : ℤ) * C.pairing i j)) • (x * r y)
  r'_mul : ∀ (ν : I →₀ ℕ) (x y : LusztigAlgebraB C), y ∈ weightSpace C ν →
    r' (x * y) = x * r' y +
      ((RatFunc.X : RatFunc ℚ)⁻¹ ^ (ν.sum fun j n => (n : ℤ) * C.pairing i j)) • (r' x * y)
  r_theta_pow : ∀ (j : I) (n : ℕ), n ≠ 0 → r (theta C j ^ n) =
    if j = i then ((1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ (2 * n)) /
      (1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ 2)) • theta C i ^ (n - 1) else 0
  r'_theta_pow : ∀ (j : I) (n : ℕ), n ≠ 0 → r' (theta C j ^ n) =
    if j = i then ((1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ (2 * n)) /
      (1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ 2)) • theta C i ^ (n - 1) else 0

end LusztigAlgebraB

end QuantumGroup
