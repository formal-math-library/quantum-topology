import Canon.RingTheory.ClusterAlgebra.Geometric
import Canon.Lemmas.RingTheory.ClusterAlgebra.RankTwoPattern
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace GeometricA2Example

open MvPolynomial ClusterAlgebra ClusterAlgebra.ExchangePattern

section Pattern

variable (P : Type*) [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)]

/-- The exchange matrix at every vertex: `B(t) = [[0, 1], [-1, 0]]` at even distance from `t₀`
and `[[0, -1], [1, 0]]` at odd distance. -/
theorem exchangeMatrix_eq (t : RegularTree (Fin 2)) :
    (a₂Pattern P).exchangeMatrix t =
      if t.1.length.bodd then !![0, -1; 1, 0] else !![0, 1; -1, 0] := by
  ext i j
  cases hb : t.1.length.bodd <;> fin_cases i <;> fin_cases j <;>
    simp [exchangeMatrix, a₂Pattern, a₂Mono, bodd_length_step, hb]

/-- The exchange matrix at the base vertex: `B(t₀) = [[0, 1], [-1, 0]]`. -/
theorem exchangeMatrix_root :
    (a₂Pattern P).exchangeMatrix RegularTree.root = !![0, 1; -1, 0] := by
  rw [exchangeMatrix_eq]
  rfl

/-- Non-degenerate: the entry `b_01(t₀)` of the exchange matrix is not `0`. -/
theorem exchangeMatrix_root_zero_one_ne_zero :
    (a₂Pattern P).exchangeMatrix RegularTree.root 0 1 ≠ 0 := by
  rw [exchangeMatrix_root]
  simp

/-- Across the `0`-edge at `t₀` the exchange matrix changes sign:
`B(t₀.step 0) = [[0, -1], [1, 0]] = -B(t₀)`. -/
theorem exchangeMatrix_root_step :
    (a₂Pattern P).exchangeMatrix (RegularTree.root.step 0) = -!![0, 1; -1, 0] := by
  rw [exchangeMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The exchange matrix is skew-symmetrizable at every vertex (indeed skew-symmetric). -/
theorem exchangeMatrix_isSkewSymmetrizable (t : RegularTree (Fin 2)) :
    ((a₂Pattern P).exchangeMatrix t).IsSkewSymmetrizable := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun i j => ?_⟩
  rw [exchangeMatrix_eq]
  split_ifs <;> fin_cases i <;> fin_cases j <;> simp

/-- The cluster variable across the `0`-edge at `t₀`: `x₀(t₀.step 0) = (1 + x₁) / x₀`, the
exchange relation `x₀ x₀' = 1 + x₁` read off the matrix `B(t₀)`. -/
theorem cluster_root_step :
    (a₂Pattern P).cluster (RegularTree.root.step 0) 0 =
      (1 + AmbientField.var 1) / AmbientField.var 0 := by
  simp [cluster, RegularTree.root, RegularTree.step, clusterAux, exchangePolynomial, a₂Pattern,
    a₂Mono, ExchangeMonomial.toMvPolynomial, ← MonoidAlgebra.one_def, aeval_monomial,
    Finsupp.prod_single_index]

end Pattern

/-- The coefficient-free `A₂` pattern over the tropical semifield `Trop(p₀, p₁)`. -/
noncomputable def a₂Trop : ExchangePattern (TropicalSemifield (Fin 2)) (Fin 2) :=
  a₂Pattern (TropicalSemifield (Fin 2))

/-- Over `Trop(p₀, p₁)` the pattern is of geometric type: `1 ⊕ 1 = 1` on every edge, and the
coefficients `1` are monomials with nonnegative exponents. -/
theorem a₂Trop_isGeometricType : a₂Trop.IsGeometricType := by
  refine ⟨fun t j => ?_, fun t j i => ?_⟩
  · show (1 : TropicalSemifield (Fin 2)) + 1 = 1
    decide
  · show 0 ≤ Tropical.untrop ((1 : TropicalSemifield (Fin 2)) i)
    fin_cases i <;> decide

/-- The exchange matrix of the pattern over `Trop(p₀, p₁)` at `t₀` has `b_01(t₀) = 1` and
`b_10(t₀) = -1`. -/
theorem a₂Trop_exchangeMatrix_root :
    a₂Trop.exchangeMatrix RegularTree.root 0 1 = 1 ∧
      a₂Trop.exchangeMatrix RegularTree.root 1 0 = -1 := by
  unfold a₂Trop
  rw [exchangeMatrix_root]
  exact ⟨rfl, rfl⟩

section RankTwo

variable (P : Type*) [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] (b c : ℕ)

/-- The exchange matrix: `B(t) = [[0, b], [-c, 0]]` at even
distance from `t₀` and its negative at odd distance. -/
theorem rankTwo_exchangeMatrix_eq (hb : 0 < b) (hc : 0 < c) (t : RegularTree (Fin 2)) :
    (rankTwoPattern P b c hb hc).exchangeMatrix t =
      if t.1.length.bodd then !![0, -(b : ℤ); c, 0] else !![0, (b : ℤ); -c, 0] := by
  ext i j
  cases hb : t.1.length.bodd <;> fin_cases i <;> fin_cases j <;>
    simp [exchangeMatrix, rankTwoPattern, rankTwoMono, bodd_length_step, hb]

/-- Type `B₂` (`b = 1`, `c = 2`): `b_10(t₀) = -2`, an entry that is not a sign. -/
theorem b₂_exchangeMatrix_root :
    (rankTwoPattern P 1 2 one_pos two_pos).exchangeMatrix RegularTree.root 1 0 = -2 := by
  rw [rankTwo_exchangeMatrix_eq]
  rfl

end RankTwo

end GeometricA2Example
