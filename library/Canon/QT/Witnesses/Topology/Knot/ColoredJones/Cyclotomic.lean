import Canon.Topology.Knot.ColoredJones.Cyclotomic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

noncomputable section

open Finset

namespace QT.Witnesses.Topology.Knot.ColoredJones.Cyclotomic

/-- The indeterminate `q = X` of `ℚ(q)` as a unit. -/
def qUnit : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The integral quadratic form `A(n, k) = k²` on `ℤ^{1+1}`. -/
def kSquareForm : QuadraticForm ℤ (Option (Fin 1) → ℤ) :=
  QuadraticMap.sq.comp (LinearMap.proj (some 0))

/-- The proper q-hypergeometric term `q^{k²} (q; q)_n / ((q; q)_k (q; q)_{n-k})` over `ℚ(q)`:
one numerator factor `(q; q)_n`, two denominator factors `(q; q)_k` and `(q; q)_{n-k}`, the
quadratic form `k²` and `ξ = 1` — the summand of the finite Rogers–Ramanujan sum, i.e.
`q^{k²}` times the q-binomial coefficient `[n; k]_q`.
See more: garoufalidis-le-q-holonomic, Definition 2.3 (formula (1)).
Catalogue: qt-def-proper-q-hypergeometric-function. -/
def rogersRamanujanSummand : ProperQHypergeometricTerm (RatFunc ℚ) (Fin 1) where
  m := 1
  l := 2
  A := fun _ => RatFunc.X
  a := fun _ => 1
  b := fun _ _ => 0
  c := fun _ => 0
  B := fun _ => RatFunc.X
  u := fun t => (t : ℕ)
  v := fun t _ => 1 - 2 * (t : ℕ)
  w := fun _ => 0
  form := kSquareForm
  ξ := fun _ => 1

theorem one_sub_X_ne_zero : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)), ← map_sub]
  refine RatFunc.algebraMap_ne_zero fun h => ?_
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- Test for the witness: at `(n, k) = (2, 1)` the term is
`q · (1 - q)(1 - q²) / ((1 - q)(1 - q)) = q (1 + q) = q [2; 1]_q`. -/
theorem rogersRamanujanSummand_toFun_two_one :
    rogersRamanujanSummand.toFun qUnit (fun x => Option.elim x 2 fun _ => 1) =
      RatFunc.X * (1 + RatFunc.X) := by
  have h := one_sub_X_ne_zero
  have hm : ∀ f : Fin rogersRamanujanSummand.m → RatFunc ℚ, ∏ s, f s = f ⟨0, Nat.one_pos⟩ :=
    fun f => Fin.prod_univ_one f
  have hl : ∀ f : Fin rogersRamanujanSummand.l → RatFunc ℚ,
      ∏ t, f t = f ⟨0, Nat.two_pos⟩ * f ⟨1, Nat.one_lt_two⟩ :=
    fun f => Fin.prod_univ_two f
  rw [ProperQHypergeometricTerm.toFun, hm, hl]
  simp [rogersRamanujanSummand, kSquareForm, qUnit, qPochhammerInt, prod_range_succ]
  field_simp
  ring

end QT.Witnesses.Topology.Knot.ColoredJones.Cyclotomic
