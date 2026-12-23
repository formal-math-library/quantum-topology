/-
The intertwiners whose relations define the quantum groups of the classical series.
-/
import Canon.Hopf.FRT.Classical.Quotient

/-!
# The intertwiners of the quantum groups of the classical series

Faddeev, Reshetikhin and Takhtajan define the coordinate algebras of the quantum orthogonal and
symplectic groups by the relations `R T₁ T₂ = T₂ T₁ R` and the metric relations
`T C Tᵗ C⁻¹ = C Tᵗ C⁻¹ T = 1`, where `C` is the matrix of the invariant form, and add the relation
that the quantum determinant is `1` for the special orthogonal groups.  Each of these relations says
that a scalar matrix between tensor powers of the vector representation `V` commutes with the tensor
powers of `T`: the braiding of `V ⊗ V`, the invariant vector of `V ⊗ V`, the invariant form on
`V ⊗ V`, and the form on `V^⊗N`, `N = dim V`, that factors through the top exterior power.

## Main definitions

* `Published3.formParity S`: the sign of the invariant form, `-1` for the symplectic series.
* `Published3.metricIntertwiners R C`: the braiding, the invariant vector and the invariant form.
* `Published3.classicalIntertwiners S n t`: the intertwiners that define the quantum group of a
  classical series, these three and the top forms, as far as the series has them.
-/

namespace Published3

/-- The sign `ε` of the invariant bilinear form of the vector representation of a classical series:
`-1` for the symplectic series `C`, whose form is antisymmetric at `q = 1`, and `1` for the
orthogonal series `B` and `D`, whose form is symmetric there.

See more: standard notion (Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902,
§3.10.1, eq. (3.10.4) (after Faddeev, Reshetikhin and Takhtajan, 1990): ε = 1 for B and D, ε = -1
for C)
Convention: series A has no invariant form and gets the default 1. -/
def formParity (S : ClassicalSeries) : ℤˣ :=
  if S = .C then -1 else 1

section Metric

variable {k ι : Type*} [CommRing k] [Fintype ι] [DecidableEq ι]

/-- The **generating intertwiners** of the quantum group with the R-matrix `R` and the metric `C`,
as matrices from `V^⊗a` to `V^⊗b` on words in the basis `ι` of `V`:

* the braiding `V ⊗ V → V ⊗ V`, that is `R` followed by the flip;
* the invariant vector `k → V ⊗ V`, with the coordinates `C i j`;
* the invariant form `V ⊗ V → k`, with the values `C⁻¹ i j`.

A square matrix `T` over an algebra has these intertwiners exactly when
`R T₁ T₂ = T₂ T₁ R`, `T C Tᵗ = C` and `Tᵗ C⁻¹ T = C⁻¹`.  For the R-matrix and the form of a series
`B`, `C` or `D` these are the relations of the quantum orthogonal or symplectic group.

See more: standard notion (Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902,
§3.10.2, eqs. (3.10.15), (3.10.16) (after Faddeev, Reshetikhin and Takhtajan, 1990): the metric
relations T C Tᵗ C⁻¹ = C Tᵗ C⁻¹ T = 1)
Convention: for any matrix R and any matrix C, meant invertible, over a commutative ring; each relation is read as an intertwiner, and the flip comes after R. -/
def metricIntertwiners (R : Matrix (ι × ι) (ι × ι) k) (C : Matrix ι ι k) :
    ∀ a b : ℕ, Set (Matrix (Fin b → ι) (Fin a → ι) k)
  | 2, 2 => {Matrix.of fun I J => R (I 1, I 0) (J 0, J 1)}
  | 0, 2 => {Matrix.of fun I _ => C (I 0) (I 1)}
  | 2, 0 => {Matrix.of fun _ J => C⁻¹ (J 0) (J 1)}
  | _, _ => ∅

end Metric

/-- The **defining intertwiners** of the coordinate algebra of a quantum group of the classical
series, for its vector representation `V` of dimension `N`:

* the braiding of `V ⊗ V`, for all series;
* the invariant vector and the invariant form of `V ⊗ V`, for the series `B`, `C` and `D`;
* the top forms, for the series `A`, `B` and `D`: these are the linear forms on `V^⊗N` that vanish
  on the relations of the quantum exterior algebra, written as vectors of `V^⊗N`.  A top form is an
  intertwiner from the scalars when the quantum determinant is `1`.

So the relations on the matrix `T` are `R T₁ T₂ = T₂ T₁ R`, the metric relations and the determinant
relation, each for the series that have it, and at `t = 1` they are those of the classical groups
`SL n`, `SO (2 n + 1)`, `Sp (2 n)` and `SO (2 n)`.

See more: standard notion (Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902, eq.
(3.2.1); §3.4.2; §3.10.2 (after Faddeev, Reshetikhin and Takhtajan, 1990): the quantum groups of
types A–D)
Convention: the special linear and special orthogonal groups, with determinant 1; q = t ^ scale; each relation is read as an intertwiner. -/
def classicalIntertwiners {k : Type*} [Field k] (S : ClassicalSeries) (n : ℕ) (t : kˣ) (a b : ℕ) :
    Set (Matrix (Fin b → Fin (S.dim n)) (Fin a → Fin (S.dim n)) k) :=
  {f | (S ≠ .A ∨ a = b) ∧ f ∈ metricIntertwiners (S.rMatrix n t) (S.formMatrix n t) a b} ∪
    {f | S ≠ .C ∧ a = 0 ∧ b = S.dim n ∧
      ∀ w ∈ S.exteriorRelations n t b, ∀ J, ∑ I, f I J * w I = 0}

end Published3
