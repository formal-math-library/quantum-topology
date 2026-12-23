/-
`q`-holonomic operators on the quantum group over the field of rational functions.
-/
import Canon.QHolonomic.Holonomic
import Canon.QuantumGroup.PBWElement
import Mathlib.Algebra.BigOperators.Finprod

/-!
# `q`-holonomic operators on the quantum group

A word `w = (i_1, …, i_t)` in the simple reflections gives the elements `x_σ = f^n K_j e^m` of
the quantum group `U` over `ℚ(v)`, indexed by the triples `σ = (n, j, m)` of
`S = ℕ^t × ℤ^ℓ × ℕ^t`; for a reduced word of the longest element of the Weyl group they are a
basis of `U`.  A linear operator `A` of `U` has a matrix in these elements,
`A x_σ = ∑ A_σ^σ' x_σ'`, and `A` is `q`-holonomic when the matrix entry is a `q`-holonomic
function of the coordinates of `σ` and `σ'`, which are natural numbers in the four blocks of
length `t` and integers in the two blocks of length `ℓ`.

The `q`-Weyl algebra acts on the functions of such variables as it does on the functions of
natural variables: `Q` multiplies by the power of `q` whose exponent is the variable and `E`
shifts the variable by one.

## Main definitions

* `QHolonomic.QWeylAlgebra.mixedToEnd M q`: the action of the `q`-Weyl algebra on the functions
  of natural variables `ι → ℕ` and integer variables `κ → ℤ`.
* `QHolonomic.IsQHolonomicMixed q f`: the function `f` of such variables is `q`-holonomic.
* `QuantumGroup.Uq.pbwCoordinates σ σ'`: the coordinates of a pair of triples of `S`.
* `QuantumGroup.Uq.IsQHolonomicOperator C w A`: the operator `A` of `U` is `q`-holonomic for the
  word `w`.
-/

namespace QHolonomic

variable {R : Type*} [CommRing R] {ι κ : Type*}

namespace QWeylAlgebra

/-- The value of a variable at a point of `ℕ^ι × ℤ^κ`, as an integer: the variable `Sum.inl i`
has the value `x.1 i` and the variable `Sum.inr j` the value `x.2 j`. -/
def mixedCoord (x : (ι → ℕ) × (κ → ℤ)) : ι ⊕ κ → ℤ :=
  Sum.elim (fun i => (x.1 i : ℤ)) x.2

/-- The multiplication operator attached to a variable `s` on the functions
`f : ℕ^ι × ℤ^κ → M`, for a unit `q` of `R`: it sends `f` to the function
`x ↦ q ^ x_s • f x`, where `x_s` is the value of the variable `s` at `x`. -/
def mixedMulOp (M : Type*) [AddCommMonoid M] [Module R M] (q : Rˣ) (s : ι ⊕ κ) :
    Module.End R ((ι → ℕ) × (κ → ℤ) → M) where
  toFun f x := ((q ^ mixedCoord x s : Rˣ) : R) • f x
  map_add' f g := by
    funext x
    simp
  map_smul' c f := by
    funext x
    simp [smul_comm c]

variable [DecidableEq ι] [DecidableEq κ]

/-- The point of `ℕ^ι × ℤ^κ` obtained from `x` by raising the variable `s` by one. -/
def mixedShift (s : ι ⊕ κ) (x : (ι → ℕ) × (κ → ℤ)) : (ι → ℕ) × (κ → ℤ) :=
  Sum.elim (fun i => (x.1 + Pi.single i 1, x.2)) (fun j => (x.1, x.2 + Pi.single j 1)) s

/-- Raising the variable `s` by one raises its value by one and keeps the other values. -/
theorem mixedCoord_mixedShift (s t : ι ⊕ κ) (x : (ι → ℕ) × (κ → ℤ)) :
    mixedCoord (mixedShift s x) t = mixedCoord x t + if t = s then 1 else 0 := by
  rcases s with i | j <;> rcases t with i' | j'
  · by_cases h : i' = i
    · subst h
      simp [mixedCoord, mixedShift]
    · simp [mixedCoord, mixedShift, h]
  · simp [mixedCoord, mixedShift]
  · simp [mixedCoord, mixedShift]
  · by_cases h : j' = j
    · subst h
      simp [mixedCoord, mixedShift]
    · simp [mixedCoord, mixedShift, h]

/-- Raising two variables by one gives the same point in either order. -/
theorem mixedShift_comm (s t : ι ⊕ κ) (x : (ι → ℕ) × (κ → ℤ)) :
    mixedShift s (mixedShift t x) = mixedShift t (mixedShift s x) := by
  rcases s with i | j <;> rcases t with i' | j' <;>
    simp [mixedShift, add_right_comm]

/-- The shift operator attached to a variable `s` on the functions `f : ℕ^ι × ℤ^κ → M`: it
sends `f` to the function `x ↦ f (x + e_s)`, where `x + e_s` is `x` with the variable `s` raised
by one. -/
def mixedShiftOp (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M] [Module R M]
    (s : ι ⊕ κ) : Module.End R ((ι → ℕ) × (κ → ℤ) → M) where
  toFun f x := f (mixedShift s x)
  map_add' f g := by
    funext x
    simp
  map_smul' c f := by
    funext x
    simp

/-- The action of the `q`-Weyl algebra, for a unit `q` of `R`, on the functions
`f : ℕ^ι × ℤ^κ → M` of natural variables `n_i`, `i : ι`, and integer variables `k_j`, `j : κ`,
with values in an `R`-module `M`: the generator `Q s` of a variable `s` acts by
`(Q s • f) x = q ^ x_s • f x` and the generator `E s` by the shift
`(E s • f) x = f (x + e_s)` of the variable `s` by one. -/
noncomputable def mixedToEnd (M : Type*) [AddCommMonoid M] [Module R M] (q : Rˣ) :
    QWeylAlgebra R (q : R) (ι ⊕ κ) →ₐ[R] Module.End R ((ι → ℕ) × (κ → ℤ) → M) :=
  lift (Sum.elim (mixedMulOp M q) (mixedShiftOp R M)) (by
    rintro x y (⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨s, t, rfl, rfl⟩ | ⟨s, t, rfl, rfl⟩)
    · ext f x
      simp [mixedMulOp, mixedShiftOp, mixedCoord_mixedShift, zpow_add, smul_smul, mul_comm]
    · ext f x
      simp [mixedMulOp, mixedShiftOp, mixedCoord_mixedShift, hst]
    · ext f x
      simp [mixedMulOp, smul_smul, mul_comm]
    · ext f x
      simp [mixedShiftOp, mixedShift_comm s t])

end QWeylAlgebra

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {M : Type*} [AddCommMonoid M]
  [Module R M]

/-- Let `R` be a domain and let the powers `q ^ k`, `k : ℕ`, be pairwise distinct.  A function
`f : ℕ^ι × ℤ^κ → M` of natural variables `n_i`, `i : ι`, and integer variables
`k_j`, `j : κ`, is `q`-holonomic when the cyclic module `A_r f` that it generates over the
`q`-Weyl algebra `A_r` of its `r` variables has dimension at most `r`.  Here `A_r` acts by
`QWeylAlgebra.mixedToEnd`, the module `A_r f` is filtered by the images `F_m f` of the
submodules `F_m` of the operators of total degree at most `m`, and the condition is that for
some constant `C` the rank over `R` of `F_m f` is at most `C * (1 + m) ^ r` for every `m`.
The module `A_r f` is the quotient of `A_r` by the left ideal of the operators that kill `f`,
and `F_m f` is the image of `F_m` in this quotient.  When `R` is not a domain or two powers of
`q` agree no function is called `q`-holonomic, as for `QHolonomic.IsQHolonomic`. -/
def IsQHolonomicMixed (q : Rˣ) (f : (ι → ℕ) × (κ → ℤ) → M) : Prop :=
  IsDomain R ∧ Function.Injective (fun k : ℕ => (q : R) ^ k) ∧ ∃ C : ℕ, ∀ m : ℕ,
    Module.rank R ↥(Submodule.map ((QWeylAlgebra.mixedToEnd M q).toLinearMap.flip f)
      (QWeylAlgebra.degreeLE (q : R) (ι ⊕ κ) m)) ≤
        ((C * (1 + m) ^ (Fintype.card ι + Fintype.card κ) : ℕ) : Cardinal)

end QHolonomic

namespace QuantumGroup

variable {I : Type*}

/-- The coordinates of a pair `(σ, σ')` of triples `σ = (n, j, m)`, `σ' = (n', j', m')` of
`S = ℕ^t × ℤ^ℓ × ℕ^t`, as a point of `ℕ^(4 t) × ℤ^(2 ℓ)`: the natural coordinates are those of
`n` and `m` (the two summands of the first summand) and those of `n'` and `m'` (the two summands
of the second summand); the integer coordinates are those of `j` (first summand) and those of
`j'` (second summand). -/
def Uq.pbwCoordinates {t : ℕ} (σ σ' : (Fin t → ℕ) × (I →₀ ℤ) × (Fin t → ℕ)) :
    ((Fin t ⊕ Fin t) ⊕ (Fin t ⊕ Fin t) → ℕ) × (I ⊕ I → ℤ) :=
  (Sum.elim (Sum.elim σ.1 σ.2.2) (Sum.elim σ'.1 σ'.2.2), Sum.elim σ.2.1 σ'.2.1)

variable [Fintype I] [DecidableEq I]

/-- A linear operator `A` of the Drinfeld–Jimbo quantum group `U` of a Cartan datum over the
field `ℚ(v)` is `q`-holonomic, for a word `w = (i_1, …, i_t)` in the simple reflections, when it
has a matrix `(A_σ^σ')` in the elements `x_σ = f^n K_j e^m` of `w`, indexed by the triples
`σ = (n, j, m)` of `S = ℕ^t × ℤ^ℓ × ℕ^t`, so that

`A x_σ = ∑ A_σ^σ' x_σ'`, the sum over `σ'` in `S` having finitely many nonzero terms for each
`σ`,

whose entry `A_σ^σ'` in `ℚ(v)` is a `q`-holonomic function `f` of all the coordinates of `σ`
and `σ'` together: a `q`-holonomic function of `4 t` natural variables and `2 ℓ` integer
variables, with `q = v ^ 2`.  For a reduced word of the longest element of the Weyl group the
`x_σ` are the Poincaré–Birkhoff–Witt basis of `U` and the matrix is the matrix of `A` in this
basis.

See more: garoufalidis-le-q-holonomic p.28
Convention: for a word whose `x_σ` are not a basis, `A` is `q`-holonomic when some matrix with finite rows presenting it has a `q`-holonomic entry; `q = v ^ 2`, as in the source; the `q`-Weyl algebra acts on the variables in `ℤ` by the formulas for those in `ℕ`; word positions count from `0`. -/
def Uq.IsQHolonomicOperator (C : CartanDatum I) (w : List I)
    (A : Module.End (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C))) :
    Prop :=
  ∃ f : ((Fin w.length ⊕ Fin w.length) ⊕ (Fin w.length ⊕ Fin w.length) → ℕ) × (I ⊕ I → ℤ) →
      RatFunc ℚ,
    QHolonomic.IsQHolonomicMixed
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero * Units.mk0 RatFunc.X RatFunc.X_ne_zero :
          (RatFunc ℚ)ˣ) f ∧
      ∀ σ, (Function.support fun σ' => f (Uq.pbwCoordinates σ σ')).Finite ∧
        A (Uq.pbwElement C w σ) = ∑ᶠ σ', f (Uq.pbwCoordinates σ σ') • Uq.pbwElement C w σ'

end QuantumGroup
