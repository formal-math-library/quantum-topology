/-
Kashiwara's upper global basis of the quantum coordinate ring of `SL₂`.
-/
import Canon.Crystal.Lattice
import Canon.QuantumGroup.QuantumSlTwo.BarInvolution
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.WeylCoeff

/-!
# The upper global basis of `O_q(SL₂)`

Let `U = U_q(sl₂)` be the quantum group of `sl₂` over `ℚ(q)`, `A₀` the ring of rational functions
regular at `q = 0` and `A = ℤ[q, q⁻¹]`. The quantum coordinate ring `O_q(SL₂)` is the space of
linear forms on `U` spanned by the matrix coefficients `x ↦ f (x v)` of the simple modules `V(n)`.
It carries an integral form `O_Z`, of the forms with values in `A` on the integral form `U_Z` of
`U`, an upper crystal lattice `L` over `A₀` with a crystal basis `B` of `L / q L`, and a bar
involution. Kashiwara's upper global basis consists of the elements `G^up(b' ⊗ b)` of `O_Z ∩ L`
fixed by the bar involution whose class in `L / q L` is an element `b' ⊗ b` of `B`.

## Main definitions

* `QuantumGroup.QuantumSlTwo.simpleRep n`: the module `V(n)`, on `ℚ(q)^(n+1)`.
* `QuantumGroup.QuantumSlTwo.lowerLattice n`, `upperLattice n`, `dualLattice n`: the lattices
  `L^low(n)`, `L^up(n)` of `V(n)` and `L^up(n)^r` of its dual.
* `QuantumGroup.QuantumSlTwo.matrixCoeff n f v`: the matrix coefficient `x ↦ f (x v)` of `V(n)`.
* `QuantumGroup.QuantumSlTwo.coordinateRing`: the quantum coordinate ring `O_q(SL₂)`.
* `QuantumGroup.QuantumSlTwo.integralForm`, `coordinateIntegralForm`: the integral forms `U_Z` of
  `U` and `O_Z` of `O_q(SL₂)`.
* `QuantumGroup.QuantumSlTwo.coordinateLattice`: the upper crystal lattice `L` of `O_q(SL₂)`.
* `QuantumGroup.QuantumSlTwo.coordinateBar`: the bar involution of the linear forms on `U`.
* `QuantumGroup.QuantumSlTwo.IsUpperGlobal n k l φ`: the form `φ` is the element `G^up(b' ⊗ b)`,
  for `b'` dual to the class of `F^(k) u_n` and `b` the class of `q ^ (l (n - l)) F^(l) u_n`.
* `QuantumGroup.QuantumSlTwo.upperGlobalBasis`: the upper global basis, as a set of linear forms
  on `U`.
-/

noncomputable section

open Matrix

open scoped Pointwise

namespace QuantumGroup

namespace QuantumSlTwo

/-- The simple module `V(n)` of highest weight `n` of the quantum group `U` of `sl₂` over `ℚ(q)`,
as the algebra map from `U` to the matrices of size `n + 1` that gives the action of `U` on
`ℚ(q)^(n+1)`. The standard basis `e_0, …, e_n` of `ℚ(q)^(n+1)`, indexed by `Fin n.succ`, is the
basis `e_k = F^(k) u_n` of `V(n)`, with `u_n = e_0` the highest weight vector, and the generators
act by `K e_k = q ^ (n - 2 k) e_k`, `E e_k = [n - k + 1] e_(k - 1)` and
`F e_k = [k + 1] e_(k + 1)`, with `E e_0 = 0` and `F e_n = 0`. -/
def simpleRep (n : ℕ) :
    QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin n.succ) (Fin n.succ) (RatFunc ℚ) :=
  lift (genericParameter ℚ) (Sl2Weyl.E (genericParameter ℚ) n) (Sl2Weyl.F (genericParameter ℚ) n)
    (Sl2Weyl.K (genericParameter ℚ) n) (Sl2Weyl.Kinv (genericParameter ℚ) n)
    (Sl2Weyl.K_mul_Kinv (genericParameter ℚ) n) (Sl2Weyl.Kinv_mul_K (genericParameter ℚ) n)
    (weyl_K_mul_E_mul_Kinv (genericParameter ℚ) n) (weyl_K_mul_F_mul_Kinv (genericParameter ℚ) n)
    (weyl_commutator (genericParameter ℚ) n genericParameter_sub_inv_ne_zero)

/-- The vector `F^(k) u_n` of the module `V(n)`: the image of the highest weight vector `u_n`,
the first vector of the standard basis, under the divided power `F^(k) = F ^ k / [k]!`. -/
def lowerVector (n k : ℕ) : Fin n.succ → RatFunc ℚ :=
  simpleRep n (dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) k) *ᵥ Pi.single 0 1

/-- The lower crystal lattice `L^low(n)` of the module `V(n)`: the span of the vectors
`F^(k) u_n`, `0 ≤ k ≤ n`, over the ring `A₀` of rational functions regular at `q = 0`. -/
def lowerLattice (n : ℕ) : Submodule Crystal.regularAtZero (Fin n.succ → RatFunc ℚ) :=
  Submodule.span Crystal.regularAtZero (Set.range fun k : Fin n.succ => lowerVector n k)

/-- The vector `q ^ (k (n - k)) F^(k) u_n` of the module `V(n)`: the vector `F^(k) u_n`, of weight
`μ = n - 2 k`, rescaled by `q ^ (((λ, λ) - (μ, μ)) / 2)`, where `λ = n` and
`((λ, λ) - (μ, μ)) / 2 = k (n - k)`. -/
def upperVector (n k : ℕ) : Fin n.succ → RatFunc ℚ :=
  (RatFunc.X : RatFunc ℚ) ^ (k * (n - k)) • lowerVector n k

/-- The upper crystal lattice `L^up(n)` of the module `V(n)`: the span of the vectors
`q ^ (k (n - k)) F^(k) u_n`, `0 ≤ k ≤ n`, over the ring `A₀` of rational functions regular at
`q = 0`. -/
def upperLattice (n : ℕ) : Submodule Crystal.regularAtZero (Fin n.succ → RatFunc ℚ) :=
  Submodule.span Crystal.regularAtZero (Set.range fun k : Fin n.succ => upperVector n k)

/-- The upper crystal lattice `L^up(n)^r` of the dual `V^r(n)` of the module `V(n)`: the linear
forms on `V(n)` whose values on the lower crystal lattice `L^low(n)` are regular at `q = 0`. -/
def dualLattice (n : ℕ) : Set (Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ)) :=
  {f | ∀ v ∈ lowerLattice n, f v ∈ Crystal.regularAtZero}

/-- The matrix coefficient of the module `V(n)` attached to a linear form `f` on `V(n)` and a
vector `v` of `V(n)`: the linear form `x ↦ f (x v)` on the quantum group `U`. -/
def matrixCoeff (n : ℕ) (f : Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ))
    (v : Fin n.succ → RatFunc ℚ) :
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) where
  toFun x := f (simpleRep n x *ᵥ v)
  map_add' x y := by rw [map_add, Matrix.add_mulVec, map_add]
  map_smul' c x := by rw [map_smul, Matrix.smul_mulVec, map_smul, RingHom.id_apply]

/-- The quantum coordinate ring `O_q(SL₂)`: the subspace of the linear dual of the quantum group
`U` spanned by the matrix coefficients of the modules `V(n)`, `n ≥ 0`. -/
def coordinateRing :
    Submodule (RatFunc ℚ) (Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) :=
  Submodule.span (RatFunc ℚ) {φ | ∃ n f v, φ = matrixCoeff n f v}

/-- The integral form `U_Z` of the quantum group `U` of `sl₂` over `ℚ(q)`: the subalgebra over
`A = ℤ[q, q⁻¹]` generated by the divided powers `E^(k)`, `F^(k)`, `k ≥ 0`, and by `K`, `K⁻¹`. -/
def integralForm : Subalgebra (laurentSubalgebra ℤ ℚ) (QuantumSlTwo (genericParameter ℚ)) :=
  Algebra.adjoin (laurentSubalgebra ℤ ℚ)
    ({x | ∃ r : ℕ, x = dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) r} ∪
      {x | ∃ r : ℕ, x = dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) r} ∪
      {K (genericParameter ℚ), Kinv (genericParameter ℚ)})

/-- The integral form `O_Z` of the quantum coordinate ring `O_q(SL₂)`: the elements whose values
on the integral form `U_Z` of the quantum group lie in `A = ℤ[q, q⁻¹]`. -/
def coordinateIntegralForm :
    Set (Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) :=
  {φ | φ ∈ coordinateRing ∧ ∀ x ∈ integralForm, φ x ∈ laurentSubalgebra ℤ ℚ}

/-- The upper crystal lattice `L` of the quantum coordinate ring `O_q(SL₂)`: the span, over the
ring `A₀` of rational functions regular at `q = 0`, of the matrix coefficients `x ↦ f (x v)` with
`f` in the lattice `L^up(n)^r` and `v` in the lattice `L^up(n)`, for all `n ≥ 0`. -/
def coordinateLattice :
    Submodule Crystal.regularAtZero
      (Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) :=
  Submodule.span Crystal.regularAtZero
    {φ | ∃ n, ∃ f ∈ dualLattice n, ∃ v ∈ upperLattice n, φ = matrixCoeff n f v}

/-- The bar involution `φ ↦ φ̄` of the linear forms on the quantum group `U`: the value of `φ̄` at
`x` is obtained by evaluating `φ` at the image `x̄` of `x` under the bar involution of `U` and
applying the bar involution `q ↦ q⁻¹` of `ℚ(q)`. -/
def coordinateBar (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)))
    (x : QuantumSlTwo (genericParameter ℚ)) : RatFunc ℚ :=
  ratFuncBar (φ (barInvolution x))

/-- The linear form `φ` on the quantum group `U` is the element `G^up(b' ⊗ b)` of the upper
global basis of `O_q(SL₂)`, where `b` is the class of `q ^ (l (n - l)) F^(l) u_n` in
`L^up(n) / q L^up(n)` and `b'` is the element of the basis of `L^up(n)^r / q L^up(n)^r` dual to
the classes of the `F^(j) u_n` that is `1` on the class of `F^(k) u_n`, the class of the `k`-th
coordinate form: `φ` lies in the integral form `O_Z` and in the upper crystal lattice `L`, is
fixed by the bar involution, and differs from the matrix coefficient of the `k`-th coordinate
form and the vector `q ^ (l (n - l)) F^(l) u_n` by an element of `q L`. -/
def IsUpperGlobal (n : ℕ) (k l : Fin n.succ)
    (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) : Prop :=
  φ ∈ coordinateIntegralForm ∧ φ ∈ coordinateLattice ∧ (∀ x, coordinateBar φ x = φ x) ∧
    φ - matrixCoeff n (LinearMap.proj k) (upperVector n l) ∈
      (RatFunc.X : RatFunc ℚ) • coordinateLattice

/-- Kashiwara's upper global basis (canonical basis, dual canonical basis) of the quantum
coordinate ring `O_q(SL₂)` over `ℚ(q)`, as a set of linear forms on the quantum group `U` of
`sl₂`: the elements `G^up(b' ⊗ b)`, for `(b', b)` in the crystal basis `B` of the upper crystal
lattice `L` of `O_q(SL₂)`. The element `G^up(b' ⊗ b)` is the linear form in the integral form
`O_Z` and in `L` that is fixed by the bar involution and whose class in `L / q L` is `b' ⊗ b`.
Here `O_q(SL₂)` is spanned by the matrix coefficients `x ↦ f (x v)` of the simple modules `V(n)`,
`n ≥ 0`; `O_Z` consists of its elements with values in `A = ℤ[q, q⁻¹]` on the integral form of
`U` generated by the divided powers `E^(k)`, `F^(k)` and `K`, `K⁻¹`; `L` is spanned over the ring
`A₀` of rational functions regular at `q = 0` by the matrix coefficients with `f` in the dual of
the lower crystal lattice of `V(n)`, spanned by the `F^(k) u_n`, and `v` in the upper crystal
lattice of `V(n)`, spanned by the `q ^ (k (n - k)) F^(k) u_n`; and `B` consists of the classes of
the matrix coefficients of a form dual to the `F^(k) u_n` and a vector
`q ^ (l (n - l)) F^(l) u_n`.

The field `ℚ(q)` is `RatFunc ℚ`, the quantum group `U` is `QuantumGroup.QuantumSlTwo` at the
indeterminate `QuantumGroup.genericParameter ℚ`, with the inverse of `K` as a fourth generator,
and the rings `A₀` and `A` are the subrings `Crystal.regularAtZero` and
`QuantumGroup.laurentSubalgebra ℤ ℚ` of `ℚ(q)`. The module `V(n)` is realised on `ℚ(q)^(n+1)` by
the matrices of `E`, `F`, `K`, `K⁻¹` in its basis `F^(k) u_n`, `0 ≤ k ≤ n`, so that `u_n` is the
first vector of the standard basis and the basis dual to `B(n)` is represented by the coordinate
forms. The vector `F^(k) u_n` has weight `μ = n - 2 k`, and `((λ, λ) - (μ, μ)) / 2 = k (n - k)`
for `λ = n` and the form with `(α, α) = 2`. The bar involution `φ ↦ φ̄` is defined for all linear
forms on `U`, as the function `x ↦ bar (φ (bar x))`.

See more: standard textbooks
Convention: the basis is given as the set of its elements `G^up(b' ⊗ b)`, linear forms on `U`; that there is exactly one for each `(b', b)` is not part of the definition; `V(n)` is `ℚ(q)^(n+1)` with the matrices of `E`, `F`, `K`, `K⁻¹` in its basis `F^(k) u_n`, and the `q^(k(n-k)) F^(k) u_n` span `L^up(n)`. -/
def upperGlobalBasis : Set (Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) :=
  {φ | ∃ (n : ℕ) (k l : Fin n.succ), IsUpperGlobal n k l φ}

end QuantumSlTwo

end QuantumGroup

end
