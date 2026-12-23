import Canon.Topology.Knot.FiniteType.KnotAlgebra

open LaurentPolynomial

namespace KnotAlgebraWideningHCoeff

/-- The family `θ(true) = q + q`, `θ(false) = q` on `X = Bool`, read at `q = e^h`: `θ₁(true) = 2`,
and the `h^0`-coefficient (the value at `q = 1`) is `2` at `true` and `1` at `false`, so it is not
the same at every point. A quantum invariant `θ_g^V` has the value `dim V` at `q = 1` on every
knot (not formalized, as in the docstring of `QuantumInvariant.bngFunction`; the library has no
`θ_g^V`); so this `θ`, on a type that is not a type of knots, is not one. -/
theorem hCoeff_bool_family_not_constant_at_one :
    QuantumInvariant.hCoeff ℚ
        (fun b : Bool => if b then (T 1 + T 1 : ℤ[T;T⁻¹]) else T 1) 1 true = 2 ∧
      QuantumInvariant.hCoeff ℚ
        (fun b : Bool => if b then (T 1 + T 1 : ℤ[T;T⁻¹]) else T 1) 0 true = 2 ∧
      QuantumInvariant.hCoeff ℚ
        (fun b : Bool => if b then (T 1 + T 1 : ℤ[T;T⁻¹]) else T 1) 0 false = 1 ∧
      QuantumInvariant.hCoeff ℚ
          (fun b : Bool => if b then (T 1 + T 1 : ℤ[T;T⁻¹]) else T 1) 0 true ≠
        QuantumInvariant.hCoeff ℚ
          (fun b : Bool => if b then (T 1 + T 1 : ℤ[T;T⁻¹]) else T 1) 0 false := by
  simp only [QuantumInvariant.hCoeff, if_true, Bool.false_eq_true, if_false, map_add,
    LaurentPolynomial.expSubstitution, LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial]

end KnotAlgebraWideningHCoeff
