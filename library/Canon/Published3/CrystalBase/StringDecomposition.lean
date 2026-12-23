/-
The maps that add up the terms of the string decompositions of quantum groups.
-/
import Mathlib.Algebra.DirectSum.Module
import Canon.QuantumGroup.DividedPower
import Canon.QuantumGroup.LusztigAlgebra
import Canon.QuantumGroup.WeightModule

/-!
# The sum maps of the string decompositions

Fix an index `i` of a Cartan datum.  The negative part `f` of the quantum group is the direct sum of
the spaces `θ_i^(n) Ker e'_i`, `n ≥ 0`, and an integrable module `V` is the direct sum of the spaces
`F_i^(n) (Ker E_i ∩ V_ν)`, `0 ≤ n ≤ ⟨h_i, ν⟩`.  Here are the linear maps that add up the terms, for
`V` any module; the decompositions themselves, as isomorphisms, are
`Published3.CrystalBase.negStringEquiv` and `Published3.CrystalBase.stringEquiv`.

## Main definitions

* `Published3.CrystalBase.negStringMap C i`: the map `(u_n) ↦ ∑ n, θ_i^(n) u_n` onto `f`.
* `Published3.CrystalBase.stringMap q R V i`: the map `(u_(n, ν)) ↦ ∑ F_i^(n) u_(n, ν)` to `V`.
-/

noncomputable section

namespace Published3.CrystalBase

open QuantumGroup

/-- **The string decomposition of the negative part** of the quantum group of a Cartan datum along
the index `i`: the linear map `(u_n) ↦ ∑ n, θ_i^(n) u_n` from the direct sum of copies of
`Ker e'_i`, one for each `n ≥ 0`, to the negative part `f`.  It is an isomorphism, so `f` is the
direct sum of the spaces `θ_i^(n) Ker e'_i`.  Here `e'_i` is Kashiwara's twisted derivation
`LusztigAlgebraB.der C i` and `θ_i^(n) = θ_i ^ n / [n]_(q_i)!` with `q_i = q ^ d_i`.

See more: kashiwara-saito-geometric-crystal p.5
Convention: the negative part is taken as Lusztig's algebra `f`, with `f_i = θ_i`. -/
def negStringMap {I : Type*} (C : CartanDatum I) (i : I) :
    (DirectSum ℕ fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) →ₗ[RatFunc ℚ]
      LusztigAlgebraB C :=
  DirectSum.toModule (RatFunc ℚ) ℕ (LusztigAlgebraB C) fun n =>
    LinearMap.mulLeft (RatFunc ℚ)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) n) ∘ₗ
      (LinearMap.ker (LusztigAlgebraB.der C i)).subtype

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The space of the terms of the pair `(n, ν)`: the vectors of weight `ν` of a module `V` that
`E_i` kills, if `n ≤ ⟨h_i, ν⟩`, that is, if `d_i n ≤ ν (root i)`, and zero otherwise. -/
def stringTerm (i : I) (p : ℕ × (Λ →+ ℤ)) : Submodule k V :=
  ⨆ _ : (C.d i : ℤ) * p.1 ≤ p.2 (R.root i),
    LinearMap.ker (Algebra.lsmul k k V (Uq.E k q R i)) ⊓ weightSpace q R V p.2

open scoped Classical in
/-- **The string decomposition of an integrable module** `V` of the quantum group along the index
`i`: the linear map `(u_(n, ν)) ↦ ∑ F_i^(n) u_(n, ν)` to `V` from the direct sum of the spaces
`Ker E_i ∩ V_ν` over the pairs of a number `n ≥ 0` and a weight `ν` with `n ≤ ⟨h_i, ν⟩`; the other
pairs have only the term `0`.  When `V` is integrable it is an isomorphism, so `V` is the direct sum
of the spaces `F_i^(n) (Ker E_i ∩ V_ν)`, `0 ≤ n ≤ ⟨h_i, ν⟩`.  Here `F_i^(n) = F_i ^ n / [n]_(q_i)!`
with `q_i = q ^ d_i`.

See more: kashiwara-saito-geometric-crystal p.4
Convention: the map is defined for every module and every unit `q` of a field, `F_i^(n)` being `0` where `[n]_(q_i)!` vanishes, which needs `q` to be a root of unity. A weight is an additive map `ν` on the group of the `K_μ`, with `ν (root i) = d_i ⟨h_i, ν⟩`. -/
def stringMap (i : I) :
    (DirectSum (ℕ × (Λ →+ ℤ)) fun p => stringTerm q R V i p) →ₗ[k] V :=
  DirectSum.toModule k (ℕ × (Λ →+ ℤ)) V fun p =>
    Algebra.lsmul k k V (dividedPowerB (q ^ C.d i) (Uq.F k q R i) p.1) ∘ₗ
      (stringTerm q R V i p).subtype

end Published3.CrystalBase

end
