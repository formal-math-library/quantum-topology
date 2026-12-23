/-
The string decompositions of the negative part of a quantum group and of its integrable modules.
-/
import Canon.Lemmas.Links3.CrystalBase.StringDecomposition
import Canon.StandardForms.CanonicalBasis

/-!
# String decompositions as isomorphisms

Fix an index `i` of a Cartan datum.  The negative part `f` of the quantum group is the direct sum of
the spaces `θ_i^(n) Ker e'_i`, `n ≥ 0`, and an integrable module `V` is the direct sum of the spaces
`F_i^(n) (Ker E_i ∩ V_ν)`, `0 ≤ n ≤ ⟨h_i, ν⟩`.

## Main definitions

* `Published3.CrystalBase.negStringEquiv C i`: the isomorphism `(u_n) ↦ ∑ n, θ_i^(n) u_n` onto `f`.
* `Published3.CrystalBase.stringEquiv hV i`: the isomorphism `(u_(n, ν)) ↦ ∑ F_i^(n) u_(n, ν)` onto
  an integrable module `V`.
-/

noncomputable section

namespace Published3.CrystalBase

open QuantumGroup StandardForms.CanonicalBasis

/-- **The string decomposition of the negative part** `f` of the quantum group of a Cartan datum
along the index `i`: `f` is the direct sum of the spaces `θ_i^(n) Ker e'_i`, `n ≥ 0`.  It is given
as the linear isomorphism from the direct sum of copies of `Ker e'_i`, one for each `n`, that takes
a family `(u_n)` to `∑ n, θ_i^(n) u_n`.  Here `e'_i` is Kashiwara's twisted derivation.

See more: kashiwara-saito-geometric-crystal p.5
Convention: the negative part is taken as Lusztig's algebra `f`, with `f_i = θ_i`. -/
def negStringEquiv {I : Type*} (C : CartanDatum I) (i : I) :
    (DirectSum ℕ fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) ≃ₗ[RatFunc ℚ]
      LusztigAlgebraB C :=
  LinearEquiv.ofBijective (negStringMap C i) (negStringMap_bijective C i)

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [Module (RationalQuantumGroup R) V]
  [IsScalarTower (RatFunc ℚ) (RationalQuantumGroup R) V]

/-- **The string decomposition of an integrable module** `V` of the quantum group along the index
`i`: `V` is the direct sum of the spaces `F_i^(n) (Ker E_i ∩ V_ν)`, `0 ≤ n ≤ ⟨h_i, ν⟩`.  It is given
as the linear isomorphism from the direct sum of the spaces `Ker E_i ∩ V_ν` over these pairs
`(n, ν)` that takes a family `(u_(n, ν))` to `∑ F_i^(n) u_(n, ν)`.

See more: kashiwara-saito-geometric-crystal p.4
Convention: the sum runs over all pairs of a number `n ≥ 0` and a weight `ν`, and a pair with `n > ⟨h_i, ν⟩` has only the term `0`. A weight is an additive map `ν` on the group of the `K_μ`, with `ν (root i) = d_i ⟨h_i, ν⟩`. -/
def stringEquiv (hV : IsIntegrable R V) (i : I) :
    (DirectSum (ℕ × (Λ →+ ℤ)) fun p =>
      stringTerm (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V i p) ≃ₗ[RatFunc ℚ] V :=
  LinearEquiv.ofBijective
    (stringMap (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V i)
    (stringMap_bijective mk0_X_zpow_ne_one i hV.typeOne (hV.nilpotent_E i) (hV.nilpotent_F i))

end Published3.CrystalBase

end
