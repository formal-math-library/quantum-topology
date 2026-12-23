/-
The map from the positive half of a quantum group to Lusztig's algebra `f`.
-/
import Canon.Lemmas.QuantumGroup.LusztigSerre
import Canon.Published3.QuantumGroup.PositiveHalfSymmetry
import Canon.QuantumGroup.IntegralForm

/-!
# The positive half of a quantum group and Lusztig's algebra `f`

Lusztig's algebra `f` is the quotient of the free algebra on the `θ_i` over `ℚ(q)` by the radical of
his bilinear form.  The positive half `U⁺` of the quantum group is the quotient of the same free
algebra by the quantum Serre relations.  These relations hold in `f`, so there is a map from `U⁺` to
`f`; it is an isomorphism.

## Main definition

* `Published3.QuantumGroup.PositiveHalf.toLusztigAlgebra C hv`: the map `θ_i ↦ θ_i`.
-/

noncomputable section

namespace Published3.QuantumGroup.PositiveHalf

open _root_.QuantumGroup

/-- The map from the positive half `U⁺` of the quantum group, given by generators `θ_i` and the
quantum Serre relations, to Lusztig's algebra `f`, the quotient of the free algebra by the radical
of his form: the homomorphism of `ℚ(q)`-algebras that sends the generator `θ_i` of `U⁺` to the
generator `θ_i` of `f`.  It is an isomorphism.

See more: khovanov-lauda-iii p.7
Convention: the parameter `v` of `U⁺` is the variable `q` of `ℚ(q)`, as in the source, or `q⁻¹`, the parameter in Lusztig's book; the quantum Serre relations are the same for both. -/
def toLusztigAlgebra {I : Type*} (C : CartanDatum I) {v : (RatFunc ℚ)ˣ}
    (hv : v = genericParameter ℚ ∨ v = (genericParameter ℚ)⁻¹) :
    PositiveHalf (RatFunc ℚ) v C →ₐ[RatFunc ℚ] LusztigAlgebraB C :=
  lift (RatFunc ℚ) v C (LusztigAlgebraB.theta C) fun i j hij => by
    have h := LusztigAlgebraB.qSerre_theta C hij
    rcases hv with rfl | rfl
    · exact h
    · simpa only [inv_pow, qSerre, qBinomial_inv] using h

end Published3.QuantumGroup.PositiveHalf

end
