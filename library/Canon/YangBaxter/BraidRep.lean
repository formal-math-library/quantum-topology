import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.YangBaxter.SiteOperator
import Canon.YangBaxter.Enhanced
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# The braid group representation of an enhanced Yang–Baxter operator

An enhanced Yang–Baxter operator `(R, μ, a, b)` on `V` gives a representation of every braid
group `B_n` on the tensor power `V^{⊗ n}`: the Artin generator `σ i` acts by the `R`-matrix on
two adjacent tensor factors.

## Main definitions

* `YangBaxter.EnhancedYangBaxterOperator.braidRep`: the homomorphism `Φ : B_n → GL (V^{⊗ n})`.
-/

open TensorProduct

namespace YangBaxter

namespace EnhancedYangBaxterOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The representation `Φ` of the braid group `B_n` on the tensor power `V^{⊗ n}` given by an
enhanced Yang–Baxter operator: the homomorphism `B_n → GL (V^{⊗ n})` that sends the Artin
generator `σ i` to `Id^{⊗ i} ⊗ R ⊗ Id^{⊗ (n - i - 2)}`, the `R`-matrix acting on the tensor
factors `i` and `i + 1`. It only depends on `R`.

See more: murakami-intro-volume-conjecture p.4
Convention: tensor factors and generators are numbered from 0, so that the generator σ_i of the source, which is `σ (i - 1)` here, goes to Id^{⊗(i-1)} ⊗ R ⊗ Id^{⊗(n-i-1)}. -/
noncomputable def braidRep (E : EnhancedYangBaxterOperator V) (n : ℕ) :
    Braid.BraidGroup n →* LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V) :=
  Braid.BraidGroup.lift
    (fun i => Units.map (adjacentSite ℂ V n i).toMonoidHom
      (LinearMap.GeneralLinearGroup.ofLinearEquiv E.R))
    (fun _ _ h => Units.ext (adjacentSite_commute h _ _).eq)
    (fun _ _ h => Units.ext (adjacentSite_braid h.symm _ E.yang_baxter))

end EnhancedYangBaxterOperator

end YangBaxter
