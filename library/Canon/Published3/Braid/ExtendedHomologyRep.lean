/-
The homological Lawrence–Krammer representation with extended coefficients.
-/
import Canon.Braid.Homological.Representation
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The Lawrence–Krammer representation over an algebra

The homological Lawrence–Krammer representation of the braid group is a representation on a module
over the ring `Λ = ℤ[q, q⁻¹, t, t⁻¹]`.  An algebra `K` over `Λ`, such as its field of fractions
`ℚ(q, t)` or a ring in which `q` and `t` have been given values, turns it into a representation
over `K`.

## Main definitions

* `Published3.extendedHomologyRep P K k`: the representation on `K ⊗ H_k`.
-/

open TensorProduct Braid

namespace Published3

/-- The homological representation of the braid group of the disc with marked points `P`, with its
scalars extended to a commutative algebra `K` over `Λ = ℤ[q, q⁻¹, t, t⁻¹]`: the braid `b` acts on
`K ⊗ H_k` by `x ⊗ v ↦ x ⊗ b v`, where `H_k` is the homology of degree `k` of the covering space of
the space of pairs of points.  For `k = 2` this is the Lawrence–Krammer representation over `K`.

See more: jackson-kerler-lkb-representations-braid p.4
See more: bigelow-braid-groups-linear p.2
Convention: `Λ` is the group ring of `ℤ × ℤ` over `ℤ`, with `q` the group element `(1, 0)` and `t` the group element `(0, 1)`; the degree `k` is a parameter, the source having `k = 2`; the structure of `K` as a `Λ`-algebra is the ring homomorphism along which the source extends. -/
noncomputable def extendedHomologyRep (P : Finset (Metric.ball (0 : ℂ) 1)) (K : Type*) [CommRing K]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) K] (k : ℕ) :
    DiscBraidGroup P →* LinearMap.GeneralLinearGroup K
      (K ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology P k) :=
  (Units.map (Module.End.baseChangeHom (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) K
    (coverHomology P k)).toMonoidHom).comp (coverHomologyRep P k)

end Published3
