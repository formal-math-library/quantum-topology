/-
The polarization of an integrable highest weight module of a quantum group.
-/
import Canon.QuantumGroup.IntegrableModule

/-!
# The polarization of `V(λ)`

The integrable highest weight module `V(λ)` of the quantum group over `ℚ(q)` carries a unique
symmetric bilinear form that is `1` on the highest weight vector and for which the operators of
the generators `F_i` have certain adjoints in the quantum group.

## Main definition

* `Published3.QuantumCrystal.IsPolarization W lam hlam B`: `B` is this form.
-/

namespace Published3.QuantumCrystal

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The bilinear form `B = ( , )` is the polarization of the integrable highest weight module
`V(lam)`, with highest weight vector `u_lam`: it is symmetric, `(u_lam, u_lam) = 1`, and
`(F_i x, y) = (x, q_i⁻¹ t_i E_i y)` for every `i`, where `q_i = q ^ d i` and `t_i = q ^ (d_i h_i)`.
The adjoint of `F_i` can be written `q_i E_i t_i`.

See more: standard textbooks
Convention: the form of Kashiwara, for crystal bases at `q = 0`; forms of the same kind with another power of `q` or with `t_i⁻¹` in the adjoint of `F_i` are also in use. -/
structure IsPolarization
    (B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam)) : Prop where
  /-- The form is symmetric. -/
  symm : ∀ x y, B x y = B y x
  /-- `(u_lam, u_lam) = 1`. -/
  vector : B (IntegrableModule.vector W lam hlam) (IntegrableModule.vector W lam hlam) = 1
  /-- `(F_i x, y) = (x, q_i⁻¹ t_i E_i y)`. -/
  adjoint : ∀ (i : I) (x y : IntegrableModule W lam hlam),
    B (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i • x) y =
      B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum
            (W.torusDatum.root i) •
          Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i • y)

end Published3.QuantumCrystal
