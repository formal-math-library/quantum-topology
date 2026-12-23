/-
The bar involutions of Lusztig's algebras `'f` and `f`.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigAlgebra

/-!
# The bar involutions of `'f` and of `f`

Lusztig's free algebra `'f` on generators `θ_i`, `i : I`, over `ℚ(q) = RatFunc ℚ` carries the
bar involution `QuantumGroup.LusztigFree.bar`: it replaces `q` by `q⁻¹` in the coefficients of
the monomials `θ_{i₁} ⋯ θ_{iₖ}`.  It preserves the radical of Lusztig's bilinear form, so it
induces a map on the quotient `f` of `'f` by the radical.

## Main definitions

* `QuantumGroup.LusztigFree.barInvolution`: the bar involution of `'f` as a ring automorphism.
* `QuantumGroup.LusztigAlgebraB.barInvolution C`: the induced ring automorphism of `f`.
-/

namespace QuantumGroup

variable {I : Type*}

/-- The bar involution of the free algebra `'f`, as a ring automorphism: the ring homomorphism
`LusztigFree.bar`, which is its own inverse. -/
noncomputable def LusztigFree.barInvolution :
    FreeAlgebra (RatFunc ℚ) I ≃+* FreeAlgebra (RatFunc ℚ) I :=
  RingEquiv.ofRingHom LusztigFree.bar LusztigFree.bar (RingHom.ext LusztigFree.bar_bar)
    (RingHom.ext LusztigFree.bar_bar)

/-- The bar involution of `'f` maps the radical of Lusztig's form onto itself. -/
theorem LusztigFree.formRadical_eq_map_barInvolution (C : CartanDatum I) :
    LusztigFree.formRadical C =
      (LusztigFree.formRadical C).map (LusztigFree.barInvolution (I := I)).toRingHom := by
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
  · have h := Ideal.mem_map_of_mem (LusztigFree.barInvolution (I := I)).toRingHom
      (LusztigFree.bar_mem_radical C hx)
    rwa [show (LusztigFree.barInvolution (I := I)).toRingHom (LusztigFree.bar x) = x from
      LusztigFree.bar_bar x] at h
  · exact LusztigFree.bar_mem_radical C hx

/-- The bar involution of Lusztig's algebra `f` of a Cartan datum `C`: the ring automorphism of
the quotient `f` of the free algebra `'f` by the radical of Lusztig's bilinear form that is
induced by the bar involution of `'f`, the map that replaces `q` by `q⁻¹` in the coefficients
`c_m ∈ ℚ(q)` of an element `Σ c_m m`, where `m` runs over the monomials `θ_{i₁} ⋯ θ_{iₖ}`.  It is
antilinear over `ℚ(q)`, fixes the image of every monomial and is its own inverse.

See more: khovanov-lauda-i p.37
See more: khovanov-lauda-i p.38
Convention: `ℚ(q)` is `RatFunc ℚ` with `q = RatFunc.X`; the algebra `f` is taken for every Cartan datum, and a graph without loops and multiple edges gives the datum `KLRAlgebra.graphCartanDatum`. -/
noncomputable def LusztigAlgebraB.barInvolution (C : CartanDatum I) :
    LusztigAlgebraB C ≃+* LusztigAlgebraB C :=
  Ideal.quotientEquiv (LusztigFree.formRadical C) (LusztigFree.formRadical C)
    LusztigFree.barInvolution (LusztigFree.formRadical_eq_map_barInvolution C)

end QuantumGroup
