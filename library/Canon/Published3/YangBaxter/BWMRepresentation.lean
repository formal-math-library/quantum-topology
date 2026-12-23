import Canon.Lemmas.Links3.Kauffman.Relations

/-!
# The Birman–Wenzl–Murakami algebra acting on tensor powers

A Kauffman braiding on `V` makes the Birman–Wenzl–Murakami algebra of Tuba and Wenzl act on the
tensor powers of `V`, as the crossing and the cap followed by the cup satisfy the Kauffman skein
relations.

## Main definitions

* `Published3.KauffmanBraiding.bwmRepresentation`: the representation on the `n`-th tensor power.
-/

open scoped TensorProduct

namespace Published3

/-- The **representation of the Birman–Wenzl–Murakami algebra** `D_n(r, q)` **on the tensor power**
`V^{⊗n}` given by a Kauffman braiding on `V` with crossing `σ`, cup `ι` and cap `π`: the algebra
homomorphism that sends the generator `T_i` to `σ` and the generator `E_i` to `ι ∘ π`, both acting
on the factors `i` and `i + 1`.

See more: tuba-wenzl-braided p.24
See more: tuba-wenzl-braided p.19
Convention: `D_n(r, q)` is `BWMAlgebra K r d (q⁻¹ - q) n` with `T_i = g i`, `E_i = e i`, where `d = π(ι)` is the value of a circle; generators and tensor factors are numbered from 0; for `q = ±1` it is the source's Brauer algebra. -/
noncomputable def KauffmanBraiding.bwmRepresentation {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {q r : Kˣ} (D : KauffmanBraiding K V q r) (n : ℕ) :
    BWMAlgebra K r (D.cap D.cup) ((q : K)⁻¹ - q) n →ₐ[K] Module.End K (⨂[K]^n V) :=
  BWMAlgebra.lift
    (G := fun i => Units.map (YangBaxter.adjacentHom K V n i).toMonoidHom
      (LinearMap.GeneralLinearGroup.ofLinearEquiv D.crossing))
    (E := fun i => TensorPower.adjacentOperator K V n i (D.cap.smulRight D.cup))
    (D.relations n)

end Published3
