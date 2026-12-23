/-
The basis of monomials of a quantum torus and its universal property.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Skein.BasedQuantumTorus

/-!
# The basis of monomials and the universal property of a quantum torus

The quantum torus `T_ω(E)` of an additive commutative group `E` with a biadditive integer form is
the algebra `Skein.BasedQuantumTorus k ω form`, with the monomials `X^a`, `a ∈ E`, which multiply
by `X^a X^b = ω ^ (a, b) X^(a + b)`.

## Main definitions

* `Published2.QuantumTorus.monomialBasis ω form`: the monomials as a basis of the module.
* `Published2.QuantumTorus.lift ω form`: the maps of algebras out of the quantum torus are the
  families of elements, indexed by exponents, that multiply like the monomials.
-/

open Skein

namespace Published2.QuantumTorus

variable {k : Type*} [CommRing k] (ω : kˣ) {E : Type*} [AddCommGroup E] (form : E →+ E →+ ℤ)

/-- The **basis of monomials** of the quantum torus: the basis, indexed by the exponents `a ∈ E`,
whose vector with index `a` is the monomial `X^a`.

See more: le-quantum-teichmuller-trace-map p.4
See more: berenstein-zelevinsky-quantum-cluster p.8
See more: korinman-stated-skein-survey p.17
Convention: the monomials are Weyl-normalised, `X^a X^b = ω ^ (a, b) X^(a + b)`; `E` is any additive commutative group with a biadditive integer form, where the sources take `ℤ^I` or a lattice with a skew-symmetric form. -/
noncomputable def monomialBasis : Module.Basis E k (BasedQuantumTorus k ω form) :=
  Skein.QuantumTorus.basis ω form

/-- The **universal property** of the quantum torus: a family `f` of elements of a `k`-algebra
`B`, indexed by the exponents, with `f 0 = 1` and `f a * f b = ω ^ (a, b) • f (a + b)` is the same
thing as a map of algebras from the quantum torus to `B`, the one that sends each monomial `X^a` to
`f a`. The inverse sends a map of algebras to its values at the monomials.

See more: standard textbooks -/
noncomputable def lift {B : Type*} [Ring B] [Algebra k B] :
    {f : E → B // f 0 = 1 ∧ ∀ a b, f a * f b = ((ω ^ form a b : kˣ) : k) • f (a + b)} ≃
      (BasedQuantumTorus k ω form →ₐ[k] B) where
  toFun f := Skein.QuantumTorus.lift f.1 f.2.2 f.2.1
  invFun φ := ⟨fun a => φ (BasedQuantumTorus.X ω form a),
    (congrArg φ Skein.QuantumTorus.e_zero).trans (map_one φ),
    fun a b => (map_mul φ _ _).symm.trans
      ((congrArg φ (Skein.QuantumTorus.e_mul_e a b)).trans (map_smul φ _ _))⟩
  left_inv f := Subtype.ext (funext fun a => Skein.QuantumTorus.lift_e f.1 f.2.2 f.2.1 a)
  right_inv _ := Skein.QuantumTorus.algHom_ext fun a => Skein.QuantumTorus.lift_e _ _ _ a

end Published2.QuantumTorus
