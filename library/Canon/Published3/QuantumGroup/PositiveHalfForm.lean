/-
The symmetric bilinear form on the positive half of a quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.PositiveHalfForm

/-!
# The bilinear form on the positive half

Let `U⁺` be the positive half of a quantum group: the algebra presented by generators `θ_i` and
the quantum Serre relations.

## Main definition

* `Published3.QuantumGroup.PositiveHalf.form k q C`: the symmetric bilinear form on `U⁺` for which
  multiplication by `θ_i` from the left and the skew derivation `_i r` are adjoint.
-/

noncomputable section

namespace Published3.QuantumGroup.PositiveHalf

open _root_.QuantumGroup

/-- **Kashiwara's symmetric bilinear form** on the positive half `U⁺` of a quantum group: the one
symmetric bilinear form with

* `(1, 1) = 1`;
* `(θ_i x, y) = (x, _i r (y))` for every index `i` and all `x` and `y`, where `_i r = e_i'` is the
  skew derivation with `_i r (θ_j y) = δ_ij y + q ^ (α_i, α_j) θ_j _i r (y)`.

On the elements of weight `∑ n_i α_i` it is the product of the factors `(1 - q_i⁻²) ^ n_i` times
Lusztig's form, for which `(θ_i, θ_i) = (1 - q_i⁻²)⁻¹`.

Original citation: Kashiwara, On crystal bases of the Q-analogue of universal enveloping algebras.
See more: standard notion (Kimura, Quantum unipotent subgroup and dual canonical basis, arXiv:1010.4242,
§2.2.2, eq. (2.10) (after Kashiwara, 1991))
Convention: over any field `k` and unit `q`, which is the inverse of Kashiwara's `q`; on the algebra with generators `θ_i` and the quantum Serre relations, in place of the isomorphic algebra of the `f_i`. -/
def form (k : Type*) [Field k] (q : kˣ) {I : Type*} (C : CartanDatum I) :
    LinearMap.BilinForm k (PositiveHalf k q C) :=
  Exists.choose (ExistsUnique.exists (show ∃! B : LinearMap.BilinForm k (PositiveHalf k q C),
    (∀ x y, B x y = B y x) ∧ B 1 1 = 1 ∧
      ∀ i x y, B (theta k q C i * x) y = B x (der k q C i y) from existsUnique_form))

end Published3.QuantumGroup.PositiveHalf

end
