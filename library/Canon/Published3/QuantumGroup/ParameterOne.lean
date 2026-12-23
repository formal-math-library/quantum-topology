/-
The half of a quantum group at parameter one and the enveloping algebra.
-/
import Canon.Lemmas.Links3.QuantumGroup.VermaAction

/-!
# The half of a quantum group at parameter one

At `q = 1` the quantum Serre relations of a Cartan datum are the relations of Serre between the
generators `f_i` of its Lie algebra `𝔤`.  So the half of the quantum group maps to the enveloping
algebra `U(𝔤)`, and it carries the Verma modules of `𝔤`, which are free of rank one over `U(𝔫⁻)`.

## Main definitions

* `Published3.QuantumGroup.PositiveHalf.toEnvelopingF`: the algebra map `θ_i ↦ f_i` to `U(𝔤)`.
* `Published3.QuantumGroup.PositiveHalf.vermaAction`: the action of `U(𝔤)` on the half that makes it
  the Verma module of a given highest weight.
-/

noncomputable section

namespace Published3.QuantumGroup.PositiveHalf

open _root_.QuantumGroup _root_.QuantumGroup.ReductiveDatum.lieAlgebra
open UniversalEnvelopingAlgebra (ι)

variable (k : Type*) [Field k] {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- The **specialisation at `q = 1`** of the negative half of the quantum group of a Cartan datum
`C`: the algebra map from the half at the parameter `1` to the enveloping algebra `U(𝔤)` of the Lie
algebra `𝔤` of `C` that sends each generator `θ_i`, which is `F_i` in the quantum group, to the
Chevalley generator `f_i`.

See more: standard notion (Voigt and Yuncken, Complex semisimple quantum groups and representation theory,
arXiv:1705.05661, Proposition 2.24)
Convention: `𝔤` is given by Serre's presentation, with one `h_i` for each index. -/
def toEnvelopingF :
    PositiveHalf k 1 C →ₐ[k] UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
  lift k 1 C (fun i => ι k (serreF k C.cartan i)) fun _ _ => qSerre_one_serreF

/-- The action of the enveloping algebra `U(𝔤)` of the Lie algebra of a Cartan datum `C` on the half
of the quantum group at the parameter `1` that makes it the **Verma module** of highest weight
`lam`: each `f_i` multiplies by the generator `θ_i` on the left, and `1` is the highest weight
vector, which every `e_i` kills and `h_i` multiplies by `lam i`.  There is exactly one such action.
With `lam = 0` this is the Verma module of highest weight zero.

See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Definition 25.6, Proposition
25.7; Kirillov, Introduction to Lie Groups and Lie Algebras; Jeong, Kang and Kashiwara, Crystal
bases for quantum generalized Kac-Moody algebras, arXiv:math/0305390)
Convention: `𝔤` is given by Serre's presentation, with one `h_i` for each index, so that a weight is a family of scalars `lam i`. -/
def vermaAction (lam : I → k) :
    UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k]
      Module.End k (PositiveHalf k 1 C) :=
  Exists.choose (ExistsUnique.exists (show ∃! ρ : UniversalEnvelopingAlgebra k
      (Matrix.ToLieAlgebra k C.cartan) →ₐ[k] Module.End k (PositiveHalf k 1 C),
    (∀ i x, ρ (ι k (serreF k C.cartan i)) x = theta k 1 C i * x) ∧
      ∀ i, ρ (ι k (serreE k C.cartan i)) 1 = 0 ∧ ρ (ι k (serreH k C.cartan i)) 1 = lam i • 1
    from existsUnique_vermaAction lam))

end Published3.QuantumGroup.PositiveHalf

end
