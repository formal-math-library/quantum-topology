import Canon.Lemmas.Soergel.Monoidal
import Canon.Soergel.CartanRouquier

/-!
# The morphisms between `B_s ⊗ X` and `X`

For a simple reflection `s` of a realization, Soergel's bimodule `B_s = R ⊗ R(1)`, the tensor
product over the polynomials fixed by `s`, has the multiplication morphism `m_s : B_s → R` and its
adjoint `R → B_s`, both of degree one. They are the differentials of the Rouquier complexes of `s`
and of its inverse. Tensoring them over `R` with a complex `X` of graded bimodules gives

* `Published3.Soergel.multiplicationMorphism`: the morphism `B_s ⊗ X → X(1)`;
* `Published3.Soergel.adjointMorphism`: the morphism `X(-1) → B_s ⊗ X`.
-/

open Soergel Soergel.BimoduleComplex

noncomputable section

namespace Published3

namespace Soergel

variable (k : Type) [Field k] {n : ℕ} {B : Type*} {W : CoxeterMatrix B}
  (P : W.Realization k (Fin n → k)) (s : B) (X : BimoduleComplex k n)

/-- The multiplication morphism `m_s ⊗ X : B_s ⊗ X → X(1)`, for a simple reflection `s` and a
complex `X` of graded bimodules over the polynomial ring `R`: the tensor product over `R` of the
multiplication `m_s : B_s → R`, `p ⊗ q ↦ p q`, with the identity of `X`, where `R ⊗ X` is
identified with `X`. For `X = R` it is the differential of the Rouquier complex of `s`.

See more: libedinsky-gentle-intro-soergel p.23
See more: elias-williamson-soergel-calculus p.5 -/
def multiplicationMorphism :
    ((reflectionBimodule k P s).tensor X).carrier →ₗ[k] X.carrier :=
  (leftUnitEquiv X).symm.toLinearMap ∘ₗ
    tensorMap (M := reflectionBimodule k P s) (M' := regular k n) (reflectionMul k P s)
      LinearMap.id (fun i => LinearMap.congr_fun ((reflectionMul_isHom k P s).2.1 i))
      fun _ _ => rfl

variable [CharZero k]

/-- The morphism `X(-1) → B_s ⊗ X` adjoint to the multiplication, for a simple reflection `s` with
root `α_s` and a complex `X` of graded bimodules over the polynomial ring `R`: the tensor product
over `R` of the morphism `R → B_s`, `1 ↦ α_s ⊗ 1 + 1 ⊗ α_s`, with the identity of `X`, where `X`
is identified with `R ⊗ X`. For `X = R` it is the differential of the Rouquier complex of the
inverse of `s`.

See more: libedinsky-gentle-intro-soergel p.23
Convention: other sources take half of this morphism, `1 ↦ ½ (α_s ⊗ 1 + 1 ⊗ α_s)`. -/
def adjointMorphism : X.carrier →ₗ[k] ((reflectionBimodule k P s).tensor X).carrier :=
  tensorMap (M := regular k n) (M' := reflectionBimodule k P s) (reflectionUnit k P s)
      LinearMap.id (fun i => LinearMap.congr_fun ((reflectionUnit_isHom k P s).2.1 i))
      (fun _ _ => rfl) ∘ₗ
    (leftUnitEquiv X).toLinearMap

end Soergel

end Published3
