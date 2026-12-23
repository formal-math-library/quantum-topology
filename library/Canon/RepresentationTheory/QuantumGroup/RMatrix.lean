import Canon.RepresentationTheory.QuantumGroup.Verma
import Canon.Topology.Knot.Braid.Group
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

open TensorProduct

namespace TensorPower

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- The identification `W ⊗ W ≃ W^{⊗2}` of the tensor square with the second tensor power: it
sends `x ⊗ y` to the pure tensor of the family `(x, y)`. -/
noncomputable def tensorSquareEquiv : W ⊗[F] W ≃ₗ[F] ⨂[F]^2 W :=
  (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => W) 0).symm
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => W) 0).symm).trans
    mulEquiv

/-- The operator `id^{⊗a} ⊗ c ⊗ id^{⊗b}` on `W^{⊗(a+2+b)}`, for a linear automorphism `c` of
`W ⊗ W`: with the tensor factors numbered from `0`, it is `c` on the factors `a` and `a + 1` and
the identity on the `a` factors before them and on the `b` factors after them. -/
noncomputable def pairCongr (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (a b : ℕ) :
    ⨂[F]^(a + 2 + b) W ≃ₗ[F] ⨂[F]^(a + 2 + b) W :=
  mulEquiv.symm ≪≫ₗ
    TensorProduct.congr
      (mulEquiv.symm ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl F _) (tensorSquareEquiv.symm ≪≫ₗ c ≪≫ₗ
          tensorSquareEquiv) ≪≫ₗ mulEquiv)
      (LinearEquiv.refl F _) ≪≫ₗ
    mulEquiv

end TensorPower

namespace QuantumGroup

section BraidRepresentation

open TensorPower

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- The operator `id^{⊗i} ⊗ c ⊗ id^{⊗(m-2-i)}` on `W^{⊗m}` of the Artin generator with the index
`i : Fin (m - 1)`: with the tensor factors numbered from `0`, it is `c` on the factors `i` and
`i + 1` and the identity on the others. -/
noncomputable def braidGeneratorAction (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (m : ℕ) (i : Fin (m - 1)) :
    ⨂[F]^m W ≃ₗ[F] ⨂[F]^m W :=
  TensorPower.cast F W (show m = i + 2 + (m - 2 - i) by have := i.isLt; omega) ≪≫ₗ
    pairCongr c i (m - 2 - i) ≪≫ₗ
    TensorPower.cast F W (show (i : ℕ) + 2 + (m - 2 - i) = m by have := i.isLt; omega)

/-- The action of braid words on `W^{⊗m}` defined by a linear automorphism `c` of `W ⊗ W`: the
homomorphism from the free group on the `m - 1` Artin generators that sends the generator with
the index `i` to `braidGeneratorAction c m i`. -/
noncomputable def braidWordHom (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (m : ℕ) :
    FreeGroup (Fin (m - 1)) →* (⨂[F]^m W ≃ₗ[F] ⨂[F]^m W) :=
  FreeGroup.lift (braidGeneratorAction c m)

/-- The braid group representation `Φ : B_m → Aut (W^{⊗m})` on the tensor powers of a vector
space `W` defined by a linear automorphism `c` of `W ⊗ W`, an R-matrix: the group homomorphism
that sends the Artin generator `σ_i` to `id^{⊗(i-1)} ⊗ c ⊗ id^{⊗(m-i-1)}`, which is `c` on the
`i`-th and the `(i+1)`-th tensor factor and the identity on the other factors; the inverse of a
generator then goes to the same operator formed with `c⁻¹`. The hypothesis `hc` says that these
operators satisfy the braid relations: every relator of the presentation of `B_m` goes to the
identity under the homomorphism `braidWordHom c m` from the free group on the generators. It
holds whenever `c` satisfies the Yang–Baxter equation.

See more: murakami-intro-volume-conjecture p.4
Convention: generators and tensor factors are numbered from 0, so the source's σ_i is `BraidGroup.sigma` at i - 1; W is any vector space over any field and c any automorphism of W ⊗ W whose operators satisfy the braid relations, where the source has an R-matrix on a finite-dimensional complex space; any m. -/
noncomputable def braidGroupRepresentation (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (m : ℕ)
    (hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, braidWordHom c m r = 1) :
    BraidGroup m →* (⨂[F]^m W ≃ₗ[F] ⨂[F]^m W) :=
  PresentedGroup.toGroup hc

end BraidRepresentation

end QuantumGroup
