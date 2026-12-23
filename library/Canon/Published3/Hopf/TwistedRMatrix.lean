/-
The comultiplication and the R-matrix of a twisted Hopf algebra.
-/
import Canon.Hopf.AdicAlgebra
import Canon.Lemmas.Hopf.TensorLegs

/-!
# Twisting a comultiplication and an R-matrix

Let `k` be a commutative ring, `I` an ideal of `k` and `H` a `k`-algebra.  Write `H ⊗̂ H` for the
`I`-adic completion of the algebra `H ⊗ H`; for `I = ⊥` it is `H ⊗ H` itself.  A comultiplication
of `H` and an R-matrix for it are changed by an invertible element `J` of `H ⊗̂ H`.

## Main definitions

* `Published3.twistComul J Δ`: the twisted comultiplication `x ↦ J⁻¹ Δ(x) J`.
* `Published3.twistRMatrix J R`: the twisted R-matrix `J₂₁⁻¹ R J`.
-/

namespace Published3

open scoped TensorProduct

open AdicAlgebra

variable {k : Type*} [CommRing k] {I : Ideal k} {H : Type*} [Ring H] [Algebra k H]

/-- The **twisted comultiplication** of a Hopf algebra, or quasi-bialgebra, `H` with
comultiplication `Δ`, for a twist `J`: the comultiplication `x ↦ J⁻¹ Δ(x) J` of `Hᴶ`.

See more: egno-tensor-categories p.128
Convention: `J` is any invertible element of the completion of `H ⊗ H` at an ideal `I`, which is `H ⊗ H` for `I = ⊥`; a twist is moreover normalised by the counit. -/
def twistComul (J : (completion I (H ⊗[k] H))ˣ) (Δ : H →ₐ[k] completion I (H ⊗[k] H)) :
    H →ₐ[k] completion I (H ⊗[k] H) :=
  Hopf.conjHom Δ J

/-- The **twisted R-matrix** of a quasitriangular Hopf algebra `(H, R)`, for a twist `J`: the
R-matrix `J₂₁⁻¹ R J` of `Hᴶ`, where `J₂₁` is `J` with its two tensor factors exchanged.

See more: egno-tensor-categories p.217
Convention: `J` is any invertible element of the completion of `H ⊗ H` at an ideal `I`, which is `H ⊗ H` for `I = ⊥`, and `R` is any element of it. -/
def twistRMatrix (J : (completion I (H ⊗[k] H))ˣ) (R : completion I (H ⊗[k] H)) :
    completion I (H ⊗[k] H) :=
  map I (Algebra.TensorProduct.comm k H H).toAlgHom J⁻¹.val * R * J.val

end Published3
