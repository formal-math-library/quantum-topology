/-
The antiinvolution of a quantum group for which the polarization is contravariant.
-/
import Canon.Published3.QuantumGroup.Symmetries
import Canon.QuantumGroup.UqAntiInvolution

/-!
# The antiinvolution of the polarization

The polarization of an integrable highest weight module of a quantum group is a symmetric bilinear
form for which every element of the quantum group has an adjoint in the quantum group.

## Main definition

* `Published3.QuantumGroup.polarAdjoint k q R`: the map that takes an element to its adjoint.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The **antiinvolution of the polarization** of the quantum group `U` with generators `E_i`, `F_i`
and `K_μ`: the linear map `φ : U → U` that reverses products, is an involution, and has the values
`φ (F_i) = q_i E_i K̃_i = q_i⁻¹ K̃_i E_i`, `φ (E_i) = q_i F_i K̃_{-i} = q_i⁻¹ K̃_{-i} F_i` and `φ
(K_μ) = K_μ`, where `q_i = q ^ (d i)` and `K̃_{±i} = K (± root i)`.  For the polarization `( , )` of
an integrable highest weight module `φ (u)` is the adjoint of `u`: `(u x, y) = (x, φ (u) y)`.

It is `σ ρ σ` for the antiinvolution `σ`, which fixes the `E_i` and the `F_i` and inverts the `K_μ`,
and the antiinvolution `ρ`, which has the same values with `q_i⁻¹` and `K̃_{-i}` in the place of
`q_i` and `K̃_i`.

See more: standard notion (Jeong, Kang, Kashiwara, Crystal bases for quantum generalized Kac-Moody algebras,
arXiv:math/0305390, §2, eqs. (2.2), (2.3) (after Kashiwara, 1991))
Convention: any field `k` and unit `q`, where the source has `ℚ(q)`; other authors have the adjoint `K̃_{-i} E_i`, up to a power of `q`, or `E_i` for `F_i`. -/
noncomputable def polarAdjoint (k : Type*) [Field k] (q : kˣ) {I Λ : Type*} [AddCommGroup Λ]
    {C : CartanDatum I} (R : LatticeDatum C Λ) : Uq k q R →ₗ[k] Uq k q R :=
  sigma k q R ∘ₗ Uq.antiInvolution k q R ∘ₗ sigma k q R

end Published3.QuantumGroup
