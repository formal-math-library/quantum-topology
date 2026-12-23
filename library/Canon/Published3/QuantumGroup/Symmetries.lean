/-
The antiinvolution `σ` and the rescalings of a quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.RescaleHom
import Canon.Lemmas.QuantumGroup.PBW.AntiInvolution

/-!
# Symmetries of a quantum group

Let `U` be the Drinfeld–Jimbo quantum group with generators `E_i`, `F_i` and `K_μ`.

## Main definitions

* `Published3.QuantumGroup.sigma`: the antiinvolution `σ`, which fixes the `E_i` and the `F_i` and
  inverts the `K_μ`.
* `Published3.QuantumGroup.rescale`: the automorphism with `E_i ↦ c_i E_i`, `F_i ↦ c_i⁻¹ F_i` and
  `K_μ ↦ K_μ`.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable (k : Type*) [Field k] (q : kˣ) {I : Type*} {Λ : Type*} [AddCommGroup Λ]
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The **antiinvolution `σ`** of the quantum group `U` with generators `E_i`, `F_i` and `K_μ`: the
linear map `σ : U → U` that reverses products, `σ (x y) = σ (y) σ (x)`, and has the values
`σ (1) = 1`, `σ (E_i) = E_i`, `σ (F_i) = F_i` and `σ (K_μ) = K_(-μ)`.  As a map from `U` to its
opposite algebra it is an algebra map.

See more: standard textbooks
See more: khovanov-lauda-iii p.8
Convention: `σ` inverts the `K_μ`; Khovanov and Lauda print `σ (K_μ) = K_μ`, against the relation between `K_μ` and `E_i`. Over any field `k` and unit `q`, where the sources have `ℚ(q)`. -/
def sigma : Uq k q R →ₗ[k] Uq k q R :=
  Uq.sigma k q R

/-- The **rescaling** of the quantum group `U` by a family of units `c_i` of the ground field: the
algebra automorphism of `U` with `E_i ↦ c_i E_i`, `F_i ↦ c_i⁻¹ F_i` and `K_μ ↦ K_μ`.  It multiplies
every element of weight `β = ∑ n_i α_i` by `∏ c_i ^ n_i`, the value at `β` of the character `χ` of
the root lattice with `χ (α_i) = c_i`.

See more: kolb-quantum-symmetric-kac p.16
Convention: the source's character `x` of the root lattice is given by its values `c_i` at the simple roots; over any field `k` and unit `q`. -/
def rescale (c : I → kˣ) : Uq k q R ≃ₐ[k] Uq k q R :=
  AlgEquiv.ofAlgHom (rescaleHom k q R c) (rescaleHom k q R c⁻¹) (rescaleHom_comp_inv c)
    (rescaleHom_inv_comp c)

end Published3.QuantumGroup

end
