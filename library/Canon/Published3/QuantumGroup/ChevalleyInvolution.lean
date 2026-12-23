/-
The Chevalley involution of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.Hopf

/-!
# The Chevalley involution of `U_q(𝔤)`

## Main definition

* `Published3.chevalleyInvolution`: the involution `ω` of a quantum group, which
  exchanges `E_i` and `F_i` and inverts the `K_μ`.
-/

noncomputable section

namespace Published3

open _root_.QuantumGroup

/-- The Chevalley involution `ω` of the quantum group `U` of the lattice data `R` over a field `k`
at a unit `q`: the `k`-linear automorphism of the algebra `U` with `ω (E_i) = F_i`,
`ω (F_i) = E_i` and `ω (K_μ) = K_(-μ)`.

See more: khovanov-lauda-iii p.8
Convention: the field and the unit `q` are arbitrary, where the source has `ℚ(q)` and its variable. -/
def chevalleyInvolution {I Λ : Type*} [AddCommGroup Λ] (k : Type*) [Field k] (q : kˣ)
    {C : CartanDatum I} (R : LatticeDatum C Λ) : Uq k q R ≃ₐ[k] Uq k q R :=
  Uq.chevalley k q R

end Published3

end
