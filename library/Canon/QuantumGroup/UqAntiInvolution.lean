/-
The antiinvolution `ρ` of the Drinfeld–Jimbo quantum group.
-/
import Canon.QuantumGroup.Basic
import Canon.Lemmas.QuantumGroup.UqAntiInvolution

/-!
# The antiinvolution `ρ` of a quantum group

Let `U` be the Drinfeld–Jimbo quantum group with generators `E_i`, `F_i` and `K_μ`, and write
`q_i = q ^ (d i)`, `K̃_i = K (root i)` and `K̃_{-i} = K (-root i)`.  The antiinvolution `ρ` of
Khovanov and Lauda is the linear map of `U` that reverses products, is an involution, and has
`ρ (E_i) = q_i K̃_i F_i`, `ρ (F_i) = q_i K̃_{-i} E_i` and `ρ (K_μ) = K_μ`.

## Main definitions

* `QuantumGroup.Uq.antiInvolution`: the antiinvolution `ρ` of `U`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- The antiinvolution `ρ` of the Drinfeld–Jimbo quantum group `U` with generators `E_i`, `F_i`
and `K_μ`: the linear map `ρ : U → U` that sends `1` to `1` and reverses products,
`ρ (x y) = ρ (y) ρ (x)`, so that it is an algebra map from `U` to its opposite algebra, that is
an involution, `ρ (ρ x) = x`, and that has the values `ρ (E_i) = q_i K̃_i F_i`,
`ρ (F_i) = q_i K̃_{-i} E_i` and `ρ (K_μ) = K_μ` on the generators, where `q_i = q ^ (d i)`,
`K̃_i = K (root i)` and `K̃_{-i} = K (-root i)`.  Exactly one linear map of `U` has these
properties (`QuantumGroup.Uq.existsUnique_rho`).

See more: khovanov-lauda-iii p.8
Convention: over any field `k` and unit `q`, where the source has the field `ℚ(q)`; `d i` and `root i` are `i · i / 2` and `(i · i / 2) i` of the source, as for `Uq`. -/
noncomputable def antiInvolution (k : Type*) [Field k] (q : kˣ) (R : LatticeDatum C Λ) :
    Uq k q R →ₗ[k] Uq k q R :=
  have h : ∃! ρ : Uq k q R →ₗ[k] Uq k q R, ρ 1 = 1 ∧ (∀ x y, ρ (x * y) = ρ y * ρ x) ∧
      (∀ x, ρ (ρ x) = x) ∧
      (∀ i, ρ (E k q R i) = ((q ^ C.d i : kˣ) : k) • (K k q R (R.root i) * F k q R i)) ∧
      (∀ i, ρ (F k q R i) = ((q ^ C.d i : kˣ) : k) • (K k q R (-R.root i) * E k q R i)) ∧
      ∀ μ, ρ (K k q R μ) = K k q R μ :=
    existsUnique_rho R
  h.choose

end Uq

end QuantumGroup
