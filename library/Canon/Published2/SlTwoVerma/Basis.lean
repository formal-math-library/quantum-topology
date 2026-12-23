import Canon.Lemmas.Links2.SlTwoVerma.Basis

/-!
# The standard basis of a Verma module of quantum `𝔰𝔩₂`

## Main definition

* `Published2.SlTwoVerma.basis q s`: the vectors `v, F v, F² v, …`, with `v` the generator.
-/

namespace Published2.SlTwoVerma

open QuantumGroup

/-- The **standard basis** `v, F v, F² v, …` of the Verma module of `U_q(𝔰𝔩₂)` with the highest
weight `s` and the highest weight vector `v`.

See more: standard textbooks
Convention: the highest weight is any nonzero element `s` of the field `k`, and `q` may be a root of unity; the page has `s = q ^ λ` for an integer `λ`, and `q` not a root of unity. -/
noncomputable def basis {k : Type*} [Field k] (q s : kˣ) : Module.Basis ℕ k (VermaModule q s) :=
  Module.Basis.mk
    (v := fun j => Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s)
    (linearIndependent_F_pow_smul_vac q s) (span_F_pow_smul_vac q s).ge

end Published2.SlTwoVerma
