/-
The Hopf link pairing on the representation ring of the h-adic quantum group of `𝔰𝔩₂`.
-/
import Canon.QuantumGroup.UhClasp
import Canon.Lemmas.QuantumGroup.UhStandardRep
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.LongestWords

/-!
# The Hopf link pairing of `U_h(𝔰𝔩₂)`

Let `U_h` be the `h`-adic quantum group of `𝔰𝔩₂` at `v = e^{h/2}`, with antipode `S` and
universal R-matrix `R`, and let `V_n` be its module of rank `n + 1`.  The universal invariant of
the clasp bottom tangle is the clasp element `J = (S ⊗̂ id)(R₂₁ R)` of the completed tensor
square of `U_h`, and the Hopf link pairing of two elements `x`, `y` of the representation ring
is the value on `J` of the tensor product of the quantum traces in `x` and in `y`.

## Main definitions

* `QuantumGroup.UhB.stdQuantumTrace k n`: the quantum trace `x ↦ tr (K⁻¹ x)` in `V_n`.
* `QuantumGroup.UhB.quantumTraceIn k x`: its linear extension to the representation ring.
* `QuantumGroup.UhB.hopfLinkPairing k x y`: the Hopf link pairing `⟨x, y⟩`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

variable (k : Type*) [Field k] [CharZero k]

/-- The quantum trace `tr_q^{V_n}` in the module `V_n` of rank `n + 1` of the `h`-adic quantum
group of `𝔰𝔩₂` at `v = e^{h/2}`: the `k⟦X⟧`-linear form `x ↦ tr (ρ_n (K⁻¹ x))`, the trace of the
matrix by which `K⁻¹ x` acts on `V_n`.  The module `V_n` is `stdRep`: it has a basis
`e_0, …, e_n` with `E e_b = [n - b + 1] e_{b - 1}`, `F e_b = [b + 1] e_{b + 1}` and
`H e_b = (n - 2 b) e_b`. -/
noncomputable def stdQuantumTrace (n : ℕ) :
    UhB k (CartanDatum.typeA 1) (halfParameter k) →ₗ[k⟦X⟧] k⟦X⟧ :=
  Matrix.traceLinearMap (Fin (n + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ
    (stdRep k (CartanDatum.typeA 1) (halfParameter k) n
      (constantCoeff_halfParameter_ne_zero k)).toLinearMap ∘ₗ
    LinearMap.mulLeft k⟦X⟧
      (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
        UhB k (CartanDatum.typeA 1) (halfParameter k))

/-- The quantum trace `tr_q^x` in an element `x = ∑ x_n V_n` of the representation ring of the
`h`-adic quantum group of `𝔰𝔩₂`, given by its finitely many coefficients `x_n` in `k⟦X⟧`: the
linear form `∑ x_n tr_q^{V_n}`. -/
noncomputable def quantumTraceIn (x : ℕ →₀ k⟦X⟧) :
    UhB k (CartanDatum.typeA 1) (halfParameter k) →ₗ[k⟦X⟧] k⟦X⟧ :=
  Finsupp.linearCombination k⟦X⟧ (stdQuantumTrace k) x

/-- The Hopf link pairing `⟨x, y⟩` of two elements of the representation ring of the `h`-adic
quantum group `U_h(𝔰𝔩₂)` at `v = e^{h/2}`: the value `(tr_q^x ⊗̂ tr_q^y)(J)` of the tensor
product of the quantum traces in `x` and in `y` on the universal invariant
`J = (S ⊗̂ id)(R₂₁ R) = ∑ S(α) S(β') ⊗ α' β` of the clasp bottom tangle, the clasp element
`claspElement` of `U_h(𝔰𝔩₂)`, where `S` is the antipode and `R = ∑ α ⊗ β = ∑ α' ⊗ β'` the
universal R-matrix.  An element of the representation ring is given by its coefficients: `x n`
is the coefficient of the module `V_n` of rank `n + 1`, so that `Finsupp.single n 1` is `V_n`,
and `tr_q^x = ∑ x_n tr_q^{V_n}` with `tr_q^{V_n}(a) = tr (K⁻¹ a)` on `V_n`.  The pairing is a
symmetric `k⟦X⟧`-bilinear form with `⟨V_m, V_n⟩ = [(m + 1)(n + 1)]`, a quantum integer at `v`;
so on the elements with coefficients in the subring `ℤ[v, v⁻¹]` of `k⟦X⟧` its values lie in
`ℤ[v, v⁻¹]`, and the pairing of the representation ring over `ℤ[v, v⁻¹]` is its restriction to
them.

See more: habiro-unified-wrt p.23
See more: habiro-unified-wrt p.23
Convention: `k` is any field of characteristic zero, for the source's `ℚ`; the representation ring with coefficients in `k⟦X⟧` enters as the free module `ℕ →₀ k⟦X⟧` on the modules `V_n`, and its product is not used; `U_h(𝔰𝔩₂)` is `UhB k (CartanDatum.typeA 1) (halfParameter k)`, with `K = v^H`, `Δ E = E ⊗ 1 + K ⊗ E` and `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`, and `R = D Θ⁻¹` is `universalRMatrix` along the one-letter word `[0]`, the reduced word of the longest element of the Weyl group. -/
noncomputable def hopfLinkPairing (x y : ℕ →₀ k⟦X⟧) : k⟦X⟧ :=
  Hadic.completedTensorForm k (quantumTraceIn k x) (quantumTraceIn k y)
    (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
      ⟨[0], CartanDatum.isLongestWord_typeA_one⟩)

end UhB

end QuantumGroup
