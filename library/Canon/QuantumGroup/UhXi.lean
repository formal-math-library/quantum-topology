/-
The homomorphism `ξ` from the representation ring of the h-adic quantum group of `𝔰𝔩₂` to its
centre.
-/
import Canon.QuantumGroup.UhHopfLinkPairing
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing
import Canon.Lemmas.QuantumGroup.UhXiHom
import Canon.Lemmas.RootSystem.LongestWords

/-!
# The homomorphism `ξ` of `U_h(𝔰𝔩₂)`

Let `U_h` be the `h`-adic quantum group of `𝔰𝔩₂` at `v = e^{h/2}`, with antipode `S` and
universal R-matrix `R`, and let `V_n` be its module of rank `n + 1`.  The universal invariant of
the clasp bottom tangle is the clasp element `J = (S ⊗̂ id)(R₂₁ R)` of the completed tensor
square of `U_h`.  Its slice `(id ⊗̂ tr_q^y)(J)` by the quantum trace in an element `y` of the
representation ring is a central element `ξ(y)` of `U_h`, and `ξ` is a homomorphism of algebras
from the representation ring to the centre of `U_h`.

## Main definitions

* `QuantumGroup.UhB.xi k hV`: the homomorphism `ξ` on a representation ring `(R, V)`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

variable (k : Type*) [Field k] [CharZero k]

/-- The homomorphism `ξ` from the representation ring of the `h`-adic quantum group
`U_h(𝔰𝔩₂)` at `v = e^{h/2}` to the centre `Z(U_h(𝔰𝔩₂))`: the homomorphism of `k⟦X⟧`-algebras
with

`ξ(y) = (id ⊗̂ tr_q^y)(J) = ∑ S(α) S(β') tr_q^y(α' β)`,

the slice, by the quantum trace in `y`, of the universal invariant
`J = (S ⊗̂ id)(R₂₁ R) = ∑ S(α) S(β') ⊗ α' β` of the clasp bottom tangle, the clasp element
`claspElement` of `U_h(𝔰𝔩₂)`; here `S` is the antipode and `R = ∑ α ⊗ β = ∑ α' ⊗ β'` the
universal R-matrix.  The representation ring is an algebra `R` over `k⟦X⟧` with the classes
`V n` of the modules `V_n` of rank `n + 1`, as in `QuantumSl2.IsRepresentationRing`.  The quantum
trace in `V_n` is `tr_q^{V_n}(x) = tr (K⁻¹ x)` on `V_n`, the quantum trace in `y = ∑ a_n V_n` is
`tr_q^y = ∑ a_n tr_q^{V_n}`, and `ξ` is the linear map with `ξ(V_n) = (id ⊗̂ tr_q^{V_n})(J)`.
These values are central, the value at `V_0` is `1`, and they multiply by the Clebsch–Gordan
rule of the classes `V_n`, because `ξ(V_n)` acts on every `V_m` by the quantum integer `[n + 1]`
at `v^(m + 1)` and the modules `V_m` separate the elements of `U_h(𝔰𝔩₂)`; so `ξ` preserves
products and the unit.  Being linear over `k⟦X⟧`, it is continuous for the `h`-adic topologies.
For example, `ξ(V_1)` is the quantum Casimir element `(v - v⁻¹)² F E + v K + v⁻¹ K⁻¹`.

See more: habiro-unified-wrt p.22
See more: habiro-unified-wrt p.22
Convention: `k` is any field of characteristic zero, for the source's `ℚ`, and `(R, V)` any representation ring over `k⟦X⟧`, which exists and is unique up to a unique isomorphism matching the classes `V n`; `U_h(𝔰𝔩₂)` is `UhB k (CartanDatum.typeA 1) (halfParameter k)`, with `K = v^H`, `Δ E = E ⊗ 1 + K ⊗ E` and `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`, and `R = D Θ⁻¹` is `universalRMatrix` along the one-letter word. -/
noncomputable def xi {R : Type*} [Ring R] [Algebra k⟦X⟧ R] {V : ℕ → R}
    (hV : QuantumSl2.IsRepresentationRing k⟦X⟧ V) :
    R →ₐ[k⟦X⟧] Subalgebra.center k⟦X⟧ (UhB k (CartanDatum.typeA 1) (halfParameter k)) :=
  AlgHom.ofLinearMap
    ((Module.Basis.mk hV.linearIndependent hV.span_range.ge).constr k⟦X⟧ fun n =>
      (⟨Hadic.completedTensorSliceLeft (stdQuantumTrace k n)
          (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩),
        sliceLeft_stdQuantumTrace_claspElement_mem_center k n⟩ :
        Subalgebra.center k⟦X⟧ (UhB k (CartanDatum.typeA 1) (halfParameter k))))
    (hV.constr_subtype_one _ _ _ (sliceLeft_stdQuantumTrace_claspElement_mul k)
      (sliceLeft_stdQuantumTrace_zero_claspElement k))
    (hV.constr_subtype_mul _ _ _ (sliceLeft_stdQuantumTrace_claspElement_mul k))

end UhB

end QuantumGroup
