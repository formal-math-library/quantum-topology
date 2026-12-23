import Canon.Published3.QuantumGroup.IntegralParameter
import Canon.QuantumGroup.UhCartan

/-!
# The even part of the integral form of De Concini and Procesi

The integral form `V_ℤ` of De Concini and Procesi of a quantum group is a module over the ring
`A = ℤ[v, v⁻¹]`. It is taken here inside the `h`-adic quantum group `U_h(𝔤)`.
-/

open PowerSeries

namespace Published3.DeConciniProcesi

open _root_.QuantumGroup

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- **The even Cartan part** `V_ℤ^{ev,0} = A[K_1^{±2}, …, K_ℓ^{±2}]` of the integral form of
De Concini and Procesi: the module over `A = ℤ[v, v⁻¹]` spanned by the elements `K_{2 γ}` of the
`h`-adic quantum group, for `γ` in the root lattice.

See more: habiro-le-unified-simple-lie p.56
Convention: every Cartan datum and every parameter `v = e^{t h}` are allowed; the source has a simple Lie algebra and `t = 1/2`. -/
noncomputable def evenCartanPart : Submodule (UhB.integerRing k t) (UhB k C t) :=
  Submodule.span (UhB.integerRing k t)
    (Set.range fun γ : I →₀ ℤ => (UhB.rootK k C t (2 • γ) : UhB k C t))

end Published3.DeConciniProcesi
