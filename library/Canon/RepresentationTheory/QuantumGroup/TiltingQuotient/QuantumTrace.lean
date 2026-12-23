import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Core

noncomputable section
universe u

namespace QuantumGroup

variable (k : Type u) [Field k] {I : Type} [Fintype I] (A : Matrix I I ℤ) (d : I → ℕ)

/-- The grouplike `q^{2ρ} = K_{2ρ} = ∏_i K_i^{c_i}` in `U_q^L`, for `c : I → ℕ` with `A c = 2`
(that is, `∑_i a_ji c_i = 2` for every `j`). This encodes `⟨α_j^∨, 2ρ⟩ = 2`, so that
`∑_i c_i α_i = 2ρ`. `K_i` acts on weight `μ` by `q^{d_i ⟨α_i^∨, μ⟩}`. So, when
`d_i a_ij = d_j a_ji`, the product acts on weight `μ` by `q^{⟨2ρ, μ⟩}` and scales `E_j` by
`q^{2 d_j}`; the binders do not assume this symmetry.
`A c = 2` pins `c` only when `det A ≠ 0`; off that domain `c` is not unique (for example,
`[[1,1],[1,1]]` admits `(2,0)`, `(1,1)` and `(0,2)`). The sign is positive, as printed. The
product is taken in the order of `Finset.univ.toList`; the order is immaterial because the `K_i`
commute. The source's rule that `q^{λ}` acts on a vector of weight `λ'` by `q^{⟨λ, λ'⟩}` is in no
binder (`V` is any module);
Not claimed: that this element implements `S²` for the library's antipode. It does not; that is
`K_{-2ρ}`.
See more: sawin-roots-of-unity, §1 (end), unnumbered (pdf p. 9).
Catalogue: qt-def-quantum-trace-qtr. -/
def LusztigAt.twoRho (q : kˣ) (c : I → ℕ) (hc : A.mulVec (fun i => (c i : ℤ)) = fun _ => 2) :
    LusztigAt k A d q :=
  (Finset.univ.toList.map fun i => LusztigAt.gen k A d q (.K i) 1 ^ c i).prod

/-- Sawin's quantum trace of a `k`-linear endomorphism `f` of a `U_q^L`-module `V`:
`qtr_V(f) = tr_V(q^{2ρ} ∘ f)`, where `q^{2ρ}` is `LusztigAt.twoRho`. This is the form used on
endomorphisms, `qtr_V(hf)` (Sawin, pdf p. 25). At `sl₂` it is EGNO's `Tr_q(f) = Tr(f K)`.
The source takes `V` finite-dimensional and free over `A′`. Here the ring is a field (so freeness
is automatic) and finite-dimensionality is dropped: `LinearMap.trace` is `0` off the finite case,
so `qtr` is `0` on a `V` that is not finite-dimensional.
Not claimed here: the invariance `qtr(a⁽¹⁾ b S(a⁽²⁾)) = ε(a) qtr(b)`; multiplicativity on tensor
products; agreement with the trace taken with `K_{-2ρ}` on module maps. Each would need `Module.Finite`.
See more: sawin-roots-of-unity, §1 (end), unnumbered (pdf p. 9).
Catalogue: qt-def-quantum-trace-qtr. -/
def LusztigAt.qtr (q : kˣ) (c : I → ℕ) (hc : A.mulVec (fun i => (c i : ℤ)) = fun _ => 2)
    (V : Type u) [AddCommGroup V] [Module k V] [Module (LusztigAt k A d q) V]
    [IsScalarTower k (LusztigAt k A d q) V] (f : V →ₗ[k] V) : k :=
  LinearMap.trace k V (DistribSMul.toLinearMap k V (LusztigAt.twoRho k A d q c hc) ∘ₗ f)

/-- The printed functional `qtr_V : U_q^L → k`, `qtr_V(x) = tr_V(q^{2ρ} x)`: the quantum trace
`LusztigAt.qtr` of the action of `x` on `V`. It is `0` on a `V` that is not finite-dimensional.
Not claimed: that it is an invariant functional (a statement of a later stage).
See more: sawin-roots-of-unity, §1 (end), unnumbered (pdf p. 9).
Catalogue: qt-def-quantum-trace-qtr. -/
def LusztigAt.qtrFun (q : kˣ) (c : I → ℕ) (hc : A.mulVec (fun i => (c i : ℤ)) = fun _ => 2)
    (V : Type u) [AddCommGroup V] [Module k V] [Module (LusztigAt k A d q) V]
    [IsScalarTower k (LusztigAt k A d q) V] (x : LusztigAt k A d q) : k :=
  LusztigAt.qtr k A d q c hc V (DistribSMul.toLinearMap k V x)

/-- The quantum dimension `qdim(V) = qtr_V(1) = tr_V(q^{2ρ})` of a `U_q^L`-module `V`. It is `0`
on a `V` that is not finite-dimensional. The definition here is this one, not the Hopf-algebraic
`HopfAlgebra.FDRep.quantumDimension`, which needs a Hopf algebra and a pivotal element and so
cannot take `LusztigAt` for a general `A`.
Not claimed: `qdim(V ⊗ W) = qdim(V) qdim(W)`, nor the Weyl-type formula (2).
See more: sawin-roots-of-unity, §1 (end), unnumbered (pdf p. 9).
Catalogue: qt-def-quantum-trace-qtr. -/
def LusztigAt.qdim (q : kˣ) (c : I → ℕ) (hc : A.mulVec (fun i => (c i : ℤ)) = fun _ => 2)
    (V : Type u) [AddCommGroup V] [Module k V] [Module (LusztigAt k A d q) V]
    [IsScalarTower k (LusztigAt k A d q) V] : k :=
  LusztigAt.qtr k A d q c hc V LinearMap.id

end QuantumGroup
