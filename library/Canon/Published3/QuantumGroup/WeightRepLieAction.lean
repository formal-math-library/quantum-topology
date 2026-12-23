/-
The action of the Lie algebra of a root datum on a weight representation at the parameter one.
-/
import Canon.Lemmas.Links3.QuantumGroup.LieActionExists

/-!
# Weight representations at the parameter one as representations of a Lie algebra

At the parameter `1` the relations of a quantum group are those of the Lie algebra `𝔤` of its root
datum.  So `𝔤` acts on the weight representations at this parameter.

## Main definition

* `Published3.QuantumGroup.WeightRep.lieAction k M`: the action of `𝔤` on `M`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup _root_.QuantumGroup.ReductiveDatum.lieAlgebra

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} (k : Type*) [Field k] [CharZero k] {S : Type u} [CommRing S]
  [Algebra k S]

/-- The **action of the Lie algebra** `𝔤` of a connected reductive group `G` on a weight
representation `M` of the quantum group of `G` at the parameter `1`.  It takes the bracket to the
commutator of operators.  The generators `e_i` and `f_i` of `𝔤` act as the operators `E_i` and `F_i`
of `M`, and the element `h_μ` of the torus, for a coweight `μ`, multiplies the vectors of weight `x`
by the integer `⟨μ, x⟩`.  There is exactly one such action.  Here `𝔤` is a Lie algebra over a field
`k` of characteristic zero and `M` is a module over a commutative `k`-algebra `S`, on which `𝔤` acts
by `S`-linear maps.

See more: standard notion (Lusztig, Introduction to Quantum Groups, 33.1) -/
def lieAction (M : WeightRep G.coroot_root S 1) :
    G.lieAlgebra k →ₛₗ[algebraMap k S] Module.End S M.V :=
  Exists.choose (ExistsUnique.exists (show
    ∃! ρ : G.lieAlgebra k →ₛₗ[algebraMap k S] Module.End S M.V,
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ i, ρ (e G k i) = M.E i ∧ ρ (f G k i) = M.F i) ∧
      ∀ (μ : Λ →+ ℤ) (x : Λ), ∀ v ∈ M.weight x, ρ (h G k μ) v = ((μ x : ℤ) : S) • v
    from M.existsUnique_lieAction k))

end Published3.QuantumGroup.WeightRep

end
