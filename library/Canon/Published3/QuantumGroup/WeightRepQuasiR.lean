/-
The action of the components of the quasi-R-matrix on two weight representations.
-/
import Canon.Published3.QuantumGroup.WeightRep
import Canon.Published3.QuantumGroup.WordPairing
import Mathlib.Data.Fintype.List

/-!
# The components of the quasi-R-matrix on weight representations

The quasi-R-matrix of a quantum group is a series `R = ∑ R_β` over the sums `β` of simple roots. In
words in the generators it is `R = ∑ θ(u, v) F_u ⊗ E_v` for a canonical series `θ`, where
`F_u = F_(u₁) F_(u₂) ⋯` and `E_v = E_(v₁) E_(v₂) ⋯`.

## Main definitions

* `Published3.QuantumGroup.WeightRep.quasiPart θ M N β`: the action of `R_β` on `M ⊗ N`.
-/

universe u

open TensorProduct

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

open Classical in
/-- The action of the component `R_β` of the **quasi-R-matrix** on the tensor product of two weight
representations `M` and `N`. The degree `β` is a sum of simple roots, given by the multiset of their
indices. A canonical series `θ` gives the quasi-R-matrix as `R = ∑ θ(u, v) F_u ⊗ E_v`. So `R_β` acts
as the sum of the operators `θ(u, v) F_u ⊗ E_v` over the words `u` and `v` with the letters of `β`,
where `F_u` is the composite of the operators `F_i` of `M` along `u`, and `E_v` that of the
operators `E_i` of `N` along `v`.

See more: balagovic-kolb-universal-k-matrix p.17
Convention: `R` is given by coefficients in words (`IsCanonicalSeries`), not by dual bases; over any commutative ring and on all weight representations, where the source has integrable ones over a field in which `q` is an indeterminate. -/
def quasiPart (θ : {θ : List I → List I → k // IsCanonicalSeries q C θ}) (M N : WeightRep D k q)
    (β : Multiset I) : Module.End k (M.V ⊗[k] N.V) :=
  ∑ u ∈ β.lists.toFinset, ∑ v ∈ β.lists.toFinset,
    θ.1 u v • TensorProduct.map (u.map M.F).prod (v.map N.E).prod

end Published3.QuantumGroup.WeightRep

end
