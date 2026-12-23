import Canon.Algebra.PDG.Module

/-!
# The map of a homotopy between p-complexes

A homotopy between two p-complexes is a linear map `h` that lowers the degrees by those of the power
`p - 1` of the differential. It gives a null-homotopic map, which for `p = 2` is `∂ ∘ h + h ∘ ∂`.

## Main definition

* `Published3.PDG.homotopySum M N h`: the map `∑ i < p, ∂^(p-1-i) ∘ h ∘ ∂ⁱ`.
-/

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ}

/-- **The map given by a homotopy** `h` from a p-DG module `M` to a p-DG module `N`, both seen as
p-complexes: the sum `∑ i < p, ∂^(p-1-i) ∘ h ∘ ∂ⁱ`.

See more: khovanov-qi-approach-categorification-some p.8
See more: khovanov-qi-approach-categorification-some p.15
Convention: it is defined for every `k`-linear map `h`; the source has `h` of degree `2 - 2p`. -/
def homotopySum (M : PDG.Mod A) (N : PDG.Mod B) (h : M.carrier →ₗ[k] N.carrier) :
    M.carrier →ₗ[k] N.carrier :=
  ∑ i ∈ Finset.range p, (N.d ^ (p - 1 - i)) ∘ₗ h ∘ₗ (M.d ^ i)

end Published3.PDG
