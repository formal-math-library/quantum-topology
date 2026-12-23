/-
The derived tensor functor of a p-DG module.
-/
import Canon.Published3.PDG.HomotopyTensor

/-!
# The derived tensor functor of a p-DG module

Over a field every p-complex is flat, so tensoring with a p-DG module `M` keeps quasi-isomorphisms
and acts on the derived categories without a resolution.

## Main definitions

* `Published3.PDG.derivedTensor M`: tensoring with `M` on the derived categories.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- The **derived tensor functor** of a p-DG module `M` over `A`, from the derived category of `B`
to that of `A`: a p-DG module `V` goes to its tensor product `M ⊗ V` with `M` over the ground field,
on which `A` acts by the first factor.  Over a field no resolution is needed.

Convention: the action of p-complexes on the derived category of `A`, at one object `M` of it; the p-complex is any one that underlies a p-DG module over `B`, the source's being finite-dimensional, and stands on the right of `M`.

See more: khovanov-qi-approach-categorification-some p.15; khovanov-qi-approach-categorification-some p.17 -/
def derivedTensor (M : PDG.Mod A) : PDG.DerivedCategory B ⥤ PDG.DerivedCategory A :=
  M.derivedTensor

end Published3.PDG
