import Canon.Algebra.PDG.Module

/-!
# Direct sums of p-DG modules

A family of p-DG modules has a direct sum, on which the algebra, the grading and the differential
act on each summand. It is described here by its inclusions, which determine it up to a unique
isomorphism.

## Main definition

* `Published3.PDG.IsDirectSum inj`: the morphisms `inj i` are the inclusions into a direct sum.
-/

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ}
variable {ι : Type*} [DecidableEq ι]

/-- The p-DG module `S` is **the direct sum** of the family `M` of p-DG modules by means of the
morphisms `inj i : M i ⟶ S`: each element of `S` is in exactly one way the sum of elements `inj i m`
with `m` in `M i`, one for each `i` and almost all of them zero. As the inclusions are morphisms of
p-DG modules, the differential and the grading of `S` are those of the summands.

See more: khovanov-qi-approach-categorification-some p.14 -/
def IsDirectSum {M : ι → PDG.Mod A} {S : PDG.Mod A} (inj : ∀ i, M i ⟶ S) : Prop :=
  Function.Bijective (DirectSum.toModule A.carrier ι S.carrier fun i => (inj i).toLinearMap)

end Published3.PDG
