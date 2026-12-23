import Canon.StateSum.Spherical
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Dual bases for the trace pairing

A trace on a linear category pairs the morphisms from `X` to `Y` with those from `Y` to `X`.  State
sums are written in bases of these spaces and their dual bases.

## Main definitions

* `Published2.TracePairing.IsDualFamily`: two bases that are dual for the trace pairing.
* `Published2.TracePairing.dualBasis`: the dual basis of a basis.
-/

namespace Published2.TracePairing

open CategoryTheory StateSum

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {X Y : C} {ι : Type*}

/-- A basis `b` of `Hom(X, Y)` and a basis `b'` of `Hom(Y, X)` are *dual* for the trace pairing
`⟨f, g⟩ = tr (f ≫ g)` when `⟨b i, b' j⟩` is one for `i = j` and zero otherwise.

See more: barenz-barrett-dichromatic-state-sum p.14
Convention: the trace is any family of linear forms on the endomorphisms, such as the trace of a spherical fusion category. -/
def IsDualFamily [DecidableEq ι] (b : Module.Basis ι k (X ⟶ Y)) (b' : Module.Basis ι k (Y ⟶ X)) :
    Prop :=
  ∀ i j, tr X (b i ≫ b' j) = if i = j then 1 else 0

/-- The basis of `Hom(Y, X)` that is *dual* to a finite basis `b` of `Hom(X, Y)` for the trace
pairing `⟨f, g⟩ = tr (f ≫ g)`, when this is a perfect pairing: the member `j` pairs with a morphism
`f : X ⟶ Y` to the coordinate `j` of `f`.

See more: barenz-barrett-dichromatic-state-sum p.14
Convention: the trace is any family of linear forms on the endomorphisms, such as the trace of a spherical fusion category, whose pairing is perfect. -/
noncomputable def dualBasis [(tracePairing tr X Y).IsPerfPair] [Finite ι]
    (b : Module.Basis ι k (X ⟶ Y)) : Module.Basis ι k (Y ⟶ X) :=
  letI := Classical.decEq ι
  b.dualBasis.map (tracePairing tr X Y).flip.toPerfPair.symm

end Published2.TracePairing
