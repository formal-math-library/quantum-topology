/-
The combinatorial data of a trisection diagram and their contraction with a Hopf triplet.
-/
import Canon.Hopf.Triplet
import Canon.Lemmas.Hopf.LarsonRadford.RegularElement
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Trisection data and the trisection bracket

Three systems of `g` oriented based closed curves on an oriented surface, called `α`, `β` and
`κ`, are recorded by their crossings: for each of the three cyclically ordered pairs
`(α, β)`, `(β, κ)`, `(κ, α)` the crossings with their signs, and for each curve the list of
the crossings on it.  Given three Hopf algebras on the colours and pairings of the three pairs,
such data have a value, the trisection bracket: the contraction of the iterated coproducts of the
cotraces by the pairings.

## Main definitions

* `Trisection.Code g`: the data.
* `Trisection.Code.bracket D P Q R`: the trisection bracket.
* `Trisection.Code.stabilising`: the data of the standard stabilising diagram of genus three.
* `Trisection.IsAdmissible P Q R`: the bracket of the standard stabilising data has a cube
  root that is a unit.
-/

open Coalgebra WithConv

namespace Trisection

/-- A **trisection datum** of genus `g`: the crossings of three systems of `g` curves, named
`α`, `β` and `κ`, on an oriented surface.  A crossing is one of two curves of different colours,
as the curves of one system of a trisection diagram are disjoint and simple; so there are finite
sets of crossings for the pairs `(α, β)`, `(β, κ)` and `(κ, α)`, a sign for every crossing, and
for each curve the list of the crossings on it.  Every crossing is listed exactly twice in all:
once among the curves of each of its two colours.

See more: ccc-4-manifold-invariants p.56
See more: ccc-4-manifold-invariants p.31
Convention: the crossings are numbered separately for the three pairs of colours, the total being the source's `N`; the two places of a crossing have two colours, which p.27 gives for every diagram and which p.56 presupposes, as it pairs the two places by the pairing of two different colours. -/
structure Code (g : ℕ) where
  /-- The number of crossings of `α`-curves with `β`-curves. -/
  numAB : ℕ
  /-- The number of crossings of `β`-curves with `κ`-curves. -/
  numBC : ℕ
  /-- The number of crossings of `κ`-curves with `α`-curves. -/
  numCA : ℕ
  /-- The crossings on each `α`-curve, in order. -/
  curveA : Fin g → List (Fin numAB ⊕ Fin numCA)
  /-- The crossings on each `β`-curve, in order. -/
  curveB : Fin g → List (Fin numAB ⊕ Fin numBC)
  /-- The crossings on each `κ`-curve, in order. -/
  curveC : Fin g → List (Fin numBC ⊕ Fin numCA)
  /-- The signs of the crossings of `α`- with `β`-curves. -/
  signAB : Fin numAB → ℤˣ
  /-- The signs of the crossings of `β`- with `κ`-curves. -/
  signBC : Fin numBC → ℤˣ
  /-- The signs of the crossings of `κ`- with `α`-curves. -/
  signCA : Fin numCA → ℤˣ
  /-- Every crossing of an `α`-curve lies on exactly one of them, once. -/
  curveA_once : (List.ofFn curveA).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn curveA).flatten
  /-- Every crossing of a `β`-curve lies on exactly one of them, once. -/
  curveB_once : (List.ofFn curveB).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn curveB).flatten
  /-- Every crossing of a `κ`-curve lies on exactly one of them, once. -/
  curveC_once : (List.ofFn curveC).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn curveC).flatten

namespace Code

/-- The identity for the sign `1` and the antipode for the sign `-1`. -/
def signMap (k : Type*) {A : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] (ε : ℤˣ) :
    A →ₗ[k] A :=
  if ε = 1 then LinearMap.id else HopfAlgebra.antipode k

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C] {g : ℕ}

/-- The **trisection bracket** of a datum `D` for the pairings `P` on `A × B`, `Q` on `B × C` and
`R` on `C × A`.  Each curve carries the iterated coproduct of the cotrace of the algebra of its
colour, one factor for every crossing on it, in the order of its list; at each crossing the two
factors are paired, the pairing of the pair of colours being used, after the antipode is applied
to the factor of the first colour of the pair when the sign is `-1`.  A curve without crossings
gives the counit of the cotrace.  The cotrace `x` of a finite-dimensional Hopf algebra is the
element with `f x = tr (a ↦ ∑ f a₁ • a₂)` for every linear form `f`.

In coordinates: a crossing carries an index `i` of a basis of the algebra of its first colour;
on the curve of that colour it gives the `i`th coordinate form, on the other curve the form
paired with the `i`th basis vector; each curve gives the value of the convolution product of
its forms at the cotrace.  The result does not depend on the bases.

See more: ccc-4-manifold-invariants p.31
See more: ccc-4-manifold-invariants p.9
Convention: the cotrace is `Hopf.regularElement`, at which convolution products commute, so that only the cyclic order of each list matters; the value does not use the laws of a triplet, under which it is used. -/
noncomputable def bracket (D : Code g) (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) : k :=
  ∑ a : Fin D.numAB → Fin (Module.finrank k A),
    ∑ b : Fin D.numBC → Fin (Module.finrank k B),
      ∑ c : Fin D.numCA → Fin (Module.finrank k C),
        (∏ i, ((D.curveA i).map (Sum.elim
            (fun x => toConv ((Module.finBasis k A).coord (a x)))
            (fun z => toConv (R (signMap k (D.signCA z) (Module.finBasis k C (c z))))))).prod
          (Hopf.regularElement k A)) *
        (∏ i, ((D.curveB i).map (Sum.elim
            (fun x => toConv (P (signMap k (D.signAB x) (Module.finBasis k A (a x)))))
            (fun y => toConv ((Module.finBasis k B).coord (b y))))).prod
          (Hopf.regularElement k B)) *
        ∏ i, ((D.curveC i).map (Sum.elim
            (fun y => toConv (Q (signMap k (D.signBC y) (Module.finBasis k B (b y)))))
            (fun z => toConv ((Module.finBasis k C).coord (c z))))).prod
          (Hopf.regularElement k C)

/-- The datum of the **standard stabilising trisection diagram** of genus three of the
4-sphere.  Its three curves of each colour form three blocks, one on each handle: in each
block two curves of different colours are parallel and the curve of the third colour crosses
each of them once.  The third colour is `α`, `β`, `κ` in the blocks `0`, `1`, `2`; the parallel
curves run in the same direction, so that the two crossings of a block have opposite signs.

See more: ccc-4-manifold-invariants p.29
Convention: the crossing of the parallel curve of the colour after the third one is given the sign `1`; the orientations are arbitrary in the source and each block has only two crossings, so that their cyclic order does not matter. -/
def stabilising : Code 3 where
  numAB := 2
  numBC := 2
  numCA := 2
  curveA := ![[Sum.inl 0, Sum.inr 0], [Sum.inl 1], [Sum.inr 1]]
  curveB := ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0], [Sum.inr 1]]
  curveC := ![[Sum.inr 0], [Sum.inl 0], [Sum.inl 1, Sum.inr 1]]
  signAB := ![1, -1]
  signBC := ![1, -1]
  signCA := ![-1, 1]
  curveA_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveB_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveC_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩

end Code

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

/-- The pairings `P`, `Q`, `R` of a Hopf triplet are **trisection admissible** when some unit
`ξ` of the field has for its cube the bracket of the standard stabilising datum.

See more: ccc-4-manifold-invariants p.50
Convention: the laws of a triplet are hypotheses of the results that use this; over an algebraically closed field the condition says that the bracket is not zero. -/
def IsAdmissible (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) : Prop :=
  ∃ ξ : kˣ, (ξ : k) ^ 3 = Code.stabilising.bracket P Q R

end Trisection
