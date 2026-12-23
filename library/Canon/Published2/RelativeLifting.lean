import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The homotopy extension and lifting property

Let `i : A → K` be a map of spaces, for instance the inclusion of a subspace, and `e : Y → Z`
another one. This file has two properties that say that a lift along `e`, given on `A`, extends to
`K` up to homotopy. For the inclusions of the spheres in the discs they characterise the weak
equivalences `e`. The proof for cubes uses the open box, the union of all faces of a cube but one.

## Main definitions

* `Published2.RelativeLifting.HasHELP i e`: the homotopy extension and lifting property.
* `Published2.RelativeLifting.LiftsUpToHomotopy i e`: its special case of a lift on `A`, with a
  homotopy relative to `A`.
* `Published2.RelativeLifting.openBox N`: the open box in the cube `I × I^N`.
-/

open unitInterval

namespace Published2.RelativeLifting

variable {A K Y Z : Type*} [TopologicalSpace A] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The **homotopy extension and lifting property** (HELP) of `e : Y → Z` with respect to
`i : A → K`. Given maps `f : K → Z` and `g : A → Y` and a homotopy `h` from `f ∘ i` to `e ∘ g`,
there are a map `g' : K → Y` with `g' ∘ i = g` and a homotopy `h'` from `f` to `e ∘ g'` that
restricts to `h` on `A`.

See more: May, A Concise Course in Algebraic Topology, Chapter 10, section 3
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.374.
See more: May, A Concise Course in Algebraic Topology, Ch. 10 §3, Theorem (HELP) -/
def HasHELP (i : C(A, K)) (e : C(Y, Z)) : Prop :=
  ∀ (f : C(K, Z)) (g : C(A, Y)) (h : (f.comp i).Homotopy (e.comp g)),
    ∃ (g' : C(K, Y)) (h' : f.Homotopy (e.comp g')),
      g'.comp i = g ∧ ∀ (t : I) (a : A), h' (t, i a) = h (t, a)

/-- The map `e : Y → Z` has the **relative lifting property up to homotopy** with respect to
`i : A → K`: given maps `f : K → Z` and `g : A → Y` with `f ∘ i = e ∘ g`, there is a map
`g' : K → Y` with `g' ∘ i = g` such that `f` is homotopic to `e ∘ g'` relative to the image of `A`.

See more: May, A Concise Course in Algebraic Topology, Chapter 10 -/
def LiftsUpToHomotopy (i : C(A, K)) (e : C(Y, Z)) : Prop :=
  ∀ (f : C(K, Z)) (g : C(A, Y)), f.comp i = e.comp g →
    ∃ g' : C(K, Y), g'.comp i = g ∧ f.HomotopicRel (e.comp g') (Set.range i)

/-- The **open box** `J` in the cube `I × I^N`: the union of the bottom face, where the first
coordinate is `0`, and of the side faces, which lie over the boundary of `I^N`.

See more: May, A Concise Course in Algebraic Topology, Chapter 9, Section 2 -/
def openBox (N : Type*) : Set (I × (N → I)) :=
  {p | p.1 = 0 ∨ p.2 ∈ Cube.boundary N}

end Published2.RelativeLifting
