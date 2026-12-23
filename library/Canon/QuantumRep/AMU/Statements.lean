/-
The Andersen–Masbaum–Ueno conjecture and theorems around it: statements.
-/
import Canon.QuantumRep.Basic
import Canon.QuantumRep.Image
import Canon.Surface.Basic
import Canon.Surface.CompactOriented
import Canon.Surface.NielsenThurston
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Andersen–Masbaum–Ueno conjecture

The conjecture of Andersen, Masbaum and Ueno says that the quantum representations of the
mapping class group of a surface send pseudo-Anosov mapping classes to elements of infinite
order, at all large enough levels.  This file states the conjecture, the theorem of Detcherry
and Kalfagianni giving infinitely many pseudo-Anosov classes for which the conjecture holds, and
Funar's theorem that the image of the representation is finite at the levels 2, 3, 4 and 6.
The theorem of Andersen, Masbaum and Ueno for the sphere with four punctures is stated in
`Canon.QuantumRep.SphereFour.Statements`.

The SU(2) theory at level `r` is the theory at a primitive `4r`-th root of unity `A` with the
colours `0, …, r - 2`; the SO(3) theory at an odd level `r` is the theory at a primitive
`2r`-th root of unity with the even colours `0, 2, …, r - 3`.
-/

open scoped Manifold ContDiff

namespace QuantumRep

/-- **The Andersen–Masbaum–Ueno conjecture.**  Let `S` be a compact oriented surface of genus
`g` with `n` boundary circles, `2g - 2 + n > 0`, and let `φ` be a pseudo-Anosov mapping class
of `S`.  Then for every large enough level `r` the boundary circles can be coloured by colours
of the SU(2) theory at level `r` so that the quantum representation sends `φ` to an element of
infinite order; and for every large enough odd level `r` they can be coloured by colours of the
SO(3) theory at level `r` so that the quantum representation sends `φ` to an element of
infinite order.

Catalogue: qt-thm-andersen-masbaum-ueno-conjecture
Convention: level `r` of the SU(2) theory means a primitive `4r`-th root of unity `A` and colours `0, …, r - 2`, odd level `r` of the SO(3) theory a primitive `2r`-th root and even colours up to `r - 3`; the order of the image is that of its conjugation action on operators, as in `QuantumRep.rep`.
First proved or stated (we believe): Andersen, Masbaum, Ueno (2006), Topological quantum field theory and the Nielsen-Thurston classification of M(0,4). -/
theorem andersen_masbaum_ueno_conjecture
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) (g n : ℕ)
    (hS : Surface.IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (φ : Surface.Mod o (∅ : Set S)) (hφ : Surface.Mod.IsPseudoAnosov φ) :
    (∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∃ c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ, (∀ b, c b ∈ colours r) ∧
        ¬ IsOfFinOrder (rep o ∅ A c 0 φ)) ∧
    ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      ∃ c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ, (∀ b, c b ∈ evenColours r) ∧
        ¬ IsOfFinOrder (rep o ∅ A c 0 φ) :=
  sorry

/-- **Finite image at small levels** (Funar).  Let `r` be one of `2`, `3`, `4`, `6` and let `A`
be a primitive `4r`-th root of unity.  Let `S` be a compact oriented surface of some genus `g`
with `n` boundary circles, a `Surface.CompactOriented`, and `P` a finite set of marked points in
its interior, the boundary circles and the marked points being coloured by colours of the SU(2)
theory at level `r`.  Then the image of
the quantum representation of the coloured surface in the projective linear group, the group
`QuantumRep.projectiveImage`, is finite.

Catalogue: qt-thm-newst-005
Convention: level `r` of the SU(2) theory means a primitive `4r`-th root of unity `A` and colours `0, …, r - 2`; the mapping classes are those that preserve the colours of the marked points, and the projective linear group acts on operators by conjugation, as in `QuantumRep.projectiveImage`.
First proved or stated (we believe): Wright (1994), The Reshetikhin-Turaev representation of the mapping class group; Wright (1996), The Reshetikhin-Turaev representation of the mapping class group at the sixth root of unity; Blanchet, Masbaum (1996), Topological quantum field theories for surfaces with spin structure. -/
theorem finite_range_rep_of_level_two_three_four_six
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {g n : ℕ} (Sg : Surface.CompactOriented S g n)
    (P : Set S) (hP : P.Finite) (hPS : P ⊆ (𝓡∂ 2).interior S) (r : ℕ)
    (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6) (A : ℂˣ) (hA : IsPrimitiveRoot A (4 * r))
    (c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ) (hc : ∀ b, c b ∈ colours r) (d : S → ℕ)
    (hd : ∀ x ∈ P, d x ∈ colours r) :
    (projectiveImage Sg.orientation P A c d hP :
      Set (OperatorSpace Sg.orientation P A c d ≃ₗ[ℂ]
        OperatorSpace Sg.orientation P A c d)).Finite :=
  sorry

/-- **Theorem of Detcherry and Kalfagianni** (Theorem 1.5 of *Gromov norm and Turaev–Viro
invariants of 3-manifolds*).  Let `S` be a compact oriented surface of genus `g` with `n`
boundary circles, where either `n = 2` and `g ≥ 3`, or `g ≥ n ≥ 3`.  Then the mapping class
group of `S` contains an infinite set of pseudo-Anosov classes, each of which satisfies the
Andersen–Masbaum–Ueno conjecture: for every large enough odd level `r` the boundary circles can be
coloured by colours of the SO(3) theory at level `r` so that the quantum representation sends the
class to an element of infinite order.  No non-zero power of one of them is conjugate to a non-zero
power of another, nor to its product with a class that is trivial when isotopies may move the
boundary, such as a product of twists along the boundary circles.

Catalogue: qt-thm-infinitely-many-amu-conjecture-satisfying-mapping-classes-in
Convention: odd level `r` of the SO(3) theory means a primitive `2r`-th root of unity `A` and even colours up to `r - 3`; the order of the image is that of its conjugation action on operators, as in `QuantumRep.rep`; mapping classes fix the boundary pointwise, and the classes are told apart modulo twists along it, since these are central of infinite order and invisible to the representation.
First proved or stated (we believe): Detcherry, Kalfagianni (2019), Quantum representations and monodromies of fibered links. -/
theorem exists_infinite_pseudoAnosov_infinite_order
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) (g n : ℕ)
    (hS : Surface.IsOfType S g n 0) (hgn : (n = 2 ∧ 3 ≤ g) ∨ (3 ≤ n ∧ n ≤ g)) :
    ∃ F : Set (Surface.Mod o (∅ : Set S)), F.Infinite ∧
      (∀ φ ∈ F, Surface.Mod.IsPseudoAnosov φ ∧
        ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
          ∃ c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ, (∀ b, c b ∈ evenColours r) ∧
            ¬ IsOfFinOrder (rep o ∅ A c 0 φ)) ∧
      ∀ φ ∈ F, ∀ ψ ∈ F, φ ≠ ψ → ∀ k l : ℤ, k ≠ 0 → l ≠ 0 →
        ∀ t : Surface.diffeoGroup o (∅ : Set S),
          Surface.SmoothIsotopicThrough (𝓡∂ 2) (Surface.orientationPreserving o) (t : S ≃ₜ S) 1 →
            ¬ IsConj (φ ^ k) (ψ ^ l * QuotientGroup.mk t) :=
  sorry

end QuantumRep
