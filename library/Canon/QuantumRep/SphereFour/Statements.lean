/-
The theorem of Andersen, Masbaum and Ueno for the sphere with four punctures: statement.
-/
import Canon.QuantumRep.Basic
import Canon.Surface.ClosedOriented
import Canon.Surface.NielsenThurston
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The theorem of Andersen, Masbaum and Ueno for the four-punctured sphere

A pseudo-Anosov mapping class of the sphere with four punctures is sent to an element of
infinite order by the quantum representations of all large enough levels.

The theory `V_p` of Blanchet, Habegger, Masbaum and Vogel is the theory at a primitive `2p`-th root
of unity `A`.  For even `p = 2r` it is the SU(2) theory, with the colours `0, …, r - 2`; for odd `p`
it is the SO(3) theory, with the even colours `0, 2, …, p - 3`.
-/

open scoped Manifold ContDiff

namespace QuantumRep

namespace SphereFour

/-- **Theorem of Andersen, Masbaum and Ueno for the sphere with four punctures.**  Let `S` be an
oriented sphere with a set `P` of four marked points, the punctures, and let `φ` be a pseudo-Anosov
mapping class of `(S, P)`, which may permute the punctures.  Then there is a level `p₀` such that
for every level `p ≥ p₀` the quantum representation with the colour `1` at all four punctures, a
colouring that every mapping class preserves, sends `φ` to an element of infinite order: no positive
power of the image is a scalar.  For even `p` the colour `1` is one of the colours of the SU(2)
theory.  For odd `p` the same holds with the colour `p - 3` at all four punctures, the even colour
that stands for `1` in the SO(3) theory.

Catalogue: qt-thm-newst-006
Convention: level `p` in the normalisation of Blanchet, Habegger, Masbaum and Vogel means any primitive `2p`-th root of unity `A`; the colouring is the constant one by 1, for odd `p` also by `p - 3`; punctures are marked points; the image of `φ` is its conjugation action on operators, so taken modulo scalars.
First proved or stated (we believe): Andersen, Masbaum, Ueno (2006), Topological quantum field theory and the Nielsen-Thurston classification of M(0,4). -/
theorem rep_pow_ne_one_of_isPseudoAnosov
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] (Sg : Surface.ClosedOriented S 0) {P : Finset S}
    (hP : P.card = 4) (φ : Surface.Mod Sg.orientation (P : Set S))
    (hφ : Surface.Mod.IsPseudoAnosov φ) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ A : ℂˣ, IsPrimitiveRoot A (2 * p) →
      (∀ n : ℕ, 0 < n →
        QuantumRep.rep Sg.orientation (P : Set S) A 0 (fun _ => 1) φ ^ n ≠ 1) ∧
      (Even p → 1 ∈ colours (p / 2)) ∧
      (Odd p → p - 3 ∈ evenColours p ∧ ∀ n : ℕ, 0 < n →
        QuantumRep.rep Sg.orientation (P : Set S) A 0 (fun _ => p - 3) φ ^ n ≠ 1) :=
  sorry

end SphereFour

end QuantumRep
