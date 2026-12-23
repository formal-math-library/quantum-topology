/-
The symbol of a Vassiliev invariant: the one-term relation and the fundamental theorem.
-/
import Canon.Vassiliev.Symbol
import Canon.ChordDiagram.WeightSystem

/-!
# The symbol of a Vassiliev invariant and weight systems

Two statements about the symbols of Vassiliev invariants of knots in `ℝ³`: the symbol of an
invariant of order at most `n` vanishes on the chord diagrams of order `n` with an isolated chord,
and, over a field of characteristic zero, the symbol induces an isomorphism of the quotient of the invariants
of order at most `n` by those of order at most `n - 1` onto the unframed weight systems of
order `n`.
-/

open scoped Manifold

namespace Vassiliev

open Knot

/-- **The one-term relation for symbols.** Let `R` be a commutative ring and `v` an `R`-valued
Vassiliev invariant of knots in `ℝ³` of order at most `n`. For every chord diagram `D` with `n`
chords that has an isolated chord, the symbol of `v` takes the value `0` at `D`: the extension of
`v` vanishes on every singular knot with chord diagram `D`.

Catalogue: qt-prop-the-symbol-of-a-vassiliev-invariant-satisfies-the-1-term-rel
First proved or stated (we believe): Vassiliev (1990), Cohomology of knot spaces. -/
theorem isSymbolAt_zero_of_hasIsolatedChord (R : Type*) [CommRing R] (n : ℕ)
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R)
    (hv : v ∈ invariantsOfOrderLE R 1 n) (D : ChordDiagram.OnCircles 1) (hn : D.order = n)
    (hD : D.HasIsolatedChord) : IsSymbolAt v D 0 := sorry

/-- **The fundamental theorem on Vassiliev invariants** (Vassiliev, Kontsevich). Over a field `F`
of characteristic zero, in particular over the real and over the complex numbers, the symbol
identifies the quotient of the space `V_n` of `F`-valued Vassiliev knot invariants of order at most
`n` by the subspace `V_(n-1)` with the space of `F`-valued unframed weight systems of order `n`.
Precisely: there is a linear isomorphism of `V_0` onto the unframed weight systems of order `0`
that sends every invariant `v` to the function whose value at each chord diagram `D` without
chords is the value of the symbol of `v` at `D` (here `V_(-1)` is zero), and for every `n` there
is a linear isomorphism of the quotient of `V_(n+1)` by `V_n` onto the unframed weight systems of
order `n + 1` that sends the class of every invariant `v` in `V_(n+1)` to the function whose
value at each chord diagram `D` with `n + 1` chords is the value of the symbol of `v` at `D`: the
value of the extension of `v` on every singular knot with chord diagram `D`. So the symbol of
every invariant is an unframed weight system, and every unframed weight system is the symbol of
an invariant.

Convention: the ground field is any field of characteristic zero; this covers the real numbers of Bar-Natan's Theorem 1, the field of its first part, and the complex numbers of CDM 4.2.1.
Catalogue: qt-thm-fundamental-theorem-on-vassiliev-invariants
First proved or stated (we believe): Vassiliev (1990), Cohomology of knot spaces; Kontsevich (1993), Vassiliev's knot invariants. -/
theorem exists_linearEquiv_unframedWeightSystem_isSymbol (F : Type*) [Field F] [CharZero F] :
    (∃ e : ↥(invariantsOfOrderLE F 1 0) ≃ₗ[F] ↥(ChordDiagram.unframedWeightSystem F 0),
      ∀ (v : ↥(invariantsOfOrderLE F 1 0)) (D : {D : ChordDiagram.OnCircles 1 // D.order = 0}),
        IsSymbolAt v.1 D.1 ((e v).1 D)) ∧
    ∀ n : ℕ, ∃ e : (↥(invariantsOfOrderLE F 1 (n + 1)) ⧸
        (invariantsOfOrderLE F 1 n).submoduleOf (invariantsOfOrderLE F 1 (n + 1))) ≃ₗ[F]
          ↥(ChordDiagram.unframedWeightSystem F (n + 1)),
      ∀ (v : ↥(invariantsOfOrderLE F 1 (n + 1)))
        (D : {D : ChordDiagram.OnCircles 1 // D.order = n + 1}),
        IsSymbolAt v.1 D.1 ((e (Submodule.Quotient.mk v)).1 D) := sorry

end Vassiliev
