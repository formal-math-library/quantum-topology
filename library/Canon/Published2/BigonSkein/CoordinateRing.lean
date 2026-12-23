/-
The isomorphism from the stated skein algebra of the bigon onto the quantum coordinate ring of
the special linear group of degree two.
-/
import Canon.Lemmas.Skein.BigonIso
import Canon.Lemmas.Skein.BigonPositivity

/-!
# The stated skein algebra of the bigon as a quantum coordinate ring

The stated skein algebra of the bigon is isomorphic to the quantum coordinate ring
`O_{q²}(SL(2))`: the four arcs from the left edge to the right edge, with the states `+` and `-`
at their ends, go to the entries of the quantum matrix.

## Main definitions

* `Published2.BigonSkein.coordinateIso R r`: this isomorphism of algebras, for `q = r²`.

## Main statements

* `Published2.BigonSkein.existsUnique_coordinateIso`: there is exactly one isomorphism with these
  four values.
-/

open QuantumGroup Skein Skein.Bigon

noncomputable section

namespace Published2.BigonSkein

/-- There is exactly one isomorphism of algebras from the stated skein algebra of the bigon onto
`O_{q²}(SL(2))`, `q² = r⁴`, that sends the arcs with the states `(+, +)`, `(+, -)`, `(-, +)` and
`(-, -)`, the left state first, to `a`, `b`, `c` and `d`. -/
theorem existsUnique_coordinateIso (R : Type*) [CommRing R] (r : Rˣ) :
    ∃! φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4),
      φ (arcs R r ![1] ![1]) = OqSL2.a ∧ φ (arcs R r ![1] ![-1]) = OqSL2.b ∧
        φ (arcs R r ![-1] ![1]) = OqSL2.c ∧ φ (arcs R r ![-1] ![-1]) = OqSL2.d := by
  obtain ⟨φ, h⟩ := exists_algEquiv_oqSL2 R r
  exact ⟨φ, h, fun ψ hψ => (algEquiv_eq_of_mk_arcs_single R r φ h ψ hψ).symm⟩

/-- **The isomorphism from the stated skein algebra of the bigon onto `O_{q²}(SL(2))`.**  It is
the isomorphism of algebras that sends the arc from the left edge to the right edge with the
states `s` and `t` at its ends to the entry of the quantum matrix in the row of `s` and the column
of `t`: the arcs with the states `(+, +)`, `(+, -)`, `(-, +)`, `(-, -)`, the left state first, go
to the generators `a`, `b`, `c`, `d`.

See more: costantino-le-stated-skein p.24
Convention: the states `+`, `-` are the units `1`, `-1` of `ℤ`; `q = r²`, so `O_{q²}(SL(2))` is `OqSL2 R (r ^ 4)`; `R` is any commutative ring. -/
def coordinateIso (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4) :=
  (existsUnique_coordinateIso R r).choose

end Published2.BigonSkein
