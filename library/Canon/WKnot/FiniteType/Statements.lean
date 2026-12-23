import Canon.WKnot.FiniteType

/-!
# Expansion of long w-knots: statement
-/

namespace WKnot

/-- **Expansion of long w-knots** (Bar-Natan–Dancso, Theorem 3.10). Write `F m` for the
`m`-th step of the Vassiliev filtration of the formal rational span of long w-knots.

(1) For every `m` the quotient `F m / F (m + 1)` is isomorphic to the part of degree `m` of
the space of arrow diagrams modulo 6T, TC and RI, by an isomorphism that sends the class of
(the resolution of) a diagram with exactly `m` semi-virtual crossings to its underlying
arrow diagram.

(2) There is an expansion `Z`; moreover `Z` maps `F m` into degrees at least `m`, and its
component of degree `m`, restricted to `F m`, is the projection to `F m / F (m + 1)`
followed by the isomorphism of (1).

(3) Every weight system integrates: every linear functional `W` on the part of degree `m` of
the space of arrow diagrams is the `m`-th derivative of an invariant of type `m`, that is,
there is a linear functional `V` on the span of long w-knots that vanishes on `F (m + 1)` and
whose value on (the resolution of) a diagram with exactly `m` semi-virtual crossings is the
value of `W` on its underlying arrow diagram.

Catalogue: qt-thm-expansion-of-long-w-knots
First proved or stated (we believe): Bar-Natan, Dancso (2014), Finite type invariants of w-knotted objects I. -/
theorem exists_expansion_longWKnot :
    ∃ φ : (m : ℕ) →
        (↥(vassilievFiltration m) ⧸
            (vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m)) ≃ₗ[ℚ]
          ↥(ArrowSpace.degreePart m),
      (∀ (m : ℕ) (x : vassilievFiltration m) (K : SingularDiagram),
          K.semivirtual.card = m → (x : LongWKnot →₀ ℚ) = K.resolution →
            (φ m (Submodule.Quotient.mk x) : ArrowSpace) = K.symbol) ∧
        (∃ Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion,
          IsExpansion Z ∧
            ∀ (m : ℕ) (x : vassilievFiltration m),
              (∀ k < m, Z x k = 0) ∧ Z x m = φ m (Submodule.Quotient.mk x)) ∧
        ∀ (m : ℕ) (W : ↥(ArrowSpace.degreePart m) →ₗ[ℚ] ℚ),
          ∃ V : (LongWKnot →₀ ℚ) →ₗ[ℚ] ℚ,
            (∀ x ∈ vassilievFiltration (m + 1), V x = 0) ∧
              ∀ (K : SingularDiagram) (y : ArrowSpace.degreePart m),
                K.semivirtual.card = m → (y : ArrowSpace) = K.symbol → V K.resolution = W y :=
  sorry

end WKnot
