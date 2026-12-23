/-
Projective unitary representations on Hilbert spaces.
-/
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Complex.Circle

/-!
# Projective unitary representations

## Main definitions

* `Representation.IsProjectiveUnitary u`: the unitaries `u g` multiply up to scalars of modulus one.
-/

namespace Representation

/-- The unitaries `u g`, for instance unitary operators on a Hilbert space, form a projective
unitary representation: `u g * u h` is `u (g * h)` times a complex number of modulus one, for all
`g`, `h`.

Original citation: Folland, A Course in Abstract Harmonic Analysis.
See more: standard notion (Kull, Molnar, Zohar, Cirac, Classification of Matrix Product States with a Local
(Gauge) Symmetry, arXiv:1708.00362, Definitions II.8, II.9; Lischka, Generalised 6j symbols over the
category of G-graded vector spaces, arXiv:2409.09055, Definition 5.13)
Convention: no continuity in g is asked, and u 1 may be any unimodular multiple of the identity. -/
def IsProjectiveUnitary {G : Type*} [Monoid G] {R : Type*} [Semiring R] [StarRing R] [Algebra ℂ R]
    (u : G → unitary R) : Prop :=
  ∀ g h : G, ∃ c : Circle, (u g : R) * u h = (c : ℂ) • (u (g * h) : R)

end Representation
