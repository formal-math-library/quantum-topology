/-
Invariance of the Khovanov–Rozansky complex for any two diagrams of a tangle: statement.
-/
import Canon.StandardForms.KhovanovRozansky
import Canon.KhovanovRozansky.DiagramPotential
import Canon.Tangle.Presents
import Canon.Tangle.Isotopy
import Mathlib.Algebra.Ring.Parity

/-!
# Invariance of the complex of factorizations, for any numbers of crossings

The complexes of two marked diagrams of one oriented tangle are isomorphic when the numbers of
crossings have the same parity and isomorphic up to the shift `⟨1⟩` when the parities differ.
-/

open CategoryTheory MatrixFactorization

namespace StandardForms.KhovanovRozansky

open _root_.KhovanovRozansky

/-- **Invariance of the Khovanov–Rozansky complex, standard form** (Khovanov–Rozansky,
Theorem 2).

1. Let `L` be an oriented tangle and let `(D, o)` and `(D', o')` be any two oriented diagrams of
   `L`, with any markings `m` and `m'`.  Then the two diagrams are directed alike at the end
   points and have the same potential `w = ∑ ± xᵢⁿ⁺¹`, so `C(D)` and `C(D')` are complexes over
   `hmf_w` for one `w`.  In the homotopy category of complexes over `hmf_w` the complex `C(D)` is
   isomorphic to `C(D')` if the numbers of crossings of `D` and `D'` have the same parity, and to
   `C(D')⟨1⟩` otherwise.  So up to `⟨1⟩` the isomorphism class depends on `L` alone.
2. For `n ≥ 1` the shift cannot be left out: some tangle has two diagrams, with numbers of
   crossings of different parity, whose complexes are not isomorphic.

The terms of every `C(D)` have finite-dimensional cohomology, and the category of such
factorizations is a full subcategory, so the isomorphisms are the same there.

Catalogue: qt-thm-w-std-invariance-of-the-khovanov-rozansky-complex-under-reidemeist

See more: khovanov-rozansky-matrix-factorizations-i p.79
See more: khovanov-rozansky-matrix-factorizations-i p.83
See more: khovanov-rozansky-matrix-factorizations-i p.84

Convention: isomorphism with no shift needs equal parities of the crossing numbers, a hypothesis the library needs, as clause 2 shows with the grading rule used here (p.79: round unknot odd parity, one curl even); for unequal parities the isomorphism carries ⟨1⟩. All n ≥ 0 are allowed; hmf_w has no finiteness condition.
-/
theorem nonempty_complex_iso_of_presents_any (n : ℕ) :
    (∀ (k l a b : ℕ) (L : TangleB k l) (D D' : TangleB.PD a b) (o : D.Orientation)
        (o' : D'.Orientation) (m : Marking D) (m' : Marking D'),
      (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T) →
      (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) →
      ∃ h : ∀ p : Fin a ⊕ Fin b,
          o'.out (Sum.inr p : (Fin D'.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) =
            o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)),
        potential n D' o' = potential n D o ∧
        let ε : Fin a ⊕ Fin b → Bool :=
          fun p => o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b))
        let K := _root_.HomotopyCategory.quotient (hmfAll (Fin a ⊕ Fin b) n (potential n D o))
          (ComplexShape.up ℤ)
        let C := K.obj (complex n D o m ε fun _ => rfl)
        let C' := K.obj (complex n D' o' m' ε h)
        (Even (D.numCrossings + D'.numCrossings) → Nonempty (C ≅ C')) ∧
          (Odd (D.numCrossings + D'.numCrossings) →
            Nonempty (C ≅ (parityShift (Fin a ⊕ Fin b) n (potential n D o)).obj C'))) ∧
    (0 < n → ∃ (k l a b : ℕ) (L : TangleB k l) (D D' : TangleB.PD a b) (o : D.Orientation)
        (o' : D'.Orientation) (m : Marking D) (m' : Marking D'),
      (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T) ∧
      (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) ∧
      Odd (D.numCrossings + D'.numCrossings) ∧
      ∃ h : ∀ p : Fin a ⊕ Fin b,
          o'.out (Sum.inr p : (Fin D'.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) =
            o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)),
        let ε : Fin a ⊕ Fin b → Bool :=
          fun p => o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b))
        let K := _root_.HomotopyCategory.quotient (hmfAll (Fin a ⊕ Fin b) n (potential n D o))
          (ComplexShape.up ℤ)
        IsEmpty (K.obj (complex n D o m ε fun _ => rfl) ≅ K.obj (complex n D' o' m' ε h))) :=
  sorry

end StandardForms.KhovanovRozansky
