import Canon.QuantumGroup.QuantumAffineMonomialOrder
import Canon.QuantumGroup.QuantumAffineQCharacter
import Canon.QuantumGroup.QuantumAffineRepGroup
import Canon.QuantumGroup.QuantumAffineScreening
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.GroupTheory.OrderOfElement

/-!
# Theorems on q-characters

For a Cartan datum of a simple Lie algebra and `q` not a root of unity: the q-character is a
ring homomorphism on the Grothendieck ring, it is injective, its image is the common kernel of
the screening operators, fundamental modules have one dominant monomial, and the algorithm of
Frenkel and Mukhin computes the q-characters of modules with one dominant monomial.
-/

namespace QuantumGroup

namespace QuantumAffine

/-- The q-character is a ring homomorphism: every type 1 module is the sum of the ℓ-weight spaces
of monomials, its q-character depends only on the class in the Grothendieck group and is additive
there, tensor products of type 1 modules exist and go to products, and the trivial
one-dimensional module goes to `1`.

Catalogue: qt-thm-w-frenkelreshetikhin-q-character-map-is-a-ring-hom
First proved or stated (we believe): Frenkel, Reshetikhin (1998), The q-characters of representations of quantum affine algebras and deformations of W-algebras. -/
theorem qCharacter_ringHom {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q) :
    ∃ φ : RepGroup C q →+ QCharacterRing I,
      (∀ V : TypeOneModule C q, ⨆ m, lWeightSpace C q V m = ⊤) ∧
      (∀ V : TypeOneModule C q, φ (RepGroup.of C q V) = qCharacter C q V) ∧
      (∀ V W : TypeOneModule C q, ∃ T, IsTensorProduct C q V W T) ∧
      (∀ V W T : TypeOneModule C q, IsTensorProduct C q V W T →
        φ (RepGroup.of C q T) = φ (RepGroup.of C q V) * φ (RepGroup.of C q W)) ∧
      (∃ V : TypeOneModule C q, IsTrivialModule C q V) ∧
      ∀ V : TypeOneModule C q, IsTrivialModule C q V →
        φ (RepGroup.of C q V) = 1 := sorry

/-- The q-character is injective. The finite-dimensional type 1 modules are of type 1 in the sense
of `IsTypeOne`, so `c^{1/2}` fixes them, and their ℓ-weight spaces of monomials decompose them;
the q-character extends additively to the Grothendieck group of these modules, and the extension
is injective.

Catalogue: qt-thm-w-injectivity-of-the-frenkelreshetikhin-q-characte
First proved or stated (we believe): Frenkel, Reshetikhin (1998), The q-characters of representations of quantum affine algebras and deformations of W-algebras. -/
theorem qCharacter_injective {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q) :
    ∃ φ : RepGroup C q →+ QCharacterRing I,
      (∀ V : TypeOneModule C q, IsTypeOne C q V ∧
        iSupIndep (lWeightSpace C q V) ∧ ⨆ m, lWeightSpace C q V m = ⊤) ∧
      (∀ V : TypeOneModule C q, φ (RepGroup.of C q V) = qCharacter C q V) ∧
      Function.Injective φ := sorry

/-- An element of `ℤ[Y_{i,a}^{±1}]` is the q-character of a virtual module exactly when every
screening operator kills it. The symmetrisers `d i` are coprime, so they are the `r_i` of the
source and `q_i = q ^ d i`.

Catalogue: qt-thm-w-image-of-the-q-character-map-is-the-common-kerne
First proved or stated (we believe): Frenkel, Mukhin (1999), Combinatorics of q-characters of finite-dimensional representations of quantum affine algebras. -/
theorem qCharacter_range_eq_ker_screeningOperator {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (q : ℂˣ) (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) :
    ∃ φ : RepGroup C q →+ QCharacterRing I,
      (∀ V : TypeOneModule C q, φ (RepGroup.of C q V) = qCharacter C q V) ∧
      ∀ P : QCharacterRing I, (∃ x, φ x = P) ↔ ∀ i, screeningOperator C q i P = 0 := sorry

/-- The algorithm of Frenkel and Mukhin computes the q-character of a module with one dominant
monomial, of multiplicity one, from that monomial, whatever choices are made among the monomials
with no higher one left to expand, where `n < m` when `n ≠ m` and `n m⁻¹` is a product of factors
`A_{i,a}⁻¹`.  It never fails: every monomial that may come next is admissible, has an expansion and
is not dominant unless it is the first.  While a monomial is left one may come next; the runs have
bounded length and a finished state is reached; and when the algorithm stops, its coefficients
are those of the q-character.  The symmetrisers `d i` are coprime, as the `r i` of the source
are, so that `q_i = q ^ d i` is its `q_i`.

Catalogue: qt-thm-w-frenkelmukhin-algorithm-computes-q-characters-of
First proved or stated (we believe): Frenkel, Mukhin (1999), Combinatorics of q-characters of finite-dimensional representations of quantum affine algebras. -/
theorem algorithm_computes_qCharacter {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (q : ℂˣ) (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q) (top : I × ℂˣ →₀ ℤ)
    (htop : IsDominant top) (hone : (qCharacter C q V).coeff top = 1)
    (hunique : ∀ m, (qCharacter C q V).coeff m ≠ 0 → IsDominant m → m = top) :
    (∀ S k, ReachesAlong C q (IsAProductBelow C q) top S k →
      (∀ m, CanExpandAlong (IsAProductBelow C q) S m → S.IsAdmissibleAt m ∧
        (∃ S', IsExpansion C q S m S') ∧ (m ≠ top → ¬ IsDominant m)) ∧
      (¬ S.IsFinished → ∃ m, CanExpandAlong (IsAProductBelow C q) S m)) ∧
    (∃ N, ∀ S k, ReachesAlong C q (IsAProductBelow C q) top S k → k ≤ N) ∧
    (∃ S k, ReachesAlong C q (IsAProductBelow C q) top S k ∧ S.IsFinished) ∧
    ∀ S k, ReachesAlong C q (IsAProductBelow C q) top S k → S.IsFinished →
      ∀ m, (S.s m : ℤ) = (qCharacter C q V).coeff m := sorry

/-- Fundamental modules are special: for every `i` and `a` the fundamental module exists, and in
its q-character `Y_{i,a}` has coefficient one and no other monomial is dominant.

Catalogue: qt-thm-w-fundamental-modules-are-special-unique-dominant
First proved or stated (we believe): Frenkel, Mukhin (1999), Combinatorics of q-characters of finite-dimensional representations of quantum affine algebras; Chari, Pressley (1991), Quantum affine algebras; Chari, Pressley (1994), Quantum affine algebras and their representations. -/
theorem fundamentalModule_special {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (q : ℂˣ) (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
    (i : I) (a : ℂˣ) :
    (∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 1 a) ∧
    ∀ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 1 a →
      (qCharacter C q V).coeff (Finsupp.single (i, a) 1) = 1 ∧
      ∀ m : I × ℂˣ →₀ ℤ, (qCharacter C q V).coeff m ≠ 0 → m ≠ Finsupp.single (i, a) 1 →
        ¬ IsDominant m := sorry

end QuantumAffine

end QuantumGroup
