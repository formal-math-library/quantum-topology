/-
Ocneanu rigidity: absence of deformations of multifusion categories, and the finiteness of
the categories with prescribed fusion rules.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Canon.RingTheory.ZPlusRing
import Canon.TensorCat.Basic
import Canon.TensorCat.Deformation
import Canon.TensorCat.Functor
import Canon.TensorCat.Grothendieck

/-!
# Ocneanu rigidity

The two forms of Ocneanu rigidity, for `ℤ₊`-rings and for based rings.  The ground field
`k` is algebraically closed and `CharZero k` holds.  Finiteness up to equivalence is phrased
by a bound: for some `N`, among any `N + 1` categories of the kind considered two are tensor
equivalent.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u x y

/-- **Ocneanu rigidity**, in the form for `ℤ₊`-rings (EGNO 9.1.4).  Let `k` be algebraically
closed with `CharZero k`.  First: each formal deformation `D` of a multifusion category `C`
over `k` is equivalent to the trivial deformation of `C`.  Second: given a `ℤ₊`-ring `R`
with basis `b`, some bound `N` exists such that whenever `N + 1` multifusion categories
over `k` are given, each with a ring isomorphism from its Grothendieck ring to `R` under
which the classes of simple objects go onto the basis `b`, two of them are tensor
equivalent.

Catalogue: qt-thm-ocneanu-rigidity-for-multifusion-categories
First proved or stated (we believe): Ocneanu (unpublished) [unitary case]; Blanchard, Wassermann (unpublished) [fusion case, nonzero global dimension]; Etingof, Nikshych, Ostrik (2005), On fusion categories [general case, including multifusion]. -/
theorem ocneanu_rigidity_zPlusRing (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [MonoidalPreadditive C] [IsMultifusion k C] (D : FormalDeformation C),
        D.IsEquivalent (FormalDeformation.trivial C)) ∧
      ∀ {ι : Type y} {R : Type x} [Ring R] (b : Module.Basis ι ℤ R), IsZPlusRing b →
        ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
          [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
          [∀ i, IsMultifusion k (D i)],
          (∀ i, ∃ e : GrothendieckRing (D i) ≃+* R,
            e '' GrothendieckRing.simpleClasses (D i) = Set.range b) →
          ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) :=
  sorry

/-- **Ocneanu rigidity**, in the form for based rings (ENO 2.28).  Let `k` be algebraically
closed with `CharZero k`.  First: each formal deformation `D` of a multifusion category `C`
over `k` is equivalent to the trivial deformation of `C`.  Second: given a based ring `R`
with basis `b`, some bound `N` exists such that whenever `N + 1` multifusion categories
over `k` are given, each with a ring isomorphism from its Grothendieck ring to `R` under
which the classes of simple objects go onto the basis `b`, two of them are tensor
equivalent.

Catalogue: qt-thm-ocneanu-rigidity
First proved or stated (we believe): Ocneanu (unpublished) [unitary case]; Blanchard, Wassermann (unpublished) [fusion case, nonzero global dimension]; Etingof, Nikshych, Ostrik (2005), On fusion categories [general case, including multifusion]. -/
theorem ocneanu_rigidity_basedRing (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [MonoidalPreadditive C] [IsMultifusion k C] (D : FormalDeformation C),
        D.IsEquivalent (FormalDeformation.trivial C)) ∧
      ∀ {ι : Type y} {R : Type x} [Ring R] (b : Module.Basis ι ℤ R), IsBasedRing b →
        ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
          [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
          [∀ i, IsMultifusion k (D i)],
          (∀ i, ∃ e : GrothendieckRing (D i) ≃+* R,
            e '' GrothendieckRing.simpleClasses (D i) = Set.range b) →
          ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) :=
  sorry

end TensorCat
