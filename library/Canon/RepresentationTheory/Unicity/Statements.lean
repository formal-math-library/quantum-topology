/-
The unicity theorem for prime affine algebras that are finite over their centre.
-/
import Canon.RepresentationTheory.CentralCharacter
import Canon.RingTheory.CharacterZariski
import Canon.RingTheory.PrimeRing
import Canon.RingTheory.RankOverCenter
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.Data.Set.Card

/-!
# Unicity theorem (Frohman, Kania-Bartoszynska, Lê)

Let `R` be a prime, finitely generated algebra over an algebraically closed field, module-finite
over its centre.  On a dense open set of characters of the centre, the central character
determines the irreducible representation up to equivalence.
-/

open scoped Topology

/-- **Unicity theorem** (Theorem 1 of Frohman, Kania-Bartoszynska and Lê).  Let `R` be a prime
algebra over an algebraically closed field `k`, finitely generated as an algebra and spanned as a
module over its centre by `r` elements.  Then the central character map is surjective, and there
are `N` and a Zariski open dense set `V` of characters of the centre such that `N ^ 2` is the rank
of `R` over its centre, each fibre over `V` is a single class of dimension `N`, and each other
fibre has at most `r` classes, all of dimension at most `N`.

Catalogue: qt-thm-unicity-theorem-for-prime-affine-algebras-finite-over-their
First proved or stated (we believe): Frohman, Kania-Bartoszynska, Lê (2019), Unicity for representations of the Kauffman bracket skein algebra (first explicit statement); Brown, Goodearl (2002), Lectures on Algebraic Quantum Groups (underlying PI-ring theory). -/
theorem MatrixRep.unicity_of_isPrimeRing (k : Type*) (R : Type*) [Field k] [IsAlgClosed k]
    [Ring R] [Algebra k R] (hprime : IsPrimeRingB R) (hfg : Algebra.FiniteType k R)
    (r : ℕ) (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤) :
    Function.Surjective (MatrixRep.Irrep.centralCharacter (k := k) (R := R)) ∧
    ∃ (N : ℕ) (V : Set (Subalgebra.center k R →ₐ[k] k)),
      IsOpen[AlgHom.zariskiTopology k (Subalgebra.center k R)] V ∧
      @Dense _ (AlgHom.zariskiTopology k (Subalgebra.center k R)) V ∧
      Ring.rankOverCenterB R = ((N ^ 2 : ℕ) : Cardinal) ∧
      (∀ τ ∈ V, ∃! ρ : MatrixRep.Irrep k R, ρ.centralCharacter = τ) ∧
      (∀ τ ∈ V, ∀ ρ : MatrixRep.Irrep k R, ρ.centralCharacter = τ → ρ.dim = N) ∧
      (∀ τ ∉ V, (MatrixRep.Irrep.centralCharacter ⁻¹' {τ}).encard ≤ r ∧
        ∀ ρ : MatrixRep.Irrep k R, ρ.centralCharacter = τ → ρ.dim ≤ N) := sorry
