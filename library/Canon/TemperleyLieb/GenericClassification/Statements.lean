import Canon.AffineVariety.AlgebraicSet
import Canon.BMW.Algebra
import Canon.Hecke.BraidQuotient
import Canon.TemperleyLieb.Category
import Canon.TensorCat.Simples
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Generic semisimplicity of the Birman–Murakami–Wenzl, Hecke and Temperley–Lieb algebras

For parameters outside a proper algebraic subset of the parameter space, each of the three
algebras on `n` strands over the complex numbers is semisimple, and the isomorphism classes of
its simple modules are in bijection with a set of partitions.
-/

/-- Generic semisimplicity and the classification of the simple modules of the three algebras on
`n` strands over `ℂ`. For each algebra there is a proper algebraic subset of its parameter space,
an algebraic set in the sense of `AffineVariety.IsAlgebraicSet` other than the whole space, such
that for all parameters outside it the algebra is a semisimple ring and the isomorphism classes
of its simple modules are in bijection with the stated set of partitions: the disjoint union
over `k = 0, …, n / 2` of the sets of partitions of `n - 2 * k` for the Birman–Murakami–Wenzl
algebra, the partitions of `n` for the Hecke algebra, and the partitions of `n` with at most two
parts for the Temperley–Lieb algebra.

Catalogue: qt-thm-classification-of-irreducible-representations-of-the-temperl
Convention: the parameter space is the plane of (l, m) = (a, z), both nonzero, for BMW, the line otherwise; the Hecke algebra with parameter A is the quotient of the algebra of braids by the skein relation at A; the Temperley–Lieb parameter is the loop value; irreducible representations are simple objects of the category of modules.
First proved or stated (we believe): Hoefsmit (1974), Representations of Hecke algebras of finite groups with BN-pairs of classical type [explicit Hecke representations]; Jones (1983), Index for subfactors [Temperley–Lieb case]; Birman, Wenzl (1989), Braids, link polynomials and a new algebra [BMW case, over fraction field]. -/
theorem generic_semisimple_classification_bmw_hecke_temperleyLieb.{v} (n : ℕ) :
    (∃ Z : Set (Fin 2 → ℂ), AffineVariety.IsAlgebraicSet Z ∧ Z ≠ Set.univ ∧
      ∀ l m : ℂˣ, ![(l : ℂ), (m : ℂ)] ∉ Z →
        IsSemisimpleRing (BMWAlgebraB ℂ l m n) ∧
        Nonempty ((Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) ≃
          TensorCat.SimpleClass (ModuleCat.{v} (BMWAlgebraB ℂ l m n)))) ∧
    (∃ Z : Set (Fin 1 → ℂ), AffineVariety.IsAlgebraicSet Z ∧ Z ≠ Set.univ ∧
      ∀ A : ℂ, ![A] ∉ Z →
        IsSemisimpleRing (Hecke.BraidQuotient A n) ∧
        Nonempty (Nat.Partition n ≃
          TensorCat.SimpleClass (ModuleCat.{v} (Hecke.BraidQuotient A n)))) ∧
    (∃ Z : Set (Fin 1 → ℂ), AffineVariety.IsAlgebraicSet Z ∧ Z ≠ Set.univ ∧
      ∀ τ : ℂ, ![τ] ∉ Z →
        IsSemisimpleRing (TemperleyLiebB.TL ℂ τ n) ∧
        Nonempty ({μ : Nat.Partition n // Multiset.card μ.parts ≤ 2} ≃
          TensorCat.SimpleClass (ModuleCat.{v} (TemperleyLiebB.TL ℂ τ n)))) := sorry
