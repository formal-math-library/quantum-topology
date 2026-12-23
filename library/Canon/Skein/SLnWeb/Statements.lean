import Canon.Skein.SLnWeb.CharacterRing
import Canon.Skein.SLnWeb.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas

open scoped MatrixGroups

universe u v

namespace Skein.SLnWeb

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X}
  [Group.FG (FundamentalGroup.Concat X x₀)] {n : ℕ}

/-- For a path connected space with finitely generated fundamental group and `n ≥ 2`, the trace of
a web does not depend on the chosen paths, and the traces of webs span the coordinate ring of the
`SL_n(ℂ)`-character variety.

Catalogue: qt-thm-w-trace-functions-of-sl-n-webs-span-the-sl-n-c-cha
First proved or stated (we believe): Sikora (2001), SL_n-character varieties as spaces of graphs. -/
theorem span_webTrace_eq_characterRing (hn : 2 ≤ n) :
    (∀ (D : GraphRep X n) (α β : D.BasePaths x₀),
        (D.webTrace α : (FundamentalGroup.Concat X x₀ →* SL(n, ℂ)) → ℂ) = D.webTrace β) ∧
      Submodule.span ℂ (Set.range fun p : Σ D : GraphRep X n, D.BasePaths x₀ =>
          (p.1.webTrace p.2 : (FundamentalGroup.Concat X x₀ →* SL(n, ℂ)) → ℂ)) =
        Subalgebra.toSubmodule (characterRing ℂ n (FundamentalGroup.Concat X x₀)) := sorry

/-- The trace of webs induces a surjective homomorphism of `ℂ`-algebras from the skein algebra of
graphs onto the coordinate ring of the character variety, which takes a loop `L_g` to `χ_g`.

Catalogue: qt-thm-w-trace-map-from-the-q-1-sl-n-graph-algebra-onto-t
First proved or stated (we believe): Sikora (2001), SL_n-character varieties as spaces of graphs. -/
theorem exists_traceHom_surjective (hn : 2 ≤ n) :
    ∃ Λ : GraphSkeinAlgebra X ℂ n →ₐ[ℂ] characterRing ℂ n (FundamentalGroup.Concat X x₀),
      (∀ (D : GraphRep X n) (α : D.BasePaths x₀) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, ℂ)),
          (Λ (GraphSkeinAlgebra.of X ℂ n (Quot.mk _ D))).1 ρ = D.webTrace α ρ) ∧
        (∀ g : FundamentalGroup.Concat X x₀,
          Λ (GraphSkeinAlgebra.loop X ℂ n g) = traceFun ℂ n g) ∧
        Function.Surjective Λ := sorry

/-- Over an algebraically closed field of characteristic zero, the functions `χ_g` generate the
coordinate ring of the `SL_n`-character variety, and the skein algebra of graphs modulo its
nilradical is isomorphic to this ring, with the class of `L_g` going to `χ_g`.

Catalogue: qt-thm-w-sikora-the-q-1-sl-n-skein-algebra-modulo-nilpote
First proved or stated (we believe): Sikora (2001), SL_n-character varieties as spaces of graphs; Sibirskii (1968), Algebraic invariants of a system of matrices; Procesi (1976), The invariant theory of n×n matrices. -/
theorem exists_equiv_characterRing (K : Type v) [Field K] [IsAlgClosed K] [CharZero K]
    (hn : 2 ≤ n) :
    Algebra.adjoin K (Set.range (traceFun K n :
        FundamentalGroup.Concat X x₀ → characterRing K n (FundamentalGroup.Concat X x₀))) = ⊤ ∧
    ∃ Λ : (GraphSkeinAlgebra X K n ⧸ nilradical (GraphSkeinAlgebra X K n)) ≃ₐ[K]
        characterRing K n (FundamentalGroup.Concat X x₀),
      ∀ g : FundamentalGroup.Concat X x₀,
        Λ (Ideal.Quotient.mk _ (GraphSkeinAlgebra.loop X K n g)) = traceFun K n g := sorry

end Skein.SLnWeb
