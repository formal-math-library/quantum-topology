import Canon.Algebra.Homology.SpectralSequence.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Convergence of spectral sequences

The limits of the terms of a convergent spectral sequence are the graded pieces of a filtration.

## Main definitions

* `WebsterWilliamson.ConvergesTo E X`: the spectral sequence `E` converges to the objects `X n`.
-/

open CategoryTheory Limits

noncomputable section

variable {A : Type*} [Category* A] [Abelian A] {r₀ : ℤ} (E : CohomologicalSpectralSequence A r₀)

/-- The sequence of the terms `E_r ^ i` with `r ≥ s`, if the differentials into them vanish. Then
each term is contained in the term before it, as the object of the cycles. -/
def Supplements.WebsterWilliamson.lateTerms (i : ℤ × ℤ) {s : ℤ} (hs : r₀ ≤ s)
    (h : ∀ (r : ℤ) (hr : s ≤ r) (j : ℤ × ℤ), (E.page r).d j i = 0) : ℕᵒᵖ ⥤ A :=
  Functor.ofOpSequence (X := fun m ↦ (E.page (s + m)).X i) fun m ↦
    (E.pageXIsoOfEq i (s + (m + 1 : ℕ)) (s + m + 1)).hom ≫
      E.edgeMono (by lia) i (h (s + m) (by lia) _)

open Supplements.WebsterWilliamson

/-- The spectral sequence `E` converges to the objects `X n`, written `E_r ^ (p, q) ⇒ X (p + q)`.
Every `X n` has a decreasing filtration `F` whose union is `X n` and whose intersection is zero. For
every `p` the differentials into the terms `E_r ^ (p, n - p)` vanish from a page `s` on, and the
graded piece `F p / F (p + 1)` is the limit `E_∞ ^ (p, n - p)`, the intersection of these terms.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.268.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.10.8; Rognes, Spectral Sequences,
Definition 1.2.8; Stacks Project, chapter homology
See more: webster-williamson-geometric-construction-colored p.12 -/
def WebsterWilliamson.ConvergesTo (X : ℤ → A) : Prop :=
  ∀ n, ∃ (F : ℤ → Subobject (X n)) (hF : Antitone F),
    IsLUB (Set.range F) ⊤ ∧ IsGLB (Set.range F) ⊥ ∧
      ∀ p, ∃ (s : ℤ) (hs : r₀ ≤ s)
        (h : ∀ (r : ℤ) (hr : s ≤ r) (i : ℤ × ℤ), (E.page r).d i (p, n - p) = 0)
        (_ : HasLimit (lateTerms E (p, n - p) hs h)), Nonempty (limit (lateTerms E _ hs h) ≅
          cokernel ((F (p + 1)).ofLE (F p) (hF (lt_add_one p).le)))
