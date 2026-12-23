/-
Classes of elements in the pages of the spectral sequence of a filtered complex.
-/
import Canon.Homology.SpectralSequence

/-!
# Classes in the pages of a spectral sequence

An element of filtration degree `p` whose image has filtration degree `p + r` has a class in the
term `E_r^p`.  The identification of the first page of the Batson–Seed spectral sequence with
Khovanov homology is described through these classes.

## Main definition

* `StandardForms.BatsonSeed.pageClass`: the class of such an element.
-/

namespace StandardForms.BatsonSeed

open FilteredComplex

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- The class in `E_r^p` of an element `x` of `Z_r^p`, that is, of an element of filtration degree
`p` whose image under the outgoing map has filtration degree `p + r`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.521.
See more: Stacks Project, Homological Algebra, §24, before Lemma 24.2; Rognes, Spectral Sequences,
Proposition 3.5.9; May, A primer on spectral sequences
See more: standard textbooks
Convention: cohomological indices, as for `FilteredComplex.page`; formed for any maps, families of submodules and integers `r` and `p`, as the terms are. -/
def pageClass (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ) (x : B) (hx : x ∈ FB p)
    (hdx : dOut x ∈ FC (p + r)) : page dIn dOut FA FB FC r p :=
  Submodule.Quotient.mk ⟨x, hx, hdx⟩

end StandardForms.BatsonSeed
