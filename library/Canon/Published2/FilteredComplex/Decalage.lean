import Canon.Homology.SpectralSequence

/-!
# Deligne's shifted filtration

A filtration of a cochain complex has a spectral sequence. Deligne's shifted filtration of the same
complex is chosen such that its spectral sequence is the same from the next page on. As in
`Canon.Homology.SpectralSequence` the terms of the complex are modules joined by linear maps, each
with a decreasing filtration indexed by the integers.

## Main definition

* `Published2.FilteredComplex.decalage`: the steps of the shifted filtration.
-/

namespace Published2.FilteredComplex

/-- The step `p` of **Deligne's shifted filtration** (décalage) `Dec F` in degree `n` of a filtered
complex: the elements of the step `p + n` of `F` in degree `n` whose differential lies in the step
`p + n + 1` of `F` in degree `n + 1`. Here `d` is the differential from degree `n` to degree
`n + 1`, and `FB` and `FC` are the filtrations of its source and target.

See more: P. Deligne, Théorie de Hodge II (1971), 1.3.3 -/
def decalage {R : Type*} [Ring R] {B C : Type*} [AddCommGroup B] [Module R B] [AddCommGroup C]
    [Module R C] (d : B →ₗ[R] C) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (n p : ℤ) :
    Submodule R B :=
  FB (p + n) ⊓ (FC (p + n + 1)).comap d

end Published2.FilteredComplex
