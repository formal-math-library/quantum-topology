import Canon.RingTheory.ZPlusRing.Basic

/-!
# Formal codegrees

A character of a based ring of finite rank, such as a dimension function on the Grothendieck ring of
a fusion category, has a formal codegree.

* `Published3.formalCodegree R χ`: the formal codegree of the character `χ`.
-/

namespace Published3

/-- The **formal codegree** of a character `χ` of a based ring of finite rank: the sum of
`χ (bᵢ) χ (bᵢ*)` over the basis elements `bᵢ`, where `i ↦ i*` is the involution of the based ring.

Convention: the source takes a dimension function with complex values and adds the squares of their absolute values; these are the same summands, since `χ (bᵢ*)` is then the complex conjugate of `χ (bᵢ)`.

See more: amp-classification-subfactors-index p.68 -/
noncomputable def formalCodegree {ι A K : Type*} [Fintype ι] [Ring A] [CommRing K] (R : BasedRing ι A)
    (χ : A →+* K) : K :=
  ∑ i, χ (R.basis i) * χ (R.basis (R.dual i))

end Published3
