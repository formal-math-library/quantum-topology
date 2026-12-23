import Mathlib.Topology.Homotopy.HSpaces

universe u

open ContinuousMap

namespace HSpace

variable (X : Type u) [TopologicalSpace X] [HSpace X]

/-- An H-space `X` with product `φ = HSpace.hmul` and unit `e = HSpace.e` is *grouplike* if there
is a based map `χ : X → X` (a homotopy inverse) such that the composite
`φ (id × χ) Δ : X → X, x ↦ x ⋀ χ x` is homotopic, relative to the basepoint, to the constant map
at `e`. For grouplike `X`, `χ` induces inverses `χ_* : [W, X] → [W, X]` for the addition induced by
`φ` on based homotopy classes. The condition depends on the H-space structure of `X`.

See more: May, A Concise Course in Algebraic Topology, §2, unnumbered (p. 178).
Catalogue: ht-def-grouplike-h-space. -/
def IsGrouplike : Prop :=
  ∃ χ : C(X, X), χ HSpace.e = HSpace.e ∧
    (HSpace.hmul.comp ((ContinuousMap.id X).prodMk χ)).HomotopicRel
      (ContinuousMap.const X HSpace.e) {HSpace.e}

/-- An H-space `X` with product `φ = HSpace.hmul` and unit `e = HSpace.e` is *homotopy
commutative* if the maps `X × X → X` given by `(x, y) ↦ y ⋀ x` and `(x, y) ↦ x ⋀ y` are
homotopic relative to the basepoint `(e, e)`. For such `X` the addition induced by `φ` on based
homotopy classes `[W, X]` is commutative. The condition depends on the H-space structure of `X`.

See more: May, A Concise Course in Algebraic Topology, §2, unnumbered (p. 178).
Catalogue: ht-def-homotopy-commutative-h-space. -/
def IsHomotopyCommutative : Prop :=
  (HSpace.hmul.comp (ContinuousMap.prodSwap : C(X × X, X × X))).HomotopicRel
    (HSpace.hmul : C(X × X, X)) {(HSpace.e, HSpace.e)}

end HSpace
