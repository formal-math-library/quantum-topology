/-
The left unit constraint of the composition of centered bimodule categories.
-/
import Canon.BraidedDualizability.BimoduleAdjunction

/-!
# The left unitor of centered bimodule categories

Centered bimodule categories are composed by relative tensor products, `M ⊠_D N`, and the regular
centered bimodule of a central algebra `C` is the identity of `C`: the left action gives an
equivalence `C ⊠_C M ≃ M`.  Composites are given by presentations, so the left unitor is a
presentation of `M` as the composite of the regular centered bimodule and `M`.

## Main definition

* `Published3.IsLeftUnitor l`: the presentation `l` is the left unitor.
-/

namespace Published3

open PrTensor

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B} {M : CenteredBimod C D}

/-- The presentation `l` of the centered bimodule category `M`, between `C` and `D`, as the
composite of the regular centered bimodule of `C` and `M` is the **left unitor** of the composition
of centered bimodule categories: its universal functor `(c, m) ↦ c ⊠ m` is the left action of `C`
on `M`, by isomorphisms `c ⊠ m ≅ c ⊙ₗ m` that are natural in both variables and take the balancing
and the left lineators of `l` to the associator of the left action, and the right lineators of `l`
to the middle associator of `M`.

See more: standard notion (unit laws for the composition of bimodule categories by relative tensor products) -/
def IsLeftUnitor (l : CenteredBimod.Composite (CenteredBimod.regular C) M M) : Prop :=
  BraidedDualizability.IsLeftUnitBimodComposite l.toComposite

end Published3
