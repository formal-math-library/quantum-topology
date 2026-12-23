/-
Equivalence of central algebras in the Morita 4-category of braided tensor categories.
-/
import Canon.BraidedDualizability.BrTensDuality

/-!
# Equivalent central algebras

Central algebras over two braided tensor categories are the 1-morphisms of the Morita 4-category of
braided tensor categories. As such they are compared by equivalences, whose 2-morphisms are centered
bimodule categories; the underlying tensor categories need not be equivalent.

## Main definition

* `Published3.AreEquivalentCentral C D`: the central algebras `C` and `D` are equivalent.
-/

namespace Published3

open PrTensor

universe u

/-- The `A`–`B`-central algebras `C` and `D` are **equivalent** as 1-morphisms of the Morita
4-category of braided tensor categories: there are a centered bimodule category from `C` to `D` and
one from `D` to `C` whose two composites are equivalent to the regular centered bimodule categories
of `C` and of `D`, the identity 2-morphisms.

See more: standard notion (equivalence of 1-morphisms in a higher category)
Convention: the composites are relative Deligne–Kelly products, given by presentations; no coherence is asked of the equivalences. -/
def AreEquivalentCentral {k : Type u} [Field k] {A B : BrTensCat k} (C D : CentralAlg A B) : Prop :=
  BraidedDualizability.IsEquivalentOne (⊤ : SubBrTens k) (X := ⟨A, trivial⟩) (Y := ⟨B, trivial⟩)
    ⟨C, trivial⟩ ⟨D, trivial⟩

end Published3
