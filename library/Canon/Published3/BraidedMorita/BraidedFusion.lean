/-
Braided fusion categories among the braided tensor categories in the presentable setting.
-/
import Canon.PrTensor.SubBrTens

/-!
# Braided fusion categories in the presentable setting

The fusion categories of the literature have finite direct sums only. In the Morita 4-category of
braided tensor categories their ind-completions take their place.

## Main definition

* `Published3.IsBraidedFusion X`: the braided tensor category `X` is a braided fusion category.
-/

namespace Published3

open PrTensor

universe u

/-- The braided tensor category `X` over the field `k` is a **braided fusion category**, in the
presentable setting: a cp-rigid tensor category in which every object is a direct sum of simple
objects, with finitely many simple objects up to isomorphism, with simple unit object, and in which
the endomorphisms of the unit object are the scalars.

See more: brochier-jordan-snyder-dualizability p.26
See more: brochier-jordan-snyder-dualizability p.27
See more: egno-tensor-categories p.82
Convention: the endomorphisms of the unit object are the scalars, as in the literature (EGNO, Definition 4.1.1), whose fusion categories have these categories as their ind-completions; the source only asks that the unit object is simple, which is the same over an algebraically closed field. -/
def IsBraidedFusion {k : Type u} [Field k] (X : BrTensCat k) : Prop :=
  SubBrTens.IsBrFus.IsObj X

end Published3
