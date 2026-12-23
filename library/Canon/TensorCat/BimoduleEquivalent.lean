/-
Equivalence of finite bimodule categories.
-/
import Canon.TensorCat.TC.Bicategory

/-!
# Equivalent bimodule categories

* `TensorCat.FinBimodCat.IsEquivalent M N`: some bimodule functor from `M` to `N` is an
  equivalence of categories.
-/

namespace TensorCat.FinBimodCat

open CategoryTheory

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

/-- Two finite bimodule categories between the same finite tensor categories are equivalent
when some bimodule functor from the first to the second is an equivalence of categories.

See more: kong-zheng-center-functor-fully p.24 -/
def IsEquivalent (M N : FinBimodCat k C D) : Prop :=
  ∃ F : M ⟶ N, F.toFunctor.IsEquivalence

end TensorCat.FinBimodCat
