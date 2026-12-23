import Canon.TensorCat.TC.Composite

/-!
# Invertible bimodule categories

A finite bimodule category over finite tensor categories `C` and `D` is invertible if it has an
inverse for the relative Deligne tensor product. If there is one, then `C` and `D` are Morita
equivalent.

## Main definitions

* `Published5.IsInvertibleBimodule`: invertible bimodule categories.
-/

namespace Published5

open TensorCat TensorCat.FinBimodCat

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

/-- A finite `C`-`D`-bimodule category `M` is invertible if there is a finite `D`-`C`-bimodule
category `N` such that `M ⊠_D N` is equivalent to `C` and `N ⊠_C M` is equivalent to `D`, as
bimodule categories.

See more: kong-zheng-center-functor-fully p.15
Convention: for finite tensor categories, with a unit that need not be simple; the equivalences are stated as `C` and `D` being the relative Deligne products, which a universal property determines up to equivalence. -/
def IsInvertibleBimodule (M : FinBimodCat k C D) : Prop :=
  ∃ N : FinBimodCat k D C, Nonempty (Composite M N (regular C)) ∧
    Nonempty (Composite N M (regular D))

end Published5
