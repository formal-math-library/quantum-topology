import Canon.Published2.DeligneSwap.External
import Canon.TensorCat.TC.Product.Sanity

/-!
# Tests for the symmetry of the Deligne tensor product of bimodule categories

* Exchanging the factors twice changes nothing, and the comparison isomorphisms of the exchanged
  product are those of the product.
* The exchange carries identity bimodule categories to identity bimodule categories.
* Example: the modules over `A ⊗ B` are the product of the modules over `B` and over `A`, by
  `(N, M) ↦ M ⊗ N`.
-/

namespace Published2.DeligneSwap.ExternalTest

open CategoryTheory MonoidalCategory TensorCat

universe w v u

section General

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
  {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}
  (X : FinBimodCat.ExternalProduct M N TA TB P)

/-- The exchanged product of bimodule categories takes the value `m ⊠ n` at `(n, m)`. -/
theorem external_obj (m : M.carrier) (n : N.carrier) :
    ((external X).functor.obj n).obj m = (X.functor.obj m).obj n :=
  rfl

/-- Exchanging the factors twice changes nothing. -/
theorem external_external : external (external X) = X :=
  rfl

/-- The comparison isomorphism of the left actions at `(a₂, a₁)` and `(n, m)` is that of the product
at `(a₁, a₂)` and `(m, n)`. -/
theorem external_leftIso (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier) :
    (external X).leftIso a₂ a₁ n m = X.leftIso a₁ a₂ m n :=
  rfl

/-- The comparison isomorphism of the right actions at `(n, m)` and `(b₂, b₁)` is that of the product
at `(m, n)` and `(b₁, b₂)`. -/
theorem external_rightIso (m : M.carrier) (n : N.carrier) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    (external X).rightIso n m b₂ b₁ = X.rightIso m n b₁ b₂ :=
  rfl

/-- The identity bimodule category of `A ⊠ B` is the product of those of `A` and `B`.  Exchanging the
factors gives the identity bimodule category of `B ⊠ A`, as the product of those of `B` and `A`. -/
theorem external_regular : external (FinBimodCat.ExternalProduct.regular TA) =
    FinBimodCat.ExternalProduct.regular (product TA) :=
  rfl

end General

section Modules

open TensorProduct

variable (k : Type w) [Field k] (A B : Type w) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [Module.Finite k A] [Module.Finite k B]

/-- The modules over `A ⊗ B` are the product of the modules over `B` and over `A`: the product of
`N` and `M` is `M ⊗ N`. -/
theorem external_fgModuleCat_obj (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) :
    ((external (FinBimodCat.ExternalProduct.fgModuleCat k A B)).functor.obj N).obj M =
      FiniteModules.tensorObj k M N :=
  rfl

/-- Vector spaces act on this product by `(x ⊗ v) ⊗ (y ⊗ w) ↦ (x ⊗ y) ⊗ (v ⊗ w)`. -/
theorem external_fgModuleCat_leftIso (V W : FGModuleCat.{w} k) (M : FGModuleCat.{w} A)
    (N : FGModuleCat.{w} B) (x : M) (v : V) (y : N) (w : W) :
    ((external (FinBimodCat.ExternalProduct.fgModuleCat k A B)).leftIso W V N M).hom.hom.hom
        (FiniteModules.tensorObj.tmul k (FiniteModules.actObj.tmul k x v)
          (FiniteModules.actObj.tmul k y w)) =
      FiniteModules.actObj.tmul k (V := V ⊗ W) (FiniteModules.tensorObj.tmul k x y) (v ⊗ₜ[k] w) :=
  rfl

end Modules

end Published2.DeligneSwap.ExternalTest
