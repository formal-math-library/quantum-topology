import Canon.RingTheory.Hochschild.Homology
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

universe u

open CategoryTheory

namespace Algebra

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A]

/-- `A` as a left module over `A^e = A ⊗_k Aᵐᵒᵖ`: `(a ⊗ bᵒᵖ) · m = a m b`; the field case of
`Algebra.selfBimodule` (`Canon.RingTheory.Hochschild.Homology`), of which it is an alias.

See more: Teleman, Five lectures on TFT, Remark 4.37.
Catalogue: qt-con-ring-structure-on-hochschild-cohomology-via-the-pair-of-pant. -/
noncomputable def diagonalBimodule : ModuleCat.{u} (EnvelopingAlgebra k A) :=
  selfBimodule k A

/-- *Hochschild cohomology* `HH^n(A) = Ext^n_{A^e}(A, A)`; for `A = 𝒪(X)` this is `Z(S¹_0)`.

See more: Teleman, Five lectures on TFT, Remark 4.37.
Catalogue: qt-con-ring-structure-on-hochschild-cohomology-via-the-pair-of-pant. -/
def hochschildCohomology (n : ℕ) : Type u :=
  Abelian.Ext (diagonalBimodule k A) (diagonalBimodule k A) n

variable {k A} in
/-- The *ring structure* on `HH^•(A)`, the Yoneda product `HH^a ⊗ HH^b → HH^{a+b}` (composition
in diagrammatic order); it is the product induced by the pair of pants `S¹_0 ⊔ S¹_0 → S¹_0`.

See more: Teleman, Five lectures on TFT, Remark 4.37.
Catalogue: qt-con-ring-structure-on-hochschild-cohomology-via-the-pair-of-pant. -/
noncomputable def hochschildCohomology.mul {a b : ℕ}
    (x : hochschildCohomology k A a) (y : hochschildCohomology k A b) :
    hochschildCohomology k A (a + b) :=
  Abelian.Ext.comp x y rfl

end Algebra
