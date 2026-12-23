/-
Property F for the Verlinde categories of quantum `sl₂`.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Canon.PropertyF.Basic
import Canon.PropertyF.Into
import Canon.QuantumSl2.SpinHalf
import Canon.QuantumSl2.Verlinde
import Canon.TensorCat.Integral

/-!
# Property F for the Verlinde categories of quantum `sl₂`

The braided fusion category `C(sl₂, q, ℓ)` has property F exactly for `ℓ ∈ {2, 3, 4, 6}`, and
these are also exactly the `ℓ` for which it is weakly integral.  For `ℓ = 4` and `ℓ = 6` it is not
integral.
-/

namespace QuantumSl2

open CategoryTheory

/-- **Property F for `C(sl₂, q, ℓ)`.** Let `ℓ ≥ 2` be an integer and let `q` be a complex number
such that `q ^ 2` is a primitive `ℓ`-th root of unity.  The category `C(sl₂, q, ℓ)`, the
semisimple subquotient of the category of finite-dimensional modules of quantum `sl₂` with its
standard braiding, is a braided fusion category, and for it the following are equivalent: for
every `m` the representation `BraidRep.rep` of the braid group `B_m` on the tensor power
`V_1^{⊗m}` of the object `V_1` of spin `1/2`, given by the braiding, has finite image; the
braid group representations on the tensor powers of its objects have finite images; the braid
group representations on the morphism spaces from the simple objects to the tensor powers of its
objects have finite images (property F); the braid group representations on the morphism spaces
from the tensor powers of its objects to the simple objects have finite images (property F into
the simple objects); `ℓ` is one of `2`, `3`, `4`, `6`; the category is weakly integral, that is,
its Frobenius–Perron dimension is an integer.  For `ℓ = 4` and for `ℓ = 6` the category is
moreover not integral: it has a simple object of dimension `√2`, respectively `√3`.

Catalogue: qt-thm-property-f-for-quantum-sl2-categories
Convention: for each square root `s` of `q`, which the standard braiding needs; property F is asserted on the tensor powers, on the spaces `Hom(a, X^{⊗m})` and on the spaces `Hom(X^{⊗m}, a)`; dimensions are Frobenius–Perron dimensions.
First proved or stated (we believe): Jones (1986), Braid groups, Hecke algebras and type II₁ factors; Freedman, Larsen, Wang (2002), The two-eigenvalue problem and density of Jones representation of braid groups. -/
theorem verlindeCat_tfae_propertyF (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (q : ℂ) (hq : IsPrimitiveRoot (q ^ 2) ℓ)
    (s : ℂˣ) (hs : (s : ℂ) ^ 2 = q) :
    TensorCat.IsFusion ℂ (VerlindeCat s) ∧
    List.TFAE [∀ m : ℕ, (Set.range (BraidRep.rep (VerlindeCat.spinHalf s) m)).Finite,
      PropertyF.HasFiniteBraidGroupImages (VerlindeCat s),
      PropertyF.HasPropertyF ℂ (VerlindeCat s),
      PropertyF.HasPropertyFInto ℂ (VerlindeCat s),
      ℓ ∈ ({2, 3, 4, 6} : Set ℕ),
      TensorCat.IsWeaklyIntegral ℂ (VerlindeCat s)] ∧
    (ℓ = 4 → ¬ TensorCat.IsIntegral ℂ (VerlindeCat s) ∧
      ∃ X : VerlindeCat s, Simple X ∧ TensorCat.FPdim X = √2) ∧
    (ℓ = 6 → ¬ TensorCat.IsIntegral ℂ (VerlindeCat s) ∧
      ∃ X : VerlindeCat s, Simple X ∧ TensorCat.FPdim X = √3) :=
  sorry

end QuantumSl2
