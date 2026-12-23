/-
Finite braid group images: the Naidu–Rowell conjecture and the group-theoretical case.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Canon.PropertyF.Basic
import Canon.TensorCat.Basic
import Canon.TensorCat.GroupTheoretical
import Canon.TensorCat.Integral

/-!
# Finite braid group images of braided fusion categories

The conjecture of Naidu and Rowell characterising the braided fusion categories over the complex
numbers whose braid group representations have finite images, and the theorem of Etingof, Rowell
and Witherspoon that group-theoretical braided fusion categories have this property.
-/

universe w v u

namespace PropertyF

open CategoryTheory MonoidalCategory

/-- **Naidu–Rowell conjecture.** A braided fusion category over the complex numbers has finite
braid group images if and only if it is weakly integral, that is, its Frobenius–Perron dimension
is an integer.

Catalogue: qt-prop-naidu-rowell-conjecture
First proved or stated (we believe): Etingof, Rowell, Witherspoon (2007), Braid group representations from twisted quantum doubles of finite groups [question, one direction]; Rowell, Stong, Wang (2007), On classification of modular tensor categories [conjecture, version for modular categories]; Naidu, Rowell (2009), A finiteness property for braided fusion categories [conjecture, form stated here]. -/
theorem hasFiniteBraidGroupImages_iff_isWeaklyIntegral (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
    [TensorCat.IsFusion ℂ C] :
    HasFiniteBraidGroupImages C ↔ TensorCat.IsWeaklyIntegral ℂ C :=
  sorry

/-- **Group-theoretical braided fusion categories have finite braid group images**
(Etingof–Rowell–Witherspoon). Let `C` be a braided fusion category over an algebraically closed
field whose underlying fusion category is group-theoretical, that is, categorically Morita
equivalent to a pointed fusion category. Then `C` has finite braid group images.

Catalogue: qt-thm-group-theoretical-braided-fusion-categories-have-finite-brai
First proved or stated (we believe): Etingof, Rowell, Witherspoon (2008), Braid group representations from twisted quantum doubles of finite groups. -/
theorem hasFiniteBraidGroupImages_of_isGroupTheoretical {k : Type w} [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [TensorCat.IsFusion k C] (h : TensorCat.IsGroupTheoretical k C) :
    HasFiniteBraidGroupImages C :=
  sorry

end PropertyF
