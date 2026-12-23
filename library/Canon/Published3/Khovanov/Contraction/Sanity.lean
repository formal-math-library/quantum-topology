import Canon.Khovanov.ArcAlgebra.Compose.Sanity
import Canon.Lemmas.Links3.Khovanov.SmallTangles
import Canon.Published3.Khovanov.Contraction

/-!
# Tests for the contraction as a map of bimodules

The map sends `x ⊗ y` to the contraction of `x` and `y`; a cap above a cup multiplies in `A`, and
three caps above three cups can give a surface of genus one.
-/

namespace Published3.Khovanov.ContractionSanity

open CategoryTheory TangleB RightGradedModuleCat KhovanovArc SmallTangles
open KhovanovArc.ComposeSanity (cap cup cap_cup_mul)

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s : (D₂.stack D₁).State} {i j l : ℤ}

/-- The tensor `x ⊗ y` of elements of `F(b)` and `F(a)`, shifted. -/
noncomputable def tensor (x : Generator D₂ s₂ → ℤ) (y : Generator D₁ s₁ → ℤ) :
    (((GradedBimodule.tensorOver (ArcAlgebra.grading k) (ArcAlgebra.grading m)
        (ArcAlgebra.grading n) ℤ).obj ((resolutionBimodule D₂ s₂).shift i)).obj
      ((resolutionBimodule D₁ s₁).shift j)).carrier :=
  BalancedTensorProduct.tmul (ArcAlgebra m) (M := ((resolutionBimodule D₂ s₂).shift i).carrier)
    (N := ((resolutionBimodule D₁ s₁).shift j).carrier) x y

/-- The map sends a tensor to the contraction of its factors. -/
theorem contraction_tensor (hs : s = Fin.append s₂ s₁) (h : i + j = l) (x : Generator D₂ s₂ → ℤ)
    (y : Generator D₁ s₁ → ℤ) : (contraction hs h).1 (tensor x y) = composeMap hs x y :=
  rfl

/-- It is the only map of bimodules that does so. -/
theorem eq_contraction (hs : s = Fin.append s₂ s₁) (h : i + j = l)
    (f : ((GradedBimodule.tensorOver (ArcAlgebra.grading k) (ArcAlgebra.grading m)
        (ArcAlgebra.grading n) ℤ).obj ((resolutionBimodule D₂ s₂).shift i)).obj
      ((resolutionBimodule D₁ s₁).shift j) ⟶ (resolutionBimodule (D₂.stack D₁) s).shift l)
    (hf : ∀ x y, f.1 (tensor x y) = composeMap hs x y) : f = contraction hs h :=
  Subtype.ext (GradedBimodule.balanced_ext hf)

/-- For a cap above a cup the map is the product of `A`: `1 ⊗ 1` goes to `1`, `1 ⊗ X` and `X ⊗ 1` go
to `X`, and `X ⊗ X` goes to zero. -/
theorem contraction_cap_cup (v : Generator cap (emptyState cap rfl))
    (w : Generator cup (emptyState cup rfl)) (u : Generator (cap.stack cup) (emptyState _ rfl)) :
    ((contraction (append_emptyState cap cup rfl rfl rfl) (add_zero (0 : ℤ))).1
        (tensor (Pi.single v 1) (Pi.single w 1)) : Generator (cap.stack cup) _ → ℤ) u =
      if (decide (∀ C, v.2 C = true) || decide (∀ C, w.2 C = true)) = decide (∀ C, u.2 C = true) ∧
          ¬(decide (∀ C, v.2 C = true) && decide (∀ C, w.2 C = true)) = true then 1 else 0 :=
  (congrFun (contraction_tensor _ _ _ _) u).trans (cap_cup_mul v w u)

/-- Three caps above three cups that close up to one circle, contracted along a matching that forms
one circle with each: the surface has genus one and `1 ⊗ 1` goes to `2 X`. -/
theorem contraction_genus_one :
    ((contraction (append_emptyState threeCaps threeCups rfl rfl rfl) (add_zero (0 : ℤ))).1
        (tensor
          (Pi.single (⟨(middleMatching, noMatching), fun _ => false⟩ : Generator threeCaps _) 1)
          (Pi.single (⟨(noMatching, middleMatching), fun _ => false⟩ : Generator threeCups _) 1)) :
      Generator (threeCaps.stack threeCups) _ → ℤ) ⟨(noMatching, noMatching), fun _ => true⟩ = 2 :=
  (congrFun (contraction_tensor _ _ _ _) _).trans composeMap_genus_one

end Published3.Khovanov.ContractionSanity
