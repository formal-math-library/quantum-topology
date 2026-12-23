/-
Colours of binary words in the circle as colours of the letters of their marked curves.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SymbolPiece
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Colours of letters

A colouring of a binary word in the circle is the same as a colour for each letter of its marked
curve, so there are finitely many of them and sums over them are sums over colours of letters.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.letterColourEquiv`: the bijection.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.bijective_toModule_comp_equiv`: a bijective sum of maps
  stays bijective after renaming the summands.
-/

universe w

open CategoryTheory Bicategory Function
open scoped DirectSum

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {A₀ : MarkedCurve BordismB.circle} [h : Unique A₀.Letter]

/-- The colouring with given colours of the letters. -/
def wordOfLetters {I : Type} : ∀ (w : FreeMonoidalCategory PUnit.{1}),
    ((wordCurve A₀ w).Letter → I) → WordColour I w
  | .of _, l => l (h.default : A₀.Letter)
  | .unit, _ => PUnit.unit
  | .tensor a b, l => (wordOfLetters a (l ∘ Sum.inl), wordOfLetters b (l ∘ Sum.inr))

/-- The colours of the letters of the colouring with given colours are these. -/
theorem letterColour_wordOfLetters {I : Type} : ∀ (w : FreeMonoidalCategory PUnit.{1})
    (l : (wordCurve A₀ w).Letter → I), letterColour w (wordOfLetters w l) = l
  | .of _, l => funext fun j => congrArg l (h.uniq j).symm
  | .unit, _ => funext fun j => PEmpty.elim j
  | .tensor a b, l => funext fun j => match j with
    | Sum.inl j => congrFun (letterColour_wordOfLetters a (l ∘ Sum.inl)) j
    | Sum.inr j => congrFun (letterColour_wordOfLetters b (l ∘ Sum.inr)) j

/-- A colouring is determined by the colours of the letters. -/
theorem wordOfLetters_letterColour {I : Type} : ∀ (w : FreeMonoidalCategory PUnit.{1})
    (X : WordColour I w), wordOfLetters w (letterColour (A₀ := A₀) w X) = X
  | .of _, _ => rfl
  | .unit, _ => rfl
  | .tensor a b, X =>
    Prod.ext (wordOfLetters_letterColour a X.1) (wordOfLetters_letterColour b X.2)

/-- **Colourings of a word are colours of its letters.** -/
def letterColourEquiv (I : Type) (w : FreeMonoidalCategory PUnit.{1}) :
    WordColour I w ≃ ((wordCurve A₀ w).Letter → I) where
  toFun := letterColour w
  invFun := wordOfLetters w
  left_inv := wordOfLetters_letterColour w
  right_inv := letterColour_wordOfLetters w

/-- A bijective sum of linear maps stays bijective after renaming the summands. -/
theorem bijective_toModule_comp_equiv {k : Type w} [CommRing k] {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] (e : κ ≃ ι) {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    {N : Type*} [AddCommGroup N] [Module k N] (φ : ∀ i, M i →ₗ[k] N)
    (h : Bijective (DirectSum.toModule k ι N φ)) :
    Bijective (DirectSum.toModule k κ N fun j => φ (e j)) := by
  let g : (⨁ j, M (e j)) →ₗ[k] ⨁ i, M i :=
    DirectSum.toModule k κ _ fun j => DirectSum.lof k ι M (e j)
  let g' : (⨁ i, M i) →ₗ[k] ⨁ j, M (e j) :=
    DirectSum.toModule k ι _ fun i => (DirectSum.lof k κ (fun j => M (e j)) (e.symm i)) ∘ₗ
      (LinearEquiv.cast (R := k) (M := M) (e.apply_symm_apply i).symm).toLinearMap
  have hc : ∀ {i i' : ι} (hi : i = i') (x : M i),
      DirectSum.lof k ι M i' (LinearEquiv.cast (R := k) (M := M) hi x) =
        DirectSum.lof k ι M i x := by
    intro i i' hi x
    subst hi
    rfl
  have hc' : ∀ {j j' : κ} (hj : j = j') (x : M (e j)),
      DirectSum.lof k κ (fun j => M (e j)) j'
          (LinearEquiv.cast (R := k) (M := M) (congrArg e hj) x) =
        DirectSum.lof k κ (fun j => M (e j)) j x := by
    intro j j' hj x
    subst hj
    rfl
  have hg : g ∘ₗ g' = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_
    simp only [g, g', LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_coe, id_eq,
      LinearEquiv.coe_coe]
    exact hc _ x
  have hg' : g' ∘ₗ g = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun j => LinearMap.ext fun x => ?_
    simp only [g, g', LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_coe, id_eq,
      LinearEquiv.coe_coe]
    exact hc' (e.symm_apply_apply j).symm x
  have key : (DirectSum.toModule k κ N fun j => φ (e j)) = DirectSum.toModule k ι N φ ∘ₗ g :=
    DirectSum.linearMap_ext k fun j => LinearMap.ext fun x => by
      simp only [g, LinearMap.comp_apply, DirectSum.toModule_lof]
  rw [key]
  exact h.comp ⟨LeftInverse.injective (g := g') (LinearMap.congr_fun hg'),
    RightInverse.surjective (g := g') (LinearMap.congr_fun hg)⟩

end ShortProofs.TuraevViroExtended.Pieces

end
