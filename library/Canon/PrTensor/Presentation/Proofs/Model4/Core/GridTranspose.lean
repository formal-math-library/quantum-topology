import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridData
import Canon.PrTensor.Presentation.Proofs.Model4.Core.TransposeMorphisms

/-!
# Transposition of grids

A grid gives one with the two directions exchanged. Transposing twice gives it back and commutes
strictly with restriction.

## Main definitions

* `BraidedDualizability.BrTensModel.GridData.transpose`: the transposed grid.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q']

namespace GridData

variable {m m' : ℕ} (L : GridData k m P Q)

/-- The grid with the two directions exchanged. -/
def transpose : GridData k m Q P where
  plane S := (L.plane S).transpose
  prod s := (L.prod s).transpose
  one hS := (L.one hS).transpose
  α h₁ h₂ h₃ h₄ _ _ h _ _ g := L.α h₁ h₂ h₃ h₄ g h
  σ h₁ h₂ _ _ h _ _ g := L.σ h₁ h₂ g h
  υ hE h₁ _ _ h _ _ g := L.υ hE h₁ g h
  α_naturality h₁ h₂ h₃ h₄ _ _ h _ _ g := L.α_naturality h₁ h₂ h₃ h₄ g h
  σ_naturality h₁ h₂ _ _ h _ _ g := L.σ_naturality h₁ h₂ g h
  υ_naturality hE h₁ _ _ h _ _ g := L.υ_naturality hE h₁ g h
  α_comp h₁ h₂ h₃ h₄ _ _ h _ _ _ g g' := L.α_vcomp h₁ h₂ h₃ h₄ g g' h
  α_unit h₁ h₂ h₃ h₄ _ _ h p := L.α_vunit h₁ h₂ h₃ h₄ p h
  α_vcomp h₁ h₂ h₃ h₄ _ _ _ h h' _ _ g := L.α_comp h₁ h₂ h₃ h₄ g h h'
  α_vunit h₁ h₂ h₃ h₄ i _ _ g := L.α_unit h₁ h₂ h₃ h₄ g i
  σ_comp h₁ h₂ _ _ h _ _ _ g g' := L.σ_vcomp h₁ h₂ g g' h
  σ_unit h₁ h₂ _ _ h p := L.σ_vunit h₁ h₂ p h
  σ_vcomp h₁ h₂ _ _ _ h h' _ _ g := L.σ_comp h₁ h₂ g h h'
  σ_vunit h₁ h₂ i _ _ g := L.σ_unit h₁ h₂ g i
  υ_comp hE h₁ _ _ h _ _ _ g g' := L.υ_vcomp hE h₁ g g' h
  υ_unit hE h₁ _ _ h p := L.υ_vunit hE h₁ p h
  υ_vcomp hE h₁ _ _ _ h h' _ _ g := L.υ_comp hE h₁ g h h'
  υ_vunit hE h₁ i _ _ g := L.υ_unit hE h₁ g i
  α_pentagon a b c d e f f' a' b' c' _ _ h _ _ g :=
    L.α_pentagon a b c d e f f' a' b' c' g h
  σ_hexagon a b c d e f a' b' c' _ _ h _ _ g := L.σ_hexagon a b c d e f a' b' c' g h
  σ_σ h₁ h₂ _ _ h _ _ g := L.σ_σ h₁ h₂ g h
  α_υ hE a b c _ _ h _ _ g := L.α_υ hE a b c g h

/-- Transposing twice gives the grid back. -/
theorem transpose_transpose : L.transpose.transpose = L :=
  ext_of_heq (fun S ↦ (L.plane S).transpose_transpose)
    (fun s ↦ (L.prod s).heq_transpose_transpose) (fun hS ↦ (L.one hS).heq_transpose_transpose)
    (fun _ _ _ _ _ _ _ _ _ _ ↦ HEq.rfl) (fun _ _ _ _ _ _ _ _ ↦ HEq.rfl)
    fun _ _ _ _ _ _ _ _ ↦ HEq.rfl

/-- Transposition commutes with restriction. -/
theorem transpose_pullback (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) :
    (L.pullback φ f e).transpose = L.transpose.pullback φ e f :=
  ext_of_heq (fun _ ↦ (L.plane _).transpose_restrict f e)
    (fun _ ↦ (L.prod _).heq_transpose_restrict f e) (fun _ ↦ (L.one _).heq_transpose_restrict f e)
    (fun _ _ _ _ _ _ _ _ _ _ ↦ HEq.rfl) (fun _ _ _ _ _ _ _ _ ↦ HEq.rfl)
    fun _ _ _ _ _ _ _ _ ↦ HEq.rfl

/-- The rows of the transpose are the columns. -/
theorem level_transpose (i j : P) (h : i ≤ j) : L.transpose.level i j h = L.colLevel i j h := rfl

/-- The columns of the transpose are the rows. -/
theorem colLevel_transpose (p q : Q) (g : p ≤ q) : L.transpose.colLevel p q g = L.level p q g :=
  rfl

variable {L} in
/-- The transpose of a Morita grid is Morita. -/
theorem IsMorita.transpose (hL : L.IsMorita) : L.transpose.IsMorita where
  plane S := (hL.plane S).transpose
  isDeligneProduct s i j h p q g := hL.isDeligneProduct s p q g i j h
  isFreeOn hS i j h p q g := hL.isFreeOn hS p q g i j h

end GridData

end BraidedDualizability.BrTensModel

end
