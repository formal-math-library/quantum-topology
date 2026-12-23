/-
The state-sum system of pieces is spanned by the vectors of the structure symbols.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Coherence
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.RangeFinite
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SymbolDimension

/-!
# The spaces of the structure symbols in the state-sum system

When the colours of the circles run over the simple objects of the centre, each once, the space of
a structure symbol is a line at colours which correspond along the symbol and zero otherwise, so
non-zero vectors of the symbols span the system.

## Main results

* `PieceChoice.finrank_space_sym`, `PieceChoice.finrank_space_symInv`: the dimensions.
* `PieceChoice.isSpanned_system`: the system is spanned.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory TensorCat BordismB TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.PieceChoice

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ m r κ)
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
  {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)

omit σ₀ hobj hdual in
/-- The colours of the letters determine along a symbol that the colourings correspond. -/
theorem symbolPerm_eq_iff {I : Type} {J : Type*} (e : I ≃ J) (X : WordColour I a) (Y : WordColour I b) :
    (e ∘ letterColour (A₀ := A₀) b Y) ∘ (symbolCorrespondence x).letters =
      e ∘ letterColour a X ↔
      symbolPerm x X = Y := by
  rw [← letterColour_symbolPerm x X, Function.comp_assoc, e.injective.comp_left.eq_iff,
    (symbolCorrespondence x).letters.surjective.injective_comp_right.eq_iff]
  exact (letterColourEquiv I b).injective.eq_iff.trans eq_comm

open Classical in
include hdim hobj hdual in
/-- **The dimension of the space of a structure symbol.** -/
theorem finrank_space_sym (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) :
    Module.finrank k (colourSpace r κ (P.piece (.word (.sym x))) X Y) =
      if symbolPerm x X = Y then 1 else 0 := by
  refine (congrArg₂
    (fun U W => Module.finrank k ((P.piece (.word (.sym x))).space k ⟨r.1, r.2.1⟩ U W))
    (funext fun j => hobj (letterColour b Y j)) (funext fun j => hdual (letterColour a X j))).trans ?_
  exact (Piece.finrank_space_symbol k hdim ⟨r.1, r.2.1⟩ x (P.piece (.word (.sym x)))
    (σ₀ ∘ letterColour b Y) (σ₀ ∘ letterColour a X)).trans
      (if_congr (symbolPerm_eq_iff x σ₀ X Y) rfl rfl)

open Classical in
include hdim hobj hdual in
/-- **The dimension of the space of the inverse of a structure symbol.** -/
theorem finrank_space_symInv (Y : WordColour κ.Colour b) (X : WordColour κ.Colour a) :
    Module.finrank k (colourSpace r κ (P.piece (.word (.symInv x))) Y X) =
      if symbolPerm x X = Y then 1 else 0 := by
  refine (congrArg₂
    (fun U W => Module.finrank k ((P.piece (.word (.symInv x))).space k ⟨r.1, r.2.1⟩ U W))
    (funext fun j => hobj (letterColour a X j)) (funext fun j => hdual (letterColour b Y j))).trans ?_
  exact (Piece.finrank_space_symbolInv k hdim ⟨r.1, r.2.1⟩ x (P.piece (.word (.symInv x)))
    (σ₀ ∘ letterColour a X) (σ₀ ∘ letterColour b Y)).trans
      (if_congr (symbolPerm_eq_iff x σ₀ X Y) rfl rfl)

variable (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))

omit x in
include hdim hobj hdual in
/-- **The state-sum system is spanned** by non-zero vectors of the structure symbols. -/
theorem isSpanned_system
    (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (X : WordColour κ.Colour a), P.symVec x X ≠ 0)
    (hinv : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (Y : WordColour κ.Colour b), P.symInvVec x Y ≠ 0) :
    (P.system D hD₀ t₂).IsSpanned where
  sym_eq_zero {a b} x X Y v hne := by
    have : Module.Finite k (colourSpace r κ (P.piece (.word (.sym x))) X Y) :=
      finiteDimensional_projectorRange k _ _ _
    have h := (P.finrank_space_sym hdim σ₀ hobj hdual x X Y).trans (if_neg hne)
    exact (Module.finrank_zero_iff.1 h).elim v 0
  sym_eq_smul {a b} x X v := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
      ((P.finrank_space_sym hdim σ₀ hobj hdual x X _).trans (if_pos rfl)) (hsym x X) v
    exact ⟨c, hc.symm⟩
  symInv_eq_zero {a b} x Y X v hne := by
    have : Module.Finite k (colourSpace r κ (P.piece (.word (.symInv x))) Y X) :=
      finiteDimensional_projectorRange k _ _ _
    have h := (P.finrank_space_symInv hdim σ₀ hobj hdual x Y X).trans
      (if_neg fun e => hne ((Equiv.symm_apply_eq _).2 e.symm))
    exact (Module.finrank_zero_iff.1 h).elim v 0
  symInv_eq_smul {a b} x Y v := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
      ((P.finrank_space_symInv hdim σ₀ hobj hdual x Y _).trans
        (if_pos ((symbolPerm x).apply_symm_apply Y))) (hinv x Y) v
    exact ⟨c, hc.symm⟩

end ShortProofs.TuraevViroExtended.Pieces.PieceChoice

end
