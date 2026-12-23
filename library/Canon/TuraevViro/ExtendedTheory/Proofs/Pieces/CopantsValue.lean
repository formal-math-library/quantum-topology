/-
The values of the pieces of the copants from those of the pants.
-/
import Canon.Lemmas.Bordism.AxialModel
import Canon.Lemmas.Bordism.PlanarInversion
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.ColourIso
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeFamily
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Mirror
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem

/-!
# The copants in the state-sum system

The copants of an input of the circle are the reversed pants, and complex conjugation of the
planar model carries the pants, with orientation, onto them, exchanging the ends.  When the marked
circle is symmetric under conjugation, a piece of the pants becomes one of the copants with the
colours exchanged, so the values of the copants follow from those of the pants at dual colours.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.exists_pantsReflection`: the reflection.
* `PieceChoice.nonempty_space_copants`: the values.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory TensorCat BordismB TuraevViro
open BordismPresentation BordismPresentation.Model
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- Complex conjugation of a standard pair of pants, from it to its reverse. -/
theorem exists_pantsReflection {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}
    (h : IsStandardPants W ι) :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W.reverse.carrier,
      W.orientation.Preserves W.reverse.orientation ψ ∧
      (∀ x : Circle, ψ (W.outEnd (x⁻¹ : Circle)) = W.reverse.inEnd x) ∧
      ∀ x : Circle ⊕ Circle,
        ψ (W.inEnd (Sum.map (Inv.inv : Circle → Circle) (Inv.inv : Circle → Circle) x)) =
          W.reverse.outEnd x := by
  obtain ⟨τ, hτ⟩ := h.isAxialModel.exists_reflection
  obtain ⟨hι, -, hl, hr, ho⟩ := h
  have hι' := hι.reverse_conj
  have hτs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ τ := fun x => hι.2.2.1 (𝓡∂ 2) τ x (by
    rw [show ι ∘ τ = (conj : ℂ → ℂ) ∘ ι from funext hτ]
    exact (Complex.conjCLE.contDiff.contMDiff.comp hι.2.1).contMDiffAt)
  have hinv : ∀ x, τ (τ x) = x := fun x =>
    hι.1 ((hτ _).trans ((congrArg conj (hτ x)).trans (Complex.conj_conj _)))
  let ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W.reverse.carrier := ⟨⟨τ, τ, hinv, hinv⟩, hτs, hτs⟩
  have hψ : ∀ x, conj (ι (ψ x)) = ι x := fun x =>
    (congrArg conj (hτ x)).trans (Complex.conj_conj _)
  have hψo : W.orientation.Preserves W.reverse.orientation ψ := fun x =>
    Manifold.Orientation.PreservesAt.of_comp_left (hι'.preserves (ψ x))
      ((congrArg (fun F : W.carrier → ℂ =>
          W.orientation.PreservesAt PlanarDomain.planeOrientation F x) (funext hψ)).mpr
        (hι.preserves x))
      ((hι'.2.1 _).mdifferentiableAt (by simp)) ((hτs x).mdifferentiableAt (by simp))
  refine ⟨ψ, hψo, fun x => ?_, fun x => ?_⟩
  · refine hι'.1 ((hψ _).trans ?_)
    show ι (W.outCollar (_, (Inv.inv (α := Circle) x : Circle))) = conj (ι (W.outCollar (_, x)))
    refine (ho _).trans (Eq.trans ?_ (congrArg conj (ho _)).symm)
    rw [map_mul, Complex.conj_ofReal]
    exact congrArg _ (Circle.coe_inv_eq_conj x)
  · refine hι'.1 ((hψ _).trans ?_)
    rcases x with x | x
    · show ι (W.inCollar (_, Sum.inl (Inv.inv (α := Circle) x))) = conj (ι (W.inCollar (_, Sum.inl x)))
      rw [hl (_, (Inv.inv (α := Circle) x : Circle)), hl (_, x), map_add, map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]
      simp [map_ofNat]
    · show ι (W.inCollar (_, Sum.inr (Inv.inv (α := Circle) x))) = conj (ι (W.inCollar (_, Sum.inr x)))
      rw [hr (_, (Inv.inv (α := Circle) x : Circle)), hr (_, x), map_add, map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]
      simp [map_ofNat]

variable {I : BuildInput} (hI : I.IsCircleInput)
  {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)
  {κ : CircleColours k C} {A₀ : MarkedCurve circle}
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))

namespace PieceChoice

variable (P : PieceChoice A₀ (fun x => dataHom I.data x) r κ)

include hI hdim hD₀ hobj hdual in
/-- **The values of the copants** from those of the pants. -/
theorem nonempty_space_copants (c : MarkedCurve.Correspondence A₀ A₀ (Inv.inv : Circle → Circle))
    (Φ : ∀ i j y : κ.Colour, Nonempty (colourSpace r κ (P.piece RibbonGen₁.m) (i, j) y ≃ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ ((σ₀ y).out : DrinfeldCenter C) ⊗
        ((HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) ⊗
          (HasRightDual.rightDual (σ₀ j).out : DrinfeldCenter C)))))
    (i j y : κ.Colour) :
    Nonempty (colourSpace r κ (P.piece RibbonGen₁.Δ) y (i, j) ≃ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ ((σ₀ i).out : DrinfeldCenter C) ⊗
        (((σ₀ j).out : DrinfeldCenter C) ⊗
          (HasRightDual.rightDual (σ₀ y).out : DrinfeldCenter C)))) := by
  have hZ : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k (inferInstance : IsFusion k C) hdim
  let d : κ.Colour → κ.Colour := fun i => σ₀.symm (TensorCat.SimpleClass.dual k (σ₀ i))
  let Z : κ.Colour → DrinfeldCenter C := fun i => (σ₀ i).out
  let W : κ.Colour → DrinfeldCenter C := fun i => HasRightDual.rightDual (σ₀ i).out
  have hW : ∀ i, Nonempty (W i ≅ Z (d i)) := fun i => by
    obtain ⟨p⟩ := TensorCat.SimpleClass.nonempty_exactPairing_out_dual k (σ₀ i)
    let _ := p
    exact ⟨rightDualIso inferInstance p ≪≫
      eqToIso (congrArg (fun c : TensorCat.SimpleClass (DrinfeldCenter C) => c.out)
        (σ₀.apply_symm_apply _).symm)⟩
  have hdd : ∀ i, d (d i) = i := fun i => by
    simp only [d, Equiv.apply_symm_apply, TensorCat.SimpleClass.dual_involutive k _,
      Equiv.symm_apply_apply]
  have hZW : ∀ i, Nonempty (Z i ≅ W (d i)) := fun i => by
    obtain ⟨a⟩ := hW (d i)
    exact ⟨eqToIso (congrArg Z (hdd i).symm) ≪≫ a.symm⟩
  obtain ⟨ι, κ₀, ⟨-, -, W₀, ι₀, hW₀, hWW, -⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain ⟨ψ, hψo, hψin, hψout⟩ := exists_pantsReflection hW₀
  obtain ⟨P', τ, hτ⟩ := (P.piece RibbonGen₁.m).exists_exchanged
    (f' := Generation.valueBordism (fun _ : PUnit.{1} => circle) (fun x => dataHom I.data x)
      RibbonGen₁.Δ)
    (A' := wordCurve A₀ (.of PUnit.unit)) (B' := wordCurve A₀ ((FreeMonoidalCategory.of
      PUnit.unit).tensor (.of PUnit.unit)))
    ψ hψo c (c.sum c) hψin hψout
  let e₁ := P'.valueEquiv k r D (P.piece RibbonGen₁.Δ)
    (κ.obj ∘ letterColour (A₀ := A₀) (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j))
    (κ.dual ∘ letterColour (A₀ := A₀) RibbonGen₁.A y) hD₀ (CollarDiffeo.refl _)
  let e := (Equiv.sumComm _ _).trans ((c.sum c).letters.sumCongr c.letters).symm
  let Y' := Sum.elim (κ.obj ∘ letterColour (A₀ := A₀) (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j))
    (κ.dual ∘ letterColour (A₀ := A₀) RibbonGen₁.A y)
  let e₂ : LinearMap.range ((P.piece RibbonGen₁.m).surface.closure.projector k (Y' ∘ e)
      ⟨r.1, r.2.1⟩) ≃ₗ[k] LinearMap.range (P'.surface.closure.projector k Y' ⟨r.1, r.2.1⟩) :=
    (hτ.relabel k Y' ⟨r.1, r.2.1⟩).ofSubmodules _ _ (hτ.map_range_relabel k Y' _)
  obtain ⟨a⟩ := hW y
  obtain ⟨b⟩ := hZW i
  obtain ⟨b'⟩ := hZW j
  obtain ⟨e₃⟩ := nonempty_range_equiv_of_colourIso k (P.piece RibbonGen₁.m).surface.closure
    ⟨r.1, r.2.1⟩ (Y := Y' ∘ e)
    (Y' := Sum.elim (κ.obj ∘ letterColour (A₀ := A₀) RibbonGen₁.A (d y))
      (κ.dual ∘ letterColour (A₀ := A₀) (RibbonGen₁.A.tensor RibbonGen₁.A) (d i, d j)))
    fun x => match x with
      | Sum.inl x => eqToIso (hdual y) ≪≫ (show (W y : Center C) ≅ (Z (d y) : Center C) from a) ≪≫ eqToIso (hobj (d y)).symm
      | Sum.inr (Sum.inl x) => eqToIso (hobj i) ≪≫ (show (Z i : Center C) ≅ (W (d i) : Center C) from b) ≪≫
          eqToIso (hdual (d i)).symm
      | Sum.inr (Sum.inr x) => eqToIso (hobj j) ≪≫ (show (Z j : Center C) ≅ (W (d j) : Center C) from b') ≪≫
          eqToIso (hdual (d j)).symm
  obtain ⟨Φ₀⟩ := Φ (d i) (d j) (d y)
  exact ⟨e₁.symm ≪≫ₗ e₂.symm ≪≫ₗ e₃ ≪≫ₗ Φ₀ ≪≫ₗ Linear.homCongr k (Iso.refl _)
    ((a.symm ⊗ᵢ (b.symm ⊗ᵢ b'.symm)) ≪≫ β_ (W y) (Z i ⊗ Z j) ≪≫ α_ (Z i) (Z j) (W y))⟩

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
