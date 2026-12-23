/-
The value of a field theory on the open book of a framed pure braid.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.CircleValue
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Paragraph
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.AnomalyValue

/-!
# The value of a field theory on an open book

The closed 2-cell of a framed pure braid is a composite of generators of the presentation.  So a
field theory which gives a premodular category has on it the value of the category, the sum over
the colourings of the components of the braid.

## Main results

* `PlanarBook.close_eq`: the closed 2-cell of a 2-cell on the identity is two halves with a wire.
* `PlanarBook.isClosedValue_closed_lift`: the value on an open book.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory FinSemisimpleLinCat TensorCat
open BordismPresentation BordismPresentation.SignatureTheory
open DeligneSymMonBicat ModularObjectOfCategory ReshetikhinTuraev ReshetikhinTuraev.ExtendedTheory

noncomputable section

namespace FurtherProofs.PlanarBook

/-- The closed 2-cell of a 2-cell on the identity, as a composite. -/
theorem close_eq {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N) (c : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    close D c = (D.nu ≫ D.unit ◁ (λ_ D.counit).inv ≫ D.unit ◁ c ▷ D.counit) ≫
      D.unit ◁ (λ_ D.counit).hom ≫ D.nuDagger := by
  unfold close
  bicategory

section Value

variable {k : Type w} [Field k] [IsAlgClosed k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  [RightRigidCategory A] (K : V.BraidedCells A) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {cop : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ cop.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)
  {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}
  {κ : braidedPresentation.{0}.Model M} {ψ : braidedPresentation.{0}.Model N}
  {φ : braidedPresentation.{0}.Model V.toSymMonBicat} {W : SymmetricMonoidalHomomorphism M N}
  {H : SymmetricMonoidalHomomorphism M V.toSymMonBicat} {d : k}

/-- **The value on an open book** of a field theory which gives the category `A`. -/
theorem isClosedValue_closed_lift [Fintype (TensorCat.SimpleClass A.carrier)]
    [Limits.HasBiproduct fun a : TensorCat.SimpleClass A.carrier => a.out]
    (Z : SymmetricMonoidalHomomorphism N V.toSymMonBicat) (hW : CarriesComposites W κ ψ)
    (hH : CarriesComposites H κ φ) (hZ : (W.comp Z).IsEquivalentTo H)
    (hφ : φ.braidedData = data K θ adjm adje tA t₂ t₁) (hC : IsPremodular k θ) (hd : d ≠ 0)
    (htA : ∀ (x : A) (f : x ⟶ x),
      ribbonTrace θ f = (d * tA.tr x f) • 𝟙 (MonoidalCategory.tensorUnit A.carrier))
    (ht₂ : ∀ {x y : A} (f : x ⟶ x) (g : y ⟶ y),
      t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g)
    (ht₁ : ∀ a : k, t₁.tr V.unitObj (a • 𝟙 V.unitObj) = a) {n : ℕ} (b : Monodromy n) :
    IsClosedValue (linearValues Z)
      (closed ψ.braidedData (lift ψ.braidedData (b.cell ψ.braidedData)).hom)
      (d ^ (-(Fintype.card (Component b.closure) : ℤ) - 1) *
        b.kirbySum k θ fun a : TensorCat.SimpleClass A.carrier => a.out) := by
  let U : FinSemisimpleLinCat.{w, v, u} k := V.monoidal.tensorUnit.unit
  let z : k := d ^ (-(Fintype.card (Component b.closure) : ℤ) - 1) *
    b.kirbySum k θ fun a : TensorCat.SimpleClass A.carrier => a.out
  have hφ' : (show 𝟙 U ⟶ 𝟙 U from closed φ.braidedData
      (lift φ.braidedData (b.cell φ.braidedData)).hom) = z • 𝟙 (𝟙 U) := by
    rw [hφ]
    exact closed_lift_cell K adjm adje tA t₂ t₁ hC hd htA ht₂ ht₁ b
  have hv : ψ.paragraph (closedPara b) ≍ closed ψ.braidedData
      (lift ψ.braidedData (b.cell ψ.braidedData)).hom :=
    (evalParagraph_heq_dataValue ψ.braidedData ψ.hom ψ.hom₂
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) _).trans
      (heq_of_eq (dataValue_closedPara b))
  have hv' : φ.paragraph (closedPara b) ≍ closed φ.braidedData
      (lift φ.braidedData (b.cell φ.braidedData)).hom :=
    (evalParagraph_heq_dataValue φ.braidedData φ.hom φ.hom₂
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) _).trans
      (heq_of_eq (dataValue_closedPara b))
  have h := linearValues_map₂_paragraph_eq_smul Z hW hH hZ (closedPara b)
    ((eq_of_heq hv').trans hφ')
  intro x
  refine (congrArg (fun t => NatTrans.app ((linearValues Z).map₂ t) x)
    (eq_of_heq hv).symm).trans ?_
  exact congrArg (fun t => NatTrans.app t x) h

end Value

end FurtherProofs.PlanarBook

end
