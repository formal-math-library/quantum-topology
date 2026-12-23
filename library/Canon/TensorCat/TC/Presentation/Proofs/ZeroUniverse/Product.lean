/-
Deligne products of finite tensor categories in the two parts of the library.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.FlipCells
import Canon.TensorCat.TC.Presentation

/-!
# Deligne products of finite tensor categories in the two parts of the library

`TensorCat.IsDeligneTensorProduct` and `Canon.IsDeligneProduct` state one universal property, the
first as an equivalence of categories, the second as essential surjectivity and full faithfulness.
So presentations of Deligne products of finite tensor categories of ours give such products of
the other part of the library, and presentations that differ by the exchange of the factors give monoidally
isomorphic products.

* `productToOther`
* `exists_regularProduct_of_isFlip`
-/

noncomputable section

universe w v u

namespace FusionFieldTheory.ZeroUniverse

open TensorCat

open CategoryTheory MonoidalCategory

section Deligne

variable {k : Type} [Field k]
  {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  {N : Type u} [Category.{v} N] [Abelian N] [Linear k N]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]

/-- The two notions of right exact bilinear functor agree. -/
theorem isRightExactBilinear_iff_other {T : M ⥤ N ⥤ P} :
    IsRightExactBilinear k T ↔ Canon.IsRightExactBilinear k T :=
  ⟨fun h => ⟨fun X => isRightExactLinear_iff_other.1 (h.1 X),
      fun Y => isRightExactLinear_iff_other.1 (h.2 Y)⟩,
    fun h => ⟨fun X => isRightExactLinear_iff_other.2 (h.1 X),
      fun Y => isRightExactLinear_iff_other.2 (h.2 Y)⟩⟩

end Deligne

section Universal

variable {k : Type} [Field k]
  {M : Type 1} [Category.{0} M] [Abelian M] [Linear k M]
  {N : Type 1} [Category.{0} N] [Abelian N] [Linear k N]
  {P : Type 1} [Category.{0} P] [Abelian P] [Linear k P] {T : M ⥤ N ⥤ P}

/-- A Deligne tensor product of ours is one of the other part of the library. -/
theorem isDeligneTensorProduct_toOther (h : IsDeligneTensorProduct k T) :
    Canon.IsDeligneProduct k T where
  isRightExactBilinear := isRightExactBilinear_iff_other.1 h.isRightExactBilinear
  exists_iso A _ _ _ F hF := by
    have := h.isEquivalence A
    let Φ := postcompBilinear k A T h.isRightExactBilinear
    let F' : (rightExactBilinear k M N A).FullSubcategory :=
      ⟨F, isRightExactBilinear_iff_other.2 hF⟩
    obtain ⟨G, ⟨e⟩⟩ : ∃ G, Nonempty (Φ.obj G ≅ F') :=
      ⟨Φ.objPreimage F', ⟨Φ.objObjPreimageIso F'⟩⟩
    exact ⟨G.obj, isRightExactLinear_iff_other.1 G.property,
      ⟨(ObjectProperty.ι _).mapIso e⟩⟩
  map_bijective A _ _ _ G G' hG hG' := by
    have := h.isEquivalence A
    let Φ := postcompBilinear k A T h.isRightExactBilinear
    let g : (rightExactLinear k P A).FullSubcategory := ⟨G, isRightExactLinear_iff_other.2 hG⟩
    let g' : (rightExactLinear k P A).FullSubcategory := ⟨G', isRightExactLinear_iff_other.2 hG'⟩
    refine ⟨fun η θ e => ?_, fun β => ?_⟩
    · exact congrArg InducedCategory.Hom.hom
        (Φ.map_injective (X := g) (Y := g') (a₁ := ⟨η⟩) (a₂ := ⟨θ⟩) (InducedCategory.hom_ext e))
    · obtain ⟨η, hη⟩ := Φ.map_surjective (X := g) (Y := g') ⟨β⟩
      exact ⟨η.hom, congrArg (fun q : Φ.obj g ⟶ Φ.obj g' => q.hom) hη⟩

end Universal

section

open FinTensorCat FinTensorCat.Product

variable {k : Type} [Field k] {C D E : FinTensorCat.{0, 0, 1} k}

/-- A presentation of a Deligne tensor product of ours as one of the other part of the library. -/
def productToOther (T : FinTensorCat.Product C D E) :
    Canon.FiniteTensorCat.ExternalProduct C.toOther D.toOther E.toOther where
  box := T.functor
  monoidal := T.monoidal
  isDeligneProduct := isDeligneTensorProduct_toOther T.isDeligneTensorProduct

open Functor.LaxMonoidal in
/-- Presentations that differ by the exchange of the factors: the regular bimodule categories
are a product between the exchanged first presentation and the second. -/
theorem exists_regularProduct_of_isFlip {T : FinTensorCat.Product C D E}
    {T' : FinTensorCat.Product D C E} (h : T.IsFlip T') :
    Nonempty (Canon.FiniteBimoduleCat.ExternalProduct
        (flipProduct (productToOther T)) (productToOther T')
      (Canon.FiniteTensorCat.regularBimodule k D.toOther)
      (Canon.FiniteTensorCat.regularBimodule k C.toOther)
      (Canon.FiniteTensorCat.regularBimodule k E.toOther)) := by
  obtain ⟨φ, hn, hμ, hε⟩ := h
  let ψ : (productToOther T').box ≅ (flipProduct (productToOther T)).box :=
    NatIso.ofComponents (fun x => (φ x.2 x.1).symm) fun {x y} f => by
      have e := hn f.2 f.1
      change T'.functor.map (Prod.mkHom f.1 f.2) ≫ (φ y.2 y.1).inv =
        (φ x.2 x.1).inv ≫ T.functor.map (Prod.mkHom f.2 f.1)
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact e.symm
  let : (productToOther T').box.Monoidal := T'.monoidal
  let : (flipProduct (productToOther T)).box.Monoidal := swapBoxMonoidal (productToOther T)
  have : ψ.hom.IsMonoidal :=
    { unit := by
        change ε T'.functor ≫ (φ (𝟙_ C.carrier) (𝟙_ D.carrier)).inv = ε T.functor
        rw [Iso.comp_inv_eq]
        exact hε.symm
      tensor := fun x y => by
        change μ T'.functor x y ≫ (φ (x.2 ⊗ y.2) (x.1 ⊗ y.1)).inv =
          ((φ x.2 x.1).inv ⊗ₘ (φ y.2 y.1).inv) ≫ μ T.functor (x.2, x.1) (y.2, y.1)
        rw [Iso.comp_inv_eq, Category.assoc, hμ x.2 y.2 x.1 y.1, tensorHom_comp_tensorHom_assoc,
          Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]
        exact (Category.id_comp _).symm }
  exact ⟨@regularOfIso _ _ _ _ _ (flipProduct (productToOther T)) (productToOther T')
    ψ this⟩

end

end FusionFieldTheory.ZeroUniverse

end
