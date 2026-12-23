/-
The homomorphism out of a bicategory reached by a model of the braided presentation which has a
given modular category on the circle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.CompareImage
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Image
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ModelData

/-!
# The homomorphism of a modular category and a root

Let `ψ` be a model of the braided presentation in `B` whose homomorphism reaches everything and
which identifies only paragraphs that every model identifies, let `C` be a modular category and
`D ^ 2` its dimension.  Then there are a model `φ` on `C` itself, with anomaly `p⁺ / D`, and a
homomorphism `Z` out of `B` which after the homomorphism of `ψ` is equivalent to that of `φ`, and
`Z` makes `C` of the cells of `ψ`.

## Main results

* `SignatureTheory.exists_homomorphism`: the model, the homomorphism and the equivalence.
* `SignatureTheory.cellsMake_image_of_isEquivalentTo`: the category which `Z` makes.
* `SignatureTheory.isBalancedCategoryOfImage_of_cellsCompare`: it is that of the image of every
  balanced pseudomonoid compared with the cells of `ψ`.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory TensorCat
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.SignatureTheory

open Classification FinSemisimpleLinCat DeligneSymMonBicat ModularObjectOfCategory

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {B : SymMonBicat.{w₁, v₁, u₁}} {ψ : braidedPresentation.{0}.Model B}

/-- **The homomorphism of a modular category and a root.**  If the homomorphism of `ψ` reaches
all objects, 1-morphisms and 2-morphisms and `ψ` identifies no more paragraphs than every model,
a homomorphism out of `B` is equivalent, after that of `ψ`, to that of a model on `C`. -/
theorem exists_homomorphism (hC : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = premodularDim k θ) (V : DeligneSymMonBicat.{w, v, u} k)
    (hobj : ∀ c : B.carrier, ∃ x : braidedPresentation.{0}.freeQuotient.carrier,
      Nonempty (Bicategory.Equivalence
        (((freeCoordinates braidedPresentation.{0}).homomorphism ψ).obj x) c))
    (hhom : ∀ (x y : braidedPresentation.{0}.freeQuotient.carrier)
      (g : ((freeCoordinates braidedPresentation.{0}).homomorphism ψ).obj x ⟶
        ((freeCoordinates braidedPresentation.{0}).homomorphism ψ).obj y),
      ∃ f : x ⟶ y,
        Nonempty (((freeCoordinates braidedPresentation.{0}).homomorphism ψ).map f ≅ g))
    (hfull : ∀ (x y : braidedPresentation.{0}.freeQuotient.carrier) (f g : x ⟶ y)
      (c : ((freeCoordinates braidedPresentation.{0}).homomorphism ψ).map f ⟶
        ((freeCoordinates braidedPresentation.{0}).homomorphism ψ).map g),
      ∃ η : f ⟶ g, ((freeCoordinates braidedPresentation.{0}).homomorphism ψ).map₂ η = c)
    (hcore : ∀ (φ : braidedPresentation.{0}.Model V.toSymMonBicat)
      {a b : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
      {f g : BinarySentence braidedPresentation.{0}.gen₁ a b}
      (p q : Paragraph braidedPresentation.{0}.gen₂ f g),
      ψ.paragraph p = ψ.paragraph q → φ.paragraph p = φ.paragraph q) :
    haveI := hC.1.1
    ∃ (K : V.BraidedCells (linCatObject k C))
      (Δ : linCatObject k C ⟶ V.monoidal.tensorObj (linCatObject k C) (linCatObject k C))
      (cap : linCatObject k C ⟶ V.monoidal.tensorUnit.unit)
      (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
      (tA : LinearTrace k C)
      (t₂ : LinearTrace k (V.monoidal.tensorObj (linCatObject k C) (linCatObject k C)).carrier)
      (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)
      (φ : braidedPresentation.{0}.Model V.toSymMonBicat)
      (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat),
      D ≠ 0 ∧
      (∀ (x : C) (f : x ⟶ x),
        ribbonTrace θ f = (D * tA.tr x f) • 𝟙 (MonoidalCategory.tensorUnit C)) ∧
      (∀ {x y : C} (f : x ⟶ x) (g : y ⟶ y),
        t₂.tr (V.box.pure (C := linCatObject k C) (D := linCatObject k C) x y)
            (V.box.pureHom f g) = tA.tr x f * tA.tr y g) ∧
      (∀ a : k, t₁.tr V.unitObj (a • 𝟙 V.unitObj) = a) ∧
      (data K θ adjm adje tA t₂ t₁).IsModular ∧
      BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators K.m K.α K.c ∧
      (data K θ adjm adje tA t₂ t₁).bubble (twistCell θ).hom (𝟙 _) =
        (TensorCat.gaussSum k θ 1 / D) • 𝟙 (𝟙 (linCatObject k C)) ∧
      φ.braidedData = data K θ adjm adje tA t₂ t₁ ∧
      (((freeCoordinates braidedPresentation.{0}).homomorphism ψ).comp Z).IsEquivalentTo
        ((freeCoordinates braidedPresentation.{0}).homomorphism φ) := by
  obtain ⟨K, Δ, cap, adjm, adje, tA, t₂, t₁, h0, htA, ht₂, ht₁, hmod, hH, hbub, φ, hφ⟩ :=
    exists_modelData.{w, v, u, 0} hC hD V
  obtain ⟨Z, hZ⟩ := Universal.exists_comp_isEquivalentTo_of_carriesTo
    (isBiequivalence_freeModel _) (bijective_word_freeModel _).2 (carriesTo_freeCoordinates _ ψ)
    (carriesTo_freeCoordinates _ φ) hobj hhom hfull (hcore φ)
  exact ⟨K, Δ, cap, adjm, adje, tA, t₂, t₁, φ, Z, h0, htA, ht₂, ht₁, hmod, hH, hbub, hφ, hZ⟩

/-- The modular relations refine themselves. -/
theorem refinesModular_self : RefinesModular braidedPresentation.{0}.rel := fun _ _ h => h

omit [RightRigidCategory C] in
/-- The homomorphism out of `B` of a model on the category `C` makes `C` with its twist of the
cells of `ψ`. -/
theorem cellsMake_image_of_isEquivalentTo [IsFusion k C]
    {V : DeligneSymMonBicat.{w, v, u} k} (K : V.BraidedCells (linCatObject k C))
    {Δ : linCatObject k C ⟶ V.monoidal.tensorObj (linCatObject k C) (linCatObject k C)}
    {cap : linCatObject k C ⟶ V.monoidal.tensorUnit.unit}
    {adjm : K.m.functor ⊣ Δ.functor} {adje : K.e.functor ⊣ cap.functor}
    {tA : LinearTrace k C}
    {t₂ : LinearTrace k (V.monoidal.tensorObj (linCatObject k C) (linCatObject k C)).carrier}
    {t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier}
    {φ : braidedPresentation.{0}.Model V.toSymMonBicat}
    (hφ : φ.braidedData = data K θ adjm adje tA t₂ t₁)
    (hobj : ∀ c : B.carrier, ∃ x : braidedPresentation.{0}.freeQuotient.carrier,
      Nonempty (Bicategory.Equivalence
        (((freeCoordinates braidedPresentation.{0}).homomorphism ψ).obj x) c))
    (hhom : ∀ (x y : braidedPresentation.{0}.freeQuotient.carrier)
      (g : ((freeCoordinates braidedPresentation.{0}).homomorphism ψ).obj x ⟶
        ((freeCoordinates braidedPresentation.{0}).homomorphism ψ).obj y),
      ∃ f : x ⟶ y,
        Nonempty (((freeCoordinates braidedPresentation.{0}).homomorphism ψ).map f ≅ g))
    (hfull : ∀ (x y : braidedPresentation.{0}.freeQuotient.carrier) (f g : x ⟶ y)
      (c : ((freeCoordinates braidedPresentation.{0}).homomorphism ψ).map f ⟶
        ((freeCoordinates braidedPresentation.{0}).homomorphism ψ).map g),
      ∃ η : f ⟶ g, ((freeCoordinates braidedPresentation.{0}).homomorphism ψ).map₂ η = c)
    (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
    (hZ : (((freeCoordinates braidedPresentation.{0}).homomorphism ψ).comp Z).IsEquivalentTo
      ((freeCoordinates braidedPresentation.{0}).homomorphism φ)) :
    CellsMake V C θ _ _ _ (Z.mapAssoc (pseudomonoidOfRefined refinesModular_self ψ))
      (Z.mapLeftUnit (pseudomonoidOfRefined refinesModular_self ψ))
      (Z.mapRightUnit (pseudomonoidOfRefined refinesModular_self ψ))
      (Z.mapBraid (refinedData refinesModular_self ψ).braid)
      (Z.mapTwist (refinedData refinesModular_self ψ).twist) := by
  obtain ⟨P, I, hI⟩ := Universal.exists_presentation_of_reaches hobj hhom hfull
  refine (cellsMake_refined_image_iff (φ₀ := ψ) refinesModular_self hI Z (φ := φ) hZ).1 ?_
  rw [show refinedData refinesModular_self φ = data K θ adjm adje tA t₂ t₁ from hφ]
  exact ⟨CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 C).Additive,
    inferInstanceAs ((𝟭 C).Linear k), K.isBraidedEquivalenceOf_refl, fun _ => rfl⟩

/-- A category which `Z` makes of the cells of a pseudomonoid is the balanced category of the
image of every balanced pseudomonoid compared with it along an equivalence. -/
theorem isBalancedCategoryOfImage_of_cellsCompare {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} {V : DeligneSymMonBicat.{w, v, u} k} (hθ : TensorCat.IsTwist θ)
    (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) {Q : Pseudomonoid B.monoidal}
    {β : Q.mul ≅ B.symmetric.braiding.bApp Q.carrier Q.carrier ≫ Q.mul}
    {t : 𝟙 Q.carrier ≅ 𝟙 Q.carrier}
    (hQ : CellsMake V C θ _ _ _ (Z.mapAssoc Q) (Z.mapLeftUnit Q) (Z.mapRightUnit Q)
      (Z.mapBraid β) (Z.mapTwist t))
    {P : BalancedPseudomonoid B} {g : Q.carrier ⟶ P.carrier} (hg : Bicategory.IsEquivalence g)
    {sm : B.monoidal.tensorHom g g ≫ P.mul ≅ Q.mul ≫ g}
    {se : 𝟙 B.monoidal.tensorUnit.unit ≫ P.one ≅ Q.one ≫ g}
    (h : CellsCompare B g sm se Q.assoc Q.leftUnit Q.rightUnit β t
      P.assoc P.leftUnit P.rightUnit P.braid P.twist) :
    V.IsBalancedCategoryOfImage Z P C θ := by
  obtain ⟨sm', se', h'⟩ := exists_cellsCompare_image Z (Q' := P.toPseudomonoid) h
  obtain ⟨g', ⟨η⟩, ⟨ε⟩⟩ := hg
  have hZg : Bicategory.IsEquivalence (Z.map g) :=
    ⟨Z.map g', ⟨(Z.mapId _).symm ≪≫ Z.map₂Iso η ≪≫ Z.mapComp _ _⟩,
      ⟨(Z.mapComp _ _).symm ≪≫ Z.map₂Iso ε ≪≫ Z.mapId _⟩⟩
  have := isEquivalence_functor hZg
  obtain ⟨E, _, _, hE, hθE⟩ := hQ
  obtain ⟨hE', hθ'⟩ := isBraidedEquivalenceOf_of_cellsCompare V (Z.map g) h' E hE hθE
  obtain ⟨hadd, hlin, hrest⟩ := hE'
  exact ⟨hθ, _, hadd, hlin, ⟨hadd, hlin, hrest⟩, hθ'⟩

end BordismPresentation.SignatureTheory
