import Canon.Lemmas.NumberTheory.GoldenSquareRoot
import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.IsingExistence
import Canon.Lemmas.TensorCat.RelativeCenter
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecG.ExternalToric
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.Lemmas.TensorCat.WittGroup.AnisotropicExists
import Canon.Lemmas.TensorCat.WittGroup.AnisotropicUnique
import Canon.Lemmas.TensorCat.WittGroup.CondensationStep
import Canon.Lemmas.TensorCat.WittGroup.IsingRelativeCenter
import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup
import Canon.Lemmas.TensorCat.WittGroup.SuperKernel
import Canon.Lemmas.TensorCat.WittGroup.SuperWittDimension
import Canon.Lemmas.TensorCat.WittGroup.SuperWittHom
import Canon.TensorCat.CompletelyAnisotropic
import Canon.TensorCat.FPdim.Sanity
import Canon.TensorCat.SuperTensorProduct.Sanity
import Canon.TensorCat.SuperWitt
import Canon.TensorCat.WittNondegenerate

/-!
# Tests for Witt equivalence over super vector spaces

`TensorCat.IsSuperWittEquivalent k eA eB` says that two braided fusion categories `A` and `B`
over `sVec` are Witt equivalent: their tensor products over `sVec` with suitable relative
centres of fusion categories over `sVec` are braided equivalent.
The relative centre `TensorCat.IsSuperWittEquivalent.relativeCenter s` is the class of the
objects of a Drinfeld centre that centralize the image of the functor `s`.

The relative centre:

* membership is tested on the objects `s V` themselves; the unit object and the Müger centre of
  the Drinfeld centre lie in it, and it is everything when the image of `s` is transparent;
* for a braided functor from a symmetric category the image of `s` lies in the relative centre
  and is transparent there: the relative centre is a braided category over the source of `s`;
* for a symmetric category `C` over itself the relative centre is the image of `C`, and
  `Z(C, C) ≃ C`; over the complex numbers `Z(sVec, sVec) ≃ sVec`;
* in the Drinfeld centre of `sVec`, the image of the odd line lies in the relative centre of
  `sVec` over itself and is not transparent in the centre, and the unit object with the parity
  half-braiding is not in that relative centre: it lies strictly between the Müger centre of
  the Drinfeld centre and the Drinfeld centre;
* over the one-object category sent to the unit object, the relative centre of `sVec` is the
  whole Drinfeld centre.

Witt equivalence over `sVec`, over the complex numbers:

* example: `sVec` is Witt equivalent to itself, with `sVec ⊠_sVec sVec = sVec = Z(sVec, sVec)`;
* example with a category that is not symmetric: the product of an Ising braided category and
  `sVec` is the relative centre of a fusion category, and is Witt equivalent to `sVec`;
* the relation is an equivalence relation on the braided fusion categories over `sVec`, and
  `A` and `B` are related as soon as `A ⊠_sVec B^rev` is a relative centre;
* non-example: `Fib ⊠ sVec` and `Vec ⊠ sVec` are categories over `sVec` that are not Witt
  equivalent: the quotient `(5 + √5) / 2` of their dimensions is no square of a quotient of
  totally positive numbers;
* non-examples: the toric code with `sVec` embedded along the diagonal is not a category over
  `sVec`, and `sVec ⊠ sVec` with `sVec` embedded as the first factor is a category over `sVec`
  that is not slightly degenerate; neither is Witt equivalent over `sVec` to anything;
* non-example with the same monoidal categories on both sides: for the pointed category `C` of
  `ℤ/3` with `q(x) = ζ ^ (x²)` the superizations of `C` and of `C` with the reversed braiding are
  not Witt equivalent over `sVec`, as the anisotropic `C ⊠ C` has dimension nine;
* Witt equivalent categories are slightly degenerate (`TensorCat.IsSlightlyDegenerate`), so
  they are degenerate and are not Witt equivalent as non-degenerate braided fusion categories
  (`TensorCat.IsNondegenerateWittEquivalent`).
-/

namespace TensorCat

namespace SuperWittSanity

open CategoryTheory MonoidalCategory groupCohomology

open IsSuperWittEquivalent (relativeCenter)

universe w v v₁ u u₁ u₂

section RelativeCenter

variable {E : Type u₁} [Category.{v₁} E] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Property. An object of the Drinfeld centre lies in the relative centre exactly when it
centralizes the objects `s V`: the double braiding of `X` and `s V` is the identity for every
object `V` of the source of `s`. -/
theorem relativeCenter_iff (s : E ⥤ DrinfeldCenter C) (X : DrinfeldCenter C) :
    relativeCenter s X ↔
      ∀ V : E, (β_ X (s.obj V)).hom ≫ (β_ (s.obj V) X).hom = 𝟙 (X ⊗ s.obj V) :=
  ⟨fun h V => h _ (s.obj_mem_essImage V), fun h _ ⟨V, ⟨e⟩⟩ => Centralize.of_iso_right e (h V)⟩

/-- Property. The Müger centre of the Drinfeld centre lies in every relative centre, and so
does the unit object. -/
theorem mugerCenter_le_relativeCenter (s : E ⥤ DrinfeldCenter C) :
    (∀ X, mugerCenter (DrinfeldCenter C) X → relativeCenter s X) ∧
      relativeCenter s (𝟙_ (DrinfeldCenter C)) :=
  ⟨fun X hX => mugerCenter_le_centralizer _ s.essImage X hX, centralizer_unit s.essImage⟩

/-- Property. When the image of `s` consists of transparent objects of the Drinfeld centre,
the relative centre is the whole Drinfeld centre. -/
theorem relativeCenter_eq_top_of_mugerCenter (s : E ⥤ DrinfeldCenter C)
    (h : ∀ V : E, mugerCenter (DrinfeldCenter C) (s.obj V)) : relativeCenter s = ⊤ :=
  top_unique fun X _ => (relativeCenter_iff s X).2 fun V =>
    ((mugerCenter_iff (DrinfeldCenter C)).1 (h V) X).symm

variable [MonoidalCategory E] [SymmetricCategory E]

/-- Property. The relative centre is a braided category over the source of `s`: for a braided
functor `s` from a symmetric category, the objects `s V` lie in the relative centre, and they
are transparent in it. -/
theorem mugerCenter_relativeCenter_obj (s : E ⥤ DrinfeldCenter C) [s.Braided] (V : E) :
    ∃ h : relativeCenter s (s.obj V),
      mugerCenter (relativeCenter s).FullSubcategory ⟨s.obj V, h⟩ := by
  have h : relativeCenter s (s.obj V) :=
    essImage_le_centralizer_essImage s _ (s.obj_mem_essImage V)
  refine ⟨h, (mugerCenter_iff _).2 fun Y => ?_⟩
  exact Centralize.of_map (relativeCenter s).ι (Y.property _ (s.obj_mem_essImage V)).symm

end RelativeCenter

section Symmetric

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Example. The relative centre of a symmetric category `C` over itself is `C`: the objects
of the Drinfeld centre that centralize the image of `C` are those isomorphic to an object `X`
of `C` with the half-braiding given by the braiding of `C`. -/
theorem relativeCenter_ofBraided :
    relativeCenter (DrinfeldCenter.ofBraided C) = (DrinfeldCenter.ofBraided C).essImage :=
  centralizer_essImage_ofBraided_of_symmetric C

/-- Example. For a symmetric linear category `C`, the embedding of `C` into its Drinfeld centre
is a braided equivalence onto the relative centre: `Z(C, C) ≃ C`. -/
theorem isBraidedEquivalent_relativeCenter_ofBraided (k : Type w) [Field k] [Preadditive C]
    [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] :
    IsBraidedEquivalent k C (relativeCenter (DrinfeldCenter.ofBraided C)).FullSubcategory :=
  isBraidedEquivalent_centralizer_essImage_ofBraided C k

end Symmetric

section SuperVec

/-- Super vector spaces form a fusion category; used as an instance in the tests below. -/
local instance superVec_isFusion : IsFusion ℂ (SuperVec ℂ).1 := SuperVecSanity.isFusion ℂ

/-- Example. The relative centre of super vector spaces over themselves is the category of
super vector spaces: `Z(sVec, sVec) ≃ sVec`. -/
theorem isBraidedEquivalent_relativeCenter_superVec :
    IsBraidedEquivalent ℂ (SuperVec ℂ).1
      (relativeCenter (DrinfeldCenter.ofBraided (SuperVec ℂ).1)).FullSubcategory :=
  isBraidedEquivalent_relativeCenter_ofBraided _ ℂ

/-- Example. The image of the odd line of `sVec` in the Drinfeld centre of `sVec` lies in the
relative centre of `sVec` over itself and is not transparent in the Drinfeld centre: the
relative centre is larger than the Müger centre of the Drinfeld centre. -/
theorem relativeCenter_fermionLine :
    relativeCenter (DrinfeldCenter.ofBraided (SuperVec ℂ).1)
        ((DrinfeldCenter.ofBraided (SuperVec ℂ).1).obj (SuperVec.fermionLine ℂ)) ∧
      ¬ mugerCenter (DrinfeldCenter (SuperVec ℂ).1)
        ((DrinfeldCenter.ofBraided (SuperVec ℂ).1).obj (SuperVec.fermionLine ℂ)) :=
  ⟨essImage_le_centralizer_essImage _ _ (Functor.obj_mem_essImage _ _),
    SuperVec.not_mugerCenter_ofBraided_fermionLine ℂ two_ne_zero⟩

/-- Non-example. In the Drinfeld centre of `sVec`, the unit object with the parity
half-braiding, which is the unit constraint followed by the sign `-1` on odd vectors, is not in
the relative centre of `sVec` over itself: its double braiding with the image of the odd line
is `-1`.  The relative centre is smaller than the Drinfeld centre. -/
theorem not_relativeCenter_parityUnit :
    ¬ relativeCenter (DrinfeldCenter.ofBraided (SuperVec ℂ).1) (SuperVec.parityUnit ℂ) :=
  fun h => SuperVec.not_centralize_parityUnit ℂ two_ne_zero
    (h _ ((DrinfeldCenter.ofBraided (SuperVec ℂ).1).obj_mem_essImage
      (SuperVec.fermionLine ℂ))).symm

/-- Example. Over the category with one object, sent to the unit object of the Drinfeld centre
of `sVec`, the relative centre is the whole Drinfeld centre: a relative centre is not the image
of its functor. -/
theorem relativeCenter_const_unit :
    relativeCenter ((Functor.const (Discrete PUnit.{1})).obj
      (𝟙_ (DrinfeldCenter (SuperVec ℂ).1))) = ⊤ :=
  relativeCenter_eq_top_of_mugerCenter _ fun _ => mugerCenter_unit _

/-- The category of super vector spaces, over itself by the identity, is the relative
centre of the fusion category `sVec` over `sVec`, embedded in its Drinfeld centre by the
braiding. -/
theorem isRelativeCenter_superVec :
    IsSuperWittEquivalent.IsRelativeCenter ℂ (𝟭 (SuperVec ℂ).1) := by
  let s := DrinfeldCenter.ofBraided (SuperVec ℂ).1
  have := DrinfeldCenter.full_ofBraided (C := (SuperVec ℂ).1)
  have := DrinfeldCenter.faithful_ofBraided (C := (SuperVec ℂ).1)
  have := DrinfeldCenter.additive_ofBraided (C := (SuperVec ℂ).1)
  have := DrinfeldCenter.linear_ofBraided (C := (SuperVec ℂ).1) ℂ
  have h : s.essImage = relativeCenter s := (relativeCenter_ofBraided _).symm
  have hF : ∀ X, relativeCenter s (s.obj X) := fun X => h ▸ s.obj_mem_essImage X
  let F := (relativeCenter s).lift s hF
  let _ : F.Monoidal := liftMonoidal _ s hF
  let _ : F.Braided :=
    { braided := fun X Y => (relativeCenter s).ι.map_injective (by
        change Functor.LaxMonoidal.μ s X Y ≫ s.map (β_ X Y).hom =
          (β_ (s.obj X) (s.obj Y)).hom ≫ Functor.LaxMonoidal.μ s Y X
        exact Functor.Braided.braided X Y) }
  have : F.Faithful := ⟨fun {X Y} f g hfg => s.map_injective (congrArg (fun m => m.hom) hfg)⟩
  have : F.Full := ⟨fun {X Y} f => ⟨s.preimage f.hom, by ext; simp [F]⟩⟩
  have : F.EssSurj := ⟨fun X => by
    have hX : s.essImage X.obj := by rw [h]; exact X.property
    obtain ⟨Y, ⟨e⟩⟩ := hX
    exact ⟨Y, ⟨(relativeCenter s).isoMk e⟩⟩⟩
  have : F.IsEquivalence := { }
  have : F.Additive := ⟨fun {X Y f g} => by ext; simp [F]; rfl⟩
  have : F.Linear ℂ := ⟨fun {X Y} f r => by ext; simp [F]; rfl⟩
  refine ⟨(SuperVec ℂ).1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, s, inferInstance, F, inferInstance, inferInstance, inferInstance,
    inferInstance, (inferInstance : (𝟭 (SuperVec ℂ).1).Full),
    (inferInstance : (𝟭 (SuperVec ℂ).1).Faithful),
    ⟨IsTensorFunctor.of_isEquivalence _, inferInstance⟩,
    NatIso.ofComponents fun _ => Iso.refl _, ?_⟩
  exact
    { unit := by simp [F]; rfl
      tensor := fun X Y => by simp [F]; rfl }

/-- Example. The category of super vector spaces is Witt equivalent to itself over `sVec`, for
the identity embeddings: it is the relative centre `Z(sVec, sVec)`, and
`sVec ⊠_sVec sVec = sVec`. -/
theorem isSuperWittEquivalent_superVec :
    IsSuperWittEquivalent ℂ (𝟭 (SuperVec ℂ).1) (𝟭 (SuperVec ℂ).1) := by
  have h1 : (𝟭 (SuperVec ℂ).1).essImage = mugerCenter (SuperVec ℂ).1 := by
    rw [SuperVecSanity.mugerCenter_eq_top]
    exact top_unique fun X _ => ⟨X, ⟨Iso.refl _⟩⟩
  have hP := SuperTensorProductSanity.isSuperTensorProduct_superVec
  exact ⟨h1, h1, (SuperVec ℂ).1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, (SuperVec ℂ).1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, (SuperVec ℂ).1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, (SuperVec ℂ).1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isRelativeCenter_superVec, isRelativeCenter_superVec, hP, hP,
    IsBraidedEquivalent.refl ℂ _⟩

end SuperVec

section Properties

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsFusion k A]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion k B]
  {eA : (SuperVec k).1 ⥤ A} [eA.Braided] [eA.Additive] [eA.Linear k] [eA.Full] [eA.Faithful]
  {eB : (SuperVec k).1 ⥤ B} [eB.Braided] [eB.Additive] [eB.Linear k] [eB.Full] [eB.Faithful]

/-- Property. Categories that are Witt equivalent over `sVec` are slightly degenerate: the
Müger centre of each is braided equivalent to the category of super vector spaces, by the given
embedding. -/
theorem IsSuperWittEquivalent.isSlightlyDegenerate (h : IsSuperWittEquivalent k eA eB) :
    IsSlightlyDegenerate k A ∧ IsSlightlyDegenerate k B :=
  ⟨(isBraidedEquivalent_mugerCenter_of_essImage k eA h.1).symm,
    (isBraidedEquivalent_mugerCenter_of_essImage k eB h.2.1).symm⟩

/-- Property. Categories that are Witt equivalent over `sVec` are degenerate, and so they are
not Witt equivalent as non-degenerate braided fusion categories: the two relations have
disjoint domains. -/
theorem IsSuperWittEquivalent.not_isNondegenerateWittEquivalent
    (h : IsSuperWittEquivalent k eA eB) :
    ¬ HasTrivialMugerCenter A ∧ ¬ HasTrivialMugerCenter B ∧
      ¬ IsNondegenerateWittEquivalent k A B :=
  ⟨(IsSuperWittEquivalent.isSlightlyDegenerate h).1.not_hasTrivialMugerCenter two_ne_zero,
    (IsSuperWittEquivalent.isSlightlyDegenerate h).2.not_hasTrivialMugerCenter two_ne_zero,
    fun h' => (IsSuperWittEquivalent.isSlightlyDegenerate h).1.not_hasTrivialMugerCenter
      two_ne_zero h'.1⟩

/-- Property. Witt equivalence over `sVec` is symmetric. -/
theorem IsSuperWittEquivalent.symm (h : IsSuperWittEquivalent k eA eB) :
    IsSuperWittEquivalent k eB eA := by
  obtain ⟨hA, hB, Z₁, _, _, _, _, _, _, f₁, _, _, _, _, _, Z₂, _, _, _, _, _, _, f₂, _, _, _, _,
    _, P₁, _, _, _, _, _, P₂, _, _, _, _, _, r₁, r₂, p₁, p₂, hP⟩ := h
  exact ⟨hB, hA, Z₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Z₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, P₂,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, P₁, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, r₂, r₁, p₂, p₁, hP.symm⟩

end Properties

section Equivalence

open SuperBraidedFusionCat

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {A B C P : SuperBraidedFusionCat.{v, v} k}

/-- Property. Every braided fusion category over `sVec` is Witt equivalent to itself. -/
theorem isSuperWittEquivalent_refl (A : SuperBraidedFusionCat.{v, v} k) :
    IsSuperWittEquivalent k A.emb A.emb :=
  superClass_eq_iff.1 rfl

/-- Property. Witt equivalence over `sVec` is transitive. -/
theorem isSuperWittEquivalent_trans (h : IsSuperWittEquivalent k A.emb B.emb)
    (h' : IsSuperWittEquivalent k B.emb C.emb) : IsSuperWittEquivalent k A.emb C.emb :=
  superClass_eq_iff.1 ((superClass_eq_iff.2 h).trans (superClass_eq_iff.2 h'))

/-- Property. If the tensor product over `sVec` of `A` and `B^rev` is a relative centre, then
`A` and `B` are Witt equivalent over `sVec`. -/
theorem isSuperWittEquivalent_of_isRelativeCenter
    (hP : IsSuperTensorProduct k A.emb B.reverse.emb P.Obj)
    (h : IsSuperWittEquivalent.IsRelativeCenter k P.emb) :
    IsSuperWittEquivalent k A.emb B.emb := by
  obtain ⟨Q, hQ⟩ := exists_isSuperTensorProduct B B.reverse
  refine superClass_eq_iff.1 (mul_right_cancel (b := superClass B.reverse) ?_)
  rw [← superClass_eq_mul hP, ← superClass_eq_mul hQ, superClass_eq_one h,
    superClass_eq_one (SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct_reverse hQ)]

omit [CharZero k] in
/-- Property. A braided equivalence between braided fusion categories over `sVec` carries one
embedding of `sVec` to the other, up to a monoidal natural isomorphism: to respect the embeddings
is no further condition on the equivalence in the definition. -/
theorem exists_monoidal_natIso_emb_of_isEquivalence (F : A.Obj ⥤ B.Obj) [F.Braided] [F.Additive]
    [F.Linear k] [F.IsEquivalence] :
    ∃ e : A.emb ⋙ F ≅ B.emb, NatTrans.IsMonoidal e.hom :=
  SuperVec.exists_monoidal_natIso (A.emb ⋙ F) B.emb
    (nonempty_map_fermionLine_iso A.emb F
      (mugerCenter_map_of_essSurj F
        (essImage_emb_eq_mugerCenter A ▸ A.emb.obj_mem_essImage _))).some

end Equivalence

section NonExamples

open VecG

attribute [local instance] SuperTensorProductSanity.toricEmbedding_braided
  SuperTensorProductSanity.toricEmbedding_additive SuperTensorProductSanity.toricEmbedding_linear
  SuperTensorProductSanity.toricEmbedding_full SuperTensorProductSanity.toricEmbedding_faithful
  SuperTensorProductSanity.sVecSqEmbedding_braided
  SuperTensorProductSanity.sVecSqEmbedding_additive
  SuperTensorProductSanity.sVecSqEmbedding_linear SuperTensorProductSanity.sVecSqEmbedding_full
  SuperTensorProductSanity.sVecSqEmbedding_faithful

variable {B : Type u₂} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]
  (eB : (SuperVec ℂ).1 ⥤ B) [eB.Braided] [eB.Additive] [eB.Linear ℂ] [eB.Full] [eB.Faithful]

/-- Non-example. The toric code, with super vector spaces embedded along the diagonal, is not
a category over `sVec`: its fermion `(1, 1)` is not transparent.  It is Witt equivalent over
`sVec` to no category. -/
theorem not_isSuperWittEquivalent_toric :
    ¬ IsSuperWittEquivalent ℂ SuperTensorProductSanity.toricEmbedding eB := by
  intro h
  have h0 : mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
      (SuperTensorProductSanity.toricEmbedding.obj (SuperVec.fermionLine ℂ)) :=
    h.1 ▸ Functor.obj_mem_essImage _ _
  have h1 := (VecG.mugerCenter_iff _).1 h0 PUnit.unit
    (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
  rw [toricCocycle_pairing, zsign_eq_one_iff ℂ two_ne_zero] at h1
  exact absurd h1 (by decide)

/-- Non-example. The symmetric category `sVec ⊠ sVec` of `ℤ/2 × ℤ/2`-graded vector spaces,
with super vector spaces embedded as the first factor, is a category over `sVec` that is not
slightly degenerate: its line `(0, 1)` is transparent and is not in the image of `sVec`.  It is
Witt equivalent over `sVec` to no category. -/
theorem not_isSuperWittEquivalent_sVecSq :
    SuperTensorProductSanity.sVecSqEmbedding.essImage ≤ mugerCenter SVecSq ∧
      ¬ IsSuperWittEquivalent ℂ SuperTensorProductSanity.sVecSqEmbedding eB := by
  have hc : ∀ X : SVecSq, mugerCenter SVecSq X :=
    fun X => (TensorCat.mugerCenter_iff SVecSq).2 fun Y => centralize_sVecSq X Y
  refine ⟨fun X _ => hc X, fun h => ?_⟩
  have h1 : SuperTensorProductSanity.sVecSqEmbedding.essImage
      (single ℂ _ (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))) := h.1 ▸ hc _
  obtain ⟨a, ha⟩ := (essImage_pushforward_iff (φ := sVecSqFst.toCocycleHom) _).1 h1 PUnit.unit
  have h2 : (0 : ZMod 2) = 1 :=
    congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => p.toAdd.2) ha
  exact absurd h2 (by decide)

end NonExamples

section Dimension

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion superVec_isFusion

/-- Non-example. The categories `Fib ⊠ sVec` and `Vec ⊠ sVec`, each over `sVec` by the second
factor, are not Witt equivalent over `sVec`: the quotient of their dimensions is not the square
of a quotient of totally positive numbers. -/
theorem not_isSuperWittEquivalent_fib
    {P : Type 1} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [IsFusion ℂ P] (e : (SuperVec ℂ).1 ⥤ P) [e.Braided] [e.Additive]
    [e.Linear ℂ] [e.Full] [e.Faithful]
    {Q : Type 1} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [BraidedCategory Q] [IsFusion ℂ Q] (e' : (SuperVec ℂ).1 ⥤ Q) [e'.Braided] [e'.Additive]
    [e'.Linear ℂ] [e'.Full] [e'.Faithful]
    (T : Fib complexDatum × (SuperVec ℂ).1 ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T)
    (he : Nonempty (e ≅ CategoryTheory.Prod.sectR (𝟙_ (Fib complexDatum)) (SuperVec ℂ).1 ⋙ T))
    (T' : FGModuleCat.{0} ℂ × (SuperVec ℂ).1 ⥤ Q) [T'.Monoidal] (hT' : IsDeligneProduct ℂ T')
    (hb' : IsProdBraided T')
    (he' : Nonempty (e' ≅ CategoryTheory.Prod.sectR (𝟙_ (FGModuleCat.{0} ℂ)) (SuperVec ℂ).1 ⋙ T')) :
    ¬ IsSuperWittEquivalent ℂ e e' := by
  intro h
  have : IsFusion ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFusion
  obtain ⟨a, b, ha, hb₂, hab⟩ := exists_FPdimCat_mul_sq_eq_of_isSuperWittEquivalent ℂ e e'
    (C := Fib complexDatum) (D := FGModuleCat.{0} ℂ) Fib.hasTrivialMugerCenter
    (fun V _ =>
      ⟨_, fgModuleCatBasisBicone V, ⟨fgModuleCatBasisBiconeIsBilimit V⟩, ⟨Iso.refl _⟩⟩)
    ⟨T, inferInstance, hT, hb, he⟩ ⟨T', inferInstance, hT', hb', he'⟩ h
  rw [FrobeniusPerron.FPdimCat_fgModuleCat, one_mul, FPdimSanity.FPdimCat_fibonacci] at hab
  refine MinpolyRoots.mul_sq_ne_sq_of_quadratic ?_ ha hb₂ hab
  have h5 := Real.goldenRatio_sq
  linear_combination h5

end Dimension

section Ising

attribute [local instance] superVec_isFusion

/-- Example. For an Ising braided category `I`, of dimension four, the category `I ⊠ sVec` is a
relative centre, and it is Witt equivalent over `sVec` to `sVec`, although it is not symmetric. -/
theorem exists_isSuperWittEquivalent_ising :
    ∃ (I : Type 1) (_ : Category.{0} I) (_ : Preadditive I) (_ : Linear ℂ I)
      (_ : MonoidalCategory I) (_ : BraidedCategory I) (_ : IsFusion ℂ I)
      (Z : Type 1) (_ : Category.{0} Z) (_ : Preadditive Z) (_ : Linear ℂ Z)
      (_ : MonoidalCategory Z) (_ : BraidedCategory Z) (_ : IsFusion ℂ Z)
      (f : (SuperVec ℂ).1 ⥤ Z) (_ : f.Braided) (_ : f.Additive) (_ : f.Linear ℂ) (_ : f.Full)
      (_ : f.Faithful),
      IsIsingBraided ℂ I ∧ IsSuperization ℂ I f ∧
        IsSuperWittEquivalent.IsRelativeCenter ℂ f ∧
        IsSuperWittEquivalent ℂ f (𝟭 (SuperVec ℂ).1) := by
  obtain ⟨I, _, _, _, _, _, hI₀, hI⟩ := exists_isIsingBraided ℂ
  obtain ⟨Z, _, _, _, _, _, hZ, f, _, _, _, _, _, hf, ⟨T, _, hT, hb, he⟩, hrel⟩ :=
    hI.exists_relativeCenter ℂ
  have hIM := IsIsingBraided.hasTrivialMugerCenter ℂ hI
  have h1 : (𝟭 (SuperVec ℂ).1).essImage = mugerCenter (SuperVec ℂ).1 := by
    rw [SuperVecSanity.mugerCenter_eq_top]
    exact top_unique fun X _ => ⟨X, ⟨Iso.refl _⟩⟩
  have hP : IsSuperTensorProduct ℂ f (𝟭 (SuperVec ℂ).1) Z :=
    isSuperTensorProduct_of_isDeligneProduct ℂ f (𝟭 _) hIM hT hb he h1.le hT hb
  have hP' : IsSuperTensorProduct ℂ (𝟭 (SuperVec ℂ).1) f Z :=
    SuperTensorProductSanity.IsSuperTensorProduct.symm (A := ⟨Z, f⟩)
      (B := ⟨(SuperVec ℂ).1, 𝟭 _⟩) hP
  refine ⟨I, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hI₀,
    Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hZ, f,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hI,
    ⟨T, inferInstance, hT, hb, he⟩, hrel, essImage_eq_mugerCenter_of_iso_sectR ℂ hIM hT hb he,
    h1, (SuperVec ℂ).1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hZ, f,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Z, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, isRelativeCenter_superVec, hrel, hP, hP',
    IsBraidedEquivalent.refl ℂ Z⟩

end Ising

section Reversed

open scoped MonObj

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- The primitive cube root of unity `exp (2 π i / 3)`, as a unit. -/
noncomputable def zeta3 : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).isUnit (by norm_num)).unit

/-- The unit `zeta3` is a primitive cube root of unity. -/
theorem isPrimitiveRoot_zeta3 : IsPrimitiveRoot zeta3 3 :=
  IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp 3 (by norm_num))

/-- The braiding `ζ ^ (a b)` on the lines of the cyclic group of order three. -/
noncomputable def threeCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  mulAbelianCocycles₃.cyclic zeta3
    (by rw [pow_mul', isPrimitiveRoot_zeta3.pow_eq_one, one_pow])
    (by rw [pow_mul, isPrimitiveRoot_zeta3.pow_eq_one, one_pow])

/-- The braiding of `threeCocycle` is `ζ ^ (a b)`. -/
theorem threeCocycle_braid (a b : Multiplicative (ZMod 3)) :
    threeCocycle.1.2 a b = zeta3 ^ (a.toAdd.val * b.toAdd.val) := rfl

/-- The pointed category of `ℤ/3` with `q(x) = ζ ^ (x²)` is non-degenerate. -/
theorem hasTrivialMugerCenter_three :
    HasTrivialMugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle threeCocycle)) := by
  refine VecG.hasTrivialMugerCenter fun g hg => ?_
  have h := hg (Multiplicative.ofAdd 1)
  rw [threeCocycle_braid, threeCocycle_braid, ← pow_add,
    isPrimitiveRoot_zeta3.pow_eq_one_iff_dvd] at h
  clear hg
  revert h
  revert g
  decide

/-- Its square is non-degenerate. -/
theorem hasTrivialMugerCenter_threeSq :
    HasTrivialMugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (mulAbelianCocycles₃.prod threeCocycle threeCocycle))) := by
  refine VecG.hasTrivialMugerCenter fun g hg => ?_
  have h1 := hg (Multiplicative.ofAdd 1, 1)
  have h2 := hg (1, Multiplicative.ofAdd 1)
  rw [mulAbelianCocycles₃.prod_braid, mulAbelianCocycles₃.prod_braid, threeCocycle_braid,
    threeCocycle_braid, threeCocycle_braid, threeCocycle_braid, ← pow_add, ← pow_add, ← pow_add,
    isPrimitiveRoot_zeta3.pow_eq_one_iff_dvd] at h1 h2
  clear hg
  revert h1 h2
  revert g
  decide

/-- The form `x² + y²` on `(ℤ/3)²` has no isotropic vector but `0`. -/
theorem threeSq_braid_self_ne_one (g : Multiplicative (ZMod 3) × Multiplicative (ZMod 3))
    (hg : g ≠ 1) : (mulAbelianCocycles₃.prod threeCocycle threeCocycle).1.2 g g ≠ 1 := by
  rw [mulAbelianCocycles₃.prod_braid, threeCocycle_braid, threeCocycle_braid, ← pow_add, Ne,
    isPrimitiveRoot_zeta3.pow_eq_one_iff_dvd]
  revert hg
  revert g
  decide

/-- The square of the pointed category of `ℤ/3` is completely anisotropic. -/
theorem isCompletelyAnisotropic_threeSq :
    IsCompletelyAnisotropic ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (mulAbelianCocycles₃.prod threeCocycle threeCocycle))) := by
  set ζ := mulAbelianCocycles₃.prod threeCocycle threeCocycle
  intro A _ hA
  have : IsFusion ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ)
    (C := VecG ℂ (mulAbelianCocycles₃.toCocycle ζ))
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := VecG ℂ (mulAbelianCocycles₃.toCocycle ζ))
  have := hA.1
  -- an algebra has no line of a degree other than the unit
  have hline : ∀ (a : Multiplicative (ZMod 3) × Multiplicative (ZMod 3)), a ≠ 1 →
      ∀ u : VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ) a ⟶ A, u = 0 := by
    intro a ha u
    have hsq : (u ⊗ₘ u) ≫ μ[A] = 0 := by
      have h : (u ⊗ₘ u) ≫ μ[A] = (ζ.1.2 a a : ℂ) • ((u ⊗ₘ u) ≫ μ[A]) := by
        conv_lhs => rw [← IsCommMonObj.mul_comm A, BraidedCategory.braiding_naturality_assoc,
          VecG.braiding_hom_single_self, Linear.smul_comp, Category.id_comp]
      have h' : ((ζ.1.2 a a : ℂ) - 1) • ((u ⊗ₘ u) ≫ μ[A]) = 0 := by
        rw [sub_smul, one_smul, ← h, sub_self]
      exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 fun h'' =>
        threeSq_braid_self_ne_one a ha (Units.ext (by simpa using h'')))
    by_contra hu
    obtain ⟨s, hs⟩ := hA.exists_comp_mul_eq_one hu
    apply hu
    calc u = (ρ_ _).inv ≫ _ ◁ η[A] ≫ u ▷ A ≫ μ[A] := by
          rw [whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality,
            Iso.inv_hom_id_assoc]
      _ = (ρ_ _).inv ≫ _ ◁ s ≫ _ ◁ u ▷ A ≫ _ ◁ μ[A] ≫ u ▷ A ≫ μ[A] := by
          rw [← hs]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (ρ_ _).inv ≫ _ ◁ s ≫ (α_ _ _ A).inv ≫ ((u ⊗ₘ u) ≫ μ[A]) ▷ A ≫ μ[A] := by
          congr 2
          rw [whisker_exchange_assoc, MonoidalCategory.tensorHom_def', comp_whiskerRight,
            comp_whiskerRight]
          simp only [Category.assoc, MonObj.mul_assoc, associator_naturality_left_assoc,
            associator_naturality_middle_assoc, Iso.inv_hom_id_assoc]
      _ = 0 := by simp [hsq, MonoidalPreadditive.zero_whiskerRight]
  have hd : ∀ i, A.deg i = 1 := fun i => by
    by_contra h
    have h1 := congrArg (· ≫ VecG.proj A i) (hline _ h (VecG.incl A i))
    simp only [VecG.incl_proj, Limits.zero_comp] at h1
    exact Simple.not_isZero _ ((Limits.IsZero.iff_id_eq_zero _).2 h1)
  have : Subsingleton A.ι := ⟨fun i j => by
    by_contra hij
    let f : ∀ l, 𝟙_ _ ⟶ A := fun l =>
      eqToHom (congrArg (VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ)) (hd l)).symm ≫
        VecG.incl A l
    obtain ⟨c, hc⟩ := hA.exists_smul_one_eq (f i)
    obtain ⟨d, hd'⟩ := hA.exists_smul_one_eq (f j)
    have h1 : f i ≫ VecG.proj A i ≠ 0 := by
      simp only [f, Category.assoc, VecG.incl_proj, Category.comp_id]
      intro h
      exact Simple.not_isZero _ ((Limits.IsZero.iff_id_eq_zero _).2
        ((cancel_epi (eqToHom (congrArg (VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ))
          (hd i)).symm)).1 (by rw [Category.comp_id, Limits.comp_zero]; exact h)))
    have h2 : f j ≫ VecG.proj A i = 0 := by
      simp only [f, Category.assoc, VecG.incl_proj_of_ne A (Ne.symm hij), Limits.comp_zero]
    rw [← hd', Linear.smul_comp, smul_eq_zero] at h2
    rw [← hc, Linear.smul_comp] at h1
    rcases h2 with h2 | h2
    · have hj : f j = 0 := by rw [← hd', h2, zero_smul]
      have h3 := congrArg (· ≫ VecG.proj A j) hj
      simp only [f, Category.assoc, VecG.incl_proj, Category.comp_id, Limits.zero_comp] at h3
      exact Simple.not_isZero _ ((Limits.IsZero.iff_id_eq_zero _).2
        ((cancel_epi (eqToHom (congrArg (VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ))
          (hd j)).symm)).1 (by rw [Category.comp_id, Limits.comp_zero]; exact h3)))
    · exact h1 (by rw [h2, smul_zero])⟩
  refine exists_isMonHom_iso_unit_of_FPdim_lt_two ℂ hA.2.2 ?_
  have hne : Nonempty A.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    refine hA.one_ne_zero ?_
    rw [← Category.comp_id η[A], ← VecG.proj_incl_total A, Finset.univ_eq_empty, Finset.sum_empty,
      Limits.comp_zero]
  obtain ⟨i⟩ := hne
  have e : A ≅ VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ) (A.deg i) :=
    ⟨VecG.proj A i, VecG.incl A i,
      by rw [← VecG.proj_incl_total A, Fintype.sum_subsingleton _ i], VecG.incl_proj A i⟩
  rw [FrobeniusPerron.FPdim_eq_of_iso e, VecG.FPdim_single]
  norm_num

/-- Non-example, with the same monoidal categories on both sides. There is a non-degenerate
braided fusion category `C`, the lines of `ℤ/3` with `q(x) = ζ ^ (x²)`, such that the superization
of `C` is not Witt equivalent over `sVec` to that of `C` with the reversed braiding: the relation
sees the braiding, not only the monoidal structure. -/
theorem exists_not_isSuperWittEquivalent_reverse :
    ∃ (C : NondegenerateBraidedFusionCat.{0, 0} ℂ) (P P' : SuperBraidedFusionCat.{0, 0} ℂ),
      IsSuperization ℂ C.Obj P.emb ∧
        IsSuperization ℂ (NondegenerateBraidedFusionCat.reverse C).Obj P'.emb ∧
        ¬ IsSuperWittEquivalent ℂ P.emb P'.emb := by
  let C : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
    ⟨VecG ℂ (mulAbelianCocycles₃.toCocycle threeCocycle), inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, VecG.isFusion, hasTrivialMugerCenter_three⟩
  let L : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
    ⟨VecG ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod threeCocycle threeCocycle)),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, VecG.isFusion,
      hasTrivialMugerCenter_threeSq⟩
  have hL : NondegenerateBraidedFusionCat.IsProduct C C L := by
    obtain ⟨T, hTm, hT, hb⟩ := VecG.exists_external_of_isBraidedEquivalent threeCocycle
      threeCocycle (IsBraidedEquivalent.refl ℂ C.Obj) (IsBraidedEquivalent.refl ℂ C.Obj)
    exact ⟨T, hTm, hT, hb⟩
  obtain ⟨P, hP⟩ := exists_superBraidedFusionCat_isSuperization C
  obtain ⟨P', hP'⟩ := exists_superBraidedFusionCat_isSuperization
    (NondegenerateBraidedFusionCat.reverse C)
  refine ⟨C, P, P', hP, hP', fun h => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_superBraidedFusionCat_isSuperization L
  obtain ⟨S, hS⟩ := exists_hom_superWitt ℂ
  have hPP : (PresentedGroup.of P : SuperWittGroup.{0, 0} ℂ) = (PresentedGroup.of P)⁻¹ := by
    calc (PresentedGroup.of P : SuperWittGroup.{0, 0} ℂ) = PresentedGroup.of P' :=
          SuperBraidedFusionCat.of_eq_of_iff.2 h
      _ = S (WittGroup.mk (NondegenerateBraidedFusionCat.reverse C)) := (hS _ _ hP').symm
      _ = _ := by rw [WittGroup.mk_reverse, map_inv, hS _ _ hP]
  have hQ1 : (PresentedGroup.of Q : SuperWittGroup.{0, 0} ℂ) = 1 := by
    rw [← hS L Q hQ, WittGroup.mk_eq_mul hL, map_mul, hS C P hP]
    nth_rw 1 [hPP]
    exact inv_mul_cancel _
  obtain ⟨M, hM, hML⟩ := exists_isFermionFour_of_of_superization_eq_one hQ hQ1
  -- a category of dimension at most four in the class of `L` condenses to a smaller one
  have key : ∀ N : NondegenerateBraidedFusionCat.{0, 0} ℂ, ∀ [IsFusion ℂ N.Obj],
      N.wittClass = L.wittClass → FPdimCat ℂ N.Obj ≤ 4 →
      ∃ (N' : NondegenerateBraidedFusionCat.{0, 0} ℂ) (_ : IsFusion ℂ N'.Obj),
        N'.wittClass = L.wittClass ∧ 4 * FPdimCat ℂ N'.Obj ≤ FPdimCat ℂ N.Obj := by
    intro N _ hN hN4
    have hLF : IsFusion ℂ L.Obj := L.2.2.2.2.2.2.1
    by_cases hA : ∀ (A : N.Obj) [MonObj A], IsCondensable ℂ A → Nonempty (A ≅ 𝟙_ N.Obj)
    · exfalso
      have he : IsBraidedEquivalent ℂ L.Obj N.Obj :=
        NondegenerateBraidedFusionCat.isBraidedEquivalent_of_wittClass_eq hN.symm
          (fun E _ hE => (isCompletelyAnisotropic_threeSq E hE).nonempty) hA
      have h9 : FPdimCat ℂ L.Obj = 9 := by
        refine (VecG.FPdimCat_eq (k := ℂ) (mulAbelianCocycles₃.toCocycle
          (mulAbelianCocycles₃.prod threeCocycle threeCocycle))).trans ?_
        rw [Nat.card_eq_fintype_card]
        rfl
      have := FPdimCat_eq_of_isTensorEquivalent ℂ he.isTensorEquivalent
      linarith
    obtain ⟨A, hA⟩ := not_forall.1 hA
    obtain ⟨iA, hA⟩ := not_forall.1 hA
    obtain ⟨hc, hne⟩ := Classical.not_imp.1 hA
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := N.Obj)
    have h2 : 2 ≤ FPdim A := not_lt.1 fun h => hne
      ((exists_isMonHom_iso_unit_of_FPdim_lt_two ℂ hc.2.2 h).nonempty)
    obtain ⟨K, Z, hKZ, hZ, hK, hd⟩ :=
      NondegenerateBraidedFusionCat.exists_isProduct_isCenter_of_isCondensable N hc
    refine ⟨NondegenerateBraidedFusionCat.reverse K,
      (NondegenerateBraidedFusionCat.reverse K).2.2.2.2.2.2.1, ?_, ?_⟩
    · rw [NondegenerateBraidedFusionCat.wittClass_reverse, ← hN, eq_comm, ← mul_eq_one_iff_eq_inv,
        ← NondegenerateBraidedFusionCat.wittClass_eq_mul hKZ,
        NondegenerateBraidedFusionCat.wittClass_eq_one_iff]
      exact hZ
    · change 4 * FPdimCat ℂ K.Obj ≤ _
      rw [← hd, mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith)
        (zero_le_one.trans (one_le_FPdimCat_of_isFusion ℂ K.Obj))
  have hMF : IsFusion ℂ M.Obj := M.2.2.2.2.2.2.1
  obtain ⟨N₁, _, hN₁, h₁⟩ := key M hML hM.1.le
  obtain ⟨N₂, _, -, h₂⟩ := key N₁ hN₁ (by linarith [hM.1, one_le_FPdimCat_of_isFusion ℂ N₁.Obj])
  linarith [hM.1, one_le_FPdimCat_of_isFusion ℂ N₂.Obj]

end Reversed

end SuperWittSanity

end TensorCat
