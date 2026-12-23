/-
Tests for the relative centre of a fusion category over a symmetric category.
-/
import Canon.Lemmas.TensorCat.RelativeCenter
import Canon.Published.TensorCategory.FusionOver.Sanity
import Canon.Published.TensorCategory.RelativeCenter
import Canon.StandardForms.GaloisSignature

/-!
# Tests for the relative centre

* An object of the Drinfeld centre lies in the relative centre exactly when its double braiding with
  the image of each object of `E` is the identity. When the image of `E` is transparent, every
  object does.
* The embedding of `E` in the relative centre is that of `E` in the Drinfeld centre, with the same
  structure morphisms.
* The relative centre of a symmetric fusion category `E` over itself is `E`.
* The unit object with the parity half-braiding is an object of the Drinfeld centre of the super
  vector spaces that is not in their relative centre over themselves.
* The class of its objects is that of `StandardForms.GaloisSignature.relativeCentre`.
-/

namespace Published.TensorCategory

namespace RelativeCenterSanity

open CategoryTheory MonoidalCategory Limits TensorCat

open FusionOverSanity (self halfBraiding_self)

universe w v v₁ u u₁

section Property

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [HasFiniteBiproducts E] [MonoidalPreadditive E]
  [MonoidalLinear k E] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A] [IsFusionCategory k A]
  (S : FusionCategoryOver k E A)

/-- Property. An object of the Drinfeld centre lies in the relative centre exactly when its double
braiding with the image of each object of `E` is the identity. -/
theorem relativeCenter_iff (Z : DrinfeldCenter A) :
    S.relativeCenter Z ↔
      ∀ X : E, (β_ Z (S.toCenter.obj X)).hom ≫ (β_ (S.toCenter.obj X) Z).hom = 𝟙 _ :=
  ⟨fun h X => h _ (S.toCenter.obj_mem_essImage X),
    fun h _ ⟨X, ⟨e⟩⟩ => Centralize.of_iso_right e (h X)⟩

/-- Property. When the image of `E` is transparent in the Drinfeld centre, as for `E` the category
of vector spaces, the relative centre is the whole Drinfeld centre. -/
theorem relativeCenter_of_mugerCenter
    (h : ∀ X : E, mugerCenter (DrinfeldCenter A) (S.toCenter.obj X)) (Z : DrinfeldCenter A) :
    S.relativeCenter Z :=
  (relativeCenter_iff S Z).2 fun X => ((mugerCenter_iff _).1 (h X) Z).symm

/-- Property. The embedding of `E` in the relative centre, followed by the inclusion of the relative
centre in the Drinfeld centre, is the embedding of `E` in the Drinfeld centre, and its structure
morphisms are the same. -/
theorem relativeCenterOver_toFunctor [IsAlgClosed k] [CharZero k] :
    S.relativeCenterOver.toFunctor ⋙ S.relativeCenter.ι = S.toCenter ∧
      ∀ X Y : E, (Functor.LaxMonoidal.μ S.relativeCenterOver.toFunctor X Y).hom =
        Functor.LaxMonoidal.μ S.toCenter X Y :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Link. The relative centre has the objects of `StandardForms.GaloisSignature.relativeCentre`. -/
theorem relativeCenter_eq_relativeCentre :
    S.relativeCenter = StandardForms.GaloisSignature.relativeCentre S.toCenter :=
  rfl

/-- Link. A functor that makes `A` a fusion category over `E` in the narrower sense of
`StandardForms.GaloisSignature.IsFusionOver`, where the composite with the forgetful functor from
the Drinfeld centre to `A` is full and faithful, is the embedding of a fusion category over `E`. -/
theorem exists_toCenter_eq (s : E ⥤ DrinfeldCenter A) [hs : s.Braided]
    (h : StandardForms.GaloisSignature.IsFusionOver k s) :
    ∃ S : FusionCategoryOver k E A, S.toCenter = s := by
  obtain ⟨-, -, ha, hl, _, _⟩ := h
  have hβ (X Y : E) : Functor.LaxMonoidal.μ s X Y ≫ s.map (β_ X Y).hom =
      (β_ (s.obj Y) (s.obj X)).inv ≫ Functor.LaxMonoidal.μ s Y X := by
    rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
      SymmetricCategory.symmetry, CategoryTheory.Functor.map_id, Category.comp_id]
  exact ⟨{
    toFunctor := s
    braided :=
      letI : BraidedCategory (Center A) := reverseBraiding (Center A)
      { toMonoidal := hs.toMonoidal
        braided := hβ }
    additive := ⟨fun {_ _ f g} =>
      (congrArg _ (ha.map_add (f := f) (g := g))).trans (DrinfeldCenter.forget_map_add _ _)⟩
    linear := ⟨fun f r =>
      (congrArg _ (hl.map_smul f r)).trans (DrinfeldCenter.forget_map_smul k r _)⟩
    full := Functor.Full.of_comp_faithful s (DrinfeldCenter.forget A)
    faithful := Functor.Faithful.of_comp s (DrinfeldCenter.forget A) }, rfl⟩

end Property

section Self

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] (E : Type u) [Category.{v} E] [Abelian E] [Linear k E]
  [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E]
  [IsFusionCategory k E] [SymmetricCategory E]

/-- The images of an object of a symmetric fusion category under the two embeddings in the Drinfeld
centre are the same. -/
theorem toCenter_obj_self (X : E) :
    (self k E).toCenter.obj X = (DrinfeldCenter.ofBraided E).obj X := by
  have h (a b : HalfBraiding X) (h : ∀ U, a.β U = b.β U) : a = b := by
    cases a
    cases b
    congr 1
    funext U
    exact h U
  exact congrArg (DrinfeldCenter.mk X) (h _ _ (halfBraiding_self k E X))

/-- Value. The relative centre of a symmetric fusion category `E` over itself is `E`: its objects
are those isomorphic to an object of `E` with the half-braiding given by the braiding. -/
theorem relativeCenter_self : (self k E).relativeCenter = (self k E).toCenter.essImage := by
  have h : (self k E).toCenter.essImage = (DrinfeldCenter.ofBraided E).essImage := by
    ext Z
    exact ⟨fun ⟨X, ⟨e⟩⟩ => ⟨X, ⟨eqToIso (toCenter_obj_self k E X).symm ≪≫ e⟩⟩,
      fun ⟨X, ⟨e⟩⟩ => ⟨X, ⟨eqToIso (toCenter_obj_self k E X) ≪≫ e⟩⟩⟩
  rw [FusionCategoryOver.relativeCenter, h, centralizer_essImage_ofBraided_of_symmetric]

/-- Value. A symmetric fusion category `E` is equivalent to its relative centre over itself, by the
embedding of `E` in it. -/
theorem isEquivalence_self [IsAlgClosed k] [CharZero k] :
    (self k E).relativeCenterOver.toFunctor.IsEquivalence where
  full := (self k E).relativeCenterOver.full
  faithful := (self k E).relativeCenterOver.faithful
  essSurj := ⟨fun Z => by
    have h : (self k E).toCenter.essImage Z.obj := relativeCenter_self k E ▸ Z.property
    obtain ⟨X, ⟨e⟩⟩ := h
    exact ⟨X, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end Self

section SuperVec

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Super vector spaces form a fusion category. -/
local instance : IsFusion ℂ (SuperVec ℂ).1 := VecG.isFusion

/-- The abelian structure of the category of super vector spaces. -/
noncomputable local instance : Abelian (SuperVec ℂ).1 := IsLocallyFinite.toAbelian ℂ _

/-- A rigid structure on the category of super vector spaces. -/
noncomputable local instance : RigidCategory (SuperVec ℂ).1 := IsMultitensor.rigidCategory ℂ _

/-- Super vector spaces form a fusion category, with the given abelian and rigid structures. -/
local instance : IsFusionCategory ℂ (SuperVec ℂ).1 := isFusionCategory_of_isFusion ℂ _

/-- Non-example. The unit object with the parity half-braiding, which is the sign `-1` on the odd
vectors, is an object of the Drinfeld centre of the super vector spaces that does not lie in the
relative centre of the super vector spaces over themselves. -/
theorem not_relativeCenter_parityUnit :
    ¬ (self ℂ (SuperVec ℂ).1).relativeCenter (SuperVec.parityUnit ℂ) := fun h => by
  have h1 := (relativeCenter_iff _ _).1 h (SuperVec.fermionLine ℂ)
  rw [toCenter_obj_self] at h1
  exact SuperVec.not_centralize_parityUnit ℂ two_ne_zero (Centralize.symm h1)

end SuperVec

end RelativeCenterSanity

end Published.TensorCategory
