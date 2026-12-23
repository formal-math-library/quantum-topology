import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.FunctorExamples
import Canon.Lemmas.TensorCat.LinearTwist
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.TensorCat.BraidedEquivalence
import Canon.TensorCat.RSymbol
import Mathlib.CategoryTheory.Action.Basic

/-!
# Tests for braided equivalences

General properties of `TensorCat.IsBraidedEquivalence`: the identity functor is a braided
equivalence, braided equivalences compose and have braided equivalences as quasi-inverses;
two categories are braided equivalent in the sense of `TensorCat.IsBraidedEquivalent` exactly
when some braided functor between them is a braided equivalence. A braided equivalence
identifies the spaces of morphisms linearly, reaches every object up to isomorphism, keeps the
scalar by which an object braids with itself and the scalar R-symbols
`TensorCat.rSymbol` of an object with itself, and carries symmetric
braidings to symmetric braidings.

Examples: the identity functor towards the monoidal opposite, with the braiding as its
monoidal structure (EGNO Exercise 8.1.9); the pullback of representations along an isomorphism
of groups; the forgetful functor from the representations of the trivial group.

Counter-examples: the forgetful functor from the representations of the group with two elements, a
braided tensor functor that is not full; the functor that lets this group act trivially on a
vector space, a full and faithful braided tensor functor that does not reach the sign
representation; the identity functor of complex vector spaces towards the conjugate linear
structure, a braided monoidal equivalence of categories that is additive but not linear; the
pointed categories of the two bicharacters on `ZMod 2`, between which a tensor functor is an
equivalence of categories, while no functor, whatever its braided structure, is a braided
equivalence. The representations of the group with two elements are braided equivalent to
themselves, but no braided equivalence takes the unit object to the sign representation.
-/

namespace TensorCat

namespace BraidedEquivalenceSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory FunctorExamples

universe w v₁ v₂ v₃ u₁ u₂ u₃

/-! ### General properties -/

section General

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

variable (k C) in
/-- The identity functor is a braided equivalence. -/
theorem isBraidedEquivalence_id : IsBraidedEquivalence k (𝟭 C) :=
  ⟨IsTensorFunctor.id k C, inferInstance⟩

/-- Braided equivalences compose. -/
theorem isBraidedEquivalence_comp (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided]
    (hF : IsBraidedEquivalence k F) (hG : IsBraidedEquivalence k G) :
    IsBraidedEquivalence k (F ⋙ G) :=
  haveI := hF.2
  haveI := hG.2
  ⟨hF.1.comp hG.1, inferInstance⟩

/-- A quasi-inverse of a braided equivalence is a braided equivalence, for the braided
monoidal structure carried over from the functor. -/
theorem isBraidedEquivalence_inverse (e : C ≌ D) [e.functor.Braided]
    (h : IsBraidedEquivalence k e.functor) :
    letI := inverseBraided e
    IsBraidedEquivalence k e.inverse := by
  let := inverseBraided e
  have := h.1.additive
  have := h.1.linear
  exact ⟨IsTensorFunctor.of_isEquivalence e.inverse, inferInstance⟩

variable (k C D) in
/-- The link with braided equivalence of categories: two braided categories are braided
equivalent exactly when some braided monoidal functor between them is a braided
equivalence. -/
theorem isBraidedEquivalent_iff_exists_isBraidedEquivalence :
    IsBraidedEquivalent k C D ↔ ∃ (F : C ⥤ D) (_ : F.Braided), IsBraidedEquivalence k F :=
  Iff.rfl

/-- A linear braided monoidal functor that is an equivalence of categories is a braided
equivalence: faithfulness and exactness come for free. -/
theorem isBraidedEquivalence_of_linear (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    [F.IsEquivalence] : IsBraidedEquivalence k F :=
  ⟨IsTensorFunctor.of_isEquivalence F, inferInstance⟩

/-- A braided equivalence identifies the spaces of morphisms: it is bijective on them, and
commutes with sums and with multiplication by scalars. -/
theorem isBraidedEquivalence_map_bijective (F : C ⥤ D) [F.Braided]
    (h : IsBraidedEquivalence k F) (X Y : C) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) ∧
      (∀ f g : X ⟶ Y, F.map (f + g) = F.map f + F.map g) ∧
      ∀ (a : k) (f : X ⟶ Y), F.map (a • f) = a • F.map f :=
  haveI := h.2
  ⟨⟨F.map_injective, F.map_surjective⟩, h.1.map_add, h.1.map_smul⟩

/-- A braided equivalence reaches every object up to isomorphism. -/
theorem isBraidedEquivalence_exists_obj_iso (F : C ⥤ D) [F.Braided]
    (h : IsBraidedEquivalence k F) (Y : D) : ∃ X : C, Nonempty (F.obj X ≅ Y) :=
  haveI := h.2
  ⟨F.objPreimage Y, ⟨F.objObjPreimageIso Y⟩⟩

/-- A braided equivalence keeps the scalar by which an object braids with itself: the
braiding of `F X` with itself is `c` times the identity exactly when that of `X` is. -/
theorem isBraidedEquivalence_braiding_self_eq_smul_iff (F : C ⥤ D) [F.Braided]
    (h : IsBraidedEquivalence k F) (X : C) (c : k) :
    (β_ (F.obj X) (F.obj X)).hom = c • 𝟙 (F.obj X ⊗ F.obj X) ↔
      (β_ X X).hom = c • 𝟙 (X ⊗ X) := by
  have := h.1.faithful
  have := h.1.linear
  have h2 := F.map_braiding X X
  constructor
  · intro hD
    apply F.map_injective
    rw [h2, hD, F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.δ_μ]
  · intro hC
    rw [hC, F.map_smul, F.map_id] at h2
    have h3 : (β_ (F.obj X) (F.obj X)).hom =
        Functor.LaxMonoidal.μ F X X ≫ (Functor.OplaxMonoidal.δ F X X ≫
          (β_ (F.obj X) (F.obj X)).hom ≫ Functor.LaxMonoidal.μ F X X) ≫
          Functor.OplaxMonoidal.δ F X X := by
      simp
    rw [h3, ← h2, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.μ_δ]

/-- A braided equivalence that takes `X` to `X'` and `Y` to `Y'` keeps the scalar by which
the braiding of `X` with itself acts on the morphisms from `Y` to `X ⊗ X`, the R-symbol of
`X`, `X`, `Y`: the three eigenvalues of Tuba and Wenzl are invariants of the braided
equivalences that take the object of the vector representation to the object of the vector
representation. -/
theorem isBraidedEquivalence_rSymbol_eq_smul_id_iff (F : C ⥤ D) [F.Braided]
    (h : IsBraidedEquivalence k F) {X Y : C} {X' Y' : D} (eX : F.obj X ≅ X')
    (eY : F.obj Y ≅ Y') (t : k) :
    rSymbol k X' X' Y' = t • LinearMap.id ↔ rSymbol k X X Y = t • LinearMap.id := by
  have := h.1.additive
  have := h.1.linear
  have := h.2
  constructor
  · intro hD
    refine LinearMap.ext fun g => F.map_injective ?_
    have h1 := congrArg (fun m => eY.hom ≫ m ≫ (eX.inv ⊗ₘ eX.inv) ≫
        Functor.LaxMonoidal.μ F X X)
      (LinearMap.congr_fun hD
        (eY.inv ≫ F.map g ≫ Functor.OplaxMonoidal.δ F X X ≫ (eX.hom ⊗ₘ eX.hom)))
    simp [rSymbol, BraidedCategory.braiding_naturality, Linear.smul_comp] at h1 ⊢
    simpa [F.map_braiding] using h1
  · intro hC
    refine LinearMap.ext fun f => ?_
    obtain ⟨g, hg⟩ : ∃ g, F.map g =
        eY.hom ≫ f ≫ (eX.inv ⊗ₘ eX.inv) ≫ Functor.LaxMonoidal.μ F X X :=
      ⟨_, F.map_preimage _⟩
    have h1 := congrArg (fun m => eY.inv ≫ F.map m ≫ Functor.OplaxMonoidal.δ F X X ≫
        (eX.hom ⊗ₘ eX.hom)) (LinearMap.congr_fun hC g)
    simp [rSymbol, F.map_braiding, Linear.smul_comp,
      hg] at h1 ⊢
    simpa using h1

/-- A braided equivalence carries symmetric braidings to symmetric braidings. -/
theorem isBraidedEquivalence_symmetric (F : C ⥤ D) [F.Braided] (h : IsBraidedEquivalence k F)
    (hD : ∀ Y Y' : D, (β_ Y Y').hom ≫ (β_ Y' Y).hom = 𝟙 (Y ⊗ Y')) (X X' : C) :
    (β_ X X').hom ≫ (β_ X' X).hom = 𝟙 (X ⊗ X') := by
  have := h.1.faithful
  apply F.map_injective
  rw [F.map_comp, F.map_braiding, F.map_braiding, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, reassoc_of% (hD (F.obj X) (F.obj X')),
    Functor.Monoidal.δ_μ, F.map_id]

end General

/-! ### Examples -/

section Examples

/-- Morphisms of the monoidal opposite `Cᴹᵒᵖ` of a preadditive category are added as in
`C`. -/
local instance mopPreadditive (C : Type u₁) [Category.{v₁} C] [Preadditive C] :
    Preadditive Cᴹᵒᵖ where
  homGroup _ _ :=
    Equiv.addCommGroup ⟨Quiver.Hom.unmop, Quiver.Hom.mop, fun _ => rfl, fun _ => rfl⟩
  add_comp _ _ _ _ _ _ := MonoidalOpposite.hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := MonoidalOpposite.hom_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- Scalars act on the morphisms of the monoidal opposite `Cᴹᵒᵖ` of a linear category as on
those of `C`. -/
local instance mopLinear (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] : Linear k Cᴹᵒᵖ where
  homModule _ _ :=
    Equiv.module k ⟨Quiver.Hom.unmop, Quiver.Hom.mop, fun _ => rfl, fun _ => rfl⟩
  smul_comp _ _ _ _ _ _ := MonoidalOpposite.hom_ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := MonoidalOpposite.hom_ext (Linear.comp_smul _ _ _ _ _ _)

/-- The identity functor from a braided category to its monoidal opposite `Cᴹᵒᵖ`, the same
category with the tensor product `X ⊗ Y` replaced by `Y ⊗ X`, is a braided equivalence, with
the braiding itself as its monoidal structure (EGNO Exercise 8.1.9). -/
theorem isBraidedEquivalence_mopFunctor (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    IsBraidedEquivalence k (mopFunctor C) :=
  haveI : (mopFunctor C).Additive := ⟨rfl⟩
  haveI : (mopFunctor C).Linear k := ⟨fun _ _ => rfl⟩
  haveI : (mopFunctor C).IsEquivalence := (MonoidalOpposite.mopEquiv C).isEquivalence_functor
  ⟨IsTensorFunctor.of_isEquivalence (mopFunctor C), inferInstance⟩

/-- The pullback of finite dimensional representations along an isomorphism of groups is a
braided equivalence. -/
theorem isBraidedEquivalence_res_of_mulEquiv (k : Type) [Field k] {G H : Type} [Group G]
    [Group H] (e : G ≃* H) :
    letI := resBraided (FGModuleCat k) (e : G →* H)
    IsBraidedEquivalence k (Action.res (FGModuleCat k) (e : G →* H)) :=
  letI := resBraided (FGModuleCat k) (e : G →* H)
  ⟨⟨inferInstance, inferInstance, inferInstance, res_preservesFiniteLimits _ (e : G →* H),
    res_preservesFiniteColimits _ (e : G →* H)⟩, res_isEquivalence (FGModuleCat k) e⟩

/-- The forgetful functor from the finite dimensional representations of the trivial group
to vector spaces is a braided equivalence. -/
theorem isBraidedEquivalence_forget_punit (k : Type) [Field k] :
    IsBraidedEquivalence k (Action.forget (FGModuleCat k) PUnit.{1}) :=
  ⟨IsTensorFunctor.of_instances _,
    (Action.actionPUnitEquivalence (V := FGModuleCat k)).isEquivalence_functor⟩

end Examples

/-! ### Counter-examples -/

section CounterExamples

/-- The forgetful functor from the representations of the group with two elements over the
rationals to vector spaces is a braided tensor functor and reaches every vector space, but it
is not a braided equivalence: it is not full, since the identity of the line is no morphism
from the trivial to the sign representation. -/
theorem not_isBraidedEquivalence_forget_units :
    IsTensorFunctor ℚ (Action.forget (FGModuleCat.{0} ℚ) ℤˣ) ∧
      ¬ IsBraidedEquivalence ℚ (Action.forget (FGModuleCat.{0} ℚ) ℤˣ) :=
  ⟨IsTensorFunctor.of_instances _, fun h =>
    haveI := h.2
    forget_units_int_not_full ℚ (by norm_num) inferInstance⟩

/-- The pullback of the representations of the trivial group along the homomorphism from
the group with two elements is full: a linear map commutes with trivial actions. -/
theorem res_punit_full :
    (Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})).Full where
  map_surjective g := ⟨⟨g.hom, fun _ => g.comm 1⟩, rfl⟩

/-- The sign representation of the group with two elements is not isomorphic to a vector
space with the trivial action. -/
theorem isEmpty_res_punit_iso_sign (X : Action (FGModuleCat.{0} ℚ) PUnit.{1}) :
    IsEmpty ((Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})).obj X ≅
      charRep ℚ (signChar ℚ)) := by
  refine ⟨fun e => ?_⟩
  have h0 : e.hom = 0 := by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h1 := hom_comm_apply ℚ e.hom (-1) x
    have h2 := hom_comm_apply ℚ e.hom 1 x
    have h3 : FDRep.ρ ((Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})).obj X) (-1) x =
        FDRep.ρ ((Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})).obj X) 1 x := rfl
    rw [h3, h2, charRep_ρ, charRep_ρ, signChar_neg_one, map_one] at h1
    simp only [LinearMap.id_coe, id_eq, one_smul, neg_smul] at h1
    have h4 : (2 : ℚ) • e.hom.hom.hom.hom x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h1]
      simp
    have h5 := (smul_eq_zero.1 h4).resolve_left (by norm_num)
    rw [h5]
    rfl
  have h6 : 𝟙 (charRep ℚ (signChar ℚ)) = 0 := by
    rw [← e.inv_hom_id, h0, comp_zero]
  have h7 := congrArg (fun m => m.hom.hom.hom (1 : ℚ)) h6
  exact one_ne_zero (α := ℚ) h7

/-- The functor that lets the group with two elements act trivially on a rational vector
space, the pullback of the representations of the trivial group, is a braided tensor functor,
full and faithful, but it is not a braided equivalence: it does not reach the sign
representation. -/
theorem not_isBraidedEquivalence_res_punit :
    letI := resBraided (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})
    (IsTensorFunctor ℚ (Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})) ∧
      (Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})).Full ∧
      (Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})).Faithful) ∧
      ¬ IsBraidedEquivalence ℚ (Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})) := by
  let := resBraided (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})
  refine ⟨⟨⟨inferInstance, inferInstance, inferInstance, res_preservesFiniteLimits _ _,
    res_preservesFiniteColimits _ _⟩, res_punit_full, inferInstance⟩, fun h => ?_⟩
  have := h.2
  exact (isEmpty_res_punit_iso_sign ((Action.res (FGModuleCat.{0} ℚ)
    (1 : ℤˣ →* PUnit.{1})).objPreimage (charRep ℚ (signChar ℚ)))).false
      ((Action.res (FGModuleCat.{0} ℚ) (1 : ℤˣ →* PUnit.{1})).objObjPreimageIso _)

/-- The identity functor from complex vector spaces to their copy with scalars twisted by
complex conjugation is a braided monoidal functor, additive and an equivalence of categories,
but it is not a braided equivalence: it is not linear. -/
theorem not_isBraidedEquivalence_toTwist_conj :
    ((LinearTwist.toTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ)).Additive ∧
      (LinearTwist.toTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ)).IsEquivalence) ∧
      ¬ IsBraidedEquivalence ℂ (LinearTwist.toTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ)) :=
  ⟨⟨inferInstance, inferInstance⟩, fun h => LinearTwist.not_linear_toTwist_conj h.1.linear⟩

/-- Over the rationals, between the pointed category on `ZMod 2` with the braiding
`(-1) ^ (x y)`, the simple objects of super vector spaces, and the one with the trivial
braiding, the functor that keeps degrees and scalars is a tensor functor and an equivalence
of categories, but no functor, whatever its braided structure, is a braided equivalence: the
braiding of the odd object with itself is `-1`, not `1`. -/
theorem not_isBraidedEquivalence_pointed_parity :
    letI := Pointed.relabelMonoidal (Pointed.parityBicharacter ℚ)
      (Pointed.trivialBicharacter ℚ (ZMod 2))
    (IsTensorFunctor ℚ (Pointed.relabel (Pointed.parityBicharacter ℚ)
        (Pointed.trivialBicharacter ℚ (ZMod 2))) ∧
      (Pointed.relabel (Pointed.parityBicharacter ℚ)
        (Pointed.trivialBicharacter ℚ (ZMod 2))).IsEquivalence) ∧
      ∀ (F : Pointed (Pointed.parityBicharacter ℚ) ⥤
          Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) [F.Braided],
        ¬ IsBraidedEquivalence ℚ F := by
  let := Pointed.relabelMonoidal (Pointed.parityBicharacter ℚ)
    (Pointed.trivialBicharacter ℚ (ZMod 2))
  refine ⟨⟨IsTensorFunctor.of_isEquivalence _, inferInstance⟩, fun F _ h => ?_⟩
  have := h.1.faithful
  exact Pointed.no_faithful_braided_parity_trivial ℚ (by norm_num) F

/-- The identity functor of the representations of the group with two elements over the
rationals is a braided equivalence, but no braided equivalence of this category takes the
unit object to the sign representation: the unit object goes to the unit object, which admits
no non-zero morphism to the sign representation. That two categories are braided equivalent
does not say where an equivalence takes a given object. -/
theorem isBraidedEquivalence_id_and_isEmpty_obj_unit_iso_sign :
    IsBraidedEquivalence ℚ (𝟭 (FDRep ℚ ℤˣ)) ∧
      ∀ (F : FDRep ℚ ℤˣ ⥤ FDRep ℚ ℤˣ) [F.Braided], IsBraidedEquivalence ℚ F →
        IsEmpty (F.obj (𝟙_ (FDRep ℚ ℤˣ)) ≅ charRep ℚ (signChar ℚ)) := by
  refine ⟨isBraidedEquivalence_id ℚ (FDRep ℚ ℤˣ), fun F _ _ => ⟨fun e => ?_⟩⟩
  have h0 := unit_sign_hom_eq_zero ℚ (by norm_num) ((Functor.Monoidal.εIso F).hom ≫ e.hom)
  have h1 : 𝟙 (charRep ℚ (signChar ℚ)) = 0 := by
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← (Functor.Monoidal.εIso F).inv_hom_id,
      Category.assoc, h0, comp_zero, comp_zero]
  have h2 := congrArg (fun m => m.hom.hom.hom (1 : ℚ)) h1
  exact one_ne_zero (α := ℚ) h2

end CounterExamples

end BraidedEquivalenceSanity

end TensorCat
