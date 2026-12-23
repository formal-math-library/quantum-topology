import Canon.TensorCat.UnitaryModule
import Canon.Lemmas.ComparisonTheorems.CStarModule.FiniteSimples
import Canon.Lemmas.FurtherNotions.SignedCopies
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.CStarModuleLaws
import Canon.Lemmas.TensorCat.KreinSpacePositive
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.TrivialAction
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.Lemmas.TensorCat.UnitaryRestrict
import Canon.Lemmas.TensorCat.VecG.DaggerModels
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.TensorCat.VecG.Unitary
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Tests for dagger functors, unitary monoidal functors and unitary module categories

Examples: identity functors and composites; tensoring with an object of a unitary fusion
category; change of group between matrix models of graded vector spaces over `ℂ`, a unitary
monoidal functor; the identity functor with its monoidal structure scaled by a number of
absolute value one; a unitary fusion category acting on itself, in particular the matrix model
of graded vector spaces for a finite group and a cocycle with values of absolute value one;
the restriction of a unitary module category along a unitary monoidal functor, in particular
graded vector spaces over a group as a module category over graded vector spaces over another
group that maps to it.
Non-examples: the identity functor from the matrix model with the conjugate transpose to the
matrix model with the adjoint for the inner products rescaled by `dim X + 1` is not a dagger
functor, and with identities as structure maps it is a monoidal functor with unitary structure
maps that is not unitary monoidal; the identity functor with its monoidal structure scaled by
`2` is a monoidal dagger functor that is not unitary; the matrix model with the rescaled inner
products is not a unitary module category over the matrix model; a unitary fusion category
acting on itself with the associativity constraint divided and the unit constraint multiplied
by a number `t` is a unitary module category only when `t` has absolute value one; a unitary
fusion category acting trivially on a copy of itself, `c ⊙ m = m`, is not a unitary module
category, because the trivial action is not additive in the acting variable, although it
satisfies all the laws on daggers; graded vector spaces over an infinite group, acted on
through change of group, are not a unitary module category, because they have infinitely many
simple objects; Hilbert spaces acting on Kreĭn spaces by the tensor product are not one, because
`f† ∘ f = 0` for a nonzero `f`; two copies of a unitary fusion category, with the dagger multiplied
by `-1` between the copies, are not one, because `f† ∘ f = -1` for an isomorphism `f`.
Properties: into C*-positive targets the unitary monoidal equivalences are the dagger equivalences
with unitary structure maps; dagger functors preserve unitary isomorphisms, isometries and
self-adjoint endomorphisms; the structure maps of a unitary monoidal functor are unitary; the
unitary module categories are the semisimple C*-categories with finitely many simple objects and a
bilinear unitary action; a unitary module category is finite and semisimple, its module product is
bilinear on morphisms and exact in each variable, positivity holds on both sides, acting with a
fixed object is a dagger functor, and the inverses of the constraints are their daggers; that
`f† ∘ f = 0` only for `f = 0` and the law for the unit constraint follow from the other laws.
-/

namespace TensorCat.UnitaryModuleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction DaggerCategory

universe v₁ u₁ v₂ u₂ v₃ u₃

section DaggerFunctor

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear ℂ E] [DaggerCategory E]

/-- The identity functor is a dagger functor. -/
theorem isDaggerFunctor_id : IsDaggerFunctor (𝟭 C) :=
  fun _ _ _ => rfl

/-- A composite of dagger functors is a dagger functor. -/
theorem isDaggerFunctor_comp {F : C ⥤ D} {G : D ⥤ E} (hF : IsDaggerFunctor F)
    (hG : IsDaggerFunctor G) : IsDaggerFunctor (F ⋙ G) := fun X Y f => by
  change G.map (F.map (dagger f)) = dagger (G.map (F.map f))
  rw [hF f, hG]

/-- A dagger functor sends unitary isomorphisms to unitary isomorphisms. -/
theorem dagger_map_unitary {F : C ⥤ D} (hF : IsDaggerFunctor F) {X Y : C} (e : X ≅ Y)
    (he : dagger e.hom = e.inv) : dagger (F.mapIso e).hom = (F.mapIso e).inv := by
  change dagger (F.map e.hom) = F.map e.inv
  rw [← hF, he]

/-- A dagger functor sends isometries to isometries and self-adjoint endomorphisms to
self-adjoint endomorphisms, and `f† ≫ f` to `(F f)† ≫ F f`. -/
theorem map_dagger_comp_self {F : C ⥤ D} (hF : IsDaggerFunctor F) {X Y : C} (f : X ⟶ Y) :
    F.map (dagger f ≫ f) = dagger (F.map f) ≫ F.map f ∧
      (dagger f ≫ f = 𝟙 Y → dagger (F.map f) ≫ F.map f = 𝟙 (F.obj Y)) ∧
        ∀ g : X ⟶ X, dagger g = g → dagger (F.map g) = F.map g := by
  refine ⟨by rw [F.map_comp, hF], fun h => ?_, fun g hg => ?_⟩
  · rw [← hF, ← F.map_comp, h, F.map_id]
  · rw [← hF, hg]

end DaggerFunctor

section MonoidalFunctor

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear ℂ E] [DaggerCategory E]
  [MonoidalCategory E]

/-- In a unitary fusion category, tensoring with a fixed object on either side is a dagger
functor. -/
theorem isDaggerFunctor_tensorLeft [IsFusion ℂ C] [IsUnitaryFusion C] (X : C) :
    IsDaggerFunctor (tensorLeft X) ∧ IsDaggerFunctor (tensorRight X) :=
  ⟨fun _ _ f => (IsUnitaryFusion.dagger_whiskerLeft X f).symm,
    fun _ _ f => (IsUnitaryFusion.dagger_whiskerRight f X).symm⟩

/-- The identity functor, with its identity structure maps, is a unitary monoidal functor. -/
theorem isUnitaryMonoidalFunctor_id : IsUnitaryMonoidalFunctor (𝟭 C) :=
  ⟨fun _ _ _ => rfl, fun X Y => DaggerCategory.dagger_id (X ⊗ Y),
    DaggerCategory.dagger_id (𝟙_ C)⟩

/-- A composite of unitary monoidal functors is a unitary monoidal functor. -/
theorem isUnitaryMonoidalFunctor_comp {F : C ⥤ D} {G : D ⥤ E} [F.Monoidal] [G.Monoidal]
    (hF : IsUnitaryMonoidalFunctor F) (hG : IsUnitaryMonoidalFunctor G) :
    IsUnitaryMonoidalFunctor (F ⋙ G) := by
  refine ⟨fun X Y f => ?_, fun X Y => ?_, ?_⟩
  · change G.map (F.map (dagger f)) = dagger (G.map (F.map f))
    rw [hF.1 f, hG.1]
  · rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, dagger_comp, ← hG.1,
      hF.2.1, hG.2.1]
  · rw [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η, dagger_comp, ← hG.1,
      hF.2.2, hG.2.2]

/-- The structure maps of a unitary monoidal functor are unitary: composed with their
daggers, on either side, they are identities; and the daggers of the inverse structure maps
`δ` and `η` are the structure maps `μ` and `ε`. -/
theorem structure_unitary {F : C ⥤ D} [F.Monoidal] (hF : IsUnitaryMonoidalFunctor F)
    (X Y : C) :
    Functor.LaxMonoidal.μ F X Y ≫ dagger (Functor.LaxMonoidal.μ F X Y) = 𝟙 _ ∧
      dagger (Functor.LaxMonoidal.μ F X Y) ≫ Functor.LaxMonoidal.μ F X Y = 𝟙 _ ∧
        Functor.LaxMonoidal.ε F ≫ dagger (Functor.LaxMonoidal.ε F) = 𝟙 _ ∧
          dagger (Functor.OplaxMonoidal.δ F X Y) = Functor.LaxMonoidal.μ F X Y ∧
            dagger (Functor.OplaxMonoidal.η F) = Functor.LaxMonoidal.ε F := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hF.2.1, Functor.Monoidal.μ_δ]
  · rw [hF.2.1, Functor.Monoidal.δ_μ]
  · rw [hF.2.2, Functor.Monoidal.ε_η]
  · rw [← hF.2.1, dagger_dagger]
  · rw [← hF.2.2, dagger_dagger]

/-- A unitary monoidal functor is a dagger functor that sends the associator, a unitary
isomorphism of a unitary fusion category, to a unitary isomorphism. -/
theorem dagger_map_associator [IsFusion ℂ C] [IsUnitaryFusion C] {F : C ⥤ D} [F.Monoidal]
    (hF : IsUnitaryMonoidalFunctor F) (X Y Z : C) :
    IsDaggerFunctor F ∧ dagger (F.map (α_ X Y Z).hom) = F.map (α_ X Y Z).inv := by
  refine ⟨hF.1, ?_⟩
  rw [← hF.1, IsUnitaryFusion.dagger_associator]

end MonoidalFunctor

section Equivalence

/-- The left unitors `𝟙 ⊗ X ≅ X` are unitary. -/
abbrev LeftUnitorsUnitary (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] [MonoidalCategory C] : Prop :=
  ∀ X : C, dagger (λ_ X).hom = (λ_ X).inv

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  [MonoidalCategory D] [IsLocallyFinite ℂ D]

/-- Into a locally finite category with C*-positive dagger, the equivalences among unitary
monoidal functors are the unitary monoidal equivalences in the usual sense: dagger functors with
unitary tensor structure maps that have a quasi-inverse dagger functor with unitary unit and
counit. That `ε : 𝟙 ⟶ F 𝟙` is unitary follows from the other conditions when the daggers respect
tensoring with an object on the right and the left unitors are unitary. -/
theorem isUnitaryMonoidalFunctor_and_isEquivalence_iff (hD : IsCStarPositive D)
    (hC : LeftUnitorsUnitary C) (hl : LeftUnitorsUnitary D)
    (hw : ∀ {X Y : D} (f : X ⟶ Y) (Z : D), dagger (f ▷ Z) = dagger f ▷ Z)
    {F : C ⥤ D} [F.Monoidal] :
    IsUnitaryMonoidalFunctor F ∧ F.IsEquivalence ↔
      IsDaggerFunctor F ∧
        (∀ X Y, dagger (Functor.LaxMonoidal.μ F X Y) = Functor.OplaxMonoidal.δ F X Y) ∧
        ∃ (G : D ⥤ C) (η : 𝟭 C ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 D), IsDaggerFunctor G ∧
          (∀ X, dagger (η.hom.app X) = η.inv.app X) ∧ ∀ Y, dagger (ε.hom.app Y) = ε.inv.app Y := by
  constructor
  · rintro ⟨⟨hd, hμ, -⟩, hE⟩
    refine ⟨hd, hμ, ?_⟩
    choose u hu using fun Y : D => exists_unitary_iso_of_isCStarPositive hD (F.objObjPreimageIso Y)
    have hu' : ∀ Y, dagger (u Y).inv = (u Y).hom := fun Y => by rw [← hu, dagger_dagger]
    let G : D ⥤ C :=
      { obj := F.objPreimage
        map := fun {Y Y'} g => F.preimage ((u Y).hom ≫ g ≫ (u Y').inv)
        map_id := fun Y => F.map_injective (by simp)
        map_comp := fun g g' => F.map_injective (by simp) }
    have hG : ∀ {Y Y' : D} (g : Y ⟶ Y'), F.map (G.map g) = (u Y).hom ≫ g ≫ (u Y').inv :=
      fun g => F.map_preimage _
    let ε : G ⋙ F ≅ 𝟭 D := NatIso.ofComponents u (fun g => by
      change F.map (G.map g) ≫ _ = _
      rw [hG]
      simp)
    let η : 𝟭 C ≅ F ⋙ G := NatIso.ofComponents (fun X => F.preimageIso (u (F.obj X)).symm)
      (fun {X X'} f => F.map_injective (by
        change F.map (f ≫ F.preimage (u (F.obj X')).inv) =
          F.map (F.preimage (u (F.obj X)).inv ≫ G.map (F.map f))
        rw [F.map_comp, F.map_comp, F.map_preimage, F.map_preimage, hG]
        simp))
    refine ⟨G, η, ε, fun Y Y' g => F.map_injective ?_, fun X => F.map_injective ?_, hu⟩
    · rw [hd, hG, hG, dagger_comp, dagger_comp, hu, hu', Category.assoc]
    · change F.map (dagger (F.preimage (u (F.obj X)).inv)) = F.map (F.preimage (u (F.obj X)).hom)
      rw [hd, F.map_preimage, F.map_preimage, hu']
  · rintro ⟨hd, hμ, G, η, ε, -, -, -⟩
    refine ⟨⟨hd, hμ, ?_⟩, (CategoryTheory.Equivalence.mk F G η ε).isEquivalence_functor⟩
    -- `ε ▷ F 𝟙` is a composite of unitary maps, and `F 𝟙 ≅ 𝟙` can be cancelled.
    have hlam : Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ C) =
        (λ_ (F.obj (𝟙_ C))).hom ≫ F.map (λ_ (𝟙_ C)).inv ≫
          Functor.OplaxMonoidal.δ F (𝟙_ C) (𝟙_ C) := by
      rw [Functor.LaxMonoidal.left_unitality F (𝟙_ C), Category.assoc, Category.assoc,
        ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp, Functor.Monoidal.μ_δ,
        Category.comp_id]
    have hFlam : dagger (F.map (λ_ (𝟙_ C)).inv) = F.map (λ_ (𝟙_ C)).hom := by
      rw [← hd, ← hC, dagger_dagger]
    have h : dagger (Functor.LaxMonoidal.ε F) ▷ F.obj (𝟙_ C) =
        Functor.OplaxMonoidal.η F ▷ F.obj (𝟙_ C) := by
      rw [← hw, hlam, dagger_comp, dagger_comp, hl, hFlam, ← hμ, dagger_dagger, Category.assoc,
        ← cancel_mono (Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ C)), ← comp_whiskerRight,
        Functor.Monoidal.η_ε, id_whiskerRight, hlam, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
        Functor.Monoidal.μ_δ]
    calc dagger (Functor.LaxMonoidal.ε F)
        = (ρ_ _).inv ≫ _ ◁ Functor.LaxMonoidal.ε F ≫
            dagger (Functor.LaxMonoidal.ε F) ▷ F.obj (𝟙_ C) ≫
              _ ◁ Functor.OplaxMonoidal.η F ≫ (ρ_ _).hom := by
          rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            Functor.Monoidal.ε_η, MonoidalCategory.whiskerLeft_id, Category.id_comp,
            rightUnitor_naturality, Iso.inv_hom_id_assoc]
      _ = Functor.OplaxMonoidal.η F := by
          rw [h, ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            Functor.Monoidal.ε_η, MonoidalCategory.whiskerLeft_id, Category.id_comp,
            rightUnitor_naturality, Iso.inv_hom_id_assoc]

end Equivalence

section Scaled

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The identity functor of `C`, to carry the monoidal structure scaled by `t`. -/
def scaledId (_t : ℂˣ) : C ⥤ C :=
  𝟭 C

/-- Multiplication by a nonzero complex number `t` on an object, as an isomorphism. -/
def smulIso (t : ℂˣ) (X : C) : X ≅ X where
  hom := (t : ℂ) • 𝟙 X
  inv := ((t⁻¹ : ℂˣ) : ℂ) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The monoidal structure of the identity functor scaled by a nonzero complex number `t`:
the structure map `X ⊗ Y ⟶ X ⊗ Y` is `t` times the identity and the structure map `𝟙 ⟶ 𝟙`
is `t⁻¹` times the identity. -/
@[reducible]
def scaledIdMonoidal (t : ℂˣ) : (scaledId C t).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (smulIso C t (𝟙_ C)).symm
      μIso := fun X Y => smulIso C t (X ⊗ Y)
      μIso_hom_natural_left := fun {X Y} f X' => by
        change f ▷ X' ≫ ((t : ℂ) • 𝟙 (Y ⊗ X')) = ((t : ℂ) • 𝟙 (X ⊗ X')) ≫ f ▷ X'
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun {X Y} X' f => by
        change X' ◁ f ≫ ((t : ℂ) • 𝟙 (X' ⊗ Y)) = ((t : ℂ) • 𝟙 (X' ⊗ X)) ≫ X' ◁ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      associativity := fun X Y Z => by
        change ((t : ℂ) • 𝟙 (X ⊗ Y)) ▷ Z ≫ ((t : ℂ) • 𝟙 ((X ⊗ Y) ⊗ Z)) ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ ((t : ℂ) • 𝟙 (Y ⊗ Z)) ≫ ((t : ℂ) • 𝟙 (X ⊗ Y ⊗ Z))
        simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, Category.comp_id]
      left_unitality := fun X => by
        change (λ_ X).hom =
          (((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ C)) ▷ X ≫ ((t : ℂ) • 𝟙 (𝟙_ C ⊗ X)) ≫ (λ_ X).hom
        rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
          Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, Category.id_comp,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      right_unitality := fun X => by
        change (ρ_ X).hom =
          X ◁ (((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ C)) ≫ ((t : ℂ) • 𝟙 (X ⊗ 𝟙_ C)) ≫ (ρ_ X).hom
        rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
          Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, Category.id_comp,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] }

attribute [local instance] scaledIdMonoidal

variable [DaggerCategory C]

/-- The identity functor with the monoidal structure scaled by `t` is a unitary monoidal
functor exactly when `t` has absolute value one, in a category whose unit object is not
zero. -/
theorem isUnitaryMonoidalFunctor_scaledId_iff (h : 𝟙 (𝟙_ C) ≠ 0) (t : ℂˣ) :
    IsUnitaryMonoidalFunctor (scaledId C t) ↔ ‖(t : ℂ)‖ = 1 := by
  constructor
  · intro hF
    have h1 : dagger (((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ C)) = (t : ℂ) • 𝟙 (𝟙_ C) := hF.2.2
    rw [DaggerCategory.dagger_smul, DaggerCategory.dagger_id] at h1
    have h2 : (starRingEnd ℂ ((t⁻¹ : ℂˣ) : ℂ) - (t : ℂ)) • 𝟙 (𝟙_ C) = 0 := by
      rw [sub_smul, h1, sub_self]
    have h3 : starRingEnd ℂ ((t⁻¹ : ℂˣ) : ℂ) = (t : ℂ) :=
      sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h)
    have h4 : (t : ℂ) * starRingEnd ℂ (t : ℂ) = 1 := by
      have h5 : starRingEnd ℂ (((t⁻¹ : ℂˣ) : ℂ) * (t : ℂ)) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rw [map_mul, h3] at h5
      exact h5
    have h6 : ‖(t : ℂ)‖ ^ 2 = 1 := by
      have h7 := Complex.mul_conj (t : ℂ)
      rw [h4, Complex.normSq_eq_norm_sq] at h7
      exact_mod_cast h7.symm
    nlinarith [norm_nonneg (t : ℂ)]
  · intro ht
    have h1 : starRingEnd ℂ (t : ℂ) = ((t⁻¹ : ℂˣ) : ℂ) := by
      rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj ht]
    have h2 : starRingEnd ℂ ((t⁻¹ : ℂˣ) : ℂ) = (t : ℂ) := by
      rw [← h1, Complex.conj_conj]
    refine ⟨fun _ _ _ => rfl, fun X Y => ?_, ?_⟩
    · change dagger ((t : ℂ) • 𝟙 (X ⊗ Y)) = ((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (X ⊗ Y)
      rw [DaggerCategory.dagger_smul, DaggerCategory.dagger_id, h1]
    · change dagger (((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ C)) = (t : ℂ) • 𝟙 (𝟙_ C)
      rw [DaggerCategory.dagger_smul, DaggerCategory.dagger_id, h2]

end Scaled

section Module

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [DaggerCategory M] [MonoidalLeftAction C M]

/-- Over a unitary fusion category two of the laws follow from the others: a finite semisimple
module category with a dagger is a unitary module category as soon as every `f† ∘ f` is `g† ∘ g` for
an endomorphism `g`, the module product commutes with the daggers and the associativity constraints
are unitary. -/
theorem isUnitaryModuleCategory_of_dagger_actionAssocIso [IsModuleCategory ℂ C M]
    (h₀ : IsFiniteAbelian ℂ M ∧ IsSemisimple M) (h₁ : IsCStarPositive M)
    (h₂ : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g)
    (h₃ : ∀ (c c' : C) (m : M), dagger (αₗ c c' m).hom = (αₗ c c' m).inv) :
    IsUnitaryModuleCategory C M :=
  have := h₀.2
  { toIsModuleCategory := inferInstance
    finite_semisimple := h₀
    eq_zero_of_dagger_comp_self := eq_zero_of_dagger_comp_self_of_isCStarPositive h₁
    cstarPositive := h₁
    dagger_actionHom := h₂
    dagger_actionAssocIso := h₃
    dagger_actionUnitIso :=
      dagger_actionUnitIso_of_dagger_actionAssocIso IsUnitaryFusion.dagger_leftUnitor h₂ h₃ }

/-- The notion in Reutter's terms: a semisimple C*-category with finitely many simple objects, those
whose endomorphisms are the scalars, and a bilinear action on it that commutes with the daggers and
has unitary associativity constraints. -/
theorem isUnitaryModuleCategory_iff_isSemisimpleCStarCategory :
    IsUnitaryModuleCategory C M ↔ IsSemisimpleCStarCategory M ∧
      (∃ (n : ℕ) (S : Fin n → M), ∀ X : M, Function.Bijective (algebraMap ℂ (End X)) →
        ∃ i, Nonempty (X ≅ S i)) ∧
      ActionLinear ℂ C M ∧
      (∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
        dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g) ∧
      ∀ (c c' : C) (m : M), dagger (αₗ c c' m).hom = (αₗ c c' m).inv := by
  have : IsCStarFusion C := ⟨fun _ _ f => IsUnitaryFusion.exists_comp_dagger_eq f⟩
  constructor
  · intro h
    have : IsCStarModuleCategory C M := { h with }
    obtain ⟨n, S, -, hS⟩ := ComparisonTheorems.CStarModule.exists_scalar_simples C M
    exact ⟨Checks.CStarUnitAction.isSemisimpleCStarCategory C M, ⟨n, S, hS⟩, h.toActionLinear,
      h.dagger_actionHom, h.dagger_actionAssocIso⟩
  · rintro ⟨_, ⟨n, S, hS⟩, _, hd, ha⟩
    have := ComparisonTheorems.CStarModule.isCStarModuleCategory_of_isSemisimpleCStarCategory S hS hd ha
    infer_instance

variable [IsUnitaryModuleCategory C M]

/-- In a unitary module category the module product is bilinear on morphisms: it is additive
in each variable and commutes with multiplication by complex numbers in each variable. -/
theorem actionHom_bilinear {c c' : C} (f f' : c ⟶ c') {m m' : M} (g g' : m ⟶ m') (r : ℂ) :
    (f + f') ⊙ₗₘ g = f ⊙ₗₘ g + f' ⊙ₗₘ g ∧ f ⊙ₗₘ (g + g') = f ⊙ₗₘ g + f ⊙ₗₘ g' ∧
      (r • f) ⊙ₗₘ g = r • (f ⊙ₗₘ g) ∧ f ⊙ₗₘ (r • g) = r • (f ⊙ₗₘ g) :=
  ⟨ActionLinear.add_actionHom ℂ f f' g, ActionLinear.actionHom_add ℂ f g g',
    ActionLinear.smul_actionHom ℂ r f g, ActionLinear.actionHom_smul ℂ r f g⟩

/-- In a unitary module category a zero morphism of the acting category acts as zero, and the
acting objects send zero morphisms to zero. -/
theorem zero_actionHomLeft_actionHomRight_zero (c c' : C) (m m' : M) :
    (0 : c ⟶ c') ⊵ₗ m = 0 ∧ c ⊴ₗ (0 : m ⟶ m') = 0 :=
  ⟨ActionLinear.zero_actionHomLeft ℂ c c' m, ActionLinear.actionHomRight_zero ℂ c m m'⟩

include C in
/-- Positivity on the other side: `f ≫ f† = 0` only for `f = 0`. -/
theorem eq_zero_of_comp_dagger_self {m m' : M} (f : m ⟶ m') (h : f ≫ dagger f = 0) :
    f = 0 := by
  have h' : dagger (dagger f) ≫ dagger f = 0 := by rw [dagger_dagger, h]
  exact (DaggerCategory.dagger_eq_zero_iff f).1
    (IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C) (dagger f) h')

/-- The action of a morphism of `C` on an object of `M`, and of an object of `C` on a
morphism of `M`, commute with the daggers. -/
theorem dagger_actionHomLeft_actionHomRight {c c' : C} (f : c ⟶ c') {m m' : M} (g : m ⟶ m') :
    dagger (f ⊵ₗ m) = dagger f ⊵ₗ m ∧ dagger (c ⊴ₗ g) = c ⊴ₗ dagger g := by
  constructor
  · rw [← actionHom_id, IsUnitaryModuleCategory.dagger_actionHom, DaggerCategory.dagger_id,
      actionHom_id]
  · rw [← id_actionHom, IsUnitaryModuleCategory.dagger_actionHom, DaggerCategory.dagger_id,
      id_actionHom]

/-- Acting with a fixed object of `C` is a dagger functor of `M`, and acting on a fixed
object of `M` is a dagger functor from `C` to `M`. -/
theorem isDaggerFunctor_actionLeft_actionRight (c : C) (m : M) :
    IsDaggerFunctor (actionLeft M c) ∧ IsDaggerFunctor (actionRight C m) :=
  ⟨fun _ _ g => (dagger_actionHomLeft_actionHomRight (𝟙 c) g).2.symm,
    fun _ _ f => (dagger_actionHomLeft_actionHomRight f (𝟙 m)).1.symm⟩

/-- The constraints of the action are unitary: composed with their daggers they are
identities, and the daggers of their inverses are the constraints. -/
theorem constraints_unitary (c c' : C) (m : M) :
    (αₗ c c' m).hom ≫ dagger (αₗ c c' m).hom = 𝟙 _ ∧
      (λₗ[C] m).hom ≫ dagger (λₗ[C] m).hom = 𝟙 _ ∧
        dagger (αₗ c c' m).inv = (αₗ c c' m).hom ∧ dagger (λₗ[C] m).inv = (λₗ[C] m).hom := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsUnitaryModuleCategory.dagger_actionAssocIso, Iso.hom_inv_id]
  · rw [IsUnitaryModuleCategory.dagger_actionUnitIso, Iso.hom_inv_id]
  · exact DaggerCategory.dagger_inv_of_dagger_hom _
      (IsUnitaryModuleCategory.dagger_actionAssocIso c c' m)
  · exact DaggerCategory.dagger_inv_of_dagger_hom _
      (IsUnitaryModuleCategory.dagger_actionUnitIso (C := C) m)

include C in
/-- A unitary module category is a finite semisimple category: its spaces of morphisms are
finite dimensional, every object is semisimple, and finitely many simple objects represent all
simple objects up to isomorphism. -/
theorem finite_semisimple (m m' : M) :
    Module.Finite ℂ (m ⟶ m') ∧ IsSemisimpleObject m ∧
      ∃ (n : ℕ) (S : Fin n → M), (∀ i, Simple (S i)) ∧
        ∀ X : M, Simple X → ∃ i, Nonempty (X ≅ S i) :=
  have h := IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)
  ⟨h.1.finite_hom m m', h.2.isSemisimpleObject m, h.1.finite_simples⟩

/-- In a unitary module category the module product is exact in each variable: acting on a
fixed object of `M` and acting with a fixed object of `C` preserve finite limits and finite
colimits. -/
theorem exact_action (c : C) (m : M) :
    PreservesFiniteLimits (actionRight C m) ∧ PreservesFiniteColimits (actionRight C m) ∧
      PreservesFiniteLimits (actionLeft M c) ∧ PreservesFiniteColimits (actionLeft M c) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := ℂ) (C := C)
  exact ⟨IsModuleCategory.preservesFiniteLimits_actionRight (k := ℂ) m,
    IsModuleCategory.preservesFiniteColimits_actionRight (k := ℂ) m,
    preservesFiniteLimits_actionLeft M c, preservesFiniteColimits_actionLeft M c⟩

end Module

section Regular

open FurtherNotions (IsProperModuleCategory SignedCopies)

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

/-- A unitary fusion category is a unitary module category over itself, for the action by
tensor product on the left. -/
theorem isUnitaryModuleCategory_self : IsUnitaryModuleCategory C C :=
  { toIsModuleCategory := (isExactModuleCategory_self ℂ C).toIsModuleCategory
    finite_semisimple := ⟨inferInstance, inferInstance⟩
    eq_zero_of_dagger_comp_self := fun f hf => IsUnitaryFusion.eq_zero_of_dagger_comp_self f hf
    cstarPositive := fun _ _ f => IsUnitaryFusion.exists_comp_dagger_eq f
    dagger_actionHom := fun f g => IsUnitaryFusion.dagger_tensorHom f g
    dagger_actionAssocIso := fun X Y Z => IsUnitaryFusion.dagger_associator X Y Z
    dagger_actionUnitIso := fun X => IsUnitaryFusion.dagger_leftUnitor X }

variable (C) in
/-- Non-example. Two copies of a unitary fusion category, with the dagger multiplied by `-1` on the
morphisms from one copy to the other, satisfy all laws but one, also that `f† ∘ f = 0` only for
`f = 0`; but for the identity of the unit object from one copy to the other `f† ∘ f = -1`. -/
theorem not_isUnitaryModuleCategory_signedCopies :
    IsProperModuleCategory C (SignedCopies C) ∧ ¬ IsUnitaryModuleCategory C (SignedCopies C) :=
  ⟨SignedCopies.isProperModuleCategory C, fun h =>
    SignedCopies.not_isCStarPositive C h.cstarPositive⟩

end Regular

section Inert

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]

/-- A copy of a category `M`, to carry the trivial action of a monoidal category, in which
every object acts as the identity functor. -/
def Inert (M : Type u₂) : Type u₂ :=
  M

instance Inert.category : Category.{v₂} (Inert M) :=
  inferInstanceAs (Category.{v₂} M)

instance Inert.preadditive [Preadditive M] : Preadditive (Inert M) :=
  inferInstanceAs (Preadditive M)

instance Inert.linear [Preadditive M] [Linear ℂ M] : Linear ℂ (Inert M) :=
  inferInstanceAs (Linear ℂ M)

instance Inert.daggerCategory [Preadditive M] [Linear ℂ M] [DaggerCategory M] :
    DaggerCategory (Inert M) :=
  inferInstanceAs (DaggerCategory M)

/-- The trivial action of `C` on the copy of `M`: `c ⊙ m = m`, every morphism of `C` acts as
an identity, and the constraints are identities. -/
instance Inert.leftAction : MonoidalLeftAction C (Inert M) :=
  (trivialLeftAction C M : MonoidalLeftAction C M)

variable {C M} in
/-- The trivial action satisfies the three laws on daggers of a unitary module category: the
module product commutes with the daggers, and the constraints, being identities, are
unitary. -/
theorem inert_dagger_laws [Preadditive M] [Linear ℂ M] [DaggerCategory M] [Preadditive C]
    [Linear ℂ C] [DaggerCategory C] {c c' : C} (f : c ⟶ c') {m m' : Inert M} (g : m ⟶ m')
    (c₁ c₂ : C) (x : Inert M) :
    dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g ∧
      dagger (αₗ c₁ c₂ x).hom = (αₗ c₁ c₂ x).inv ∧ dagger (λₗ[C] x).hom = (λₗ[C] x).inv :=
  ⟨rfl, DaggerCategory.dagger_id x, DaggerCategory.dagger_id x⟩

/-- A unitary fusion category acting trivially on a copy of itself is not a unitary module
category: the dagger is positive and the laws on daggers hold, but the trivial action is not
additive in the acting variable, since a zero morphism of `C` acts as an identity. -/
theorem not_isUnitaryModuleCategory_inert [Preadditive C] [Linear ℂ C] [IsFusion ℂ C]
    [DaggerCategory C] [IsUnitaryFusion C] : ¬ IsUnitaryModuleCategory C (Inert C) := by
  intro h
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun h => by
    have h1 : algebraMap ℂ (End (𝟙_ C)) 1 = algebraMap ℂ (End (𝟙_ C)) 0 := by
      rw [map_one, map_zero]
      exact h
    exact one_ne_zero ((IsFusion.unit_end (k := ℂ) (C := C)).1 h1)
  exact h0 (ActionLinear.zero_actionHomLeft (M := Inert C) ℂ (𝟙_ C) (𝟙_ C) (𝟙_ C))

end Inert

section Restriction

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D]
  [MonoidalCategory D] [DaggerCategory D] (F : C ⥤ D) [F.Monoidal] (M : Type u₃)
  [Category.{v₃} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M] [MonoidalLeftAction D M]
  [IsFusion ℂ C] [IsUnitaryFusion C] [IsFusion ℂ D] [IsUnitaryFusion D]

/-- The restriction of a unitary module category along a linear unitary monoidal functor
between unitary fusion categories is a unitary module category, in which `c` acts on objects
as `F c`.  The restricted action lives on the copy `RestrictAlong F M` of `M`. -/
theorem isUnitaryModuleCategory_restricted [F.Additive] [F.Linear ℂ]
    (hF : IsUnitaryMonoidalFunctor F) [IsUnitaryModuleCategory D M] :
    IsUnitaryModuleCategory C (RestrictAlong F M) ∧
      ∀ (c : C) (m : RestrictAlong F M),
        c ⊙ₗ m = ((F.obj c ⊙ₗ (show M from m) : M) : RestrictAlong F M) := by
  refine ⟨?_, fun _ _ => rfl⟩
  have hM : IsFiniteAbelian ℂ M ∧ IsSemisimple M :=
    IsUnitaryModuleCategory.finite_semisimple (C := D)
  have h : ∀ {c c' : D} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g :=
    fun f g => IsUnitaryModuleCategory.dagger_actionHom f g
  have : IsLocallyFinite ℂ C := IsMultitensor.toIsLocallyFinite
  exact
    { toIsModuleCategory := isModuleCategory_of_isSemisimple ℂ C (RestrictAlong F M)
      finite_semisimple := hM
      eq_zero_of_dagger_comp_self := fun {m m'} f hf =>
        IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := D) (M := M) f hf
      cstarPositive := IsUnitaryModuleCategory.cstarPositive (C := D) (M := M)
      dagger_actionHom := fun f g => RestrictAlong.dagger_actionHom hF.1 h f g
      dagger_actionAssocIso := fun c c' m => RestrictAlong.dagger_actionAssocIso hF.2.1 h
        (fun c c' m => IsUnitaryModuleCategory.dagger_actionAssocIso c c' m) c c' m
      dagger_actionUnitIso := fun m => RestrictAlong.dagger_actionUnitIso hF.2.2 h
        (fun m => IsUnitaryModuleCategory.dagger_actionUnitIso (C := D) m) m }

end Restriction

section ScaledModule

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C]

attribute [local instance] scaledIdMonoidal

/-- A unitary fusion category `C` acting on itself through the identity functor with its
monoidal structure scaled by `t`: the module product is the tensor product, the associativity
constraint is the associator divided by `t` and the unit constraint is the left unitor
multiplied by `t`.  The dagger is positive and the module product commutes with the daggers
for every `t`, but this is a unitary module category exactly when `t` has absolute value
one. -/
theorem isUnitaryModuleCategory_restricted_scaledId_iff (t : ℂˣ) :
    IsUnitaryModuleCategory C (RestrictAlong (scaledId C t) C) ↔ ‖(t : ℂ)‖ = 1 := by
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun h => by
    have h1 : algebraMap ℂ (End (𝟙_ C)) 1 = algebraMap ℂ (End (𝟙_ C)) 0 := by
      rw [map_one, map_zero]
      exact h
    exact one_ne_zero ((IsFusion.unit_end (k := ℂ) (C := C)).1 h1)
  constructor
  · intro h
    have h1 := h.dagger_actionUnitIso (𝟙_ C)
    change dagger (C := C) (((t : ℂ) • 𝟙 (𝟙_ C)) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) =
      (λ_ (𝟙_ C)).inv ≫ (((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ C)) ▷ 𝟙_ C at h1
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      DaggerCategory.dagger_smul, IsUnitaryFusion.dagger_leftUnitor] at h1
    have h4 : (starRingEnd ℂ (t : ℂ) - ((t⁻¹ : ℂˣ) : ℂ)) • (λ_ (𝟙_ C)).inv = 0 := by
      rw [sub_smul, h1, sub_self]
    have h5 : (λ_ (𝟙_ C)).inv ≠ 0 := fun h => by
      apply h0
      rw [← Iso.inv_hom_id (λ_ (𝟙_ C)), h, Limits.zero_comp]
    have h6 : starRingEnd ℂ (t : ℂ) = ((t⁻¹ : ℂˣ) : ℂ) :=
      sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right h5)
    have h7 : (t : ℂ) * starRingEnd ℂ (t : ℂ) = 1 := by
      rw [h6, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h8 : ‖(t : ℂ)‖ ^ 2 = 1 := by
      have h9 := Complex.mul_conj (t : ℂ)
      rw [h7, Complex.normSq_eq_norm_sq] at h9
      exact_mod_cast h9.symm
    nlinarith [norm_nonneg (t : ℂ)]
  · intro ht
    have := isUnitaryModuleCategory_self (C := C)
    have : (scaledId C t).Additive := inferInstanceAs (𝟭 C).Additive
    have : (scaledId C t).Linear ℂ := inferInstanceAs ((𝟭 C).Linear ℂ)
    exact (isUnitaryModuleCategory_restricted (scaledId C t) C
      ((isUnitaryMonoidalFunctor_scaledId_iff C h0 t).2 ht)).1

end ScaledModule

section VecG

open VecG groupCohomology

variable {G : Type} [Group G] {ω : mulCocycles₃ G ℂˣ} {H : Type} [Group H]
  {ωH : mulCocycles₃ H ℂˣ}

/-- In the matrix model of graded vector spaces over `ℂ` the dagger is the conjugate
transpose: a functor between two matrix models is a dagger functor exactly when it sends
morphisms with conjugate transpose matrices to morphisms with conjugate transpose
matrices. -/
theorem isDaggerFunctor_vecG_iff (F : VecG ℂ ωH ⥤ VecG ℂ ω) :
    IsDaggerFunctor F ↔ ∀ (X Y : VecG ℂ ωH) (f : X ⟶ Y) (g : Y ⟶ X),
      mat g = (mat f).conjTranspose → mat (F.map g) = (mat (F.map f)).conjTranspose := by
  constructor
  · intro hF X Y f g hg
    have h1 : g = dagger f := mat_injective hg
    rw [h1, hF f]
    rfl
  · intro h X Y f
    exact mat_injective (h X Y f (dagger f) rfl)

/-- Change of group along a homomorphism of groups compatible with the 3-cocycles, which
relabels the degrees of the basis vectors and does not change matrices, is a dagger
functor. -/
theorem isDaggerFunctor_pushforward (φ : CocycleHom ωH ω) :
    IsDaggerFunctor (pushforward φ) ∧
      ∀ (X Y : VecG ℂ ωH) (f : X ⟶ Y) (i : X.ι) (j : Y.ι),
        ((pushforward φ).obj X).deg i = φ.toMonoidHom (X.deg i) ∧
          mat ((pushforward φ).map f) i j = mat f i j :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- Change of group along a homomorphism of groups compatible with the 3-cocycles, for
instance the inclusion of a subgroup with the restricted cocycle, is a unitary monoidal
functor. -/
theorem isUnitaryMonoidalFunctor_pushforward (φ : CocycleHom ωH ω) :
    IsUnitaryMonoidalFunctor (pushforward φ) := by
  refine ⟨(isDaggerFunctor_pushforward φ).1, fun X Y => ?_, ?_⟩
  · change adjoint (pushμ φ X Y).hom = (pushμ φ X Y).inv
    rw [pushμ_hom_eq, adjoint_mono, pushμ, monoIso_inv]
    exact mono_congr (fun _ => rfl) (fun _ => by simp)
  · change adjoint (pushε φ).hom = (pushε φ).inv
    rw [pushε_hom_eq, adjoint_mono, pushε, monoIso_inv]
    exact mono_congr (fun _ => rfl) (fun _ => by simp)

attribute [local instance] scaledIdMonoidal

/-- On the matrix model, the identity functor with its monoidal structure scaled by the
imaginary unit is a unitary monoidal functor. -/
theorem isUnitaryMonoidalFunctor_scaledId_I :
    IsUnitaryMonoidalFunctor (scaledId (VecG ℂ ω) (Units.mk0 Complex.I Complex.I_ne_zero)) := by
  refine (isUnitaryMonoidalFunctor_scaledId_iff (VecG ℂ ω) (fun h => ?_) _).2 Complex.norm_I
  have h1 := congrArg (fun f => mat f PUnit.unit PUnit.unit) h
  exact one_ne_zero ((mat_id_apply_self (𝟙_ (VecG ℂ ω)) PUnit.unit).symm.trans h1)

/-- On the matrix model, the identity functor with its monoidal structure scaled by `2` is a
monoidal dagger functor that is not a unitary monoidal functor. -/
theorem not_isUnitaryMonoidalFunctor_scaledId_two :
    IsDaggerFunctor (scaledId (VecG ℂ ω) (Units.mk0 2 two_ne_zero)) ∧
      ¬ IsUnitaryMonoidalFunctor (scaledId (VecG ℂ ω) (Units.mk0 2 two_ne_zero)) := by
  refine ⟨fun _ _ _ => rfl, fun hF => ?_⟩
  have h2 := (isUnitaryMonoidalFunctor_scaledId_iff (VecG ℂ ω) (fun h => ?_) _).1 hF
  · rw [Units.val_mk0] at h2
    norm_num at h2
  · have h1 := congrArg (fun f => mat f PUnit.unit PUnit.unit) h
    exact one_ne_zero ((mat_id_apply_self (𝟙_ (VecG ℂ ω)) PUnit.unit).symm.trans h1)

/-- For a finite group and a 3-cocycle with values of absolute value one, the matrix model of
graded vector spaces over `ℂ` is a unitary fusion category, and a unitary module category over
itself. -/
theorem isUnitaryModuleCategory_vecG [Finite G] [IsUnitaryCocycle ω] :
    IsUnitaryModuleCategory (VecG ℂ ω) (VecG ℂ ω) :=
  isUnitaryModuleCategory_self

/-- For a homomorphism of finite groups `H → G` compatible with the 3-cocycles, which have
values of absolute value one, graded vector spaces over `G` form a unitary module category
over graded vector spaces over `H`, which act through change of group. -/
theorem isUnitaryModuleCategory_pushforward [Finite G] [Finite H] [IsUnitaryCocycle ω]
    [IsUnitaryCocycle ωH] (φ : CocycleHom ωH ω) :
    IsUnitaryModuleCategory (VecG ℂ ωH) (RestrictAlong (pushforward φ) (VecG ℂ ω)) :=
  have := isUnitaryModuleCategory_self (C := VecG ℂ ω)
  (isUnitaryModuleCategory_restricted (pushforward φ) (VecG ℂ ω)
    (isUnitaryMonoidalFunctor_pushforward φ)).1

/-- Non-example.  Graded vector spaces over an infinite group, on which graded vector spaces
over a finite group act through change of group, are not a unitary module category: their
simple objects, one for every element of the group, fall into infinitely many classes. -/
theorem not_isUnitaryModuleCategory_pushforward_of_infinite [Infinite G] [Finite H]
    [IsUnitaryCocycle ωH] (φ : CocycleHom ωH ω) :
    ¬ IsUnitaryModuleCategory (VecG ℂ ωH) (RestrictAlong (pushforward φ) (VecG ℂ ω)) := by
  intro h
  obtain ⟨n, S, -, hS⟩ := h.finite_semisimple.1.finite_simples
  have key : ∀ g : G, ∃ i, Nonempty
      ((single ℂ ω g : RestrictAlong (pushforward φ) (VecG ℂ ω)) ≅ S i) := fun g =>
    hS _ (single_simple (k := ℂ) (ω := ω) g)
  choose f hf using key
  refine not_injective_infinite_finite f fun g g' hgg' => ?_
  obtain ⟨e⟩ := hf g
  obtain ⟨e'⟩ := hf g'
  rw [hgg'] at e
  exact single_iso_iff.1 ⟨(e ≪≫ e'.symm : single ℂ ω g ≅ single ℂ ω g')⟩

/-- Graded vector spaces acting on themselves through the identity functor with its monoidal
structure scaled by `2`, so that the associativity constraint is half the associator and the
unit constraint twice the left unitor, do not form a unitary module category. -/
theorem not_isUnitaryModuleCategory_restricted_scaledId_two [Finite G] [IsUnitaryCocycle ω] :
    ¬ IsUnitaryModuleCategory (VecG ℂ ω)
      (RestrictAlong (scaledId (VecG ℂ ω) (Units.mk0 2 two_ne_zero)) (VecG ℂ ω)) := by
  intro h
  have h2 := (isUnitaryModuleCategory_restricted_scaledId_iff (VecG ℂ ω) _).1 h
  rw [Units.val_mk0] at h2
  norm_num at h2

/-- Two copies of the graded vector spaces over `ℂ` with the signed dagger are not a unitary module
category. -/
theorem not_isUnitaryModuleCategory_signedCopies_vecG [Finite G] [IsUnitaryCocycle ω] :
    ¬ IsUnitaryModuleCategory (VecG ℂ ω) (FurtherNotions.SignedCopies (VecG ℂ ω)) :=
  (not_isUnitaryModuleCategory_signedCopies (VecG ℂ ω)).2

/-- Graded vector spaces over `ℂ` acting trivially on a copy of themselves do not form a
unitary module category: the trivial action is not bilinear on morphisms. -/
theorem not_isUnitaryModuleCategory_inert_vecG [Finite G] [IsUnitaryCocycle ω] :
    ¬ IsUnitaryModuleCategory (VecG ℂ ω) (Inert (VecG ℂ ω)) :=
  not_isUnitaryModuleCategory_inert (VecG ℂ ω)

/-! ### The weighted inner products -/

/-- A copy of the matrix model of graded vector spaces over `ℂ`, to carry the weighted
dagger: the inner product of every object `X` is the standard one multiplied by
`dim X + 1`. -/
def Weighted (ω : mulCocycles₃ G ℂˣ) : Type 1 :=
  VecG ℂ ω

instance Weighted.category : Category.{0} (Weighted ω) :=
  inferInstanceAs (Category.{0} (VecG ℂ ω))

instance Weighted.preadditive : Preadditive (Weighted ω) :=
  inferInstanceAs (Preadditive (VecG ℂ ω))

instance Weighted.linear : Linear ℂ (Weighted ω) :=
  inferInstanceAs (Linear ℂ (VecG ℂ ω))

/-- The matrix model acts on its copy by the tensor product on the left. -/
instance Weighted.leftAction : MonoidalLeftAction (VecG ℂ ω) (Weighted ω) :=
  inferInstanceAs (MonoidalLeftAction (VecG ℂ ω) (VecG ℂ ω))

/-- The weighted adjoint of a morphism `X ⟶ Y` of the matrix model: its dagger, the conjugate
transpose, multiplied by `(dim Y + 1) / (dim X + 1)`.  It is the adjoint for the inner
products multiplied by `dim X + 1`. -/
noncomputable def weightedDagger {X Y : VecG ℂ ω} (f : X ⟶ Y) : Y ⟶ X :=
  (((Fintype.card Y.ι + 1 : ℝ) / (Fintype.card X.ι + 1) : ℝ) : ℂ) • dagger f

/-- The weighted dagger of the copy of the matrix model: the weighted adjoint. -/
noncomputable instance Weighted.daggerCategory : DaggerCategory (Weighted ω) where
  dagger {X Y} :=
    { toFun := weightedDagger (X := X) (Y := Y)
      map_add' := VecG.weightedAdjoint_add
      map_smul' := VecG.weightedAdjoint_smul }
  dagger_comp := VecG.weightedAdjoint_comp
  dagger_dagger := VecG.weightedAdjoint_weightedAdjoint

/-- The identity on objects and on morphisms, as a functor from the matrix model with the
conjugate transpose to its copy with the weighted dagger. -/
def toWeighted (ω : mulCocycles₃ G ℂˣ) : VecG ℂ ω ⥤ Weighted ω where
  obj X := X
  map f := f

/-- The identity functor from the matrix model with the conjugate transpose to the matrix
model with the weighted dagger is not a dagger functor, although it is the identity on
objects and morphisms and respects the daggers of endomorphisms. -/
theorem not_isDaggerFunctor_toWeighted : ¬ IsDaggerFunctor (toWeighted ω) := by
  intro h
  have h1 := congrArg (fun f => mat f (0 : Fin 2) PUnit.unit) (h (unitDiag (ω := ω)))
  change star (mat (unitDiag (ω := ω)) PUnit.unit (0 : Fin 2)) =
    mat (VecG.weightedAdjoint (unitDiag (ω := ω))) (0 : Fin 2) PUnit.unit at h1
  rw [mat_weightedAdjoint_apply, mat_unitDiag, weight_unit, weight_unitSum] at h1
  norm_num at h1

/-- The copy of the matrix model with the weighted dagger has the tensor product of the matrix
model. -/
instance Weighted.monoidalCategory : MonoidalCategory (Weighted ω) :=
  inferInstanceAs (MonoidalCategory (VecG ℂ ω))

/-- The identity functor from the matrix model to its copy with the weighted dagger is
monoidal, with identities as structure maps. -/
instance toWeighted.monoidal : (toWeighted ω).Monoidal :=
  inferInstanceAs (𝟭 (VecG ℂ ω)).Monoidal

/-- The identity functor from the matrix model with the conjugate transpose to the matrix
model with the weighted dagger is a monoidal functor whose structure maps, identities, are
unitary; it is not a unitary monoidal functor, because it is not a dagger functor. -/
theorem not_isUnitaryMonoidalFunctor_toWeighted :
    (∀ X Y : VecG ℂ ω, dagger (Functor.LaxMonoidal.μ (toWeighted ω) X Y) =
        Functor.OplaxMonoidal.δ (toWeighted ω) X Y) ∧
      dagger (Functor.LaxMonoidal.ε (toWeighted ω)) = Functor.OplaxMonoidal.η (toWeighted ω) ∧
        ¬ IsUnitaryMonoidalFunctor (toWeighted ω) := by
  refine ⟨fun X Y => ?_, ?_, fun h => not_isDaggerFunctor_toWeighted h.1⟩
  · change VecG.weightedAdjoint (𝟙 (X ⊗ Y)) = 𝟙 (X ⊗ Y)
    rw [VecG.weightedAdjoint_eq_adjoint (Equiv.refl _)]
    exact DaggerCategory.dagger_id (X ⊗ Y)
  · change VecG.weightedAdjoint (𝟙 (𝟙_ (VecG ℂ ω))) = 𝟙 (𝟙_ (VecG ℂ ω))
    rw [VecG.weightedAdjoint_eq_adjoint (Equiv.refl _)]
    exact DaggerCategory.dagger_id (𝟙_ (VecG ℂ ω))

/-- The matrix model of graded vector spaces with the weighted dagger is not a unitary module
category over the matrix model with the conjugate transpose: its dagger is positive and the
constraints of the action are unitary, but the action does not commute with the daggers. -/
theorem not_isUnitaryModuleCategory_weighted [Finite G] [IsUnitaryCocycle ω] :
    ¬ IsUnitaryModuleCategory (VecG ℂ ω) (Weighted ω) := by
  intro h
  let g : (𝟙_ (VecG ℂ ω) : Weighted ω) ⟶ (unitSum : VecG ℂ ω) := unitDiag (ω := ω)
  have h0 := h.dagger_actionHom (unitDiag (ω := ω)) g
  have h1 := congrArg (fun f => mat f ((0 : Fin 2), (0 : Fin 2)) (PUnit.unit, PUnit.unit)) h0
  change mat (VecG.weightedAdjoint (unitDiag (ω := ω) ⊗ₘ unitDiag (ω := ω)))
      ((0 : Fin 2), (0 : Fin 2)) (PUnit.unit, PUnit.unit) =
    mat (adjoint (unitDiag (ω := ω)) ⊗ₘ VecG.weightedAdjoint (unitDiag (ω := ω)))
      ((0 : Fin 2), (0 : Fin 2)) (PUnit.unit, PUnit.unit) at h1
  rw [mat_weightedAdjoint_apply, mat_tensorHom, mat_tensorHom, mat_weightedAdjoint_apply,
    mat_adjoint_apply, mat_unitDiag, weight_unit_tensor_unit, weight_unitSum_tensor_unitSum,
    weight_unit, weight_unitSum] at h1
  norm_num at h1

end VecG

section Coboundary

open VecG groupCohomology

/-- Vector spaces graded by the group of signs. -/
abbrev Signs : Type 1 := VecG ℂ (1 : mulCocycles₃ ℤˣ ℂˣ)

/-- The scalars `1` in degree `1` and `2` in degree `-1`, a natural automorphism of the identity
functor. -/
noncomputable def degreeTwo : 𝟭 Signs ≅ 𝟭 Signs :=
  NatIso.ofComponents
    (fun X => monoIso (Equiv.refl X.ι) (Obj.DegPreserving.refl X)
      (fun i => if X.deg i = 1 then 1 else Units.mk0 2 two_ne_zero))
    (fun {X Y} f => by
      apply VecG.hom_ext
      intro i j
      change mat (f ≫ mono (Equiv.refl Y.ι) (Obj.DegPreserving.refl Y)
          (fun i => ((if Y.deg i = 1 then 1 else Units.mk0 2 two_ne_zero : ℂˣ) : ℂ))) i j =
        mat (mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X)
          (fun i => ((if X.deg i = 1 then 1 else Units.mk0 2 two_ne_zero : ℂˣ) : ℂ)) ≫ f) i j
      rw [mat_comp_mono, mat_mono_comp]
      by_cases h : X.deg i = Y.deg j
      · rw [h]; exact mul_comm _ _
      · simp [mat_eq_zero f h])

/-- The identity functor, to carry the monoidal structure moved along `degreeTwo`. -/
def cobId : Signs ⥤ Signs :=
  𝟭 Signs

/-- The structure maps of the identity moved along `degreeTwo`. -/
@[reducible]
noncomputable def cobIdMonoidal : cobId.Monoidal :=
  Functor.Monoidal.transport (F := 𝟭 Signs) degreeTwo

attribute [local instance] cobIdMonoidal

/-- Non-example. With the structure maps moved along the scalars `1` and `2` the unit constraint is
still unitary, but the associativity constraint at two odd lines is multiplication by `4`. -/
theorem not_isUnitaryModuleCategory_cobId :
    ¬ IsUnitaryModuleCategory Signs (RestrictAlong cobId Signs) := by
  intro h
  let s : Signs := single ℂ (1 : mulCocycles₃ ℤˣ ℂˣ) (-1 : ℤˣ)
  have h0 := h.dagger_actionAssocIso s s (𝟙_ Signs)
  let x : Signs := 𝟙_ Signs
  change adjoint (Functor.OplaxMonoidal.δ cobId s s ▷ x ≫ (α_ s s x).hom) =
    (α_ s s x).inv ≫ Functor.LaxMonoidal.μ cobId s s ▷ x at h0
  have hδ : Functor.OplaxMonoidal.δ cobId s s =
      degreeTwo.inv.app (s ⊗ s) ≫ 𝟙 _ ≫ (degreeTwo.hom.app s ⊗ₘ degreeTwo.hom.app s) :=
    Functor.Monoidal.transport_δ (F := 𝟭 Signs) degreeTwo s s
  have hμ : Functor.LaxMonoidal.μ cobId s s =
      (degreeTwo.inv.app s ⊗ₘ degreeTwo.inv.app s) ≫ 𝟙 _ ≫ degreeTwo.hom.app (s ⊗ s) :=
    Functor.Monoidal.transport_μ (F := 𝟭 Signs) degreeTwo s s
  have h1 := congrArg (fun f => mat f (PUnit.unit, (PUnit.unit, PUnit.unit))
    ((PUnit.unit, PUnit.unit), PUnit.unit)) h0
  rw [hδ, hμ] at h1
  simp only [Category.id_comp] at h1
  erw [mat_adjoint_apply, mat_comp_mono, mat_whiskerRight, mat_mono_comp, mat_mono_comp,
    mat_whiskerRight] at h1
  have hu : mat (degreeTwo.hom.app s) PUnit.unit PUnit.unit = (2 : ℂ) := by
    change mat (mono (Equiv.refl s.ι) (Obj.DegPreserving.refl s) _) PUnit.unit PUnit.unit = _
    erw [mat_mono_apply, if_pos rfl]
    rfl
  have hv : mat (degreeTwo.inv.app s) PUnit.unit PUnit.unit = (2 : ℂ)⁻¹ := by
    change mat (mono (Equiv.refl s.ι).symm (Obj.DegPreserving.refl s).symm _) PUnit.unit
      PUnit.unit = _
    erw [mat_mono_apply, if_pos rfl]
    rfl
  erw [if_pos rfl, if_pos rfl, mat_tensorHom, mat_comp_mono, mat_tensorHom, hu, hv] at h1
  change star ((((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) * (2 * 2) * ((1 : ℂˣ) : ℂ)) =
    (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) * (2⁻¹ * 2⁻¹ * ((1 : ℂˣ) : ℂ)) at h1
  norm_num [Complex.ext_iff] at h1
  all_goals exact fun _ => rfl

/-- Non-example. With these structure maps the map of the unit is unitary and the identity commutes
with the daggers, but the tensor structure map at two odd lines is multiplication by `1 / 4`, so
the functor is not unitary monoidal. -/
theorem not_isUnitaryMonoidalFunctor_cobId : ¬ IsUnitaryMonoidalFunctor cobId := by
  intro h
  let s : Signs := single ℂ (1 : mulCocycles₃ ℤˣ ℂˣ) (-1 : ℤˣ)
  have h0 := h.2.1 s s
  change adjoint (Functor.LaxMonoidal.μ cobId s s) = Functor.OplaxMonoidal.δ cobId s s at h0
  have hδ : Functor.OplaxMonoidal.δ cobId s s =
      degreeTwo.inv.app (s ⊗ s) ≫ 𝟙 _ ≫ (degreeTwo.hom.app s ⊗ₘ degreeTwo.hom.app s) :=
    Functor.Monoidal.transport_δ (F := 𝟭 Signs) degreeTwo s s
  have hμ : Functor.LaxMonoidal.μ cobId s s =
      (degreeTwo.inv.app s ⊗ₘ degreeTwo.inv.app s) ≫ 𝟙 _ ≫ degreeTwo.hom.app (s ⊗ s) :=
    Functor.Monoidal.transport_μ (F := 𝟭 Signs) degreeTwo s s
  have hu : mat (degreeTwo.hom.app s) PUnit.unit PUnit.unit = (2 : ℂ) := by
    change mat (mono (Equiv.refl s.ι) (Obj.DegPreserving.refl s) _) PUnit.unit PUnit.unit = _
    erw [mat_mono_apply, if_pos rfl]
    rfl
  have hv : mat (degreeTwo.inv.app s) PUnit.unit PUnit.unit = (2 : ℂ)⁻¹ := by
    change mat (mono (Equiv.refl s.ι).symm (Obj.DegPreserving.refl s).symm _) PUnit.unit
      PUnit.unit = _
    erw [mat_mono_apply, if_pos rfl]
    rfl
  have h1 := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h0
  rw [hδ, hμ] at h1
  simp only [Category.id_comp] at h1
  erw [mat_adjoint_apply, mat_comp_mono, mat_mono_comp, mat_tensorHom, mat_tensorHom, hu, hv] at h1
  change star ((2⁻¹ * 2⁻¹ : ℂ) * ((1 : ℂˣ) : ℂ)) = (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) * (2 * 2) at h1
  norm_num [Complex.ext_iff] at h1
  all_goals exact fun _ => rfl

end Coboundary

section Krein

attribute [local instance] KreinSpace.indefiniteDagger KreinSpace.definiteDagger
  KreinSpace.isUnitaryFusion_definite

/-- Positivity is not a consequence of the other laws: finite-dimensional Hilbert spaces act on
Kreĭn spaces by the tensor product, compatibly with the adjoints and with unitary constraints,
but the adjoint for the indefinite forms is not positive. -/
theorem not_isUnitaryModuleCategory_krein :
    ¬ IsUnitaryModuleCategory KreinSpace.definite.FullSubcategory
      (RestrictAlong KreinSpace.definite.ι KreinSpace) := by
  intro h
  obtain ⟨X, Y, f, hf, hne⟩ := KreinSpace.exists_kreinAdjoint_comp_self_eq_zero_and_ne_zero
  exact hne (h.eq_zero_of_dagger_comp_self (m := X) (m' := Y) f hf)

end Krein

end TensorCat.UnitaryModuleSanity
