import Canon.CategoryTheory.Monoidal.TensorCategory.SplittingAlgebra
import Mathlib.CategoryTheory.Monoidal.Internal.Module

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Opposite

namespace QT.Witnesses.CategoryTheory.Monoidal.TensorCategory.SplittingAlgebra

section Yoneda

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

set_option backward.defeqAttrib.useBackward true in
attribute [local simp] types_tensorObj_def types_tensorUnit_def in
/-- `Hom(-, A)` is lax monoidal for a monoid object `A`: `(f, g) ↦ (f ⊗ g) ≫ μ`,
unit `η`. -/
@[instance_reducible]
def yonedaMonLaxMonoidal (A : C) [MonObj A] : (yoneda.obj A).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom
    (ε := ↾fun _ ↦ (MonObj.one : 𝟙_ C ⟶ A))
    (μ := fun X Y ↦ ↾fun p ↦ (p.1 ⊗ₘ p.2) ≫ MonObj.mul)
    (μ_natural := fun f g => by
      ext ⟨a, b⟩
      simp [tensorHom_comp_tensorHom_assoc])
    (associativity := fun X Y Z => by
      ext ⟨⟨a, b⟩, c⟩
      simp only [yoneda_obj_obj, yoneda_obj_map] at a b c ⊢
      have h1 : ((a ⊗ₘ b) ≫ MonObj.mul ⊗ₘ c) = ((a ⊗ₘ b) ⊗ₘ c) ≫ (MonObj.mul ▷ A) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      have h2 : (a ⊗ₘ (b ⊗ₘ c) ≫ MonObj.mul) = (a ⊗ₘ (b ⊗ₘ c)) ≫ (A ◁ MonObj.mul) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      simp
      rw [Iso.inv_comp_eq, h1, h2, Category.assoc, MonObj.mul_assoc, associator_naturality_assoc,
        Category.assoc])
    (left_unitality := fun X => by
      ext ⟨⟨⟩, a⟩
      simp)
    (right_unitality := fun X => by
      ext ⟨a, ⟨⟩⟩
      simp)

/-- The algebra `Hom(-, A)` in `C` of a commutative monoid object `A` of `C` with some
nonzero `Hom(X, A)`. -/
def commIndAlgebraOfCommMonObj (A : C) [MonObj A] [IsCommMonObj A]
    (h : ∃ X : C, Nontrivial (X ⟶ A)) : CommIndAlgebra C where
  obj := yoneda.obj A
  isIndObject := Limits.isIndObject_yoneda A
  laxMonoidal := yonedaMonLaxMonoidal A
  braided X Y := by
    ext ⟨a, b⟩
    change (β_ Y.unop X.unop).hom ≫ (a ⊗ₘ b) ≫ MonObj.mul = (b ⊗ₘ a) ≫ MonObj.mul
    rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]
  nontrivial := h

/-- A morphism `f : A → B` of commutative monoid objects of `C` makes the algebra
`Hom(-, B)` an `Hom(-, A)`-algebra, with unit homomorphism postcomposition with `f`. -/
def algebraOfMonHom (A B : C) [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (hA : ∃ X : C, Nontrivial (X ⟶ A)) (hB : ∃ X : C, Nontrivial (X ⟶ B)) (f : A ⟶ B)
    [IsMonHom f] : (commIndAlgebraOfCommMonObj A hA).Algebra where
  toCommIndAlgebra := commIndAlgebraOfCommMonObj B hB
  algebraMap := yoneda.map f
  isMonoidal :=
    { unit := by
        ext ⟨⟩
        change (MonObj.one : 𝟙_ C ⟶ A) ≫ f = MonObj.one
        exact IsMonHom.one_hom f
      tensor X Y := by
        ext ⟨a, b⟩
        change unop X ⟶ A at a
        change unop Y ⟶ A at b
        change ((a ⊗ₘ b) ≫ MonObj.mul) ≫ f = ((a ≫ f) ⊗ₘ (b ≫ f)) ≫ MonObj.mul
        rw [Category.assoc, IsMonHom.mul_hom f, tensorHom_comp_tensorHom_assoc] }

end Yoneda

section Extension

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The regular module of an algebra `B` in `C`, `B` acting on itself by
multiplication (the free `B`-module of rank one). -/
def regularMod (B : CommIndAlgebra C) : B.Mod where
  obj := B.obj
  isIndObject := B.isIndObject
  act := Functor.LaxMonoidal.μ B.obj
  act_natural_left := Functor.LaxMonoidal.μ_natural_left B.obj
  act_natural_right := fun X _ _ g => Functor.LaxMonoidal.μ_natural_right B.obj X g
  act_assoc := Functor.LaxMonoidal.associativity B.obj
  act_unit := Functor.LaxMonoidal.right_unitality B.obj

variable {A : CommIndAlgebra C} (B : A.Algebra)

/-- The morphism of ind-objects `B → N`, `b ↦ n₀ · b`, of a `B`-module `N` and an element
`n₀ ∈ N(𝟙)`. -/
def actOn (N : B.toCommIndAlgebra.Mod) (n₀ : N.obj.obj (𝟙_ Cᵒᵖ)) : B.obj ⟶ N.obj where
  app Y := ↾fun b => N.obj.map (λ_ Y).hom (N.act (𝟙_ Cᵒᵖ) Y (n₀, b))
  naturality Y Y' f := by
    ext b
    have h := types_congr_hom (N.act_natural_right (𝟙_ Cᵒᵖ) f) (n₀, b)
    change N.obj.map (λ_ Y').hom (N.act (𝟙_ Cᵒᵖ) Y' (n₀, B.obj.map f b)) =
      N.obj.map f (N.obj.map (λ_ Y).hom (N.act (𝟙_ Cᵒᵖ) Y (n₀, b)))
    change N.act (𝟙_ Cᵒᵖ) Y' (n₀, B.obj.map f b) =
      N.obj.map (𝟙_ Cᵒᵖ ◁ f) (N.act (𝟙_ Cᵒᵖ) Y (n₀, b)) at h
    rw [h, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      leftUnitor_naturality]

/-- `b ↦ n₀ · b` is a morphism of `B`-modules from the regular module. -/
def actOnHom (N : B.toCommIndAlgebra.Mod) (n₀ : N.obj.obj (𝟙_ Cᵒᵖ)) :
    CommIndAlgebra.Mod.Hom (regularMod B.toCommIndAlgebra) N where
  hom := actOn B N n₀
  comm X Y := by
    ext ⟨b, b'⟩
    have h := types_congr_hom (N.act_assoc (𝟙_ Cᵒᵖ) X Y) ((n₀, b), b')
    have h' := types_congr_hom (N.act_natural_left (λ_ X).hom Y) (N.act (𝟙_ Cᵒᵖ) X (n₀, b), b')
    change N.obj.map (α_ (𝟙_ Cᵒᵖ) X Y).hom (N.act (𝟙_ Cᵒᵖ ⊗ X) Y (N.act (𝟙_ Cᵒᵖ) X (n₀, b), b'))
      = N.act (𝟙_ Cᵒᵖ) (X ⊗ Y) (n₀, Functor.LaxMonoidal.μ B.obj X Y (b, b')) at h
    change N.act X Y (N.obj.map (λ_ X).hom (N.act (𝟙_ Cᵒᵖ) X (n₀, b)), b') =
      N.obj.map ((λ_ X).hom ▷ Y) (N.act (𝟙_ Cᵒᵖ ⊗ X) Y (N.act (𝟙_ Cᵒᵖ) X (n₀, b), b')) at h'
    change N.obj.map (λ_ (X ⊗ Y)).hom
        (N.act (𝟙_ Cᵒᵖ) (X ⊗ Y) (n₀, Functor.LaxMonoidal.μ B.obj X Y (b, b'))) =
      N.act X Y (N.obj.map (λ_ X).hom (N.act (𝟙_ Cᵒᵖ) X (n₀, b)), b')
    rw [h', ← h, ← Functor.map_comp_apply, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]

/-- For every `A`-algebra `B`, the regular `B`-module is the extension of scalars of the
regular `A`-module along `B`, `A ⊗_A B = B`, with unit the unit homomorphism `A → B`. -/
def extensionOfRegular : CommIndAlgebra.ExtensionOfScalars B (regularMod A) where
  obj := regularMod B.toCommIndAlgebra
  unit := B.algebraMap
  isLinear X Y := NatTrans.IsMonoidal.tensor (τ := B.algebraMap) X Y
  universal N g hg := by
    let n₀ : N.obj.obj (𝟙_ Cᵒᵖ) := g.app (𝟙_ Cᵒᵖ) (Functor.LaxMonoidal.ε A.obj PUnit.unit)
    refine ⟨actOnHom B N n₀, ?_, fun h hh => ?_⟩
    · ext Y a
      have h1 := types_congr_hom (hg (𝟙_ Cᵒᵖ) Y) (Functor.LaxMonoidal.ε A.obj PUnit.unit, a)
      have h2 := types_congr_hom (Functor.LaxMonoidal.left_unitality A.obj Y) (PUnit.unit, a)
      change g.app (𝟙_ Cᵒᵖ ⊗ Y)
          (Functor.LaxMonoidal.μ A.obj (𝟙_ Cᵒᵖ) Y (Functor.LaxMonoidal.ε A.obj PUnit.unit, a)) =
        N.act (𝟙_ Cᵒᵖ) Y (n₀, B.algebraMap.app Y a) at h1
      change a = A.obj.map (λ_ Y).hom
        (Functor.LaxMonoidal.μ A.obj (𝟙_ Cᵒᵖ) Y (Functor.LaxMonoidal.ε A.obj PUnit.unit, a)) at h2
      change N.obj.map (λ_ Y).hom (N.act (𝟙_ Cᵒᵖ) Y (n₀, B.algebraMap.app Y a)) = g.app Y a
      rw [← h1]
      exact (NatTrans.naturality_apply g (λ_ Y).hom _).symm.trans (congrArg _ h2.symm)
    · apply CommIndAlgebra.Mod.Hom.ext
      ext Y b
      have h1 := types_congr_hom (h.comm (𝟙_ Cᵒᵖ) Y) (Functor.LaxMonoidal.ε B.obj PUnit.unit, b)
      have h2 := types_congr_hom (Functor.LaxMonoidal.left_unitality B.obj Y) (PUnit.unit, b)
      have h3 := types_congr_hom (NatTrans.congr_app hh (𝟙_ Cᵒᵖ))
        (Functor.LaxMonoidal.ε A.obj PUnit.unit)
      have h4 := types_congr_hom (NatTrans.IsMonoidal.unit (τ := B.algebraMap)) PUnit.unit
      change h.hom.app (𝟙_ Cᵒᵖ ⊗ Y)
          (Functor.LaxMonoidal.μ B.obj (𝟙_ Cᵒᵖ) Y (Functor.LaxMonoidal.ε B.obj PUnit.unit, b)) =
        N.act (𝟙_ Cᵒᵖ) Y (h.hom.app (𝟙_ Cᵒᵖ) (Functor.LaxMonoidal.ε B.obj PUnit.unit), b) at h1
      change b = B.obj.map (λ_ Y).hom
        (Functor.LaxMonoidal.μ B.obj (𝟙_ Cᵒᵖ) Y (Functor.LaxMonoidal.ε B.obj PUnit.unit, b)) at h2
      change h.hom.app (𝟙_ Cᵒᵖ) (B.algebraMap.app (𝟙_ Cᵒᵖ)
        (Functor.LaxMonoidal.ε A.obj PUnit.unit)) = n₀ at h3
      change B.algebraMap.app (𝟙_ Cᵒᵖ) (Functor.LaxMonoidal.ε A.obj PUnit.unit) =
        Functor.LaxMonoidal.ε B.obj PUnit.unit at h4
      change h.hom.app Y b = N.obj.map (λ_ Y).hom (N.act (𝟙_ Cᵒᵖ) Y (n₀, b))
      rw [← h3, h4, ← h1]
      exact (congrArg _ h2).trans (NatTrans.naturality_apply h.hom (λ_ Y).hom _)

end Extension

section Rat

open ModuleCat.MonModuleEquivalenceAlgebra

/-- The split algebra `ℚ × ℚ` as an object of `Vec_ℚ`. -/
abbrev ratSplitObj : ModuleCat.{0} ℚ := ModuleCat.of ℚ (AlgCat.of ℚ (ℚ × ℚ))

/-- `ℚ × ℚ` is a monoid object of `Vec_ℚ`. -/
instance monObjRatSplitObj : MonObj ratSplitObj := inverseObj (AlgCat.of ℚ (ℚ × ℚ))

/-- `ℚ × ℚ` is a commutative monoid object of `Vec_ℚ`. -/
instance isCommMonObjRatSplitObj : IsCommMonObj ratSplitObj where
  mul_comm := ModuleCat.MonoidalCategory.tensor_ext fun (x y : ℚ × ℚ) => by
    change (MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom (y ⊗ₜ[ℚ] x) =
      (MonObj.mul : ratSplitObj ⊗ ratSplitObj ⟶ ratSplitObj).hom (x ⊗ₜ[ℚ] y)
    simp only [inverseObj_mul, ModuleCat.hom_ofHom]
    rw [LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]

/-- The unit homomorphism `ℚ → ℚ × ℚ`, `a ↦ (a, a)`, the unit of the monoid object
`ℚ × ℚ`, is a morphism of monoid objects from the unit algebra `ℚ`. -/
instance isMonHomRatSplitOne : IsMonHom (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj) where
  one_hom := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
  mul_hom := by
    change (λ_ _).hom ≫ _ = _
    rw [← leftUnitor_naturality, tensorHom_def', Category.assoc, MonObj.one_mul]

/-- A nonzero vector space `V` has a nonzero endomorphism, the identity. -/
theorem nontrivial_end (V : ModuleCat.{0} ℚ) (v : V) (hv : v ≠ 0) : Nontrivial (V ⟶ V) :=
  nontrivial_of_ne (𝟙 V) 0 fun h => hv (congrArg (fun f : V ⟶ V => f.hom v) h)

/-- `Hom(ℚ, ℚ) ≠ 0`. -/
theorem exists_nontrivial_hom_rat :
    ∃ X : ModuleCat.{0} ℚ, Nontrivial (X ⟶ 𝟙_ (ModuleCat.{0} ℚ)) :=
  ⟨_, nontrivial_end (𝟙_ (ModuleCat.{0} ℚ)) (1 : ℚ) (one_ne_zero : (1 : ℚ) ≠ 0)⟩

/-- `Hom(ℚ × ℚ, ℚ × ℚ) ≠ 0`. -/
theorem exists_nontrivial_hom_ratSplitObj : ∃ X : ModuleCat.{0} ℚ, Nontrivial (X ⟶ ratSplitObj) :=
  ⟨_, nontrivial_end ratSplitObj ((1, 1) : ℚ × ℚ)
    fun h => one_ne_zero (congrArg Prod.fst h)⟩

/-- The unit algebra `A = ℚ` of `Vec_ℚ`, as an algebra in the §9.10 (ind-object) sense. -/
def ratAlgebra : CommIndAlgebra (ModuleCat.{0} ℚ) :=
  commIndAlgebraOfCommMonObj (𝟙_ (ModuleCat.{0} ℚ)) exists_nontrivial_hom_rat

/-- EGNO §9.10, `A`-algebra (for `C = Vec_ℚ`, `A = ℚ`, where `A`-algebras are commutative
`ℚ`-algebras): the split algebra `B = ℚ × ℚ = Fun({0, 1}, ℚ)` with its unit homomorphism
`1 : ℚ → ℚ × ℚ`, `a ↦ (a, a)`. -/
def ratSplitOverRat : ratAlgebra.Algebra :=
  algebraOfMonHom (𝟙_ (ModuleCat.{0} ℚ)) ratSplitObj exists_nontrivial_hom_rat
    exists_nontrivial_hom_ratSplitObj MonObj.one

/-- EGNO §9.10, extension of scalars (for `C = Vec_ℚ`, `A = ℚ`, `B = ℚ × ℚ`): the free module
`M = ℚ ∈ C_A` has `M_B = ℚ ⊗_ℚ (ℚ × ℚ) = ℚ × ℚ`, the regular `B`-module, with
`m ↦ m ⊗ 1 = (m, m)`. -/
def ratExtensionToSplit :
    CommIndAlgebra.ExtensionOfScalars ratSplitOverRat (regularMod ratAlgebra) :=
  extensionOfRegular ratSplitOverRat

/-- The `A`-algebra `ℚ × ℚ` is not `A`: its unit homomorphism `ℚ → ℚ × ℚ` is not onto (the
idempotent `(1, 0)` is not in its image). -/
theorem ratSplitOverRat_algebraMap_not_surjective :
    ¬ Function.Surjective (ratSplitOverRat.algebraMap.app (op (𝟙_ (ModuleCat.{0} ℚ)))) := by
  intro hs
  obtain ⟨a, ha⟩ := hs (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (1, 0)))
  change a ≫ (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj) = _ at ha
  have h := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj => f.hom (1 : ℚ)) ha
  simp only [inverseObj_one, ModuleCat.hom_ofHom] at h
  change algebraMap ℚ (ℚ × ℚ) (a.hom 1) = (1 : ℚ) • ((1, 0) : ℚ × ℚ) at h
  rw [one_smul] at h
  obtain ⟨x, hx⟩ : ∃ x : ℚ, algebraMap ℚ (ℚ × ℚ) x = ((1, 0) : ℚ × ℚ) := ⟨_, h⟩
  have h1 : (algebraMap ℚ (ℚ × ℚ) x).1 = 1 := congrArg Prod.fst hx
  have h2 : (algebraMap ℚ (ℚ × ℚ) x).2 = 0 := congrArg Prod.snd hx
  simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
  rw [h1] at h2
  exact one_ne_zero h2

end Rat

end QT.Witnesses.CategoryTheory.Monoidal.TensorCategory.SplittingAlgebra
