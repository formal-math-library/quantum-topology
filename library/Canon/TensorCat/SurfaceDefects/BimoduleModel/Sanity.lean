import Canon.Lemmas.TensorCat.BimoduleModelModels
import Canon.TensorCat.SurfaceDefects.BimoduleModel
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Field.Rat

/-!
# Tests for the monoidal category of bimodules

Modules over pairs of rationals, with the tensor product over the pairs, are a model; so is every
braided category over its unit, where the product is the tensor product of the category.  The
point is not one for the rational vector spaces, and sums of natural numbers are not one among
numbers under maximum, although their lax inclusion is an equivalence of categories.  Balancing
identifies the two actions of the pairs on either side.
-/

namespace TensorCat.BimoduleModelSanity

open CategoryTheory MonoidalCategory MonObj BimoduleModelModels

universe v v' u u'

attribute [local instance] algebraMon

section Models

open scoped TensorProduct

universe w

/-- Over two copies of the unit every morphism is balanced. -/
theorem isBalancedOverPair_unit {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [BraidedCategory E] (X Y : Bimod (Mon.mk (𝟙_ E)) (Mon.mk (𝟙_ E))) {Z : E}
    (h : X.X ⊗ Y.X ⟶ Z) : IsBalancedOverPair X Y h :=
  balanced_units X Y h

variable (E : Type u) [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- A braided category is the category of bimodules over two copies of its unit. -/
def selfModel : BimoduleTensorModel (𝟙_ E) (𝟙_ E) E where
  bimod := unitBimod E
  isEquivalence := unitBimod_isEquivalence E
  balanced X Y := isBalancedOverPair_unit _ _ _
  universal X Y Z h _ := ⟨h, Category.id_comp h, fun g hg =>
    (Category.id_comp g).symm.trans hg⟩
  actLeft_tensor X Y := by
    change 𝟙_ E ◁ 𝟙 (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom =
      (α_ (𝟙_ E) X Y).inv ≫ (λ_ X).hom ▷ Y ≫ 𝟙 (X ⊗ Y)
    simp
  actRight_tensor X Y := by
    change 𝟙 (X ⊗ Y) ▷ 𝟙_ E ≫ (ρ_ (X ⊗ Y)).hom =
      (α_ X Y (𝟙_ E)).hom ≫ X ◁ (ρ_ Y).hom ≫ 𝟙 (X ⊗ Y)
    simp
  unit := by
    refine ⟨λ_ (𝟙_ E), ?_, ?_, ?_⟩
    · change 𝟙_ E ◁ (λ_ (𝟙_ E)).hom ≫ (λ_ (𝟙_ E)).hom =
        (α_ (𝟙_ E) (𝟙_ E) (𝟙_ E)).inv ≫ (λ_ (𝟙_ E)).hom ▷ 𝟙_ E ≫ (λ_ (𝟙_ E)).hom
      monoidal
    · change (λ_ (𝟙_ E)).hom ▷ 𝟙_ E ≫ (ρ_ (𝟙_ E)).hom =
        (α_ (𝟙_ E) (𝟙_ E) (𝟙_ E)).hom ≫ 𝟙_ E ◁ (λ_ (𝟙_ E)).hom ≫ (λ_ (𝟙_ E)).hom
      monoidal
    · change (λ_ (𝟙_ E)).inv ≫ (𝟙 (𝟙_ E) ⊗ₘ 𝟙 (𝟙_ E)) ≫ (λ_ (𝟙_ E)).hom = 𝟙 (𝟙_ E)
      simp

variable (k A : Type w) [CommRing k] [CommRing A] [Algebra k A]

attribute [local instance] restrictModule

/-- The modules of `A`, tensored over `A`, are the bimodules over `A` and the unit. -/
noncomputable def algebraModel :
    BimoduleTensorModel (algebraObj k A) (𝟙_ (ModuleCat.{w} k)) (ModuleCat.{w} A) where
  bimod := moduleBimod k A
  isEquivalence := moduleBimod_isEquivalence k A
  balanced M N := by
    constructor
    · refine ModuleCat.hom_ext (TensorProduct.ext' fun x n => ?_)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul a m =>
        refine (ModuleCat.restrictScalars_μ_tmul (algebraMap k A) M N _ _).trans ?_
        have key : ∀ (a : A) (m : M) (n : N), (a • m) ⊗ₜ[A] n = m ⊗ₜ[A] (a • n) :=
          fun a m n => TensorProduct.smul_tmul a m n
        exact (key a m n).trans (ModuleCat.restrictScalars_μ_tmul (algebraMap k A) M N _ _).symm
    · exact balanced_unit_right _
  universal M N Z h hh := by
    have hA : ∀ (a : A) (m : M) (n : N),
        h.hom ((a • m : M) ⊗ₜ[k] (n : (restrict k A).obj N)) =
          h.hom ((m : (restrict k A).obj M) ⊗ₜ[k] (a • n : N)) := fun a m n =>
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh.1)
        ((a ⊗ₜ[k] (m : (restrict k A).obj M)) ⊗ₜ[k] (n : (restrict k A).obj N))
    let φ : M →+ N →+ Z :=
      AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
          (fun n => h.hom ((m : (restrict k A).obj M) ⊗ₜ[k] (n : (restrict k A).obj N)))
          (fun n n' => (congrArg h.hom (TensorProduct.tmul_add _ _ _)).trans (map_add _ _ _)))
        (fun m m' => AddMonoidHom.ext fun n => by
          exact (congrArg h.hom (TensorProduct.add_tmul _ _ _)).trans (map_add _ _ _))
    let g₀ : TensorProduct A M N →+ Z :=
      TensorProduct.liftAddHom φ fun a m n => hA a m n
    let g : (restrict k A).obj (M ⊗ N) ⟶ Z := ModuleCat.ofHom
      { toFun := g₀
        map_add' := map_add g₀
        map_smul' := fun c x => by
          change g₀ (algebraMap k A c • (x : TensorProduct A M N)) = c • g₀ x
          induction (x : TensorProduct A M N) using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [smul_add, map_add, ha, hb]
          | tmul m n =>
            change h.hom ((c • (m : (restrict k A).obj M)) ⊗ₜ[k] (n : (restrict k A).obj N)) =
              c • h.hom _
            exact (congrArg h.hom (TensorProduct.smul_tmul' (R := k) c
              (m : (restrict k A).obj M) (n : (restrict k A).obj N)).symm).trans
              (map_smul h.hom c _) }
    refine ⟨g, ?_, fun g' hg' => ?_⟩
    · refine ModuleCat.hom_ext (TensorProduct.ext' fun m n => ?_)
      exact congrArg g₀ (ModuleCat.restrictScalars_μ_tmul (algebraMap k A) M N m n)
    · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      induction (x : TensorProduct A M N) using TensorProduct.induction_on with
      | zero => exact (map_zero g'.hom).trans (map_zero g₀).symm
      | add a b ha hb => exact (map_add g'.hom a b).trans ((congrArg₂ (· + ·) ha hb).trans
          (map_add g₀ a b).symm)
      | tmul m n =>
        refine (congrArg g'.hom
          (ModuleCat.restrictScalars_μ_tmul (algebraMap k A) M N m n)).symm.trans ?_
        exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hg')
          ((m : (restrict k A).obj M) ⊗ₜ[k] (n : (restrict k A).obj N))
  actLeft_tensor M N := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
    | tmul m n =>
      refine (congrArg (fun y : TensorProduct A M N => (a : A) • y)
        (ModuleCat.restrictScalars_μ_tmul (algebraMap k A) M N _ _)).trans ?_
      have key : ∀ (a : A) (m : M) (n : N), a • (m ⊗ₜ[A] n) = (a • m) ⊗ₜ[A] n :=
        fun a m n => TensorProduct.smul_tmul' a m n
      exact (key a m n).trans (ModuleCat.restrictScalars_μ_tmul (algebraMap k A) M N _ _).symm
  actRight_tensor M N := actRight_tensor_unit _
  unit := by
    let e : MonoidalCategory.tensorObj (algebraObj k A) (𝟙_ (ModuleCat.{w} k)) ≅ (restrict k A).obj (𝟙_ (ModuleCat.{w} A)) :=
      ρ_ (algebraObj k A) ≪≫ LinearEquiv.toModuleIso
        { toFun := id
          map_add' := fun _ _ => rfl
          map_smul' := fun c x => Algebra.smul_def (R := k) (A := A) c x
          invFun := id }
    refine ⟨e, ?_, ?_, ?_⟩
    · refine ModuleCat.hom_ext (TensorProduct.ext' fun a x => ?_)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
      | tmul b c =>
        change (a : A) * (c • (b : A)) = c • ((a : A) * (b : A))
        exact mul_smul_comm c a (b : A)
    · refine ModuleCat.hom_ext (TensorProduct.ext' fun x d => ?_)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
      | tmul b c =>
        change algebraMap k A d * (c • (b : A)) = (c * d) • (b : A)
        rw [mul_comm c d, mul_smul, Algebra.smul_def d]
        rfl
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      refine Eq.trans ?_ (ModuleCat.restrictScalars_η (algebraMap k A) (1 : k)).symm
      change (1 : k) • algebraMap k A 1 = algebraMap k A 1
      rw [one_smul]

end Models

/-- The rational pairs in the category of rational vector spaces. -/
abbrev pairs : ModuleCat.{0} ℚ := algebraObj ℚ (Fin 2 → ℚ)

/-- Modules over the pairs are the bimodules over the pairs and the unit. -/
theorem pairs_model :
    Nonempty (BimoduleTensorModel pairs (𝟙_ (ModuleCat.{0} ℚ)) (ModuleCat.{0} (Fin 2 → ℚ))) :=
  ⟨algebraModel ℚ (Fin 2 → ℚ)⟩

/-- The underlying vector space of a module is the module. -/
theorem pairs_model_underlying :
    (algebraModel ℚ (Fin 2 → ℚ)).underlying =
      ModuleCat.restrictScalars (algebraMap ℚ (Fin 2 → ℚ)) :=
  rfl

/-- A braided category is a model over two copies of its unit. -/
theorem self_model (E : Type u) [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] :
    Nonempty (BimoduleTensorModel (𝟙_ E) (𝟙_ E) E) :=
  ⟨selfModel E⟩

/-- The unit of a model has underlying object `A ⊗ B`. -/
theorem unit_underlying {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
    {A B : E} [MonObj A] [MonObj B] {M : Type u'} [Category.{v'} M] [MonoidalCategory M]
    (T : BimoduleTensorModel A B M) : Nonempty (T.underlying.obj (𝟙_ M) ≅ A ⊗ B) :=
  have ⟨e, _⟩ := T.unit
  ⟨e.symm⟩

/-- Over units the product of a model is the tensor product of the category. -/
theorem isIso_comparison {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
    {M : Type u'} [Category.{v'} M] [MonoidalCategory M]
    (T : BimoduleTensorModel (𝟙_ E) (𝟙_ E) M) (X Y : M) :
    IsIso (Functor.LaxMonoidal.μ T.underlying X Y) := by
  obtain ⟨g, hg, -⟩ := T.universal X Y (𝟙 _) (isBalancedOverPair_unit _ _ _)
  obtain ⟨g', -, hu⟩ := T.universal X Y (Functor.LaxMonoidal.μ T.underlying X Y)
    (T.balanced X Y)
  refine ⟨⟨g, hg, ?_⟩⟩
  exact (hu _ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans
    (Category.id_comp _)))).trans (hu _ (Category.comp_id _)).symm

/-- Sums of numbers are not a model among numbers under maximum. -/
theorem not_sums_model :
    ¬ Nonempty (BimoduleTensorModel (𝟙_ MaxNat) (𝟙_ MaxNat) SumNat) := by
  rintro ⟨T⟩
  have h : ∀ x y : SumNat, ((T.bimod.obj (x ⊗ y)).X).val =
      max (T.bimod.obj x).X.val (T.bimod.obj y).X.val := fun x y => by
    obtain ⟨g, -⟩ := (isIso_comparison T x y).out
    exact le_antisymm (leOfHom g) (leOfHom (Functor.LaxMonoidal.μ T.underlying x y))
  have := T.isEquivalence
  let one : SumNat := ⟨1⟩
  have h2 : (T.bimod.obj (one ⊗ one)).X.val = (T.bimod.obj one).X.val := by
    rw [h, max_self]
  let f : T.bimod.obj (one ⊗ one) ⟶ T.bimod.obj one :=
    ⟨homOfLE h2.le, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact absurd (leOfHom (T.bimod.preimage f)) (by decide)

/-- The point is not a model for the rational vector spaces. -/
theorem not_point_model :
    ¬ Nonempty (BimoduleTensorModel (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))
      (Discrete PUnit.{1})) := by
  rintro ⟨T⟩
  have := T.isEquivalence
  obtain ⟨x, ⟨e₁⟩⟩ := Functor.EssSurj.mem_essImage (F := T.bimod)
    ((unitBimod (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ))
  obtain ⟨y, ⟨e₂⟩⟩ := Functor.EssSurj.mem_essImage (F := T.bimod)
    ((unitBimod (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ (Fin 0 → ℚ)))
  obtain rfl : x = y := Subsingleton.elim _ _
  have e : ModuleCat.of ℚ ℚ ≅ ModuleCat.of ℚ (Fin 0 → ℚ) :=
    (Bimod.forget _).mapIso (e₁.symm ≪≫ e₂)
  exact one_ne_zero ((e.toLinearEquiv.injective (Subsingleton.elim _ _)) : (1 : ℚ) = 0)

/-! ### Balancing -/

/-- An algebra as a bimodule over itself and the unit. -/
def leftRegular {E : Type u} [Category.{v} E] [MonoidalCategory E] (A : E) [MonObj A] :
    Bimod (Mon.mk A) (Mon.mk (𝟙_ E)) where
  X := A
  actLeft := μ[A]
  actRight := (ρ_ A).hom
  one_actLeft := MonObj.one_mul A
  left_assoc := MonObj.mul_assoc A
  actRight_one := by simp
  right_assoc := by simp [unitors_equal]
  middle_assoc := by simp

/-- An algebra as a bimodule over the unit and itself. -/
def rightRegular {E : Type u} [Category.{v} E] [MonoidalCategory E] (B : E) [MonObj B] :
    Bimod (Mon.mk (𝟙_ E)) (Mon.mk B) where
  X := B
  actLeft := (λ_ B).hom
  actRight := μ[B]
  one_actLeft := by simp
  left_assoc := by simp
  actRight_one := MonObj.mul_one B
  right_assoc := by simp [MonObj.mul_assoc]
  middle_assoc := by simp

/-- The multiplication of a commutative algebra is balanced for the action from either side. -/
theorem mul_isBalanced {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
    (A : E) [MonObj A] [IsCommMonObj A] :
    IsBalancedOverPair (leftRegular A) (leftRegular A) μ[A] ∧
      IsBalancedOverPair (rightRegular A) (rightRegular A) μ[A] := by
  refine ⟨⟨?_, balanced_unit_right _⟩, ?_, ?_⟩
  · change μ[A] ▷ A ≫ μ[A] = (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]
    rw [← MonObj.mul_assoc, ← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]
  · change (λ_ A).hom ▷ A ≫ μ[A] =
      (β_ (𝟙_ E) A).hom ▷ A ≫ (α_ A (𝟙_ E) A).hom ≫ A ◁ (λ_ A).hom ≫ μ[A]
    simp
  · change μ[A] ▷ A ≫ μ[A] = (α_ A A A).hom ≫ A ◁ ((β_ A A).inv ≫ μ[A]) ≫ μ[A]
    have h : (β_ A A).inv ≫ μ[A] = μ[A] := by
      rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]
    rw [h, MonObj.mul_assoc]

/-- The identity of pairs of pairs does not identify the actions on the left. -/
theorem id_not_balanced_left :
    ¬ IsBalancedOverPair (leftRegular pairs) (leftRegular pairs) (𝟙 (pairs ⊗ pairs)) := by
  intro h
  have e := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h.1)
    (((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : Fin 2 → ℚ)) ⊗ₜ[ℚ] (1 : Fin 2 → ℚ))
  have e' := congrArg (TensorProduct.lift ((LinearMap.lsmul ℚ ℚ).compl₁₂
    (LinearMap.proj 0) (LinearMap.proj 1) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ)) e
  change ((Pi.single 0 1 : Fin 2 → ℚ) 0 * 1) • (1 : ℚ) =
    (1 : ℚ) • ((Pi.single 0 1 : Fin 2 → ℚ) 1 * 1) at e'
  simp at e'

/-- The identity of pairs of pairs does not identify the actions on the right. -/
theorem id_not_balanced_right :
    ¬ IsBalancedOverPair (rightRegular pairs) (rightRegular pairs) (𝟙 (pairs ⊗ pairs)) := by
  intro h
  have e := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h.2)
    (((1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) ⊗ₜ[ℚ] (1 : Fin 2 → ℚ))
  have e' := congrArg (TensorProduct.lift ((LinearMap.lsmul ℚ ℚ).compl₁₂
    (LinearMap.proj 0) (LinearMap.proj 1) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ)) e
  change (1 * (Pi.single 0 1 : Fin 2 → ℚ) 0) • (1 : ℚ) =
    (1 : ℚ) • (1 * (Pi.single 0 1 : Fin 2 → ℚ) 1) at e'
  simp at e'

end TensorCat.BimoduleModelSanity
