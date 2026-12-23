import Canon.Lemmas.ComplementaryLemmas.BiInvariants.VectorSpaces
import Canon.Lemmas.ComplementaryLemmas.ContinuousDual.VectorSpaces
import Canon.Lemmas.ComplementaryLemmas.SpectralHecke.FunctionSheaves
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.RepresentationTheory.GeometricLanglands.SpectralHecke.Action
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

noncomputable section

namespace ComplementaryLemmas.SpectralHeckeSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe w v u

section Translation

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {B Y : C} [GrpObj B]
  [ModObj B Y]

/-- Translation by a point acts on the identity of `Y` as the constant point does. -/
theorem translateBy_eq_smul (p : 𝟙_ C ⟶ B) :
    CartesianMonoidalCategory.translateBy (Y := Y) p = (toUnit Y ≫ p) • 𝟙 Y :=
  rfl

/-- Translation by the unit point is the identity. -/
theorem translateBy_one :
    CartesianMonoidalCategory.translateBy (Y := Y) (1 : 𝟙_ C ⟶ B) = 𝟙 Y := by
  rw [translateBy_eq_smul, MonObj.comp_one, one_smul]

/-- Translation by `p` followed by translation by `q` is translation by `q · p`. -/
theorem translateBy_comp (p q : 𝟙_ C ⟶ B) :
    CartesianMonoidalCategory.translateBy (Y := Y) p ≫ CartesianMonoidalCategory.translateBy q =
      CartesianMonoidalCategory.translateBy (q * p) := by
  rw [translateBy_eq_smul, translateBy_eq_smul, translateBy_eq_smul, ModObj.comp_smul,
    Category.comp_id, MonObj.comp_mul, mul_smul, comp_toUnit_assoc]

variable (F : ShriekSheafFormalism.{w} C)

/-- The automorphism `(transl_P)_*` is inverse to the pullback along the translation by `P`: this
characterises the push-forward along the invertible map `transl_P`.
Catalogue: rt-con-identification-monoidal-automorphism-sphm. -/
theorem translationPullback_comp_pull (p : 𝟙_ C ⟶ B) :
    Nonempty (F.translationPullback (Y := Y) p ⋙
        F.pull (CartesianMonoidalCategory.translateBy p) ≅ 𝟭 _) ∧
      Nonempty (F.pull (CartesianMonoidalCategory.translateBy p) ⋙
        F.translationPullback (Y := Y) p ≅ 𝟭 _) := by
  constructor
  · refine ⟨(F.pullComp _ _).symm ≪≫ eqToIso (congrArg F.pull ?_) ≪≫ F.pullId Y⟩
    rw [translateBy_comp, ← Hom.inv_def, inv_mul_cancel, translateBy_one]
  · refine ⟨(F.pullComp _ _).symm ≪≫ eqToIso (congrArg F.pull ?_) ≪≫ F.pullId Y⟩
    rw [translateBy_comp, ← Hom.inv_def, mul_inv_cancel, translateBy_one]

/-- `P ↦ (transl_P)_*` is covariant: `(transl_{Q·P})_* ≅ (transl_Q)_* ∘ (transl_P)_*`.
Catalogue: rt-con-identification-monoidal-automorphism-sphm. -/
theorem translationPullback_mul (p q : 𝟙_ C ⟶ B) :
    Nonempty (F.translationPullback (Y := Y) (q * p) ≅
      F.translationPullback p ⋙ F.translationPullback q) := by
  refine ⟨eqToIso (congrArg F.pull ?_) ≪≫ F.pullComp _ _⟩
  rw [translateBy_comp, ← Hom.inv_def, ← Hom.inv_def, ← Hom.inv_def, mul_inv_rev]

/-- When the sheaves are functions on sets, `(transl_P)_*` is the push-forward of functions along
the translation by `P`: the sum over the fibres.
Catalogue: rt-con-identification-monoidal-automorphism-sphm. -/
theorem translationPullback_eq_pushShriek {B Y : Type} [GrpObj B] [ModObj B Y] (p : 𝟙_ Type ⟶ B)
    (K : functionSheaves.D Y) :
    (functionSheaves.translationPullback (Y := Y) p).obj K =
      (functionSheaves.pushShriek (CartesianMonoidalCategory.translateBy p)).obj K := by
  have h₁ (y : Y) : CartesianMonoidalCategory.translateBy (Y := Y) (p ≫ ι[B])
      (CartesianMonoidalCategory.translateBy (Y := Y) p y) = y := by
    have h := translateBy_comp (Y := Y) p (p ≫ ι[B])
    rw [← Hom.inv_def, inv_mul_cancel, translateBy_one] at h
    exact ConcreteCategory.congr_hom h y
  have h₂ (y : Y) : CartesianMonoidalCategory.translateBy (Y := Y) p
      (CartesianMonoidalCategory.translateBy (Y := Y) (p ≫ ι[B]) y) = y := by
    have h := translateBy_comp (Y := Y) (p ≫ ι[B]) p
    rw [← Hom.inv_def, mul_inv_cancel, translateBy_one] at h
    exact ConcreteCategory.congr_hom h y
  refine Discrete.ext (funext fun y => ?_)
  have h : {x : Y | CartesianMonoidalCategory.translateBy (Y := Y) p x = y} =
      {CartesianMonoidalCategory.translateBy (Y := Y) (p ≫ ι[B]) y} :=
    Set.ext fun x =>
      ⟨fun hx => (h₁ x).symm.trans (congrArg _ hx), fun hx => (congrArg _ hx).trans (h₂ y)⟩
  exact ((congrArg (fun S => ∑ᶠ x ∈ S, K.as x) h).trans finsum_mem_singleton).symm

end Translation

section Cyclic

attribute [local instance] grpObjOfAddGroup ModObj.regular

/-- For the group of order three acting on itself, `(transl_1)_*` sends the skyscraper at `0` to the
skyscraper at `1 + 0 = 1`. The pullback along the translation by `1` would give the skyscraper at
`-1 = 2`.
Catalogue: rt-con-identification-monoidal-automorphism-sphm. -/
theorem translationPullback_skyscraper :
    (functionSheaves.translationPullback (Y := ZMod 3)
      (TypeCat.ofHom fun _ => (1 : ZMod 3) : 𝟙_ Type ⟶ ZMod 3)).obj (skyscraper 0) =
      skyscraper 1 :=
  Discrete.ext (funext fun x => by
    change (if -1 + x = 0 then (1 : ℚ) else 0) = if x = 1 then 1 else 0
    exact if_congr (neg_add_eq_zero.trans eq_comm) rfl rfl)

end Cyclic

section Dual

/-- For small categories `𝒬` and `𝒯`, the functionals are the cocontinuous linear functors in the
sense of the presentable setting.
Catalogue: rt-con-indcoh-mutual-duality-indcoh. -/
theorem functionals_eq_cocontinuousLinear (k : Type u) [Field k] (𝒬 𝒯 : Type u) [SmallCategory 𝒬]
    [MonoidalCategory 𝒬] [SmallCategory 𝒯] (𝒞 𝒱 : Type (u + 1)) [Category.{u} 𝒞] [Category.{u} 𝒱]
    [Preadditive 𝒞] [Linear k 𝒞] [Preadditive 𝒱] [Linear k 𝒱]
    [MonoidalLeftAction (𝒬 × 𝒬ᴹᵒᵖ) 𝒯] [MonoidalLeftAction (𝒬 × 𝒬ᴹᵒᵖ) 𝒞]
    [∀ q : 𝒬 × 𝒬ᴹᵒᵖ, ((MonoidalLeftAction.curriedAction (𝒬 × 𝒬ᴹᵒᵖ) 𝒞).obj q).Additive]
    [∀ q : 𝒬 × 𝒬ᴹᵒᵖ, ((MonoidalLeftAction.curriedAction (𝒬 × 𝒬ᴹᵒᵖ) 𝒞).obj q).Linear k] :
    BiInvariants.functionals 𝒬 𝒯 𝒞 k 𝒱 =
      PrTensor.cocontinuousLinear k (BiInvariants 𝒬 𝒯 𝒞) 𝒱 :=
  rfl

attribute [local instance] TensorCat.twoSidedLeftAction

variable (k : Type u) [Field k]

/-- Tensoring a vector space on both sides is additive. -/
instance (q : ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) :
    ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ)
      (ModuleCat.{u} k)).obj q).Additive :=
  inferInstanceAs (tensorLeft q.1 ⋙ tensorRight q.2.unmop).Additive

/-- Tensoring a vector space on both sides is linear. -/
instance (q : ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) :
    ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ)
      (ModuleCat.{u} k)).obj q).Linear k :=
  inferInstanceAs ((tensorLeft q.1 ⋙ tensorRight q.2.unmop).Linear k)

instance : (BiInvariants.evalUnit k).Additive := ⟨rfl⟩

instance : (BiInvariants.evalUnit k).Linear k := ⟨fun _ _ => rfl⟩

/-- The continuous linear functionals on the bi-invariants of the trivial group are those on
vector spaces. -/
theorem inverseImage_cocontinuousLinear :
    (PrTensor.cocontinuousLinear k (ModuleCat.{u} k) (ModuleCat.{u} k)).inverseImage
      (BiInvariants.vectorSpaces k).congrLeft.functor =
        BiInvariants.functionals (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k) k
          (ModuleCat.{u} k) := by
  have h₁ : (BiInvariants.vectorSpaces k).functor.Additive :=
    inferInstanceAs (BiInvariants.evalUnit k).Additive
  have h₂ : (BiInvariants.vectorSpaces k).functor.Linear k :=
    inferInstanceAs ((BiInvariants.evalUnit k).Linear k)
  ext Φ
  constructor
  · intro (h : PrTensor.IsCocontinuousLinear k ((BiInvariants.vectorSpaces k).inverse ⋙ Φ))
    obtain ⟨_, _, _⟩ := h
    have i := (BiInvariants.vectorSpaces k).funInvIdAssoc Φ
    exact ⟨Functor.additive_of_iso i, Functor.linear_of_iso k i,
      Limits.preservesColimits_of_natIso i⟩
  · rintro ⟨_, _, _⟩
    exact ⟨inferInstanceAs ((BiInvariants.vectorSpaces k).inverse ⋙ Φ).Additive,
      inferInstanceAs (((BiInvariants.vectorSpaces k).inverse ⋙ Φ).Linear k),
      inferInstanceAs (Limits.PreservesColimitsOfSize.{u, u}
        ((BiInvariants.vectorSpaces k).inverse ⋙ Φ))⟩

instance : (PrTensor.cocontinuousLinear k (ModuleCat.{u} k)
    (ModuleCat.{u} k)).IsClosedUnderIsomorphisms :=
  ⟨fun e h => PrTensor.IsCocontinuousLinear.of_iso e h⟩

/-- For the trivial group `H`, where `𝒬`, `𝒯` and `𝒞` are the vector spaces, both
`IndCoh*(Hecke^{spec,loc}_H)` and its dual `IndCoh^!(Hecke^{spec,loc}_H)` are the vector spaces.
Catalogue: rt-con-indcoh-mutual-duality-indcoh. -/
theorem nonempty_dual_equivalence :
    Nonempty (BiInvariants.Dual (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k) k
      (ModuleCat.{u} k) ≌ ModuleCat.{u} k) :=
  ⟨((BiInvariants.vectorSpaces k).congrLeft.congrFullSubcategory
    (inverseImage_cocontinuousLinear k)).trans (ContinuousDual.vectorDual k)⟩

end Dual

end ComplementaryLemmas.SpectralHeckeSanity

end
