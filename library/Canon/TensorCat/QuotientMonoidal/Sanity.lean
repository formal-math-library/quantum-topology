import Canon.TensorCat.QuotientMonoidal
import Canon.TensorCat.TensorIdeal.Sanity

import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.AdditiveSpherical
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Hopf.FDRep.Tensor
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the quotient by a tensor ideal

The quotient has the objects of the category, and its morphisms from `X` to `Y` are the
quotient of the space of morphisms of the category by the subspace of the members of the ideal,
as a vector space. The quotient functor has the universal property of a quotient. It carries a
monoidal structure, which is strict: it sends tensor products, the unit object, associators and
unitors of the category to those of the quotient, and its structure isomorphisms are
identities. The tensor product of morphisms of the quotient is computed on representatives, and
it does not depend on them: this is where the ideal has to be stable under tensor products with
arbitrary morphisms.

The order of the factors is tested in the linear category of the ordinals, where `1 + ω = ω`
and `ω + 1` are different objects, and values are computed in the quotient of the linear
category of the integers by the morphisms between different objects, in which only the
identities and their multiples survive. These are the negligible morphisms of that category,
the ones whose trace against every morphism in the opposite direction vanishes, so this is its
quotient by the negligible morphisms; the structure morphisms of the quotient monoidal functor
change no value there. In every quotient of the linear category of the integers a non-zero
member of the ideal kills the whole space of morphisms between its two objects, also when no
identity is a member of the ideal.

Structure carried along the quotient monoidal functor: with a braiding it is a braided functor, a
symmetric category has a symmetric quotient, duals, pivotal isomorphisms and traces are images,
and sphericality passes to the quotient. As an instance, in characteristic dividing the order of
a finite group the regular representation becomes a zero object in the semisimplification of the
representations, while the trivial one survives.
-/

namespace CategoryTheory

namespace QuotientMonoidalSanity

open MonoidalCategory TensorCat TensorIdealSanity

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The quotient functor is a bijection on objects: the objects of the quotient are the
objects of the category. -/
theorem quotientFunctor_obj_bijective (I : TensorIdeal k C) :
    Function.Bijective I.quotientMonoidalFunctor.1.obj :=
  ⟨fun _ _ h => congrArg CategoryTheory.Quotient.as h, I.quotientFunctor_obj_surjective⟩

/-- The quotient functor is surjective on morphisms, and it identifies two morphisms exactly
when their difference is a member of the ideal. -/
theorem quotientFunctor_map_surjective_and_eq_iff (I : TensorIdeal k C) (X Y : C) :
    Function.Surjective (I.quotientMonoidalFunctor.1.map : (X ⟶ Y) → _) ∧
      ∀ f g : X ⟶ Y,
        I.quotientMonoidalFunctor.1.map f = I.quotientMonoidalFunctor.1.map g ↔ f - g ∈ I.hom X Y :=
  ⟨I.quotientFunctor_map_surjective X Y, I.quotientFunctor_map_eq_iff⟩

/-- The morphisms of the quotient from `X` to `Y` are the quotient of the space of morphisms
of the category by the subspace of the members of the ideal. -/
theorem nonempty_quotient_linearEquiv (I : TensorIdeal k C) (X Y : C) :
    Nonempty (((X ⟶ Y) ⧸ I.hom X Y) ≃ₗ[k]
      (I.quotientMonoidalFunctor.1.obj X ⟶ I.quotientMonoidalFunctor.1.obj Y)) := by
  let φ : (X ⟶ Y) →ₗ[k] (I.quotientMonoidalFunctor.1.obj X ⟶ I.quotientMonoidalFunctor.1.obj Y) :=
    I.quotientMonoidalFunctor.1.mapLinearMap k
  have hker : LinearMap.ker φ = I.hom X Y := by
    ext f
    exact I.quotientFunctor_map_eq_zero_iff f
  have hsurj : Function.Surjective φ := I.quotientFunctor_map_surjective X Y
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

/-- Sums and scalar multiples of morphisms of the quotient are computed on representatives:
the quotient functor is linear on morphisms. -/
theorem quotientFunctor_map_smul_add (I : TensorIdeal k C) {X Y : C} (a : k) (f g : X ⟶ Y) :
    I.quotientMonoidalFunctor.1.map (a • f + g) =
      a • I.quotientMonoidalFunctor.1.map f + I.quotientMonoidalFunctor.1.map g := by
  rw [Functor.map_add, Functor.map_smul]

/-- The universal property of the quotient: a functor that identifies the morphisms that
differ by a member of the ideal factors through the quotient functor, in exactly one way. -/
theorem existsUnique_quotientFunctor_comp (I : TensorIdeal k C) {D : Type u} [Category.{v} D]
    (F : C ⥤ D)
    (hF : ∀ (X Y : C) (f g : X ⟶ Y), f - g ∈ I.hom X Y → F.map f = F.map g) :
    ∃! G : I.Quotient ⥤ D, I.quotientMonoidalFunctor.1 ⋙ G = F :=
  ⟨CategoryTheory.Quotient.lift I.homRel F (fun X Y f g h => hF X Y f g h),
    CategoryTheory.Quotient.lift_spec I.homRel F (fun X Y f g h => hF X Y f g h),
    fun G hG => CategoryTheory.Quotient.lift_unique I.homRel F
      (fun X Y f g h => hF X Y f g h) G hG⟩

/-- The quotient by the zero ideal has the morphisms of the category: the quotient functor is
faithful. -/
theorem quotientFunctor_map_injective_of_bot (I : TensorIdeal k C)
    (h : ∀ X Y : C, I.hom X Y = ⊥) (X Y : C) :
    Function.Injective (I.quotientMonoidalFunctor.1.map : (X ⟶ Y) → _) := fun f g hfg => by
  have := (I.quotientFunctor_map_eq_iff f g).1 hfg
  rw [h, Submodule.mem_bot] at this
  exact sub_eq_zero.1 this

/-- In the quotient by the ideal of all morphisms any two parallel morphisms are equal. -/
theorem quotient_subsingleton_of_top (I : TensorIdeal k C) (h : ∀ X Y : C, I.hom X Y = ⊤)
    (X Y : I.Quotient) : Subsingleton (X ⟶ Y) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨f', rfl⟩ := I.quotientFunctor_map_surjective X.as Y.as f
  obtain ⟨g', rfl⟩ := I.quotientFunctor_map_surjective X.as Y.as g
  refine (I.quotientFunctor_map_eq_iff f' g').2 ?_
  rw [h]
  exact Submodule.mem_top

/-- The quotient monoidal functor is the pair of the quotient functor and of the monoidal
structure that the tests below use for it. -/
theorem quotientMonoidalFunctor_eq (I : TensorIdeal k C) :
    I.quotientMonoidalFunctor = ⟨I.quotientFunctor, inferInstance⟩ :=
  rfl

/-- The quotient functor sends tensor products of objects to tensor products, and the unit
object to the unit object. -/
theorem quotientFunctor_obj_tensor_and_unit (I : TensorIdeal k C) (X Y : C) :
    I.quotientMonoidalFunctor.1.obj (X ⊗ Y) =
        I.quotientMonoidalFunctor.1.obj X ⊗ I.quotientMonoidalFunctor.1.obj Y ∧
      I.quotientMonoidalFunctor.1.obj (𝟙_ C) = 𝟙_ I.Quotient :=
  ⟨rfl, rfl⟩

/-- The quotient functor sends tensor products of morphisms to tensor products, also when one
factor is an identity. -/
theorem quotientFunctor_map_tensor (I : TensorIdeal k C) {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    I.quotientMonoidalFunctor.1.map (f ⊗ₘ g) =
        I.quotientMonoidalFunctor.1.map f ⊗ₘ I.quotientMonoidalFunctor.1.map g ∧
      I.quotientMonoidalFunctor.1.map (X₁ ◁ g) =
        I.quotientMonoidalFunctor.1.obj X₁ ◁ I.quotientMonoidalFunctor.1.map g ∧
      I.quotientMonoidalFunctor.1.map (f ▷ X₂) =
        I.quotientMonoidalFunctor.1.map f ▷ I.quotientMonoidalFunctor.1.obj X₂ :=
  ⟨I.quotientFunctor_map_tensorHom f g, rfl, rfl⟩

/-- The associator and the unitors of the quotient are the images of those of the category. -/
theorem quotientFunctor_map_associator_and_unitors (I : TensorIdeal k C) (X Y Z : C) :
    I.quotientMonoidalFunctor.1.map (α_ X Y Z).hom =
        (α_ (I.quotientMonoidalFunctor.1.obj X) (I.quotientMonoidalFunctor.1.obj Y)
          (I.quotientMonoidalFunctor.1.obj Z)).hom ∧
      I.quotientMonoidalFunctor.1.map (λ_ X).hom = (λ_ (I.quotientMonoidalFunctor.1.obj X)).hom ∧
      I.quotientMonoidalFunctor.1.map (ρ_ X).hom = (ρ_ (I.quotientMonoidalFunctor.1.obj X)).hom :=
  ⟨rfl, rfl, rfl⟩

/-- The monoidal structure of the quotient functor is strict: its structure morphisms are
identities. -/
theorem quotientFunctor_μ_and_ε (I : TensorIdeal k C) (X Y : C) :
    Functor.LaxMonoidal.μ I.quotientMonoidalFunctor.1 X Y =
        𝟙 (I.quotientMonoidalFunctor.1.obj (X ⊗ Y)) ∧
      Functor.LaxMonoidal.ε I.quotientMonoidalFunctor.1 =
        𝟙 (I.quotientMonoidalFunctor.1.obj (𝟙_ C)) :=
  ⟨rfl, rfl⟩

/-- The tensor product of the images of two morphisms, followed by the structure morphism of
the quotient monoidal functor, is the image of their tensor product. -/
theorem quotientFunctor_map_tensorHom_comp_μ (I : TensorIdeal k C) {X₁ Y₁ X₂ Y₂ : C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (I.quotientMonoidalFunctor.1.map f ⊗ₘ I.quotientMonoidalFunctor.1.map g) ≫
        Functor.LaxMonoidal.μ I.quotientMonoidalFunctor.1 Y₁ Y₂ =
      I.quotientMonoidalFunctor.1.map (f ⊗ₘ g) := by
  rw [(quotientFunctor_μ_and_ε I Y₁ Y₂).1]
  exact (Category.comp_id _).trans (I.quotientFunctor_map_tensorHom f g).symm

/-- The tensor product of the quotient does not depend on representatives: morphisms that
differ by members of the ideal have tensor products that differ by a member of the ideal. -/
theorem tensorHom_sub_tensorHom_mem (I : TensorIdeal k C) {X₁ Y₁ X₂ Y₂ : C} {f f' : X₁ ⟶ Y₁}
    {g g' : X₂ ⟶ Y₂} (hf : f - f' ∈ I.hom X₁ Y₁) (hg : g - g' ∈ I.hom X₂ Y₂) :
    (f ⊗ₘ g) - (f' ⊗ₘ g') ∈ I.hom (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) := by
  rw [← I.quotientFunctor_map_eq_iff, I.quotientFunctor_map_tensorHom,
    I.quotientFunctor_map_tensorHom, (I.quotientFunctor_map_eq_iff f f').2 hf,
    (I.quotientFunctor_map_eq_iff g g').2 hg]

/-- The tensor product of a morphism of the quotient with the image of a member of the ideal,
on either side, is zero. -/
theorem tensorHom_map_eq_zero_of_mem (I : TensorIdeal k C) {X₁ Y₁ : C} {f : X₁ ⟶ Y₁}
    (hf : f ∈ I.hom X₁ Y₁) {X₂ Y₂ : I.Quotient} (g : X₂ ⟶ Y₂) :
    I.quotientMonoidalFunctor.1.map f ⊗ₘ g = 0 ∧ g ⊗ₘ I.quotientMonoidalFunctor.1.map f = 0 := by
  rw [(I.quotientFunctor_map_eq_zero_iff f).2 hf]
  exact ⟨MonoidalPreadditive.zero_tensor g, MonoidalPreadditive.tensor_zero g⟩

/-- The tensor product of the quotient is linear in each factor. -/
theorem smul_tensorHom_smul (I : TensorIdeal k C) {X₁ Y₁ X₂ Y₂ : I.Quotient} (a b : k)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (a • f) ⊗ₘ (b • g) = (a * b) • (f ⊗ₘ g) := by
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm b a]

end General

section Models

variable (k : Type) [Field k]

/-- In every quotient of the linear category of the ordinals the tensor product keeps the
order of the factors: the product of the images of `1` and `ω` is the image of `1 + ω = ω`,
and the product of the images of `ω` and `1` is the image of `ω + 1`, a different object. -/
theorem quotientFunctor_obj_tensor_ordinal
    (I : TensorIdeal k (HomSystem.ofLE k k Ordinal.{0}).Cat) :
    (I.quotientMonoidalFunctor.1.obj ⟨1⟩ ⊗
        I.quotientMonoidalFunctor.1.obj ⟨Ordinal.omega0⟩).as.as = Ordinal.omega0 ∧
      (I.quotientMonoidalFunctor.1.obj ⟨Ordinal.omega0⟩ ⊗
        I.quotientMonoidalFunctor.1.obj ⟨1⟩).as.as =
        Ordinal.omega0 + 1 ∧
      I.quotientMonoidalFunctor.1.obj ⟨1⟩ ⊗ I.quotientMonoidalFunctor.1.obj ⟨Ordinal.omega0⟩ ≠
        I.quotientMonoidalFunctor.1.obj ⟨Ordinal.omega0⟩ ⊗ I.quotientMonoidalFunctor.1.obj ⟨1⟩ := by
  refine ⟨Ordinal.one_add_omega0, rfl, fun h => ?_⟩
  have h' : (1 : Ordinal.{0}) + Ordinal.omega0 = Ordinal.omega0 + 1 :=
    congrArg (fun X : I.Quotient => X.as.as) h
  rw [Ordinal.one_add_omega0] at h'
  exact (lt_add_one Ordinal.omega0).ne h'

/-- A value in every quotient of the linear category of the integers, whose spaces of
morphisms have dimension at most one: if a non-zero morphism from `X` to `Y` is a member of the
ideal, then every morphism of the quotient from `X` to `Y` is zero. -/
theorem quotient_hom_eq_zero_of_mem_of_ne_zero (I : TensorIdeal k (HomSystem.ofLE k k ℤ).Cat)
    {X Y : (HomSystem.ofLE k k ℤ).Cat} {f : X ⟶ Y} (hf : f ∈ I.hom X Y) (hne : f ≠ 0)
    (g : I.quotientMonoidalFunctor.1.obj X ⟶ I.quotientMonoidalFunctor.1.obj Y) : g = 0 := by
  obtain ⟨g', rfl⟩ := I.quotientFunctor_map_surjective X Y g
  have hval : f.1 ≠ 0 := fun h => hne (HomSystem.hom_ext h)
  have e : g' = (g'.1 / f.1) • f :=
    HomSystem.hom_ext (by rw [HomSystem.smul_val, smul_eq_mul, div_mul_cancel₀ _ hval])
  rw [e, Functor.map_smul, (I.quotientFunctor_map_eq_zero_iff f).2 hf, smul_zero]

/-- In the quotient of the linear category of the integers by the ideal of threshold `1`
there is no non-zero morphism between different objects: every morphism of the category
between different objects becomes zero, in particular the generator from `0` to `1`. -/
theorem quotient_thresholdIdeal_map_eq_zero {X Y : LinInt k} (h : X.as ≠ Y.as) (f : X ⟶ Y) :
    (thresholdIdeal k 1).quotientMonoidalFunctor.1.map f = 0 := by
  refine ((thresholdIdeal k 1).quotientFunctor_map_eq_zero_iff f).2 ?_
  rw [mem_thresholdIdeal_iff]
  by_cases hle : X.as ≤ Y.as
  · exact Or.inl (by
      simp only [Nat.cast_one]
      omega)
  · exact Or.inr (HomSystem.eq_zero_of_not_le f hle)

/-- In the quotient of the linear category of the integers by the ideal of threshold `1` the
endomorphisms of every object survive: the quotient functor is injective on them. -/
theorem quotient_thresholdIdeal_map_end_injective (X : LinInt k) :
    Function.Injective ((thresholdIdeal k 1).quotientMonoidalFunctor.1.map : (X ⟶ X) → _) := by
  intro f g hfg
  have := ((thresholdIdeal k 1).quotientFunctor_map_eq_iff f g).1 hfg
  rw [mem_thresholdIdeal_iff] at this
  rcases this with h | h
  · simp at h
  · exact sub_eq_zero.1 h

/-- In the quotient of the linear category of the integers by the morphisms between different
objects, the tensor product of the images of two endomorphisms is the image of the endomorphism
whose value is the product of their values. -/
theorem quotient_thresholdIdeal_tensorHom_end (X Y : LinInt k) (a b : k) :
    (thresholdIdeal k 1).quotientMonoidalFunctor.1.map (LinInt.homOfLE (le_refl X.as) a) ⊗ₘ
        (thresholdIdeal k 1).quotientMonoidalFunctor.1.map (LinInt.homOfLE (le_refl Y.as) b) =
      (thresholdIdeal k 1).quotientMonoidalFunctor.1.map
        (LinInt.homOfLE (le_refl (X ⊗ Y).as) (a * b)) := by
  rw [← (thresholdIdeal k 1).quotientFunctor_map_tensorHom]
  exact congrArg _ (HomSystem.hom_ext (by simp [LinInt.homOfLE]))

/-- In the quotient of the linear category of the integers by the morphisms between different
objects, the tensor product of the images of two endomorphisms, followed by the structure
morphism of the quotient monoidal functor, is the image of the endomorphism whose value is the
product of their values: the structure morphism changes no value. -/
theorem quotient_thresholdIdeal_tensorHom_comp_μ (X Y : LinInt k) (a b : k) :
    ((thresholdIdeal k 1).quotientMonoidalFunctor.1.map (LinInt.homOfLE (le_refl X.as) a) ⊗ₘ
        (thresholdIdeal k 1).quotientMonoidalFunctor.1.map (LinInt.homOfLE (le_refl Y.as) b)) ≫
      Functor.LaxMonoidal.μ (thresholdIdeal k 1).quotientMonoidalFunctor.1 X Y =
      (thresholdIdeal k 1).quotientMonoidalFunctor.1.map
        (LinInt.homOfLE (le_refl (X ⊗ Y).as) (a * b)) := by
  rw [(quotientFunctor_μ_and_ε (thresholdIdeal k 1) X Y).1]
  exact (Category.comp_id _).trans (quotient_thresholdIdeal_tensorHom_end k X Y a b)

/-- In that quotient the unit morphism of the quotient monoidal functor, followed by the image
of an endomorphism of the unit object, is that image: the unit morphism changes no value. -/
theorem quotient_thresholdIdeal_ε_comp (a : k) :
    Functor.LaxMonoidal.ε (thresholdIdeal k 1).quotientMonoidalFunctor.1 ≫
        (thresholdIdeal k 1).quotientMonoidalFunctor.1.map
          (LinInt.homOfLE (le_refl (𝟙_ (LinInt k)).as) a) =
      (thresholdIdeal k 1).quotientMonoidalFunctor.1.map
        (LinInt.homOfLE (le_refl (𝟙_ (LinInt k)).as) a) := by
  rw [(quotientFunctor_μ_and_ε (thresholdIdeal k 1) (𝟙_ (LinInt k)) (𝟙_ (LinInt k))).2]
  exact Category.id_comp _

/-- The quotient of the linear category of the integers by the ideal of threshold `1` is its
quotient by the negligible morphisms: a morphism becomes zero in the quotient exactly when its
trace against every morphism in the opposite direction vanishes. -/
theorem quotient_thresholdIdeal_map_eq_zero_iff {X Y : LinInt k} (f : X ⟶ Y) :
    (thresholdIdeal k 1).quotientMonoidalFunctor.1.map f = 0 ↔
      ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0 := by
  rw [forall_leftTrace_comp_eq_zero_iff]
  exact (thresholdIdeal k 1).quotientFunctor_map_eq_zero_iff f

/-- In that quotient the tensor product of the image of the generator from `0` to `1` with
any morphism is zero, although the tensor product of the generator with an identity is not
zero in the category. -/
theorem quotient_thresholdIdeal_generator_tensorHom {X Y : (thresholdIdeal k 1).Quotient}
    (g : X ⟶ Y) :
    (thresholdIdeal k 1).quotientMonoidalFunctor.1.map
        (LinInt.homOfLE (X := ⟨0⟩) (Y := ⟨1⟩) zero_le_one 1) ⊗ₘ g = 0 ∧
      (LinInt.homOfLE (X := ⟨0⟩) (Y := ⟨1⟩) zero_le_one (1 : k)) ⊗ₘ 𝟙 (⟨0⟩ : LinInt k) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [quotient_thresholdIdeal_map_eq_zero k (by simp)]
    exact MonoidalPreadditive.zero_tensor g
  · have := congrArg Subtype.val h
    simp [LinInt.homOfLE] at this

end Models

section Transfer

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- For a braided category, the quotient monoidal functor with its own monoidal structure is a
braided functor to the quotient. -/
theorem quotientMonoidalFunctor_braided [BraidedCategory C] (I : TensorIdeal k C) :
    ∃ F : I.quotientMonoidalFunctor.1.Braided, F.toMonoidal = I.quotientMonoidalFunctor.2 := by
  refine ⟨{ toMonoidal := I.quotientMonoidalFunctor.2, braided := fun X Y => ?_ }, rfl⟩
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The quotient of a symmetric category is symmetric for the braiding that makes the quotient
functor braided. -/
theorem quotient_symmetric [SymmetricCategory C] (I : TensorIdeal k C) :
    ∃ S : SymmetricCategory I.Quotient,
      S.toBraidedCategory = TensorIdeal.Quotient.braidedCategory I := by
  refine ⟨{ toBraidedCategory := TensorIdeal.Quotient.braidedCategory I, symmetry := ?_ }, rfl⟩
  rintro ⟨X⟩ ⟨Y⟩
  have h := congrArg I.quotientFunctor.map (SymmetricCategory.symmetry X Y)
  rw [Functor.map_comp, Functor.map_id] at h
  exact h

/-- The quotient monoidal functor transports right and left duals: through its structure
morphisms the images of the coevaluations are those of the quotient. -/
theorem quotientMonoidalFunctor_map_duals [RigidCategory C] (I : TensorIdeal k C) (X : C) :
    (η_ (I.quotientMonoidalFunctor.1.obj X)
        ((I.quotientMonoidalFunctor.1.obj X)ᘁ : I.Quotient) =
      Functor.LaxMonoidal.ε I.quotientMonoidalFunctor.1 ≫
        I.quotientMonoidalFunctor.1.map (η_ X (Xᘁ : C)) ≫
        Functor.OplaxMonoidal.δ I.quotientMonoidalFunctor.1 X (Xᘁ : C)) ∧
    (η_ (ᘁ(I.quotientMonoidalFunctor.1.obj X) : I.Quotient)
        (I.quotientMonoidalFunctor.1.obj X) =
      Functor.LaxMonoidal.ε I.quotientMonoidalFunctor.1 ≫
        I.quotientMonoidalFunctor.1.map (η_ (ᘁX : C) X) ≫
        Functor.OplaxMonoidal.δ I.quotientMonoidalFunctor.1 (ᘁX : C) X) := by
  constructor
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The quotient monoidal functor carries pivotal isomorphisms and traces to those of the
quotient. -/
theorem quotientMonoidalFunctor_map_pivotal [RightRigidCategory C] [PivotalCategoryB C]
    (I : TensorIdeal k C) {X : C} (f : X ⟶ X) :
    (PivotalCategoryB.pivotalIso (I.quotientMonoidalFunctor.1.obj X)).hom =
        I.quotientMonoidalFunctor.1.map (PivotalCategoryB.pivotalIso X).hom ∧
      PivotalCategoryB.leftTrace (I.quotientMonoidalFunctor.1.map f) =
        I.quotientMonoidalFunctor.1.map (PivotalCategoryB.leftTrace f) :=
  ⟨rfl, (I.quotientFunctor_map_leftTrace f).symm⟩

/-- The quotient of a spherical category is spherical. -/
theorem isSpherical_quotient [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
    (I : TensorIdeal k C) : IsSpherical I.Quotient :=
  TensorIdeal.quotient_isSpherical I

end Transfer

section GroupRepresentations

open Hopf

variable (k : Type) [Field k] (G : Type) [Group G] [Finite G]

/-- The left regular representation of a finite group. -/
noncomputable def regularRep : FDRep k (MonoidAlgebra k G) where
  V := MonoidAlgebra k G
  finite := Module.Finite.of_basis (MonoidAlgebra.basis G k)
  ρ := Algebra.lmul k (MonoidAlgebra k G)

/-- When the order of the group is zero in the field, the regular representation has zero
identity in the quotient of the representations by the negligible morphisms although it is not
zero itself, and the unit object of that quotient is not zero. -/
theorem quotient_negligible_regularRep (hG : (Nat.card G : k) = 0) :
    letI : PivotalCategoryB (FDRep k (MonoidAlgebra k G)) :=
      FDRep.pivotalCategory (isSphericalElem_one_monoidAlgebra).toIsPivotalElem
    𝟙 ((TensorIdeal.negligible k (FDRep k (MonoidAlgebra k G))).quotientMonoidalFunctor.1.obj
          (regularRep k G)) = 0 ∧
      𝟙 (𝟙_ (TensorIdeal.negligible k (FDRep k (MonoidAlgebra k G))).Quotient) ≠ 0 ∧
      𝟙 (regularRep k G) ≠ 0 := by
  classical
  let hg : IsSphericalElem k (1 : MonoidAlgebra k G) := isSphericalElem_one_monoidAlgebra
  let _ : PivotalCategoryB (FDRep k (MonoidAlgebra k G)) :=
    FDRep.pivotalCategory hg.toIsPivotalElem
  have : IsSpherical (FDRep k (MonoidAlgebra k G)) := FDRep.isSpherical_of_isSphericalElem hg
  have := Fintype.ofFinite G
  let b := MonoidAlgebra.basis G k
  refine ⟨?_, ?_, ?_⟩
  · rw [← Functor.map_id]
    refine (TensorIdeal.quotientFunctor_map_eq_zero_iff _ _).2 ?_
    rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
    intro g
    rw [Category.id_comp, FDRep.leftTrace_eq, HopfAlgebra.antipode_one,
      Hopf.quantumTrace_one_left]
    let φ : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G := g.1
    have hr : ∀ a : MonoidAlgebra k G, φ a = a * φ 1 := fun a => by
      have h : φ (a * 1) = a * φ 1 := LinearMap.congr_fun (g.2 a) (1 : MonoidAlgebra k G)
      rwa [mul_one] at h
    have htr : LinearMap.trace k (MonoidAlgebra k G) φ = 0 := by
      rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
      have hd : ∀ h : G, LinearMap.toMatrix b b φ h h = (φ 1).coeff 1 := fun h => by
        rw [LinearMap.toMatrix_apply, hr (b h)]
        change (MonoidAlgebra.single h 1 * φ 1).coeff h = _
        have e := MonoidAlgebra.coeff_single_mul_mul (φ 1) (1 : k) h (1 : G)
        rwa [mul_one, one_mul] at e
      simp only [Matrix.diag_apply, hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, hG, zero_mul]
    change LinearMap.trace k (MonoidAlgebra k G) φ • _ = 0
    rw [htr, zero_smul]
  · rw [show 𝟙_ (TensorIdeal.negligible k (FDRep k (MonoidAlgebra k G))).Quotient =
        (TensorIdeal.negligible k (FDRep k (MonoidAlgebra k G))).quotientFunctor.obj
          (𝟙_ (FDRep k (MonoidAlgebra k G))) from rfl, ← Functor.map_id, Ne,
      TensorIdeal.quotientFunctor_map_eq_zero_iff,
      TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
    intro h
    have h1 := h (𝟙 _)
    rw [Category.id_comp, FDRep.leftTrace_eq, HopfAlgebra.antipode_one,
      Hopf.quantumTrace_one_left] at h1
    refine FDRep.id_unit_ne_zero (k := k) (A := MonoidAlgebra k G) ?_
    rw [FDRep.id_val] at h1
    change LinearMap.trace k k LinearMap.id • _ = _ at h1
    rwa [LinearMap.trace_id, Module.finrank_self, Nat.cast_one, one_smul] at h1
  · intro h
    have h1 : (1 : MonoidAlgebra k G) = 0 := LinearMap.congr_fun (congrArg Subtype.val h)
      (show (regularRep k G).V from (1 : MonoidAlgebra k G))
    exact one_ne_zero h1

/-- Over the field with two elements the regular representation of the group of order two is
killed by semisimplification. -/
theorem quotient_negligible_regularRep_two :
    letI : PivotalCategoryB (FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) :=
      FDRep.pivotalCategory (isSphericalElem_one_monoidAlgebra).toIsPivotalElem
    𝟙 ((TensorIdeal.negligible (ZMod 2)
        (FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))).quotientMonoidalFunctor.1.obj
          (regularRep (ZMod 2) (Multiplicative (ZMod 2)))) = 0 := by
  have h : (Nat.card (Multiplicative (ZMod 2)) : ZMod 2) = 0 := by
    rw [show Nat.card (Multiplicative (ZMod 2)) = 2 by simp]
    rfl
  exact (quotient_negligible_regularRep (ZMod 2) (Multiplicative (ZMod 2)) h).1

end GroupRepresentations

end QuotientMonoidalSanity

end CategoryTheory
