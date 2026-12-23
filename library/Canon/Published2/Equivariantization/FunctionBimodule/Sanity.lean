import Canon.Published2.Equivariantization.FunctionBimodule
import Canon.Published2.TwistedBimodule
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Tests for `Published2.Equivariantization.bimoduleComponent`

* `regular`: the algebra of functions, as a bimodule over itself, has degree `1`.
* `twisted`: twisted by the right translation by `d`, it has degree `d`.
* `hom_eq_zero`: a morphism between bimodules of different degrees is `0`.
-/

namespace Published2.FunctionBimoduleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Induction Equivariantization
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η)

universe w v u

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasFiniteBiproducts C] (T : GroupAction G C)

/-- The projection of the algebra of functions to a summand. -/
noncomputable def proj (g : G) : (functionAlgebra T).X.obj ⟶ (T.F g).obj (𝟙_ C) :=
  biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g

/-- The inclusion of a summand in the algebra of functions. -/
noncomputable def incl (g : G) : (T.F g).obj (𝟙_ C) ⟶ (functionAlgebra T).X.obj :=
  biproduct.ι (fun g => (T.F g).obj (𝟙_ C)) g

variable {T} in
theorem hom_ext {X : C} {f f' : X ⟶ (functionAlgebra T).X.obj} (h : ∀ g, f ≫ proj T g = f' ≫ proj T g) :
    f = f' :=
  biproduct.hom_ext _ _ h

theorem incl_proj_self (g : G) : incl T g ≫ proj T g = 𝟙 _ :=
  biproduct.ι_π_self _ _

theorem incl_proj_ne {g h : G} (hgh : g ≠ h) : incl T g ≫ proj T h = 0 :=
  biproduct.ι_π_ne _ hgh

@[reassoc]
theorem mul_proj (g : G) : (MonObj.mul (X := (functionAlgebra T).X)).1 ≫ proj T g =
    (proj T g ⊗ₘ proj T g) ≫ μ (T.F g) _ _ ≫ (T.F g).map (λ_ (𝟙_ C)).hom := by
  change (tensorMap T (𝟙_ C) (𝟙_ C) ≫ biproduct.map fun g => (T.F g).map (λ_ (𝟙_ C)).hom) ≫
    biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g = _
  rw [Category.assoc, biproduct.map_π, tensorMap_π_assoc]
  rfl

theorem one_proj (g : G) : (MonObj.one (X := (functionAlgebra T).X)).1 ≫ proj T g = ε (T.F g) := by
  change (unitMap T ≫ biproduct.map fun g => (T.F g).map (𝟙 (𝟙_ C))) ≫
    biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g = _
  rw [Category.assoc, biproduct.map_π, ← Category.assoc, unitMap_π, CategoryTheory.Functor.map_id,
    Category.comp_id]

section

variable [MonoidalPreadditive C]

/-- The left multiplication by this function is the projection to a summand. -/
theorem delta_mul (g : G) :
    (λ_ (functionAlgebra T).X.obj).inv ≫ (ε (T.F g) ≫ incl T g) ▷ (functionAlgebra T).X.obj ≫
      (MonObj.mul (X := (functionAlgebra T).X)).1 = proj T g ≫ incl T g := by
  refine hom_ext fun k => ?_
  rw [Category.assoc, Category.assoc, mul_proj, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc, Category.id_comp]
  by_cases h : g = k
  · subst h
    rw [incl_proj_self, Category.comp_id, Category.comp_id, tensorHom_def'_assoc,
      ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  · rw [incl_proj_ne T h]
    simp

/-- The right multiplication by this function is the projection to a summand. -/
theorem mul_delta (g : G) :
    (ρ_ (functionAlgebra T).X.obj).inv ≫ (functionAlgebra T).X.obj ◁ (ε (T.F g) ≫ incl T g) ≫
      (MonObj.mul (X := (functionAlgebra T).X)).1 = proj T g ≫ incl T g := by
  refine hom_ext fun k => ?_
  rw [Category.assoc, Category.assoc, mul_proj, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc, Category.id_comp]
  by_cases h : g = k
  · subst h
    rw [incl_proj_self, Category.comp_id, Category.comp_id, tensorHom_def_assoc, unitors_equal,
      ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  · rw [incl_proj_ne T h]
    simp

/-- The algebra of functions, as a bimodule over itself, has degree `1`. -/
theorem regular : bimoduleComponent T 1 (Bimod.regular (functionAlgebra T)) := fun g => by
  rw [mul_one]
  exact (delta_mul T g).trans (mul_delta T g).symm

end

/-- The right translation by `d`: the translate of a function has at `g` the value of the function
at `g * d⁻¹`. -/
noncomputable def translateHom (d : G) : (functionAlgebra T).X.obj ⟶ (functionAlgebra T).X.obj :=
  biproduct.lift fun g => proj T (g * d⁻¹) ≫ η (T.F (g * d⁻¹)) ≫ ε (T.F g)

theorem translateHom_proj (d g : G) :
    translateHom T d ≫ proj T g = proj T (g * d⁻¹) ≫ η (T.F (g * d⁻¹)) ≫ ε (T.F g) :=
  biproduct.lift_π _ _

theorem u_proj (h g : G) : ((functionAlgebra T).X.u h).hom ≫ proj T (h * g) =
    (T.F h).map (proj T g) ≫ (T.γ h g).hom.app (𝟙_ C) :=
  permuteIso_comp_π T (𝟙_ C) h g

omit [Preadditive C] [HasFiniteBiproducts C] [Finite G] in
theorem μ_map_leftUnitor (g : G) : μ (T.F g) (𝟙_ C) (𝟙_ C) ≫ (T.F g).map (λ_ (𝟙_ C)).hom =
    (η (T.F g) ⊗ₘ η (T.F g)) ≫ (λ_ (𝟙_ C)).hom ≫ ε (T.F g) := by
  rw [tensorHom_def_assoc, leftUnitor_naturality_assoc, Functor.Monoidal.η_ε, Category.comp_id,
    Functor.LaxMonoidal.left_unitality, ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε,
    id_whiskerRight, Category.id_comp]

omit [Preadditive C] [HasFiniteBiproducts C] [Finite G] in
theorem map_ε_γ (h g : G) :
    (T.F h).map (ε (T.F g)) ≫ (T.γ h g).hom.app (𝟙_ C) = η (T.F h) ≫ ε (T.F (h * g)) := by
  rw [← cancel_mono (η (T.F (h * g))), Category.assoc, T.γ_app_unit, ← Functor.map_comp_assoc]
  simp

/-- The right translation by `d` as a morphism of algebras. -/
noncomputable def translate (d : G) : functionAlgebra T ⟶ functionAlgebra T where
  hom := ⟨translateHom T d, fun h => by
    refine hom_ext fun k => ?_
    obtain ⟨l, rfl⟩ : ∃ l, h * l = k := ⟨h⁻¹ * k, by simp⟩
    rw [Category.assoc, Category.assoc, u_proj, translateHom_proj, ← Functor.map_comp_assoc,
      translateHom_proj, mul_assoc, reassoc_of% u_proj, reassoc_of% T.γ_app_unit, Functor.map_comp,
      Functor.map_comp, Category.assoc, Category.assoc, map_ε_γ]⟩
  isMonHom_hom :=
    { one_hom := Equivariant.hom_ext <| hom_ext fun g => by
        change (_ ≫ translateHom T d) ≫ _ = _
        rw [Category.assoc, translateHom_proj, reassoc_of% one_proj, one_proj]
        simp
      mul_hom := Equivariant.hom_ext <| hom_ext fun g => by
        change ((MonObj.mul (X := (functionAlgebra T).X)).1 ≫ translateHom T d) ≫ proj T g =
          ((translateHom T d ▷ (functionAlgebra T).X.obj ≫
            (functionAlgebra T).X.obj ◁ translateHom T d) ≫
              (MonObj.mul (X := (functionAlgebra T).X)).1) ≫ proj T g
        rw [← tensorHom_def, Category.assoc, Category.assoc, translateHom_proj, mul_proj_assoc, mul_proj,
          tensorHom_comp_tensorHom_assoc, translateHom_proj, μ_map_leftUnitor, reassoc_of% μ_map_leftUnitor]
        simp }

theorem delta_proj {g h : G} (e : g = h) :
    ε (T.F g) ≫ incl T g ≫ proj T h ≫ η (T.F h) = 𝟙 _ := by
  subst e
  rw [reassoc_of% incl_proj_self, Functor.Monoidal.ε_η]

theorem delta_translate (d g : G) :
    (ε (T.F g) ≫ incl T g) ≫ translateHom T d = ε (T.F (g * d)) ≫ incl T (g * d) := by
  refine hom_ext fun k => ?_
  rw [Category.assoc, Category.assoc, Category.assoc, translateHom_proj]
  by_cases h : g * d = k
  · rw [reassoc_of% delta_proj T (eq_mul_inv_of_mul_eq h)]
    subst h
    rw [incl_proj_self, Category.comp_id]
  · rw [incl_proj_ne T h, reassoc_of% incl_proj_ne T fun e => h (eq_mul_inv_iff_mul_eq.1 e)]
    simp

variable [MonoidalPreadditive C]

/-- The algebra of functions, with the left action twisted by the right translation by `d`, has
degree `d`. -/
theorem twisted (d : G) :
    bimoduleComponent T d (twistedBimodule (translate T d) (Bimod.regular (functionAlgebra T))) :=
  fun g => by
    have h := mul_delta T (g * d)
    rw [← delta_mul, ← delta_translate T d g, comp_whiskerRight_assoc, delta_translate T d g] at h
    exact h.symm

omit [Preadditive C] [HasFiniteBiproducts C] [MonoidalPreadditive C] in
theorem act_comp {X A : C} {r : X ⊗ A ⟶ X} {m : A ⊗ A ⟶ A} (h : X ◁ m ≫ r = (α_ X A A).inv ≫ r ▷ A ≫ r)
    (a b : 𝟙_ C ⟶ A) : ((ρ_ X).inv ≫ X ◁ a ≫ r) ≫ (ρ_ X).inv ≫ X ◁ b ≫ r =
      (ρ_ X).inv ≫ X ◁ (a ≫ (ρ_ A).inv ≫ A ◁ b ≫ m) ≫ r := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, h]
  rw [rightUnitor_inv_naturality_assoc r, ← whisker_exchange_assoc r]
  simp

variable {T} (M N : Bimod (functionAlgebra T) (functionAlgebra T))

/-- The right action of an element of the algebra. -/
noncomputable def right (a : 𝟙_ C ⟶ (functionAlgebra T).X.obj) : N.X.obj ⟶ N.X.obj :=
  (ρ_ N.X.obj).inv ≫ N.X.obj ◁ a ≫ N.actRight.1

theorem right_comp (a : 𝟙_ C ⟶ (functionAlgebra T).X.obj) (g : G) :
    right N a ≫ right N (ε (T.F g) ≫ incl T g) = right N (a ≫ proj T g ≫ incl T g) := by
  rw [← mul_delta]
  exact act_comp (congrArg (·.1) N.right_assoc) _ _

omit [MonoidalPreadditive C] in
theorem right_one : right N (MonObj.one (X := (functionAlgebra T).X)).1 = 𝟙 _ := by
  have h : N.X.obj ◁ (MonObj.one (X := (functionAlgebra T).X)).1 ≫ N.actRight.1 =
      (ρ_ _).hom := congrArg (·.1) N.actRight_one
  rw [right, h, Iso.inv_hom_id]

theorem right_sum {f : M.X.obj ⟶ N.X.obj} (h : ∀ g, f ≫ right N (ε (T.F g) ≫ incl T g) = 0) : f = 0 := by
  have := Fintype.ofFinite G
  have h₁ : (MonObj.one (X := (functionAlgebra T).X)).1 = ∑ g, ε (T.F g) ≫ incl T g := by
    refine hom_ext fun k => ?_
    rw [one_proj, Preadditive.sum_comp, Finset.sum_eq_single k]
    · rw [Category.assoc, incl_proj_self, Category.comp_id]
    · intro g _ hg
      rw [Category.assoc, incl_proj_ne T hg, comp_zero]
    · simp
  have h₂ : right N (∑ g, ε (T.F g) ≫ incl T g) = ∑ g, right N (ε (T.F g) ≫ incl T g) := by
    simp only [right, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  rw [← Category.comp_id f, ← right_one, h₁, h₂, Preadditive.comp_sum, Finset.sum_eq_zero fun g _ => h g]

theorem hom_eq_zero {M N : Bimod (functionAlgebra T) (functionAlgebra T)} {d d' : G}
    (hM : bimoduleComponent T d M) (hN : bimoduleComponent T d' N) (hd : d ≠ d') (f : M ⟶ N) :
    f.hom.1 = 0 := by
  have h₀ (a : 𝟙_ C ⟶ (functionAlgebra T).X.obj) : right M a ≫ f.hom.1 = f.hom.1 ≫ right N a := by
    have h : M.actRight.1 ≫ f.hom.1 = f.hom.1 ▷ (functionAlgebra T).X.obj ≫ N.actRight.1 :=
      congrArg (·.1) f.right_act_hom
    rw [right, right]
    simp [h, whisker_exchange_assoc]
  have h₁ (g : G) : f.hom.1 ≫ right N (ε (T.F (g * d)) ≫ incl T (g * d)) =
      f.hom.1 ≫ right N (ε (T.F (g * d')) ≫ incl T (g * d')) := by
    have h : M.actLeft.1 ≫ f.hom.1 = (functionAlgebra T).X.obj ◁ f.hom.1 ≫ N.actLeft.1 :=
      congrArg (·.1) f.left_act_hom
    have hM' : right M (ε (T.F (g * d)) ≫ incl T (g * d)) =
        (λ_ M.X.obj).inv ≫ (ε (T.F g) ≫ incl T g) ▷ M.X.obj ≫ M.actLeft.1 := (hM g).symm
    have hN' : right N (ε (T.F (g * d')) ≫ incl T (g * d')) =
        (λ_ N.X.obj).inv ≫ (ε (T.F g) ≫ incl T g) ▷ N.X.obj ≫ N.actLeft.1 := (hN g).symm
    rw [← h₀, hM', hN']
    simp [h, ← whisker_exchange_assoc]
  refine right_sum M N fun g => ?_
  obtain ⟨x, rfl⟩ : ∃ x, x * d = g := ⟨g * d⁻¹, by simp⟩
  have h₂ : right N (ε (T.F (x * d)) ≫ incl T (x * d)) = right N (ε (T.F (x * d)) ≫ incl T (x * d)) ≫
      right N (ε (T.F (x * d)) ≫ incl T (x * d)) := by
    rw [right_comp, Category.assoc, reassoc_of% incl_proj_self]
  rw [h₂, reassoc_of% h₁, right_comp, Category.assoc,
    reassoc_of% incl_proj_ne T fun e => hd (mul_left_cancel e).symm]
  simp [right]

end Published2.FunctionBimoduleSanity
