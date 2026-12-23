/-
Tests for the extension of the scalars of a linear category.
-/
import Canon.Published3.Category.ScalarExtension
import Canon.RepresentationTheory.Categorification.QuantumSLTwo.Hom
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the extension of scalars

* The morphisms are the elements of `K ⊗ Hom(X, Y)`; over fields the dimensions of the spaces of
  morphisms do not change.
* The functor from `C` is linear, and universal among the linear functors to categories over `K`.
* The extension from `k` to `k` is `C`.
* The extension from the integers is the base change of a preadditive category.
* The one-dimensional complex vector space is simple, but not after extension of the real scalars of
  the category to the complex numbers: it has a proper idempotent.
-/

namespace Published3

open CategoryTheory TensorProduct

universe w w' v v' u u'

namespace ScalarExtension

section Basic

variable (k : Type w) [CommRing k] (K : Type w') [CommRing K] [Algebra k K] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C]

/-- The morphisms from `X` to `Y` are the elements of `K ⊗ Hom(X, Y)`. -/
theorem exists_linearEquiv_hom (X Y : C) :
    ∃ e : K ⊗[k] (X ⟶ Y) ≃ₗ[K] ((functor k K C).obj X ⟶ (functor k K C).obj Y),
      ∀ a f, e (a ⊗ₜ f) = a • (functor k K C).map f := by
  refine ⟨LinearEquiv.refl K (HomSpace k K X Y), fun a f => ?_⟩
  change a ⊗ₜ[k] f = a • ((1 : K) ⊗ₜ[k] f)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The functor is linear over `k`. -/
theorem functor_map_smul {X Y : C} (c : k) (f : X ⟶ Y) :
    (functor k K C).map (c • f) = algebraMap k K c • (functor k K C).map f := by
  change (1 : K) ⊗ₜ[k] (c • f) = algebraMap k K c • ((1 : K) ⊗ₜ[k] f)
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]

/-- The functor is additive. -/
instance : (functor k K C).Additive where
  map_add := TensorProduct.tmul_add _ _ _

/-- The functor to the extension from `k` to `k` is bijective on morphisms. -/
theorem functor_self_bijective (X Y : C) :
    Function.Bijective ((functor k k C).map : (X ⟶ Y) → _) :=
  (TensorProduct.lid k (X ⟶ Y)).symm.bijective

end Basic

section Universal

variable {k : Type w} [CommRing k] {K : Type w'} [CommRing K] [Algebra k K] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [Linear k D] [Linear K D] [∀ X Y : D, IsScalarTower k K (X ⟶ Y)]

variable (K) in
/-- The action on morphisms of the extension of a linear functor: `a ⊗ f` goes to `a F(f)`. -/
noncomputable def liftHom (F : C ⥤ D) [F.Additive] [F.Linear k] (X Y : C) :
    HomSpace k K X Y →ₗ[K] (F.obj X ⟶ F.obj Y) :=
  (F.mapLinearMap k).liftBaseChange K

theorem liftHom_compHom (F : C ⥤ D) [F.Additive] [F.Linear k] {X Y Z : C} (f : HomSpace k K X Y)
    (g : HomSpace k K Y Z) :
    liftHom K F X Z (compHom k K X Y Z f g) = liftHom K F X Y f ≫ liftHom K F Y Z g := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | tmul a f => induction g using TensorProduct.induction_on <;>
      simp_all [liftHom, compHom, mul_smul, smul_comm a]

variable (K) in
/-- The extension of a linear functor from `C` to a category over `K`. -/
noncomputable def lift (F : C ⥤ D) [F.Additive] [F.Linear k] : ScalarExtension k K C ⥤ D where
  obj (X : C) := F.obj X
  map {X Y : C} f := liftHom K F X Y f
  map_id (X : C) := by
    change (F.mapLinearMap k).liftBaseChange K ((1 : K) ⊗ₜ[k] 𝟙 X) = _
    simp
  map_comp := liftHom_compHom F

/-- A linear functor from `C` to a category over `K` extends in one way to a linear functor of the
extension of scalars. -/
theorem existsUnique_lift (F : C ⥤ D) [F.Additive] [F.Linear k] :
    ∃! F' : ScalarExtension k K C ⥤ D,
      F'.Additive ∧ F'.Linear K ∧ functor k K C ⋙ F' = F := by
  refine ⟨lift K F, ⟨⟨fun {X Y f g} => map_add (liftHom K F X Y) f g⟩,
    ⟨fun {X Y} f a => map_smul (liftHom K F X Y) a f⟩, ?_⟩, ?_⟩
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => ?_
    exact (by simp [liftHom, lift, functor] : _ = F.map f).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rintro F' ⟨_, _, rfl⟩
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun (X : C) (Y : C) f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    let χ := liftHom (k := k) K (functor k K C ⋙ F') X Y
    change F'.map f = χ f
    induction f using TensorProduct.induction_on with
    | zero => exact (F'.map_zero _ _).trans (map_zero χ).symm
    | add f f' hf hf' =>
      exact (F'.map_add (f := f) (g := f')).trans
        ((congrArg₂ _ hf hf').trans (map_add χ f f').symm)
    | tmul a f =>
      have h : (a ⊗ₜ[k] f : K ⊗[k] (X ⟶ Y)) = a • ((1 : K) ⊗ₜ[k] f) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      exact (congrArg F'.map h).trans (F'.map_smul a ((functor k K C).map f))

end Universal

/-- The extension of scalars from the integers is the base change of a preadditive category. -/
theorem exists_functor_extendScalars (K : Type w') [CommRing K] (C : Type u) [Category.{v} C]
    [Preadditive C] :
    ∃ F : ScalarExtension ℤ K C ⥤ ExtendScalars K C,
      Function.Bijective F.obj ∧ (∀ X Y, Function.Bijective (F.map : (X ⟶ Y) → _)) ∧
        functor ℤ K C ⋙ F = ExtendScalars.functor K C :=
  ⟨{ obj := fun X => ⟨X⟩, map := fun f => f },
    ⟨fun _ _ => congrArg ExtendScalars.as, fun X => ⟨X.as, rfl⟩⟩,
    fun _ _ => Function.bijective_id, rfl⟩

/-- Over fields the dimensions of the spaces of morphisms do not change. -/
theorem finrank_hom (k : Type w) [Field k] (K : Type w') [Field K] [Algebra k K] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] (X Y : C) :
    Module.finrank K ((functor k K C).obj X ⟶ (functor k K C).obj Y) =
      Module.finrank k (X ⟶ Y) :=
  let ⟨e, _⟩ := exists_linearEquiv_hom k K X Y
  e.finrank_eq.symm.trans Module.finrank_baseChange

/-- The one-dimensional complex vector space has a proper idempotent after extension of the real
scalars to the complex numbers. -/
theorem exists_idempotent :
    ∃ e : (functor ℝ ℂ (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ) ⟶
        (functor ℝ ℂ (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ),
      e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 _ := by
  let V := ModuleCat.of ℂ ℂ
  let J : V ⟶ V := ModuleCat.ofHom (Complex.I • LinearMap.id)
  have hJ : J ≫ J = -𝟙 V := by
    ext
    simp [J, V]
  let g : (V ⟶ V) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (f.hom (1 : ℂ)).re
      map_add' := fun f f' => Complex.add_re _ _
      map_smul' := fun c f => Complex.re_ofReal_mul c _ }
  let φ : ℂ ⊗[ℝ] (V ⟶ V) →ₗ[ℝ] ℝ :=
    TensorProduct.lift ((LinearMap.mul ℝ ℝ).compl₁₂ Complex.reLm g)
  let E : ℂ ⊗[ℝ] (V ⟶ V) := (1 / 2 : ℂ) ⊗ₜ[ℝ] 𝟙 V + (Complex.I / 2) ⊗ₜ[ℝ] J
  have hE : φ E = 1 / 2 := by
    simp [φ, E, g, J, V]
  refine ⟨E, ?_, fun h => ?_, fun h => ?_⟩
  · have h : ∀ (a b : ℂ) (f f' : V ⟶ V),
        compHom ℝ ℂ V V V (a ⊗ₜ[ℝ] f) (b ⊗ₜ[ℝ] f') = (a * b) ⊗ₜ[ℝ] (f ≫ f') := fun _ _ _ _ => rfl
    change compHom ℝ ℂ V V V E E = E
    have h1 : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
    have h2 : (Complex.I / 2) * (Complex.I / 2) = -(1 / 4) := by
      rw [div_mul_div_comm, Complex.I_mul_I]
      norm_num
    have h3 : (1 / 2 : ℂ) * (Complex.I / 2) = Complex.I / 4 := by ring
    have h4 : (Complex.I / 2) * (1 / 2 : ℂ) = Complex.I / 4 := by ring
    simp only [E, map_add, LinearMap.add_apply, h, hJ, h1, h2, h3, h4, Category.id_comp,
      Category.comp_id, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    have h5 : (1 / 2 : ℂ) = 1 / 4 + 1 / 4 := by norm_num
    have h6 : Complex.I / 2 = Complex.I / 4 + Complex.I / 4 := by ring
    rw [h5, h6, TensorProduct.add_tmul, TensorProduct.add_tmul]
    abel
  · have h0 : φ E = 0 := (congrArg φ h).trans (map_zero φ)
    rw [hE] at h0
    norm_num at h0
  · have h0 : φ E = φ ((1 : ℂ) ⊗ₜ[ℝ] 𝟙 V) := congrArg φ h
    rw [hE] at h0
    simp [φ, g, V] at h0

end ScalarExtension

end Published3
