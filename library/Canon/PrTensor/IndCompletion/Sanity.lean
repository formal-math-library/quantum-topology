/-
Tests for ind-completions, finite semisimple categories in the presentable setting, and
functors that preserve compact objects.
-/
import Canon.PrTensor.IndCompletion
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.IndCompletion
import Canon.Lemmas.PrTensor.IndObjects
import Canon.Lemmas.PrTensor.IndSimple
import Canon.Lemmas.PrTensor.ModuleCompact
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.CategoryTheory.Presentable.Adjunction

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

section Vect

variable (k : Type u) [Field k]

/-- The compact objects of the category of vector spaces are the finite-dimensional
spaces. -/
theorem isFinitelyPresentable_moduleCat_iff (V : ModuleCat.{u} k) :
    IsFinitelyPresentable.{u} V ↔ Module.Finite k V :=
  ⟨PrTensorLemmas.finite_of_isFinitelyPresentable k V,
    fun _ => PrTensorLemmas.isFinitelyPresentable_of_finite k V⟩

/-- The inclusion of the finite-dimensional vector spaces exhibits the category of all
vector spaces as their ind-completion. -/
theorem isIndCompletion_forget₂_fgModuleCat :
    IsIndCompletion (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) where
  full := inferInstance
  faithful := inferInstance
  isFinitelyPresentable_obj X := PrTensorLemmas.isFinitelyPresentable_of_finite k X.obj
  hasFilteredColimits := inferInstance
  exists_isColimit Y := by
    obtain ⟨J, hJ, hJ', F, c, hc, h⟩ := PrTensorLemmas.exists_filtered_isColimit_fgModuleCat k Y
    exact ⟨J, hJ, hJ', F, c, hc, ⟨eqToIso h⟩⟩

/-- The identity functor of the category of vector spaces does not exhibit an
ind-completion: its value on an infinite-dimensional space is not compact. -/
theorem not_isIndCompletion_id_moduleCat : ¬ IsIndCompletion (𝟭 (ModuleCat.{u} k)) := fun h =>
  PrTensorLemmas.not_finite_finsupp_nat k
    (PrTensorLemmas.finite_of_isFinitelyPresentable k (ModuleCat.of k (ℕ →₀ k))
      (h.isFinitelyPresentable_obj (ModuleCat.of k (ℕ →₀ k))))

/-- The identity functor of the category of finite-dimensional vector spaces does not
exhibit an ind-completion: that category lacks filtered colimits. -/
theorem not_isIndCompletion_id_fgModuleCat : ¬ IsIndCompletion (𝟭 (FGModuleCat.{u} k)) :=
  fun h => PrTensorLemmas.not_hasFilteredColimits_fgModuleCat k h.hasFilteredColimits

/-- The category of vector spaces is finite semisimple in the presentable setting: it is
the ind-completion of the finite semisimple category of finite-dimensional spaces. -/
theorem isFiniteSemisimple_moduleCat : IsFiniteSemisimple k (ModuleCat.{u} k) where
  exists_isIndCompletion :=
    ⟨FGModuleCat.{u} k, inferInstance, inferInstance, inferInstance,
      forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k), inferInstance,
      TensorCat.fgModuleCat_isFiniteAbelian, TensorCat.fgModuleCat_isSemisimple, inferInstance,
      isIndCompletion_forget₂_fgModuleCat k⟩

/-- The finite semisimple category of finite-dimensional vector spaces is not itself finite
semisimple in the presentable setting: it lacks filtered colimits. -/
theorem not_isFiniteSemisimple_fgModuleCat : ¬ IsFiniteSemisimple k (FGModuleCat.{u} k) := by
  rintro ⟨M₀, _, _, _, I, _, _, _, _, h⟩
  exact PrTensorLemmas.not_hasFilteredColimits_fgModuleCat k h.hasFilteredColimits

/-- Tensoring with a finite-dimensional vector space preserves compact objects. -/
theorem preservesCompactObjects_tensorLeft_of_finite (W : ModuleCat.{u} k) [Module.Finite k W] :
    PreservesCompactObjects (tensorLeft W) := fun X hX => by
  have := PrTensorLemmas.finite_of_isFinitelyPresentable k X hX
  have : Module.Finite k (W ⊗ X : ModuleCat.{u} k) :=
    inferInstanceAs (Module.Finite k (TensorProduct k W X))
  exact PrTensorLemmas.isFinitelyPresentable_of_finite k (W ⊗ X)

/-- Tensoring with an infinite-dimensional vector space, a cocontinuous functor, does not
preserve compact objects: it sends the ground field to an infinite-dimensional space. -/
theorem not_preservesCompactObjects_tensorLeft_finsupp :
    ¬ PreservesCompactObjects (tensorLeft (ModuleCat.of k (ℕ →₀ k))) := fun h => by
  have h1 := h (𝟙_ (ModuleCat.{u} k))
    (PrTensorLemmas.isFinitelyPresentable_of_finite k (ModuleCat.of k k))
  have h2 : Module.Finite k (ModuleCat.of k (ℕ →₀ k) ⊗ 𝟙_ (ModuleCat.{u} k) : ModuleCat.{u} k) :=
    PrTensorLemmas.finite_of_isFinitelyPresentable k _ h1
  exact PrTensorLemmas.not_finite_finsupp_nat k
    (Module.Finite.equiv (ρ_ (ModuleCat.of k (ℕ →₀ k))).toLinearEquiv)

end Vect

section General

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  {E : Type (u + 1)} [Category.{u} E]

/-- The identity functor preserves compact objects. -/
theorem preservesCompactObjects_id : PreservesCompactObjects (𝟭 C) := fun _ h => h

/-- A composite of functors that preserve compact objects preserves compact objects. -/
theorem preservesCompactObjects_comp {F : C ⥤ D} {G : D ⥤ E} (hF : PreservesCompactObjects F)
    (hG : PreservesCompactObjects G) : PreservesCompactObjects (F ⋙ G) :=
  fun X h => hG _ (hF X h)

end General

section Retract

variable {M₀ : Type (u + 1)} [Category.{u} M₀] {M : Type (u + 1)} [Category.{u} M]
  {I : M₀ ⥤ M}

/-- In an ind-completion every compact object is a retract of a value of the functor: its
identity factors through a stage of a filtered diagram of values. -/
theorem IsIndCompletion.exists_retract (hI : IsIndCompletion I) (Y : M)
    (hY : IsFinitelyPresentable.{u} Y) : ∃ X : M₀, Nonempty (Retract Y (I.obj X)) := by
  obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit Y
  obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc e.inv
  refine ⟨F.obj j, ⟨⟨p, c.ι.app j ≫ e.hom, ?_⟩⟩⟩
  rw [reassoc_of% hp, e.inv_hom_id]

/-- In an ind-completion the compact objects are exactly the retracts of the values of the
functor. -/
theorem IsIndCompletion.isFinitelyPresentable_iff (hI : IsIndCompletion I) (Y : M) :
    IsFinitelyPresentable.{u} Y ↔ ∃ X : M₀, Nonempty (Retract Y (I.obj X)) := by
  refine ⟨hI.exists_retract Y, ?_⟩
  rintro ⟨X, ⟨r⟩⟩
  have := hI.isFinitelyPresentable_obj X
  have := Cardinal.fact_isRegular_aleph0.{u}
  exact r.isCardinalPresentable _

/-- The category of modules over a Noetherian ring is the ind-completion of the category
of finitely generated modules: these are compact, and every module is the filtered colimit
of its finitely generated submodules. -/
theorem isIndCompletion_forget₂_fgModuleCat_of_isNoetherianRing (R : Type u) [Ring R]
    [IsNoetherianRing R] : IsIndCompletion (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)) where
  full := inferInstance
  faithful := inferInstance
  isFinitelyPresentable_obj X :=
    (PrTensorLemmas.isFinitelyPresentable_iff_finite
      ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).obj X)).2
        (inferInstanceAs (Module.Finite R X))
  hasFilteredColimits := inferInstance
  exists_isColimit Y := ⟨PrTensorLemmas.FGSub Y, inferInstance, inferInstance,
    PrTensorLemmas.fgSubFunctor Y, PrTensorLemmas.fgSubCocone Y,
    ⟨PrTensorLemmas.isColimitFGSubCocone Y⟩, ⟨Iso.refl _⟩⟩

/-- The inclusion of the zero spaces into the vector spaces is fully faithful with compact
values, but it is not an ind-completion: a colimit of zero spaces is zero. -/
theorem not_isIndCompletion_ι_isZero (k : Type u) [Field k] :
    ¬ IsIndCompletion (ObjectProperty.ι fun X : ModuleCat.{u} k => IsZero X) := by
  intro h
  obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := h.exists_isColimit (ModuleCat.of k k)
  have hzero : IsZero c.pt := by
    rw [IsZero.iff_id_eq_zero]
    exact hc.hom_ext fun j => (F.obj j).property.eq_of_src _ _
  have hk : IsZero (ModuleCat.of k k) := hzero.of_iso e.symm
  have hsub : Subsingleton k := ModuleCat.subsingleton_of_isZero hk
  exact one_ne_zero (Subsingleton.elim (1 : k) 0)

end Retract

section CompactPreserving

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]

/-- A left adjoint whose right adjoint preserves filtered colimits preserves compact
objects. -/
theorem preservesCompactObjects_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [PreservesFilteredColimitsOfSize.{u, u} G] : PreservesCompactObjects F := by
  intro X hX
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : G.IsCardinalAccessible Cardinal.aleph0.{u} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.2 inferInstance
  exact adj.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{u} X

/-- A functor out of an ind-completion preserves compact objects exactly when it sends the
values of the ind-completion functor to compact objects. -/
theorem IsIndCompletion.preservesCompactObjects_iff {M₀ : Type (u + 1)} [Category.{u} M₀]
    {I : M₀ ⥤ C} (hI : IsIndCompletion I) (F : C ⥤ D) :
    PreservesCompactObjects F ↔ ∀ X : M₀, IsFinitelyPresentable.{u} (F.obj (I.obj X)) := by
  refine ⟨fun h X => h _ (hI.isFinitelyPresentable_obj X), fun h Y hY => ?_⟩
  obtain ⟨X, ⟨r⟩⟩ := hI.exists_retract Y hY
  have := h X
  have := Cardinal.fact_isRegular_aleph0.{u}
  exact (r.map F).isCardinalPresentable _

/-- Tensoring with a vector space `V` preserves compact objects exactly when `V` is
finite-dimensional. -/
theorem preservesCompactObjects_tensorLeft_moduleCat_iff (k : Type u) [Field k]
    (V : ModuleCat.{u} k) : PreservesCompactObjects (tensorLeft V) ↔ Module.Finite k V := by
  constructor
  · intro h
    have h1 := h (𝟙_ (ModuleCat.{u} k)) (PrTensorLemmas.isFinitelyPresentable_regular k)
    have h2 : Module.Finite k (TensorProduct k V k) :=
      PrTensorLemmas.moduleFinite_of_isFinitelyPresentable _ h1
    exact Module.Finite.equiv (TensorProduct.rid k V)
  · intro hV
    exact preservesCompactObjects_tensorLeft_of_finite k V

/-- Under ind-completion, functors between the small categories give compact preserving
functors: if `I` and `J` exhibit ind-completions and the functor `F` between them restricts,
up to isomorphism, to a functor `F₀` between the small categories, then `F` preserves compact
objects. -/
theorem preservesCompactObjects_of_isIndCompletion_of_iso {M₀ : Type (u + 1)} [Category.{u} M₀]
    {N₀ : Type (u + 1)} [Category.{u} N₀] {I : M₀ ⥤ C} {J : N₀ ⥤ D} (hI : IsIndCompletion I)
    (hJ : IsIndCompletion J) (F₀ : M₀ ⥤ N₀) (F : C ⥤ D) (e : I ⋙ F ≅ F₀ ⋙ J) :
    PreservesCompactObjects F := by
  rw [hI.preservesCompactObjects_iff]
  intro X
  have : IsFinitelyPresentable.{u} ((F₀ ⋙ J).obj X) := hJ.isFinitelyPresentable_obj (F₀.obj X)
  have := Cardinal.fact_isRegular_aleph0.{u}
  exact isCardinalPresentable_of_iso (e.app X).symm _

/-- The inclusion of the finite-dimensional vector spaces into all vector spaces preserves
compact objects. -/
theorem preservesCompactObjects_forget₂_fgModuleCat (k : Type u) [Field k] :
    PreservesCompactObjects (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) :=
  fun X _ => PrTensorLemmas.isFinitelyPresentable_of_finite k X.obj

/-- The constant functor at an infinite-dimensional vector space does not preserve compact
objects: it sends the ground field, which is compact, to a space that is not. -/
theorem not_preservesCompactObjects_const_finsupp (k : Type u) [Field k] :
    ¬ PreservesCompactObjects
      ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k (ℕ →₀ k))) := fun h =>
  PrTensorLemmas.not_finite_finsupp_nat k
    (PrTensorLemmas.finite_of_isFinitelyPresentable k (ModuleCat.of k (ℕ →₀ k))
      (h (ModuleCat.of k k) (PrTensorLemmas.isFinitelyPresentable_of_finite k (ModuleCat.of k k))))

end CompactPreserving

section FiniteSemisimple

variable (k : Type u) [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M]
  [Linear k M]

/-- In a finite semisimple presentable category the morphisms between two compact objects
form a finite-dimensional space. -/
theorem IsFiniteSemisimple.finite_hom [IsFiniteSemisimple k M] {X Y : M}
    (hX : IsFinitelyPresentable.{u} X) (hY : IsFinitelyPresentable.{u} Y) :
    Module.Finite k (X ⟶ Y) := by
  obtain ⟨M₀, _, _, _, I, _, hfin, hss, hlin, hI⟩ :=
    IsFiniteSemisimple.exists_isIndCompletion (k := k) (M := M)
  obtain ⟨X₀, ⟨rX⟩⟩ := hI.exists_retract X hX
  obtain ⟨Y₀, ⟨rY⟩⟩ := hI.exists_retract Y hY
  have := hI.full
  have h0 : Module.Finite k (X₀ ⟶ Y₀) := hfin.toIsLocallyFinite.finite_hom X₀ Y₀
  have h1 : Module.Finite k (I.obj X₀ ⟶ I.obj Y₀) :=
    Module.Finite.of_surjective (I.mapLinearMap k) I.map_surjective
  let φ : (X ⟶ Y) →ₗ[k] (I.obj X₀ ⟶ I.obj Y₀) :=
    (Linear.leftComp k (I.obj Y₀) rX.r) ∘ₗ (Linear.rightComp k X rY.i)
  have hinj : Function.Injective φ := by
    intro f g hfg
    have h2 : rX.r ≫ f ≫ rY.i = rX.r ≫ g ≫ rY.i := hfg
    have h3 := congrArg (fun t => rX.i ≫ t ≫ rY.r) h2
    simpa using h3
  exact Module.Finite.of_injective φ hinj

/-- In a finite semisimple presentable category every morphism `f` between compact objects
is von Neumann regular: some `g` in the opposite direction satisfies `f ≫ g ≫ f = f`. -/
theorem IsFiniteSemisimple.exists_regular [IsFiniteSemisimple k M] {X Y : M}
    (hX : IsFinitelyPresentable.{u} X) (hY : IsFinitelyPresentable.{u} Y) (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨M₀, _, _, _, I, _, hfin, hss, hlin, hI⟩ :=
    IsFiniteSemisimple.exists_isIndCompletion (k := k) (M := M)
  obtain ⟨X₀, ⟨rX⟩⟩ := hI.exists_retract X hX
  obtain ⟨Y₀, ⟨rY⟩⟩ := hI.exists_retract Y hY
  have := hI.full
  obtain ⟨g, hg⟩ := I.map_surjective (rX.r ≫ f ≫ rY.i)
  have := hfin.toIsLocallyFinite
  obtain ⟨h, hh⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k g
  refine ⟨rY.i ≫ I.map h ≫ rX.r, ?_⟩
  have key : I.map g ≫ I.map h ≫ I.map g = I.map g := by
    rw [← I.map_comp, ← I.map_comp, hh]
  rw [hg] at key
  have h3 := congrArg (fun t => rX.i ≫ t ≫ rY.r) key
  simpa using h3

/-- For a finite-dimensional algebra `A`, the category of all `A`-modules is finite
semisimple in the presentable setting exactly when `A` is a semisimple ring. -/
theorem isFiniteSemisimple_moduleCat_iff_isSemisimpleRing (A : Type u) [Ring A] [Algebra k A]
    [Module.Finite k A] : IsFiniteSemisimple k (ModuleCat.{u} A) ↔ IsSemisimpleRing A := by
  have hN : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hA : IsArtinianRing A := IsArtinianRing.of_finite k A
  constructor
  · intro h
    exact PrTensorLemmas.isSemisimpleRing_of_regular A
      (PrTensorLemmas.exists_mul_mul_eq_of_regular A fun f =>
        IsFiniteSemisimple.exists_regular k (PrTensorLemmas.isFinitelyPresentable_regular A)
          (PrTensorLemmas.isFinitelyPresentable_regular A) f)
  · intro hss
    exact ⟨FGModuleCat.{u} A, inferInstance, inferInstance, inferInstance,
      forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A), { map_add := rfl },
      TensorCat.FiniteModules.isFiniteAbelian k A,
      TensorCat.FiniteModules.isSemisimple_iff_isSemisimpleRing.2 hss, ⟨fun _ _ => rfl⟩,
      isIndCompletion_forget₂_fgModuleCat_of_isNoetherianRing A⟩

/-- The modules over the dual numbers are not a finite semisimple category in the
presentable setting, although they are the ind-completion of a finite abelian category. -/
theorem not_isFiniteSemisimple_moduleCat_dualNumber :
    ¬ IsFiniteSemisimple k (ModuleCat.{u} (DualNumber k)) := fun h =>
  have := TensorCat.FiniteModules.finite_dualNumber k
  TensorCat.FiniteModules.not_isSemisimpleRing_dualNumber k
    ((isFiniteSemisimple_moduleCat_iff_isSemisimpleRing k (DualNumber k)).1 h)

/-- If the modules over a `k`-algebra `A` form a finite semisimple category in the
presentable setting, then `A` is finite-dimensional: it is the space of endomorphisms of a
compact object, the algebra as a module over itself. -/
theorem finite_of_isFiniteSemisimple_moduleCat (A : Type u) [Ring A] [Algebra k A]
    [IsFiniteSemisimple k (ModuleCat.{u} A)] : Module.Finite k A := by
  let : Module k (ModuleCat.of A A ⟶ ModuleCat.of A A) := Linear.homModule _ _
  have hfin : Module.Finite k (ModuleCat.of A A ⟶ ModuleCat.of A A) :=
    IsFiniteSemisimple.finite_hom k (PrTensorLemmas.isFinitelyPresentable_regular A)
      (PrTensorLemmas.isFinitelyPresentable_regular A)
  let ev : (ModuleCat.of A A ⟶ ModuleCat.of A A) →ₗ[k] A :=
    { toFun := fun f => f.hom (1 : A)
      map_add' := fun _ _ => rfl
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def]
        exact PrTensorLemmas.moduleCat_smul_hom_apply k A c f 1 }
  have hsurj : Function.Surjective ev := fun a =>
    ⟨PrTensorLemmas.regularRightMul A a, by simp [ev, PrTensorLemmas.regularRightMul]⟩
  exact Module.Finite.of_surjective ev hsurj

/-- The modules over the polynomial ring are not a finite semisimple category in the
presentable setting: the polynomial ring has infinite dimension. -/
theorem not_isFiniteSemisimple_moduleCat_polynomial :
    ¬ IsFiniteSemisimple k (ModuleCat.{u} (Polynomial k)) := fun _ =>
  Polynomial.not_finite (finite_of_isFiniteSemisimple_moduleCat k (Polynomial k))

/-- A finite semisimple presentable category has only finitely many simple objects up to
isomorphism: some finite list of simple objects contains an isomorphic copy of every simple
object. -/
theorem IsFiniteSemisimple.exists_fin_simple [IsFiniteSemisimple k M] :
    ∃ (n : ℕ) (S : Fin n → M),
      (∀ i, Simple (S i)) ∧ ∀ X : M, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨M₀, _, _, _, I, _, hfin, hss, hlin, hI⟩ :=
    IsFiniteSemisimple.exists_isIndCompletion (k := k) (M := M)
  have := hI.full
  have := hI.faithful
  have := TensorCat.IsLocallyFinite.hasKernels k M₀
  exact PrTensorLemmas.exists_fin_simple_of_ind I (fun B => TensorCat.exists_bicone_simple k B)
    (fun Y => let ⟨J, i, _, F, c, h⟩ := hI.exists_isColimit Y; ⟨J, i, F, c, h⟩)
    hfin.finite_simples

/-- The families of vector spaces indexed by the natural numbers are not a finite semisimple
category in the presentable setting: the families with the ground field at one index and zero
elsewhere are infinitely many pairwise non-isomorphic simple objects. -/
theorem not_isFiniteSemisimple_functor_discrete_nat :
    ¬ IsFiniteSemisimple k (Discrete ℕ ⥤ ModuleCat.{u} k) := fun _ =>
  PrTensorLemmas.not_exists_fin_simple_functor_discrete_nat k
    (IsFiniteSemisimple.exists_fin_simple k)

end FiniteSemisimple

section IndObjects

variable {M₀ : Type (u + 1)} [Category.{u} M₀] {M : Type (u + 1)} [Category.{u} M]

/-- Mathlib's category of ind-objects of `C`, with the canonical functor `C ⥤ Ind C`, is an
ind-completion of `C`. -/
theorem isIndCompletion_indYoneda (C : Type (u + 1)) [Category.{u} C] :
    IsIndCompletion (Ind.yoneda : C ⥤ Ind C) where
  full := inferInstance
  faithful := inferInstance
  isFinitelyPresentable_obj := PrTensorLemmas.isFinitelyPresentable_indYoneda_obj
  hasFilteredColimits := inferInstance
  exists_isColimit := PrTensorLemmas.exists_isColimit_indYoneda

/-- A functor `I : M₀ ⥤ M` is an ind-completion exactly when an equivalence of `M` with
Mathlib's category `Ind M₀` of ind-objects carries it to the canonical functor
`M₀ ⥤ Ind M₀`. -/
theorem isIndCompletion_iff_exists_equivalence_ind (I : M₀ ⥤ M) :
    IsIndCompletion I ↔ ∃ E : M ≌ Ind M₀, Nonempty (I ⋙ E.functor ≅ Ind.yoneda) := by
  constructor
  · intro h
    have := h.full
    have := h.faithful
    have := h.hasFilteredColimits
    exact PrTensorLemmas.exists_equivalence_ind h.isFinitelyPresentable_obj h.exists_isColimit
  · rintro ⟨E, ⟨e⟩⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := PrTensorLemmas.indCompletion_of_equivalence I Ind.yoneda E e
      PrTensorLemmas.isFinitelyPresentable_indYoneda_obj
      PrTensorLemmas.exists_isColimit_indYoneda
    exact ⟨h1, h2, h3, h4, h5⟩

/-- The ind-completion is unique: two ind-completions of the same category are equivalent,
by an equivalence that carries one of the two functors to the other. -/
theorem IsIndCompletion.exists_equivalence {M' : Type (u + 1)} [Category.{u} M'] {I : M₀ ⥤ M}
    {I' : M₀ ⥤ M'} (h : IsIndCompletion I) (h' : IsIndCompletion I') :
    ∃ E : M ≌ M', Nonempty (I ⋙ E.functor ≅ I') := by
  obtain ⟨E, ⟨e⟩⟩ := (isIndCompletion_iff_exists_equivalence_ind I).1 h
  obtain ⟨E', ⟨e'⟩⟩ := (isIndCompletion_iff_exists_equivalence_ind I').1 h'
  exact ⟨E.trans E'.symm, ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (e ≪≫ e'.symm) E'.inverse ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft I' E'.unitIso.symm ≪≫ Functor.rightUnitor I'⟩⟩

end IndObjects

section Morita

variable {k : Type u} [Field k] {M₀ : Type (u + 1)} [Category.{u} M₀] [Preadditive M₀]
  [Linear k M₀] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {I : M₀ ⥤ M}

/-- A functor out of an ind-completion that preserves colimits is linear as soon as it is linear on
the values of the ind-completion functor. -/
theorem IsIndCompletion.linear_of_comp (hI : IsIndCompletion I) [I.Linear k] {N : Type (u + 1)}
    [Category.{u} N] [Preadditive N] [Linear k N] (E : M ⥤ N) [PreservesColimitsOfSize.{u, u} E]
    [(I ⋙ E).Linear k] : E.Linear k := by
  have key (r : k) (X : M) : E.map (r • 𝟙 X) = r • 𝟙 (E.obj X) := by
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit X
    have h : E.map (r • 𝟙 c.pt) = r • 𝟙 (E.obj c.pt) := by
      refine (isColimitOfPreserves E hc).hom_ext fun j => ?_
      have h1 : I.map (r • 𝟙 (F.obj j)) ≫ c.ι.app j = c.ι.app j ≫ (r • 𝟙 c.pt) := by
        rw [I.map_smul, I.map_id, Linear.comp_smul, Linear.smul_comp]
        exact congrArg (r • ·) ((Category.id_comp _).trans (Category.comp_id _).symm)
      have h2 : E.map (I.map (r • 𝟙 (F.obj j))) = r • 𝟙 (E.obj (I.obj (F.obj j))) := by
        simpa using (I ⋙ E).map_smul r (𝟙 (F.obj j))
      have h3 := congrArg E.map h1
      rw [E.map_comp, E.map_comp, h2] at h3
      exact h3.symm.trans (by simp)
    have h3 : r • 𝟙 X = e.inv ≫ (r • 𝟙 c.pt) ≫ e.hom := by simp
    rw [h3, E.map_comp, E.map_comp, h]
    simp [← E.map_comp]
  refine ⟨fun {X Y} f r => ?_⟩
  simpa [← E.map_comp] using congrArg (· ≫ E.map f) (key r X)

variable (k M) in
/-- The finite semisimple categories in the presentable setting are, up to linear equivalence, the
categories of all modules over the semisimple algebras of finite dimension. -/
theorem isFiniteSemisimple_iff_exists_equivalence_moduleCat :
    IsFiniteSemisimple k M ↔
      ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (E : M ≌ ModuleCat.{u} A),
        Module.Finite k A ∧ IsSemisimpleRing A ∧ E.functor.Additive ∧ E.functor.Linear k := by
  constructor
  · rintro ⟨M₀, _, _, _, I, _, hfin, hss, _, hI⟩
    obtain ⟨A, _, _, _, e, _, _⟩ := TensorCat.IsFiniteAbelian.exists_equivalence_fgModuleCat k M₀
    have := IsNoetherianRing.of_finite k A
    have hA := isIndCompletion_forget₂_fgModuleCat_of_isNoetherianRing A
    let U := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
    have hU : IsIndCompletion (e.functor ⋙ U) :=
      { full := inferInstance
        faithful := inferInstance
        isFinitelyPresentable_obj := fun X => hA.isFinitelyPresentable_obj (e.functor.obj X)
        hasFilteredColimits := inferInstance
        exists_isColimit := fun Y => by
          obtain ⟨J, _, _, F, c, ⟨hc⟩, h⟩ := hA.exists_isColimit Y
          let i : (F ⋙ e.inverse) ⋙ e.functor ⋙ U ≅ F ⋙ U :=
            Functor.isoWhiskerRight (Functor.isoWhiskerLeft F e.counitIso ≪≫ F.rightUnitor) U
          exact ⟨J, inferInstance, inferInstance, F ⋙ e.inverse, (Cocone.precompose i.hom).obj c,
            ⟨(IsColimit.precomposeHomEquiv i c).symm hc⟩, h⟩ }
    obtain ⟨E, ⟨i⟩⟩ := hI.exists_equivalence hU
    have := Adjunction.hasLimitsOfShape_of_equivalence (J := Discrete WalkingPair) E.functor
    have : U.Linear k := ⟨fun _ _ => rfl⟩
    have : (I ⋙ E.functor).Linear k := Functor.linear_of_iso k i.symm
    exact ⟨A, inferInstance, inferInstance, E, inferInstance,
      TensorCat.FiniteModules.isSemisimple_iff_isSemisimpleRing.1
        ((TensorCat.isSemisimple_congr e).1 hss),
      Functor.additive_of_preserves_binary_products _, hI.linear_of_comp E.functor⟩
  · rintro ⟨A, _, _, E, _, hA, _, _⟩
    have hN : IsNoetherianRing A := IsNoetherianRing.of_finite k A
    have hU := isIndCompletion_forget₂_fgModuleCat_of_isNoetherianRing A
    let U := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
    have : U.Additive := { map_add := rfl }
    have : U.Linear k := ⟨fun _ _ => rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := PrTensorLemmas.indCompletion_of_equivalence (U ⋙ E.inverse) U E
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E.counitIso ≪≫ U.rightUnitor)
      hU.isFinitelyPresentable_obj hU.exists_isColimit
    exact ⟨FGModuleCat.{u} A, inferInstance, inferInstance, inferInstance, U ⋙ E.inverse,
      inferInstance, TensorCat.FiniteModules.isFiniteAbelian k A,
      TensorCat.FiniteModules.isSemisimple_iff_isSemisimpleRing.2 hA, inferInstance,
      ⟨h1, h2, h3, h4, h5⟩⟩

end Morita

end PrTensor
