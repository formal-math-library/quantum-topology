import Canon.Lemmas.Links3.TensorCat.HilbForget
import Canon.Published3.TensorCat.Hilb
import Canon.TensorCat.Witnesses.FdHilb
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Tests for the category of finite-dimensional Hilbert spaces

* Every finite-dimensional Hilbert space is an object and every linear map a morphism, so the
  category is equivalent to the category of finite-dimensional complex vector spaces.
* Inner products, structure isomorphisms and adjoints of tensor products.
* With the adjoints the category is a unitary fusion category, and its braiding is unitary.
* An isomorphism is unitary exactly when it preserves the norms.
* The category is `TensorCat.FdHilb`, with the same tensor product, braiding and adjoints.
-/

noncomputable section

namespace Published3.HilbSanity

open CategoryTheory MonoidalCategory Published3.Hilb
open scoped TensorProduct InnerProductSpace ComplexConjugate

/-- Morphisms are applied as linear maps. -/
local instance {X Y : Hilb} : CoeFun (X ⟶ Y) fun _ => X.space → Y.space where
  coe f := DFunLike.coe (F := X.space →ₗ[ℂ] Y.space) f

/-! ### The category -/

/-- The category is equivalent to the category of finite-dimensional complex vector spaces, by a
braided functor. -/
theorem isBraidedEquivalent_fgModuleCat :
    TensorCat.IsBraidedEquivalent ℂ Hilb (FGModuleCat.{0} ℂ) :=
  Hilb.isBraidedEquivalent_fgModuleCat

/-- Every linear map of finite-dimensional Hilbert spaces is a morphism. -/
theorem exists_hom {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) : ∃ g : (⟨V⟩ : Hilb) ⟶ ⟨W⟩, ∀ v : V, g v = f v :=
  ⟨f, fun _ => rfl⟩

/-- Composition is composition of maps. -/
theorem comp_apply {X Y Z : Hilb} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.space) : (f ≫ g) x = g (f x) :=
  rfl

/-- There is a zero object. -/
theorem exists_id_eq_zero : ∃ X : Hilb, 𝟙 X = 0 :=
  ⟨⟨EuclideanSpace ℂ (Fin 0)⟩, LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- Two objects are isomorphic exactly when they have the same dimension. -/
theorem nonempty_iso_iff (X Y : Hilb) :
    Nonempty (X ≅ Y) ↔ Module.finrank ℂ X.space = Module.finrank ℂ Y.space := by
  refine ⟨fun ⟨e⟩ => LinearEquiv.finrank_eq (.ofLinearMap e.hom e.inv e.inv_hom_id e.hom_inv_id),
    fun h => ⟨isoOf (LinearEquiv.ofFinrankEq _ _ h)⟩⟩

/-! ### The tensor product -/

/-- The inner product of the tensor product of Hilbert spaces. -/
theorem inner_tmul {X Y : Hilb} (x x' : X.space) (y y' : Y.space) :
    inner ℂ (x ⊗ₜ[ℂ] y : (X ⊗ Y).space) (x' ⊗ₜ[ℂ] y' : (X ⊗ Y).space) =
      inner ℂ x x' * inner ℂ y y' :=
  TensorProduct.inner_tmul _ _ _ _ _

/-- The unit object is the one-dimensional space `ℂ` with `‖1‖ = 1`. -/
theorem inner_unit (a b : ℂ) :
    inner ℂ (a : (𝟙_ Hilb).space) (b : (𝟙_ Hilb).space) = b * conj a :=
  rfl

theorem tensorHom_tmul {W X Y Z : Hilb} (f : W ⟶ X) (g : Y ⟶ Z) (w : W.space) (y : Y.space) :
    (f ⊗ₘ g) (w ⊗ₜ[ℂ] y : (W ⊗ Y).space) = (f w ⊗ₜ[ℂ] g y : (X ⊗ Z).space) :=
  rfl

theorem associator_tmul {X Y Z : Hilb} (x : X.space) (y : Y.space) (z : Z.space) :
    (α_ X Y Z).hom ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z : ((X ⊗ Y) ⊗ Z).space) =
      (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) : (X ⊗ Y ⊗ Z).space) :=
  rfl

theorem leftUnitor_tmul {X : Hilb} (a : ℂ) (x : X.space) :
    (λ_ X).hom (a ⊗ₜ[ℂ] x : (𝟙_ Hilb ⊗ X).space) = a • x :=
  rfl

theorem rightUnitor_tmul {X : Hilb} (a : ℂ) (x : X.space) :
    (ρ_ X).hom (x ⊗ₜ[ℂ] a : (X ⊗ 𝟙_ Hilb).space) = a • x :=
  rfl

theorem braiding_tmul {X Y : Hilb} (x : X.space) (y : Y.space) :
    (β_ X Y).hom (x ⊗ₜ[ℂ] y : (X ⊗ Y).space) = (y ⊗ₜ[ℂ] x : (Y ⊗ X).space) :=
  rfl

/-! ### Adjoints -/

/-- The defining property of the adjoint of a linear map. -/
theorem inner_dagger {X Y : Hilb} (f : X ⟶ Y) (x : X.space) (y : Y.space) :
    inner ℂ x (Hilb.adjoint.dagger f y) = inner ℂ (f x) y :=
  LinearMap.adjoint_inner_right f x y

/-- In orthonormal bases the adjoint has the conjugate transpose as its matrix. -/
theorem toMatrix_dagger {X Y : Hilb} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (v : OrthonormalBasis m ℂ X.space) (w : OrthonormalBasis n ℂ Y.space)
    (f : X ⟶ Y) :
    LinearMap.toMatrix w.toBasis v.toBasis (Hilb.adjoint.dagger f) =
      (LinearMap.toMatrix v.toBasis w.toBasis f).conjTranspose :=
  LinearMap.toMatrix_adjoint v w f

/-- An isomorphism is unitary exactly when it preserves the norms. -/
theorem dagger_hom_eq_inv_iff {X Y : Hilb} (e : X ≅ Y) :
    Hilb.adjoint.dagger e.hom = e.inv ↔ ∀ x : X.space, ‖e.hom x‖ = ‖x‖ := by
  have hinv (y : Y.space) : e.hom (e.inv y) = y := LinearMap.congr_fun e.inv_hom_id y
  have hhom (x : X.space) : e.inv (e.hom x) = x := LinearMap.congr_fun e.hom_inv_id x
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · have := inner_dagger e.hom x (e.hom x)
    rw [h, hhom, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast this.symm)
  · refine ((LinearMap.eq_adjoint_iff _ _).2 fun y x => ?_).symm
    have := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ)
      (F := X.space →ₗ[ℂ] Y.space) e.hom).1 h (e.inv y) x
    rw [← this]
    exact congrArg (inner ℂ · (e.hom x)) (hinv y)

/-- The category is a unitary fusion category with a unitary braiding. -/
theorem isUnitaryBraidedFusion :
    letI := Hilb.adjoint
    letI := Hilb.isFusion
    TensorCat.IsUnitaryBraidedFusion Hilb := by
  let _ := Hilb.adjoint
  let _ := Hilb.isFusion
  exact
    { eq_zero_of_dagger_comp_self := fun {X Y} f h => by
        have h0 (y : Y.space) : Hilb.adjoint.dagger f y = 0 := by
          refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
          rw [inner_dagger]
          exact (congrArg (inner ℂ · y) (LinearMap.congr_fun h y)).trans (inner_zero_left y)
        rw [← TensorCat.DaggerCategory.dagger_dagger f]
        exact (congrArg _ (LinearMap.ext h0)).trans (map_zero _)
      exists_comp_dagger_eq := fun {X Y} f => by
        -- `g` is `f` followed by an isometry of the range of `f` with a subspace of `X`.
        have key (f : X.space →ₗ[ℂ] Y.space) : ∃ g : X.space →ₗ[ℂ] X.space,
            LinearMap.adjoint f ∘ₗ f = LinearMap.adjoint g ∘ₗ g := by
          have h : Module.finrank ℂ (LinearMap.range f) =
              Module.finrank ℂ (LinearMap.ker f)ᗮ := by
            have h1 := LinearMap.finrank_range_add_finrank_ker f
            have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker f)
            omega
          let U := (stdOrthonormalBasis ℂ (LinearMap.range f)).equiv
            (stdOrthonormalBasis ℂ (LinearMap.ker f)ᗮ) (finCongr h)
          refine ⟨(LinearMap.ker f)ᗮ.subtype ∘ₗ U.toLinearEquiv.toLinearMap ∘ₗ f.rangeRestrict,
            LinearMap.ext fun x => ext_inner_left ℂ fun y => ?_⟩
          simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
          have hU := U.inner_map_map (f.rangeRestrict y) (f.rangeRestrict x)
          rw [Submodule.coe_inner, Submodule.coe_inner] at hU
          exact hU.symm
        exact key f
      dagger_tensorHom := fun f g => TensorProduct.adjoint_map f g
      dagger_associator := fun X Y Z =>
        (dagger_hom_eq_inv_iff _).2 TensorProduct.norm_assoc
      dagger_leftUnitor := fun X => (dagger_hom_eq_inv_iff _).2 TensorProduct.norm_lid
      dagger_rightUnitor := fun X => (dagger_hom_eq_inv_iff _).2 TensorProduct.norm_rid
      dagger_braiding := fun X Y => (dagger_hom_eq_inv_iff _).2 TensorProduct.norm_comm }

/-- Comparison: the category is `TensorCat.FdHilb`, with its braided monoidal structure and its
adjoints. -/
theorem exists_equivalence_fdHilb :
    ∃ e : Hilb ≌ TensorCat.FdHilb, Nonempty e.functor.Braided ∧
      (∀ X, e.functor.obj X = ⟨X.space⟩) ∧ ∀ {X Y : Hilb} (f : X ⟶ Y),
        e.functor.map (Hilb.adjoint.dagger f) = TensorCat.FdHilb.adjoint (e.functor.map f) := by
  let F : Hilb ⥤ TensorCat.FdHilb := { obj := fun X => ⟨X.space⟩, map := fun f => f }
  let M : F.CoreMonoidal := { εIso := Iso.refl _, μIso := fun _ _ => Iso.refl _ }
  let e : Hilb ≌ TensorCat.FdHilb :=
    { functor := F
      inverse := { obj := fun X => ⟨X.carrier⟩, map := fun f => f }
      unitIso := Iso.refl _
      counitIso := Iso.refl _ }
  exact ⟨e, ⟨{ toMonoidal := M.toMonoidal }⟩, fun _ => rfl, fun _ => rfl⟩

end Published3.HilbSanity

end
