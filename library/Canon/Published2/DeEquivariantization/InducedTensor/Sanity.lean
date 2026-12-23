/-
Tests for the tensor structure of the induced modules.
-/
import Canon.Lemmas.Links2.DeEquivariantization.InducedMonoidal
import Canon.Lemmas.TensorCat.Gauging.Recovery.DeEquivariantization
import Canon.Lemmas.TensorCat.Gauging.RepFunctor
import Canon.Published2.DeEquivariantization.InducedTensor
import Canon.Published2.Induction.TensorMap.Sanity

/-!
# Tests for the tensor structure of the induced modules

* `comp_regularIso_π`: a function on the group goes to the family of its values.
* `projection_inducedTensorIso`: the isomorphism sends the class of `T_g X ⊗ T_g Y` to `T_g (X ⊗
  Y)`, and the class of `T_g X ⊗ T_h Y` for `g ≠ h` to zero.
* `exists_monoidal`: the isomorphisms make the functor to the induced modules a tensor functor.
* `exists_crossed`: the equivariantization of a braided `G`-crossed category is an example.
-/

namespace Published2.InducedTensorSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DeEquivariantization
open Functor.LaxMonoidal (ε μ)

universe w v u

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C] {a : GroupAction G C}
  [∀ g, (a.F g).Linear k]

/-- A function on the group goes to the family of its values. -/
theorem comp_regularIso_π {F : Rep.FinDim k G ⥤ Equivariant a} [F.Monoidal]
    {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}
    (he : Equivariant.IsRepEmbeddingVia F e) (f : (Rep.FinDim.regularAlgebraMon k G).X.obj.V)
    (g : G) : e _ f ≫ (regularIso he).hom.hom.1 ≫ biproduct.π (fun g => (a.F g).obj (𝟙_ C)) g =
      eval k g f • ε (a.F g) := by
  refine (congrArg (e _ f ≫ ·) (regularHom_π he g)).trans ((Category.assoc _ _ _).symm.trans ?_)
  rw [comp_value, Linear.smul_comp, Category.id_comp]

section Tensor

variable [MonoidalPreadditive C] [IsIdempotentComplete (Equivariant a)]
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)
  (hβ : ∀ (Y : Equivariant a) f, e (Rep.FinDim.regularAlgebraMon k G).X f ▷ Y.obj ≫
    (T.regularBraiding Y).hom.1 = (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv ≫ Y.obj ◁ e _ f)

/-- The class of the product of the summands of `g` and `h` goes to the summand of `g` of the module
induced from the tensor product if `g = h`. -/
theorem ι_tensor_ι_projection_inducedTensorIso (X Y : C) (g : G) :
    (biproduct.ι (fun g => (a.F g).obj X) g ⊗ₘ biproduct.ι (fun g => (a.F g).obj Y) g) ≫
        (μ (Mod.forget (D := Equivariant a) T.regularAlgebra.X) (inducedObject he X)
          (inducedObject he Y) ≫ (inducedTensorIso he hβ X Y).hom.hom).1 =
      μ (a.F g) X Y ≫ biproduct.ι (fun g => (a.F g).obj (X ⊗ Y)) g := by
  rw [projection_inducedTensorIso he hβ X Y]
  exact InductionTensorMapSanity.ι_tensor_ι_tensorMap_self a X Y g

/-- The class of the product of the summands of different elements of the group goes to zero. -/
theorem ι_tensor_ι_projection_inducedTensorIso_ne (X Y : C) {g h : G} (hgh : g ≠ h) :
    (biproduct.ι (fun g => (a.F g).obj X) g ⊗ₘ biproduct.ι (fun g => (a.F g).obj Y) h) ≫
        (μ (Mod.forget (D := Equivariant a) T.regularAlgebra.X) (inducedObject he X)
          (inducedObject he Y) ≫ (inducedTensorIso he hβ X Y).hom.hom).1 = 0 := by
  rw [projection_inducedTensorIso he hβ X Y]
  exact InductionTensorMapSanity.ι_tensor_ι_tensorMap_ne a X Y hgh

/-- The isomorphisms make the functor to the induced modules a tensor functor to the
de-equivariantization. -/
theorem exists_monoidal : ∃ _ : (inducedFunctorTo he).Monoidal,
    ∀ X Y, μ (inducedFunctorTo he) X Y = (inducedTensorIso he hβ X Y).hom :=
  ⟨inducedMonoidal he hβ, fun _ _ => rfl⟩

end Tensor

section Crossed

open Gauging

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The equivariantization of a braided `G`-crossed category is an example, the half-braidings being
its braidings. -/
theorem exists_crossed (S : BraidedGCrossed k G C) :
    ∃ (T : CentralFunctor (Rep.FinDim k G) (Equivariant S.action))
      (e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
        (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant S.action)).obj V).obj)),
      Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant S.action)) e ∧
        ∀ (Y : Equivariant S.action) f, e (Rep.FinDim.regularAlgebraMon k G).X f ▷ Y.obj ≫
          (T.regularBraiding Y).hom.1 = (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv ≫ Y.obj ◁ e _ f :=
  letI := S.equivariantBraidedCategory
  letI := repFunctorBraided S
  ⟨centralFunctorOfBraided (repFunctor S.action), fun V => repVec C V,
    isRepEmbeddingVia_centralFunctor (isRepEmbeddingVia_repFunctor S),
    fun Y _ => S.whiskerRight_comp_flipIso_unit _ Y⟩

end Crossed

section Graded

open Gauging groupCohomology

variable (S : BraidedGCrossed ℚ ℤˣ (VecG ℚ (1 : mulCocycles₃ ℤˣ ℚˣ)))

/-- In graded vector spaces the constant function one goes to the family of the units. -/
theorem one_comp_regularIso_graded :
    repVec _ (Rep.FinDim.regularAlgebraMon ℚ ℤˣ).X (1 : ℤˣ → ℚ) ≫
        (regularIso (isRepEmbeddingVia_repFunctor S)).hom.hom.1 ≫
          biproduct.π (fun g => (S.action.F g).obj (𝟙_ _)) 1 = ε (S.action.F 1) :=
  (comp_regularIso_π (isRepEmbeddingVia_repFunctor S) _ 1).trans (one_smul ℚ _)

/-- In graded vector spaces the isomorphism sends the class of the product of two summands to the
summand of the tensor product. -/
theorem projection_inducedTensorIso_graded [IsIdempotentComplete (Equivariant S.action)]
    {T : CentralFunctor (Rep.FinDim ℚ ℤˣ) (Equivariant S.action)}
    {e : ∀ V : Rep.FinDim ℚ ℤˣ, V.obj.V →ₗ[ℚ]
      (𝟙_ _ ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant S.action)).obj V).obj)}
    (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant S.action)) e)
    (hβ : ∀ (Y : Equivariant S.action) f, e (Rep.FinDim.regularAlgebraMon ℚ ℤˣ).X f ▷ Y.obj ≫
      (T.regularBraiding Y).hom.1 = (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv ≫ Y.obj ◁ e _ f)
    (X Y : VecG ℚ (1 : mulCocycles₃ ℤˣ ℚˣ)) :
    μ (Mod.forget (D := Equivariant S.action) T.regularAlgebra.X) (inducedObject he X)
        (inducedObject he Y) ≫ (inducedTensorIso he hβ X Y).hom.hom =
      μ (Induction.toEquivariant S.action) X Y :=
  projection_inducedTensorIso he hβ X Y

end Graded

end Published2.InducedTensorSanity
