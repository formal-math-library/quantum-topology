/-
Tests for the induced modules of equivariant objects.
-/
import Canon.Lemmas.TensorCat.Gauging.RepFunctor
import Canon.Published2.DeEquivariantization.InducedFree
import Mathlib.Data.Rat.Init

/-!
# Tests for the induced modules of equivariant objects

* On the summand of `g` the isomorphism to the free module is the isomorphism of the equivariant
  object for `g`, followed by the element of the algebra for the function that is one at `g` and
  zero elsewhere.
* An example in graded vector spaces.
-/

namespace Published2.DeEquivariantization.InducedFreeSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped Obj

universe w v u

theorem comp_lift_diagonalAction {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {J : Type w} [DecidableEq J] {P : J → C}
    [HasBiproduct P] {A Y : C} {v : J → (A ⟶ 𝟙_ C)} {x : 𝟙_ C ⟶ A} {j : J}
    (h : ∀ i, x ≫ v i = if i = j then 𝟙 _ else 0) (w : ∀ j, P j ≅ Y) :
    ((w j).hom ≫ (λ_ Y).inv ≫ x ▷ Y) ≫
        A ◁ biproduct.lift (fun j => (w j).inv) ≫ diagonalAction P v =
      biproduct.ι P j := by
  refine biproduct.hom_ext _ _ fun i => ?_
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, diagonalAction,
    biproduct.lift_π, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    biproduct.lift_π, MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
    ← comp_whiskerRight_assoc, h]
  obtain rfl | hij := eq_or_ne i j
  · simp
  · simp [hij, biproduct.ι_π_ne _ hij.symm]

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C] {a : GroupAction G C}
  {F : Rep.FinDim k G ⥤ Equivariant a} [F.Monoidal]
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia F e) [∀ g, (a.F g).Linear k] [HasFiniteBiproducts C]
  [MonoidalPreadditive C]

/-- The isomorphism on the summand of `g`. -/
theorem ι_inducedFreeIso (Y : Equivariant a) (g : G) :
    biproduct.ι (fun g => (a.F g).obj Y.obj) g ≫ ((inducedFreeIso he).hom.app Y).hom.1 =
      (Y.u g).hom ≫ (λ_ Y.obj).inv ≫
        e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single g (1 : k) : G → k) ▷ Y.obj := by
  have h1 (h : G) : e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single g (1 : k) : G → k) ≫
      value he h = if h = g then 𝟙 _ else 0 := by
    refine (comp_value he h _).trans ?_
    change (Pi.single g (1 : k) : G → k) h • _ = _
    simp [Pi.single_apply]
  have h2 := comp_lift_diagonalAction h1 Y.u
  have h3 : ((inducedFreeIso he).inv.app Y).hom.1 ≫ ((inducedFreeIso he).hom.app Y).hom.1 = 𝟙 _ :=
    congrArg (fun f => f.hom.1) ((inducedFreeIso he).inv_hom_id_app Y)
  exact (congrArg (· ≫ _) h2.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg _ h3).trans (Category.comp_id _)))

open Gauging groupCohomology in
/-- In graded vector spaces, the isomorphism on the summand of the nontrivial group element. -/
theorem ι_inducedFreeIso_vecG (S : BraidedGCrossed ℚ ℤˣ (VecG ℚ (1 : mulCocycles₃ ℤˣ ℚˣ)))
    (Y : Equivariant S.action) :
    biproduct.ι (fun g => (S.action.F g).obj Y.obj) (-1) ≫ (Equivariant.forget _).map
        ((inducedFreeIso (isRepEmbeddingVia_repFunctor S)).hom.app Y).hom =
      (Y.u (-1)).hom ≫ (λ_ Y.obj).inv ≫
        repVec _ (Rep.FinDim.regularAlgebraMon ℚ ℤˣ).X (Pi.single (-1) 1 : ℤˣ → ℚ) ▷ Y.obj :=
  ι_inducedFreeIso (isRepEmbeddingVia_repFunctor S) Y (-1)

end Published2.DeEquivariantization.InducedFreeSanity
