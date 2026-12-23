/-
The induced modules of equivariant objects.
-/
import Canon.Lemmas.Links2.DeEquivariantization.FreeTensor
import Canon.Lemmas.Links2.Induction.Tensor
import Canon.Published2.DeEquivariantization.Induced
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The induced modules of equivariant objects

Let a finite group `G` act on a linear monoidal category `C`, and let `A` be the algebra of
functions on `G` in the equivariantization of `C`. An object `X` of `C` gives an induced module over
`A`, the sum of the translates of `X`. When `X` is equivariant, this is the free module `A ⊗ X`.

## Main definition

* `Published2.DeEquivariantization.inducedFreeIso he`: the natural isomorphism from the induced
  modules of the equivariant objects to the free modules.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat MonObj
open scoped Obj

universe w v u

noncomputable section

namespace Published2.DeEquivariantization

open FreeModule

section Sum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {J : Type w} [Fintype J] {P : J → C} [HasBiproduct P] {A Y : C}

/-- Let `A` be the sum of copies of the unit object, with the projections `v j` and the inclusions
`p j`. Then `A ⊗ Y` is the sum of objects `P j` that are isomorphic to `Y`. -/
private theorem isIso_lift {v : J → (A ⟶ 𝟙_ C)} {p : J → (𝟙_ C ⟶ A)} (h1 : ∀ j, p j ≫ v j = 𝟙 _)
    (h2 : ∀ i j, i ≠ j → p i ≫ v j = 0) (h3 : ∑ j, v j ≫ p j = 𝟙 A) (w : ∀ j, P j ≅ Y) :
    IsIso (A ◁ biproduct.lift (fun j => (w j).inv) ≫ diagonalAction P v) := by
  have h4 : A ◁ biproduct.lift (fun j => (w j).inv) ≫ diagonalAction P v =
      biproduct.lift fun j => v j ▷ Y ≫ (λ_ Y).hom ≫ (w j).inv := by
    refine biproduct.hom_ext _ _ fun j => ?_
    rw [Category.assoc, diagonalAction, biproduct.lift_π, biproduct.lift_π, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, biproduct.lift_π,
      MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
  refine ⟨biproduct.desc fun j => (w j).hom ≫ (λ_ Y).inv ≫ p j ▷ Y, ?_, ?_⟩
  · rw [h4, ← Category.id_comp (biproduct.desc _), ← IsBilimit.total (biproduct.isBilimit P),
      Preadditive.sum_comp, Preadditive.comp_sum]
    simp [← comp_whiskerRight, ← sum_whiskerRight, h3]
  · refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    rw [h4, biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.assoc,
      Category.assoc, ← comp_whiskerRight_assoc]
    obtain rfl | hij := eq_or_ne i j
    · simp [h1]
    · simp [h2 i j hij, biproduct.ι_π_ne _ hij]

end Sum

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C]

/-- The morphism from an equivariant object to the sum of the translates of its underlying object,
whose component for `g` is the inverse of the isomorphism of `Y` for `g`, is equivariant. -/
private theorem isHom_lift [HasFiniteBiproducts C] {a : GroupAction G C} (Y : Equivariant a)
    (h : G) : (a.F h).map (biproduct.lift fun g => (Y.u g).inv) ≫
        (Induction.permuteIso a Y.obj h).hom =
      (Y.u h).hom ≫ biproduct.lift fun g => (Y.u g).inv := by
  refine biproduct.hom_ext _ _ fun j => ?_
  obtain ⟨g, rfl⟩ : ∃ g, h * g = j := ⟨h⁻¹ * j, mul_inv_cancel_left h j⟩
  rw [Category.assoc, Category.assoc, Induction.permuteIso_comp_π, biproduct.lift_π,
    ← Functor.map_comp_assoc, biproduct.lift_π, ← cancel_mono (Y.u (h * g)).hom, Category.assoc,
    Category.assoc, Iso.inv_hom_id, ← Y.comm, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  simp

variable [Linear k C] {a : GroupAction G C}
  {F : Rep.FinDim k G ⥤ Equivariant a} [F.Monoidal]
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia F e)

/-- The element of the algebra for the function that is one at `g` and zero at the others. -/
private def point (e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)) (g : G) :
    𝟙_ C ⟶ (F.obj (Rep.FinDim.regularAlgebraMon k G).X).obj :=
  open Classical in e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single g (1 : k) : G → k)

private theorem point_value (g : G) : point e g ≫ value he g = 𝟙 _ := by
  classical
  refine (comp_value he g _).trans ?_
  change (Pi.single g (1 : k) : G → k) g • _ = _
  simp

private theorem point_value_ne {g h : G} (hgh : g ≠ h) : point e g ≫ value he h = 0 := by
  classical
  refine (comp_value he h _).trans ?_
  change (Pi.single g (1 : k) : G → k) h • _ = _
  simp [hgh.symm]

/-- The functions that are one at one element and zero at the others decompose the algebra. -/
private theorem sum_value_point [Fintype G] : ∑ g, value he g ≫ point e g = 𝟙 _ := by
  classical
  refine (he.2.1 (Rep.FinDim.regularAlgebraMon k G).X _).1 (LinearMap.ext fun f => ?_)
  change e _ f ≫ _ = e _ f ≫ _
  have h1 (g : G) : e _ f ≫ value he g ≫ point e g = e _ (Pi.single g ((f : G → k) g) : G → k) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (comp_value he g f)).trans ?_)
    rw [Linear.smul_comp, Category.id_comp]
    refine ((e _).map_smul _ _).symm.trans (congrArg (e _) ?_)
    change (f : G → k) g • (Pi.single g (1 : k) : G → k) = _
    simp [← Pi.single_smul]
  rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_congr rfl fun g _ => h1 g]
  exact (map_sum (e _) _ _).symm.trans (congrArg (e _) (Finset.univ_sum_single (f : G → k)))

variable [∀ g, (a.F g).Linear k] [HasFiniteBiproducts C]

/-- The morphism from an equivariant object `Y` to the induced module of its underlying object,
whose component to the summand `T_g Y` is the inverse of the isomorphism of `Y` for `g`. -/
def toInduced (Y : Equivariant a) : Y ⟶ (Mod.forget _).obj (inducedModule he Y.obj) :=
  ⟨biproduct.lift fun g => (Y.u g).inv, isHom_lift Y⟩

private theorem toInduced_naturality {Y Y' : Equivariant a} (f : Y ⟶ Y') :
    f ≫ toInduced he Y' =
      toInduced he Y ≫ (Mod.forget _).map ((inducedFunctor he).map f.1) := by
  refine Equivariant.hom_ext ?_
  change f.1 ≫ biproduct.lift (fun g => (Y'.u g).inv) =
    biproduct.lift (fun g => (Y.u g).inv) ≫ biproduct.map fun g => (a.F g).map f.1
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [Category.assoc, Category.assoc, biproduct.map_π, biproduct.lift_π, biproduct.lift_π_assoc,
    ← cancel_mono (Y'.u g).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, f.2 g]
  simp

/-- The morphism of modules from the free module on an equivariant object `Y` to the induced module
that extends the morphism from `Y`. -/
def freeToInduced (Y : Equivariant a) :
    (freeLeft (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X).obj Y ⟶
      inducedModule he Y.obj :=
  ((adjunction _).homEquiv Y (inducedModule he Y.obj)).symm (toInduced he Y)

private theorem freeToInduced_naturality {Y Y' : Equivariant a} (f : Y ⟶ Y') :
    (freeLeft _).map f ≫ freeToInduced he Y' =
      freeToInduced he Y ≫ (inducedFunctor he).map f.1 := by
  let adj := adjunction (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X
  have h1 := adj.homEquiv_naturality_left_symm f (toInduced he Y')
  have h2 := adj.homEquiv_naturality_right_symm (toInduced he Y) ((inducedFunctor he).map f.1)
  exact h1.symm.trans ((congrArg _ (toInduced_naturality he f)).trans h2)

variable [MonoidalPreadditive C]

private theorem isIso_freeToInduced (Y : Equivariant a) : IsIso (freeToInduced he Y) := by
  have := Fintype.ofFinite G
  have h1 : IsIso (freeToInduced he Y).hom.1 :=
    isIso_lift (point_value he) (fun _ _ => point_value_ne he) (sum_value_point he) Y.u
  have h2 : IsIso (freeToInduced he Y).hom :=
    (Equivariant.isoMk (asIso (freeToInduced he Y).hom.1) (freeToInduced he Y).hom.2).isIso_hom
  exact isIso_of_isIso_hom _

/-- Let a finite group `G` act on a linear monoidal category `C`, and let `A` be the algebra of
functions on `G` in the equivariantization of `C`. This is the canonical isomorphism, natural in the
equivariant object `Y`, from the module induced from the underlying object of `Y` to the free module
`A ⊗ Y`. It is inverse to the morphism of modules from `A ⊗ Y` to the sum of the translates `T_g Y`
that extends the isomorphisms `Y ≅ T_g Y` of the equivariant object.

See more: dgno-braided-fusion-i p.37
See more: dgno-braided-fusion-i p.39
See more: dgno-braided-fusion-i p.41
Convention: `C` is a tensor category with an action of `G`, the setting of the second and third page, so that the modules are those over an algebra of the equivariantization; the first page gives the isomorphism for linear categories. -/
def inducedFreeIso :
    Equivariant.forget a ⋙ inducedFunctor he ≅
      freeLeft (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X :=
  (NatIso.ofComponents
    (fun Y => @asIso _ _ _ _ (freeToInduced he Y) (isIso_freeToInduced he Y))
    (freeToInduced_naturality he)).symm

end Published2.DeEquivariantization
