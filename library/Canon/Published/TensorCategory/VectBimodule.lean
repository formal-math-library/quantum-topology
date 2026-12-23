/-
Right module categories as bimodule categories over finite-dimensional vector spaces.
-/
import Canon.Published.TensorCategory.VectAction
import Canon.TensorCat.BimoduleStructure

/-!
# Right module categories as bimodule categories

Let `M` be a `k`-linear right module category over a monoidal category `D`. The canonical left action
of the category `Vect` of finite-dimensional vector spaces on `M` commutes with the right action of
`D`, because the objects of `D` act by linear functors, and linear functors preserve direct sums. So
`M` is a bimodule category, from `Vect` to `D`. For `D = Vect` this is the structure of a bimodule
category from `Vect` to `Vect` that every linear category has.

## Main definitions

* `Published.TensorCategory.copowerComparison F V X`: a linear functor `F` commutes with the action of
  finite-dimensional vector spaces.
* `Published.TensorCategory.vectBimodule k D M`: a right module category over `D` as a bimodule
  category from `Vect` to `D`.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory Limits MonoidalCategory Module TensorCat TensorProduct

universe w

section Comparison

variable {k : Type w} [Field k] {C D : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [Category* D] [Preadditive D]

/-- The identity of `V ⊙ X` is the sum over a basis of the composites of the coordinates and the
inclusions. -/
theorem copower_total (V : FGModuleCat.{w} k) (X : C) :
    ∑ i, copowerDesc (((finBasis k V).coord i).smulRight (𝟙 X)) ≫
      copowerι V X (finBasis k V i) = 𝟙 (copower V X) :=
  copower_hom_ext fun v => by
    simp only [Preadditive.comp_sum, copowerι_desc_assoc, LinearMap.smulRight_apply,
      Linear.smul_comp, Category.id_comp, Category.comp_id, ← map_smul, ← map_sum]
    exact congrArg _ ((finBasis k V).sum_repr v)

/-- For an additive functor `F`, two morphisms out of `F (V ⊙ X)` agree if their composites with
every `F (v ⊙ X)` do. -/
theorem map_copower_hom_ext (F : C ⥤ D) [F.Additive] {V : FGModuleCat.{w} k} {X : C} {Y : D}
    {f g : F.obj (copower V X) ⟶ Y}
    (h : ∀ v : V, F.map (copowerι V X v) ≫ f = F.map (copowerι V X v) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← copower_total, F.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [F.map_comp, Category.assoc, Category.assoc, h]

variable [Linear k D]

/-- For a linear functor `F`, two morphisms out of `F ((V ⊗ W) ⊙ X)` agree if they do on pure
tensors. -/
theorem map_copower_hom_ext₂ (F : C ⥤ D) [F.Additive] [F.Linear k] {V W : FGModuleCat.{w} k} {X : C}
    {Y : D} {f g : F.obj (copower (V ⊗ W) X) ⟶ Y}
    (h : ∀ (v : V) (w : W), F.map (copowerι (V ⊗ W) X (v ⊗ₜ[k] w)) ≫ f =
      F.map (copowerι (V ⊗ W) X (v ⊗ₜ[k] w)) ≫ g) : f = g :=
  map_copower_hom_ext F <| LinearMap.congr_fun <|
    show Linear.rightComp k _ f ∘ₗ F.mapLinearMap k ∘ₗ copowerι (V ⊗ W) X =
      Linear.rightComp k _ g ∘ₗ F.mapLinearMap k ∘ₗ copowerι (V ⊗ W) X from TensorProduct.ext' h

variable [HasFiniteBiproducts D]

/-- A linear functor `F` commutes with the action of finite-dimensional vector spaces: the
isomorphism `V ⊙ F X ≅ F (V ⊙ X)`, which takes `v ⊙ F X` to the image of `v ⊙ X`. -/
def copowerComparison (F : C ⥤ D) [F.Additive] [F.Linear k] (V : FGModuleCat.{w} k) (X : C) :
    copower V (F.obj X) ≅ F.obj (copower V X) where
  hom := copowerDesc (F.mapLinearMap k ∘ₗ copowerι V X)
  inv := ∑ i, F.map (copowerDesc (((finBasis k V).coord i).smulRight (𝟙 X))) ≫
    copowerι V (F.obj X) (finBasis k V i)
  hom_inv_id := copower_hom_ext fun v => by
    have h (i) : F.map (copowerι V X v) ≫
        F.map (copowerDesc (((finBasis k V).coord i).smulRight (𝟙 X))) =
          (finBasis k V).coord i v • 𝟙 (F.obj X) := by
      rw [← F.map_comp, copowerι_desc, LinearMap.smulRight_apply, F.map_smul, F.map_id]
    rw [copowerι_desc_assoc, Preadditive.comp_sum, Category.comp_id]
    simp only [LinearMap.comp_apply, Functor.coe_mapLinearMap, reassoc_of% h, Linear.smul_comp,
      Category.id_comp, ← map_smul, ← map_sum]
    exact congrArg _ ((finBasis k V).sum_repr v)
  inv_hom_id := by
    simp only [Preadditive.sum_comp, Category.assoc, copowerι_desc, LinearMap.comp_apply,
      Functor.coe_mapLinearMap, ← F.map_comp, ← F.map_sum, copower_total, F.map_id]

@[reassoc (attr := simp)]
theorem copowerι_comparison_hom (F : C ⥤ D) [F.Additive] [F.Linear k] (V : FGModuleCat.{w} k)
    (X : C) (v : V) :
    copowerι V (F.obj X) v ≫ (copowerComparison F V X).hom = F.map (copowerι V X v) :=
  copowerι_desc _ _

@[reassoc (attr := simp)]
theorem map_copowerι_comparison_inv (F : C ⥤ D) [F.Additive] [F.Linear k] (V : FGModuleCat.{w} k)
    (X : C) (v : V) :
    F.map (copowerι V X v) ≫ (copowerComparison F V X).inv = copowerι V (F.obj X) v := by
  rw [← copowerι_comparison_hom_assoc, Iso.hom_inv_id, Category.comp_id]

end Comparison

open MonoidalRightAction

section Middle

variable {k : Type w} [Field k] {D M : Type*} [Category* D] [MonoidalCategory D] [Category* M]
  [Preadditive M] [Linear k M] [HasFiniteBiproducts M] [MonoidalRightAction D M]
  [∀ d : D, (actionRight M d).Additive] [∀ d : D, (actionRight M d).Linear k]

/-- The isomorphism `(V ⊙ X) ⊙ d ≅ V ⊙ (X ⊙ d)`, which takes the image of `v ⊙ X` under the action of
`d` to `v ⊙ (X ⊙ d)`. -/
def copowerMiddle (V : FGModuleCat.{w} k) (X : M) (d : D) :
    copower V X ⊙ᵣ d ≅ copower V (X ⊙ᵣ d) :=
  (copowerComparison (actionRight M d) V X).symm

@[reassoc (attr := simp)]
theorem copowerι_middle_hom (V : FGModuleCat.{w} k) (X : M) (d : D) (v : V) :
    copowerι V X v ⊵ᵣ d ≫ (copowerMiddle V X d).hom = copowerι V (X ⊙ᵣ d) v :=
  map_copowerι_comparison_inv (actionRight M d) V X v

theorem copowerMiddle_naturality {V V' : FGModuleCat.{w} k} {X X' : M} {d d' : D} (a : V ⟶ V')
    (f : X ⟶ X') (g : d ⟶ d') :
    (copowerMap a f ⊙ᵣₘ g) ≫ (copowerMiddle V' X' d').hom =
      (copowerMiddle V X d).hom ≫ copowerMap a (f ⊙ᵣₘ g) :=
  map_copower_hom_ext (actionRight M d) fun v => by
    change copowerι V X v ⊵ᵣ d ≫ _ = copowerι V X v ⊵ᵣ d ≫ _
    rw [copowerι_middle_hom_assoc, copowerι_map, actionHom_def', actionHom_def', Category.assoc,
      Category.assoc, ← action_exchange_assoc, ← comp_actionHomLeft_assoc, copowerι_map,
      comp_actionHomLeft_assoc, copowerι_middle_hom]

theorem copowerMiddle_pentagon_left (V W : FGModuleCat.{w} k) (X : M) (d : D) :
    (copowerAssocLeft V W X).hom ⊵ᵣ d ≫ (copowerMiddle V (copower W X) d).hom ≫
        copowerMap (𝟙 V) (copowerMiddle W X d).hom =
      (copowerMiddle (V ⊗ W) X d).hom ≫ (copowerAssocLeft V W (X ⊙ᵣ d)).hom :=
  map_copower_hom_ext₂ (actionRight M d) fun v w => by
    change copowerι (V ⊗ W) X (v ⊗ₜ[k] w) ⊵ᵣ d ≫ _ = copowerι (V ⊗ W) X (v ⊗ₜ[k] w) ⊵ᵣ d ≫ _
    rw [copowerι_middle_hom_assoc, copowerι_assocLeft_hom, ← comp_actionHomLeft_assoc,
      copowerι_assocLeft_hom, comp_actionHomLeft_assoc, copowerι_middle_hom_assoc, copowerι_map,
      copowerι_middle_hom_assoc]
    rfl

theorem copowerMiddle_pentagon_right (V : FGModuleCat.{w} k) (X : M) (d d' : D) :
    (copowerMiddle V X (d ⊗ d')).hom ≫ copowerMap (𝟙 V) (αᵣ X d d').hom =
      (αᵣ (copower V X) d d').hom ≫ (copowerMiddle V X d).hom ⊵ᵣ d' ≫
        (copowerMiddle V (X ⊙ᵣ d) d').hom :=
  map_copower_hom_ext (actionRight M (d ⊗ d')) fun v => by
    change copowerι V X v ⊵ᵣ (d ⊗ d') ≫ _ = copowerι V X v ⊵ᵣ (d ⊗ d') ≫ _
    rw [copowerι_middle_hom_assoc, copowerι_map, actionHomLeft_tensor_assoc, Iso.inv_hom_id_assoc,
      ← comp_actionHomLeft_assoc, copowerι_middle_hom, copowerι_middle_hom]
    rfl

end Middle

variable (k : Type w) [Field k] (D : Type (w + 1)) [Category.{w} D] [MonoidalCategory D] (M : Type*)
  [Category* M] [Preadditive M] [Linear k M] [HasFiniteBiproducts M] [MonoidalRightAction D M]
  [∀ d : D, (actionRight M d).Additive] [∀ d : D, (actionRight M d).Linear k]

/-- A `k`-linear right module category `M` over a monoidal category `D` **as a bimodule category**
from `Vect` to `D`, where `Vect` is the category of finite-dimensional vector spaces over `k`. The
right action of `D` is the given one, whose functors `X ↦ X ⊙ d` are linear, the left action of
`Vect` is the canonical one, and the middle constraint `(V ⊙ X) ⊙ d ≅ V ⊙ (X ⊙ d)` is the one that
takes the image of `v ⊙ X` under the action of `d` to `v ⊙ (X ⊙ d)`, for every vector `v` of `V`.

See more: dsps-dualizable-tensor-categories p.40
Convention: the source takes `D = Vect`; here `D` is any monoidal category that acts by linear functors. -/
def vectBimodule : BimoduleStructure (FGModuleCat.{w} k) D M :=
  letI := vectLeftAction k M
  { middle V X d := copowerMiddle V X d
    middle_hom_naturality := copowerMiddle_naturality
    pentagon_left := copowerMiddle_pentagon_left
    pentagon_right := copowerMiddle_pentagon_right }

end Published.TensorCategory
