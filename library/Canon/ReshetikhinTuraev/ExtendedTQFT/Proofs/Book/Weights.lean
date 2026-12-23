/-
The weights of the simple objects and the trace of a bubble at the unit object.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.BubbleLaws
import Canon.Lemmas.TensorCat.RibbonDual

/-!
# Weights of simple objects

Let the trace of a ribbon fusion category be a multiple of a linear trace.  The weight of an object
is the linear trace of its identity.

## Main results

* `PlanarBook.tr_id_rightDual`: an object and its dual have one weight.
* `PlanarBook.sum_tr_mul_finrank`: the weight of an object as a sum over the simple objects.
* `PlanarBook.tr_bubbleCell_unit`: the trace of a bubble at the unit object.
-/

universe w v u

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat
open BordismPresentation FinSemisimpleLinCat DeligneSymMonBicat ModularObjectOfCategory
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.PlanarBook

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (t : LinearTrace k C)

/-- An object with scalar endomorphisms has a nonzero weight. -/
theorem tr_id_ne_zero {x : C} (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) (h0 : 𝟙 x ≠ 0) :
    t.tr x (𝟙 x) ≠ 0 := fun h => h0 (t.eq_zero (𝟙 x) fun f => by
  obtain ⟨c, rfl⟩ := hx f
  rw [Category.comp_id, map_smul, h, smul_zero])

variable {d : k} (hd : d ≠ 0)

section Weights

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
  (ht : ∀ (x : C) (f : x ⟶ x), ribbonTrace θ f = (d * t.tr x f) • 𝟙 (𝟙_ C))

include hd hθ ht

/-- A dual object has the same weight. -/
theorem tr_id_rightDual (x : C) : t.tr (xᘁ : C) (𝟙 _) = t.tr x (𝟙 x) := by
  have := IsFusion.simple_unit k C
  have h := ribbonDim_rightDual hθ x
  rw [ribbonDim, ribbonDim, ht, ht] at h
  exact mul_left_cancel₀ hd (smul_left_injective k (id_nonzero (𝟙_ C)) h)

/-- The weights of the simple objects, counted with the morphisms from the unit object to their
products with an object. -/
theorem sum_tr_mul_finrank [IsAlgClosed k] [Fintype (TensorCat.SimpleClass C)] (y : C) :
    ∑ i : TensorCat.SimpleClass C, t.tr i.out (𝟙 i.out) *
        (Module.finrank k (𝟙_ C ⟶ i.out ⊗ y) : k) = t.tr y (𝟙 y) := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) (𝟙_ C ⊗ (yᘁ : C))
  have h := D.trace_eq_sum_trace_rightComp TensorCat.SimpleClass.homOrthogonal_out
    (fun i f => IsLocallyFinite.exists_eq_smul_id_of_simple k i.out inferInstance f)
    TensorCat.SimpleClass.id_out_ne_zero t.tr (fun _ _ => t.comm) (𝟙 _)
  calc _ = t.tr (𝟙_ C ⊗ (yᘁ : C)) (𝟙 _) := by
        refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_) h.symm
        have := IsLocallyFinite.finite_hom (k := k) i.out (𝟙_ C ⊗ (yᘁ : C))
        rw [finrank_hom_tensor_eq_finrank_hom_tensor_rightDual k i.out y (yᘁ : C),
          show Linear.rightComp k i.out (𝟙 (𝟙_ C ⊗ (yᘁ : C))) = LinearMap.id from
            LinearMap.ext Category.comp_id, LinearMap.trace_id]
    _ = t.tr y (𝟙 y) := by
        rw [← (λ_ (yᘁ : C)).hom_inv_id, t.comm, Iso.inv_hom_id, tr_id_rightDual t hd hθ ht]

end Weights

variable [IsAlgClosed k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  [RightRigidCategory A] [IsFusion k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] (K : V.BraidedCells A) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {Δ : A ⟶ V.monoidal.tensorObj A A} (adjm : K.m.functor ⊣ Δ.functor) (tA : LinearTrace k A)
  (t₂ : LinearTrace k (V.monoidal.tensorObj A A))

/-- **The trace of a bubble at the unit object** is the sum of the traces at the simple objects
counted with their weights. -/
theorem tr_bubbleCell_unit (hd : d ≠ 0) (hθ : IsRibbon θ)
    (htA : ∀ (x : A) (f : x ⟶ x),
      ribbonTrace θ f = (d * tA.tr x f) • 𝟙 (MonoidalCategoryStruct.tensorUnit A.carrier))
    (ht₂ : ∀ {x y : A} (f : x ⟶ x) (g : y ⟶ y),
      t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g)
    (c : 𝟙 A ⟶ 𝟙 A) {y : A} (e : MonoidalCategoryStruct.tensorUnit A.carrier ≅ y) :
    tA.tr y (NatTrans.app (bubbleCell K adjm tA t₂ (𝟙 _) c) y) =
      ∑ j : TensorCat.SimpleClass A.carrier,
        tA.tr j.out (𝟙 j.out) * tA.tr j.out (NatTrans.app c j.out : j.out ⟶ j.out) := by
  have := IsLocallyFinite.hasKernels k A.carrier
  have hs (i : TensorCat.SimpleClass A.carrier) (f : i.out ⟶ i.out) : ∃ c : k, f = c • 𝟙 i.out :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k i.out inferInstance f
  have hw (i : TensorCat.SimpleClass A.carrier) : tA.tr i.out (𝟙 i.out) ≠ 0 :=
    tr_id_ne_zero tA (hs i) (TensorCat.SimpleClass.id_out_ne_zero i)
  have hdec := fun x : A => nonempty_decomposition_out k (C := A.carrier) x
  rw [tr_bubble, LinearTrace.tr_app_pure_eq_sum V.box tA tA t₂ ht₂
    TensorCat.SimpleClass.homOrthogonal_out TensorCat.SimpleClass.homOrthogonal_out hs hs hdec hdec
    hw hw (fun Z => (NatTrans.app (productCell V (𝟙 _) c) Z : Z ⟶ Z))
    (fun Z Z' f => NatTrans.naturality (productCell V (𝟙 _) c) f) (Δ.functor.obj y),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_tr_mul_finrank tA hd hθ htA, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [app_productCell_pure, ← finrank_adjunction adjm,
    ← (Linear.homCongr k (K.μ i.out j.out) e).finrank_eq, finrank_hom_comm_multifusion k]
  refine (congrArg (· * _) (ht₂ _ _)).trans ?_
  exact mul_right_comm _ _ _

end FurtherProofs.PlanarBook

end
