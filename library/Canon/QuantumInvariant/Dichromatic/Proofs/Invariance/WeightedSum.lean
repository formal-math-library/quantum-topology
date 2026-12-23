/-
Weighted sums of closed diagrams with one weight for each component.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationFunctor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# Weighted sums with one weight for each component

A colour is given by a function on the classes of simple objects, its coefficients.  A closed
diagram with a colour on each label is evaluated by summing over the colourings of the labels by
simple objects, each term with the product of the coefficients.  A link with dots carries one
colour on the labels of the dots and another on the rest.

## Main definitions

* `HandleCalculus.weightedSum`: the sum with a weight for each label.
* `HandleCalculus.dotWeights`: one weight on the labels in a set and another on the others.

## Main results

* `HandleCalculus.weightedSum_colourStrands`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon (SimpleClass SlicedTangle endScalar qdim)
open Canon.SlicedTangle (NoCoupon noCouponMap)

namespace HandleCalculus

universe w v u

/-- The weights of a link with dots: `v` on the labels in `s`, `u` on the others. -/
def dotWeights {ι α : Type*} (s : Set ι) (v u : α) (i : ι) : α :=
  open Classical in if i ∈ s then v else u

/-- A label in the set carries the first weight. -/
theorem dotWeights_of_mem {ι α : Type*} {s : Set ι} (v u : α) {i : ι} (h : i ∈ s) :
    dotWeights s v u i = v :=
  if_pos h

/-- A label outside the set carries the second weight. -/
theorem dotWeights_of_not_mem {ι α : Type*} {s : Set ι} (v u : α) {i : ι} (h : i ∉ s) :
    dotWeights s v u i = u :=
  if_neg h

/-- Renamed labels carry the weights of the image of the set. -/
theorem dotWeights_image {ι κ α : Type*} (σ : ι ≃ κ) (s : Set ι) (v u : α) (i : ι) :
    dotWeights (σ '' s) v u (σ i) = dotWeights s v u i := by
  by_cases h : i ∈ s
  · rw [dotWeights_of_mem v u h, dotWeights_of_mem v u (Set.mem_image_of_mem σ h)]
  · rw [dotWeights_of_not_mem v u h,
      dotWeights_of_not_mem v u (σ.injective.mem_set_image.not.2 h)]


variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)]

/-- The evaluation of a closed diagram with the colour `∑ W i a • a` on the label `i`: the sum
over the colourings `f` of the labels by classes of simple objects of the product of the
coefficients `W i (f i)` times the scalar to which the coloured diagram evaluates. -/
def weightedSum [Finite (SimpleClass C)] {m : ℕ} (W : Fin m → SimpleClass C → k)
    (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) : k :=
  ∑ f : Fin m → SimpleClass C, (∏ i, W i (f i)) *
    endScalar k (X := 𝟙_ C) (d.eval (fun i => (f i).rep) (noCouponMap fun i => (f i).rep))

variable [Finite (SimpleClass C)]

/-- Renaming the labels renames the weights. -/
theorem weightedSum_colourStrands {m n : ℕ} (σ : Fin m ≃ Fin n) (W : Fin n → SimpleClass C → k)
    (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) :
    weightedSum W (d.colourStrands σ : SlicedTangle _ (NoCoupon (Fin n)) [] []) =
      weightedSum (W ∘ σ) d := by
  rw [weightedSum, weightedSum]
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl _)) _ _ fun f => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (Fintype.prod_equiv σ _ _ fun i => rfl).symm
  · exact congrArg _ (Canon.SlicedTangle.eval_colourStrands σ _ d)

end HandleCalculus

end
