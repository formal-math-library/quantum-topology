/-
Tests of the restriction of representations and of external tensor products.
-/
import Canon.Lemmas.Links2.GroupFunctor.Scalar
import Canon.Published2.GroupFunctor.Restrict
import Canon.Published2.GroupFunctor.Tensor.Sanity

/-!
# Tests: restriction and external tensor products

* Along `t ↦ t ^ a` the line of weight `n` of the multiplicative group becomes the line of weight
  `a * n`.
* Along the identity nothing changes, and restriction along a composite is the composite of the
  restrictions.
* The external tensor product of the lines of weights `m` and `n` along `t ↦ t ^ a` and `t ↦ t ^ b`
  is the line of weight `a * m + b * n`.
* Restriction carries tensor products to tensor products.
-/

namespace Published2.GroupFunctor.RestrictTest

universe u

open CategoryTheory TensorProduct MonoidalCategory

noncomputable section

variable {k : Type u} [CommRing k] {G H K : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-! ### Restriction -/

theorem restrict_id : Rep.restrict (𝟙 G) = 𝟭 (Rep G) := rfl

theorem restrict_comp (β : K ⟶ H) (α : H ⟶ G) :
    Rep.restrict (β ≫ α) = Rep.restrict α ⋙ Rep.restrict β := rfl

/-- Restriction keeps modules and linear maps. -/
theorem restrict_forget (α : H ⟶ G) : Rep.restrict α ⋙ Rep.forget H = Rep.forget G := rfl

theorem power_comp_weight (k : Type u) [CommRing k] (a n : ℤ) :
    power k a ≫ weight k n = weight k (a * n) :=
  NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun (t : Rˣ) => Units.ext
    (LinearMap.ext fun (x : R ⊗[k] k) => by
      change (((t ^ a) ^ n : Rˣ) : R) • x = ((t ^ (a * n) : Rˣ) : R) • x
      rw [zpow_mul])))

/-- Along `t ↦ t ^ a` the weight `n` becomes the weight `a * n`. -/
theorem restrict_power (k : Type u) [CommRing k] (a n : ℤ) :
    (Rep.restrict (power k a)).obj ⟨k, weight k n⟩ = ⟨k, weight k (a * n)⟩ :=
  congrArg (fun r => (⟨k, r⟩ : Rep (unitsFunctor k))) (power_comp_weight k a n)

/-- The restriction of a tensor product is the tensor product of the restrictions. -/
theorem restrict_tensor (α : H ⟶ G) (V W : Rep G) (R : CommAlgCat.{u} k) (h : H.obj R)
    (x : R ⊗[k] V) (y : R ⊗[k] W) : ((Rep.restrict α).obj (V ⊗ W)).act R h (baseMul x y) =
      baseMul (((Rep.restrict α).obj V).act R h x) (((Rep.restrict α).obj W).act R h y) := by
  rw [Rep.restrict_act, Rep.restrict_act, Rep.restrict_act]
  exact Rep.tensorObj_act V W R _ x y

/-! ### External tensor products -/

/-- A point acts on the external tensor product through its two images. -/
theorem externalProduct_act {G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : G ⟶ G₁) (β : G ⟶ G₂)
    (V : Rep G₁) (W : Rep G₂) (R : CommAlgCat.{u} k) (g : G.obj R) (x : R ⊗[k] V)
    (y : R ⊗[k] W) : (((Rep.externalProduct α β).obj V).obj W).act R g (baseMul x y) =
      baseMul (V.act R ((α.app R).hom g) x) (W.act R ((β.app R).hom g) y) :=
  Rep.tensorObj_act ((Rep.restrict α).obj V) ((Rep.restrict β).obj W) R g x y

/-- The external tensor product of the lines of weights `m` and `n` along `t ↦ t ^ a` and
`t ↦ t ^ b` has the weight `a * m + b * n`. -/
theorem externalProduct_power (k : Type u) [CommRing k] (a b m n : ℤ) :
    Nonempty (((Rep.externalProduct (power k a) (power k b)).obj ⟨k, weight k m⟩).obj
      ⟨k, weight k n⟩ ≅ ⟨k, weight k (a * m + b * n)⟩) := by
  change Nonempty (Rep.tensorObj ((Rep.restrict (power k a)).obj ⟨k, weight k m⟩)
    ((Rep.restrict (power k b)).obj ⟨k, weight k n⟩) ≅ _)
  rw [restrict_power, restrict_power]
  exact TensorTest.weights_add k (a * m) (b * n)

end

end Published2.GroupFunctor.RestrictTest
