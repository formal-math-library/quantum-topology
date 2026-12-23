import Canon.CategoryTheory.Monoidal.Frobenius.Object
import Canon.CategoryTheory.Monoidal.Frobenius.Object.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Prod

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped CategoryTheory.Obj TensorProduct

attribute [local instance] Functor.obj.instComonObj

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Frobenius.Object

/-- `ℚ × ℚ` as an object of `Mod_ℚ`. -/
abbrev Pair : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

/-- The first idempotent `(1, 0)` of `ℚ × ℚ`. -/
abbrev e₁ : ℚ × ℚ := (1, 0)

/-- The second idempotent `(0, 1)` of `ℚ × ℚ`. -/
abbrev e₂ : ℚ × ℚ := (0, 1)

/-- The unit `r ↦ (r, r)` of `ℚ × ℚ`, as a linear map. -/
def etaLin : ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun r := (r, r)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem etaLin_apply (r : ℚ) : etaLin r = (r, r) := rfl

/-- The trace form `(a, b) ↦ a + b` of `ℚ × ℚ`, as a linear map. -/
def epsLin : ℚ × ℚ →ₗ[ℚ] ℚ where
  toFun x := x.1 + x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; exact add_add_add_comm _ _ _ _
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    exact (mul_add _ _ _).symm

@[simp] theorem epsLin_apply (x : ℚ × ℚ) : epsLin x = x.1 + x.2 := rfl

/-- The comultiplication dual to the multiplication under the trace form,
`(a, b) ↦ a • e₁ ⊗ e₁ + b • e₂ ⊗ e₂`, as a linear map. -/
def deltaLin : ℚ × ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) where
  toFun x := x.1 • (e₁ ⊗ₜ e₁) + x.2 • (e₂ ⊗ₜ e₂)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

@[simp] theorem deltaLin_apply (x : ℚ × ℚ) :
    deltaLin x = x.1 • (e₁ ⊗ₜ e₁) + x.2 • (e₂ ⊗ₜ e₂) := rfl

/-- The swap `(a, b) ↦ (b, a)` of `ℚ × ℚ`, as a linear map. -/
def swapLin : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun x := (x.2, x.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem swapLin_apply (x : ℚ × ℚ) : swapLin x = (x.2, x.1) := rfl

/-- Morphisms out of `Pair` agree once they agree on the idempotents `e₁`, `e₂`. -/
theorem hom_ext₁ {N : ModuleCat.{0} ℚ} {f g : Pair ⟶ N} (h₁ : f e₁ = g e₁) (h₂ : f e₂ = g e₂) :
    f = g := by
  refine ModuleCat.hom_ext (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  all_goals first | exact h₁ | exact h₂

/-- Morphisms out of `Pair ⊗ Pair` agree once they agree on the four basis tensors. -/
theorem hom_ext₂ {N : ModuleCat.{0} ℚ} {f g : Pair ⊗ Pair ⟶ N}
    (h₁₁ : f (e₁ ⊗ₜ e₁) = g (e₁ ⊗ₜ e₁)) (h₁₂ : f (e₁ ⊗ₜ e₂) = g (e₁ ⊗ₜ e₂))
    (h₂₁ : f (e₂ ⊗ₜ e₁) = g (e₂ ⊗ₜ e₁)) (h₂₂ : f (e₂ ⊗ₜ e₂) = g (e₂ ⊗ₜ e₂)) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.prod_ext
    (LinearMap.ext_ring (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)))
    (LinearMap.ext_ring (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)))))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply]
  all_goals first | exact h₁₁ | exact h₁₂ | exact h₂₁ | exact h₂₂

/-- Morphisms out of `𝟙 ⊗ Pair` agree once they agree on `1 ⊗ e₁` and `1 ⊗ e₂`. -/
theorem hom_ext₁ₗ {N : ModuleCat.{0} ℚ} {f g : 𝟙_ (ModuleCat.{0} ℚ) ⊗ Pair ⟶ N}
    (h₁ : f (1 ⊗ₜ e₁) = g (1 ⊗ₜ e₁)) (h₂ : f (1 ⊗ₜ e₂) = g (1 ⊗ₜ e₂)) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring
    (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_))))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.compr₂ₛₗ_apply]
  all_goals first | exact h₁ | exact h₂

/-- Morphisms out of `Pair ⊗ 𝟙` agree once they agree on `e₁ ⊗ 1` and `e₂ ⊗ 1`. -/
theorem hom_ext₁ᵣ {N : ModuleCat.{0} ℚ} {f g : Pair ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ N}
    (h₁ : f (e₁ ⊗ₜ 1) = g (e₁ ⊗ₜ 1)) (h₂ : f (e₂ ⊗ₜ 1) = g (e₂ ⊗ₜ 1)) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.prod_ext
    (LinearMap.ext_ring (LinearMap.ext_ring ?_)) (LinearMap.ext_ring (LinearMap.ext_ring ?_))))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.compr₂ₛₗ_apply]
  all_goals first | exact h₁ | exact h₂

/-- `ℚ × ℚ`, the split semisimple algebra with the trace form `(a, b) ↦ a + b`, as a Frobenius
object of `Mod_ℚ`: the multiplication is that of the ring, the unit `r ↦ (r, r)`, the counit the
trace form, and the comultiplication its dual `Δ e₁ = e₁ ⊗ e₁`, `Δ e₂ = e₂ ⊗ e₂`. -/
instance pairFrobenius : FrobeniusObj Pair where
  one := ModuleCat.ofHom etaLin
  mul := ModuleCat.MonoidalCategory.tensorLift (fun x y : ℚ × ℚ => x * y)
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
    (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_smul_comm _ _ _)
  one_mul := hom_ext₁ₗ
    (by show etaLin 1 * e₁ = (1 : ℚ) • e₁; simp [e₁])
    (by show etaLin 1 * e₂ = (1 : ℚ) • e₂; simp [e₂])
  mul_one := hom_ext₁ᵣ
    (by show e₁ * etaLin 1 = (1 : ℚ) • e₁; simp [e₁])
    (by show e₂ * etaLin 1 = (1 : ℚ) • e₂; simp [e₂])
  mul_assoc := ModuleCat.hom_ext
    (TensorProduct.ext_threefold fun (x y z : ℚ × ℚ) => _root_.mul_assoc x y z)
  counit := ModuleCat.ofHom epsLin
  comul := ModuleCat.ofHom deltaLin
  counit_comul := hom_ext₁
    (by
      show epsLin (e₁.1 • e₁) ⊗ₜ[ℚ] e₁ + epsLin (e₁.2 • e₂) ⊗ₜ[ℚ] e₂ = (1 : ℚ) ⊗ₜ[ℚ] e₁
      simp [e₁, e₂])
    (by
      show epsLin (e₂.1 • e₁) ⊗ₜ[ℚ] e₁ + epsLin (e₂.2 • e₂) ⊗ₜ[ℚ] e₂ = (1 : ℚ) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂])
  comul_counit := hom_ext₁
    (by
      show (e₁.1 • e₁) ⊗ₜ[ℚ] epsLin e₁ + (e₁.2 • e₂) ⊗ₜ[ℚ] epsLin e₂ = e₁ ⊗ₜ[ℚ] (1 : ℚ)
      simp [e₁, e₂])
    (by
      show (e₂.1 • e₁) ⊗ₜ[ℚ] epsLin e₁ + (e₂.2 • e₂) ⊗ₜ[ℚ] epsLin e₂ = e₂ ⊗ₜ[ℚ] (1 : ℚ)
      simp [e₁, e₂])
  comul_assoc := hom_ext₁
    (by
      show (e₁.1 • e₁) ⊗ₜ[ℚ] deltaLin e₁ + (e₁.2 • e₂) ⊗ₜ[ℚ] deltaLin e₂ =
        (((e₁.1 • e₁).1 • e₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁) + ((e₁.1 • e₁).2 • e₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₁)) +
        (((e₁.2 • e₂).1 • e₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₂) + ((e₁.2 • e₂).2 • e₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₂))
      simp [e₁, e₂])
    (by
      show (e₂.1 • e₁) ⊗ₜ[ℚ] deltaLin e₁ + (e₂.2 • e₂) ⊗ₜ[ℚ] deltaLin e₂ =
        (((e₂.1 • e₁).1 • e₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁) + ((e₂.1 • e₁).2 • e₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₁)) +
        (((e₂.2 • e₂).1 • e₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₂) + ((e₂.2 • e₂).2 • e₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₂))
      simp [e₁, e₂])
  mul_comul := hom_ext₂
    (by
      show deltaLin (e₁ * e₁) = (e₁.1 • e₁) ⊗ₜ[ℚ] (e₁ * e₁) + (e₁.2 • e₂) ⊗ₜ[ℚ] (e₂ * e₁)
      simp [e₁, e₂])
    (by
      show deltaLin (e₁ * e₂) = (e₁.1 • e₁) ⊗ₜ[ℚ] (e₁ * e₂) + (e₁.2 • e₂) ⊗ₜ[ℚ] (e₂ * e₂)
      simp [e₁, e₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₁) = (e₂.1 • e₁) ⊗ₜ[ℚ] (e₁ * e₁) + (e₂.2 • e₂) ⊗ₜ[ℚ] (e₂ * e₁)
      simp [e₁, e₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₂) = (e₂.1 • e₁) ⊗ₜ[ℚ] (e₁ * e₂) + (e₂.2 • e₂) ⊗ₜ[ℚ] (e₂ * e₂)
      simp [e₁, e₂, Prod.mk_zero_zero])
  mul_comul' := hom_ext₂
    (by
      show deltaLin (e₁ * e₁) = (e₁ * (e₁.1 • e₁)) ⊗ₜ[ℚ] e₁ + (e₁ * (e₁.2 • e₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂])
    (by
      show deltaLin (e₁ * e₂) = (e₁ * (e₂.1 • e₁)) ⊗ₜ[ℚ] e₁ + (e₁ * (e₂.2 • e₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₁) = (e₂ * (e₁.1 • e₁)) ⊗ₜ[ℚ] e₁ + (e₂ * (e₁.2 • e₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₂) = (e₂ * (e₂.1 • e₁)) ⊗ₜ[ℚ] e₁ + (e₂ * (e₂.2 • e₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂])

/-- The swap `(a, b) ↦ (b, a)` of `ℚ × ℚ` as a morphism of `Mod_ℚ`. -/
def swap : Pair ⟶ Pair := ModuleCat.ofHom swapLin

/-- The swap of `ℚ × ℚ` is a Frobenius homomorphism: it is a ring automorphism preserving the
trace form, and it permutes the idempotents, so it preserves `Δ`. -/
instance swap_isFrobeniusHom : IsFrobeniusHom swap where
  one_hom := ModuleCat.hom_ext (LinearMap.ext_ring (by show swapLin (etaLin 1) = etaLin 1; simp))
  mul_hom := ModuleCat.hom_ext (TensorProduct.ext' fun (x y : ℚ × ℚ) => by
    show swapLin (x * y) = swapLin x * swapLin y
    simp)
  hom_counit := ModuleCat.hom_ext (LinearMap.ext fun (x : ℚ × ℚ) => by
    show epsLin (swapLin x) = epsLin x
    simp [add_comm])
  hom_comul := hom_ext₁
    (by
      show deltaLin (swapLin e₁) =
        swapLin (e₁.1 • e₁) ⊗ₜ[ℚ] swapLin e₁ + swapLin (e₁.2 • e₂) ⊗ₜ[ℚ] swapLin e₂
      simp [e₁, e₂, Prod.mk_zero_zero])
    (by
      show deltaLin (swapLin e₂) =
        swapLin (e₂.1 • e₁) ⊗ₜ[ℚ] swapLin e₁ + swapLin (e₂.2 • e₂) ⊗ₜ[ℚ] swapLin e₂
      simp [e₁, e₂, Prod.mk_zero_zero])

/-- The swap is an involution, `swap ≫ swap = 𝟙`. -/
theorem swap_comp_swap : swap ≫ swap = 𝟙 Pair := hom_ext₁ (by simp [swap, e₁]) (by simp [swap, e₂])

/-- The swap is not the identity of `ℚ × ℚ`. -/
theorem swap_ne_id : swap ≠ 𝟙 Pair := fun h => by
  have h' := congrArg (fun f : Pair ⟶ Pair => (f e₁).1) h
  simp [swap, e₁] at h'

/-- The swap `(a, b) ↦ (b, a)` of `ℚ × ℚ` as an isomorphism of Frobenius algebras `Pair → Pair`.

See Müger, Definition 3.3, pdf p. 14. There an isomorphism is a map `s` with `s ∘ v = ṽ`,
`v′ = ṽ′ ∘ s`, `(s ⊗ s) ∘ w = w̃ ∘ s` and `s ∘ w′ = w̃′ ∘ (s ⊗ s)`; here `Q̃ = Q`.

The swap is a ring automorphism of `ℚ × ℚ` that fixes the unit `(r, r)` and the trace form
`a + b`. It permutes the idempotents `e₁, e₂`, so it preserves `Δ e_i = e_i ⊗ e_i`. It is its
own inverse. -/
def swapFrobeniusIso : FrobeniusIso Pair Pair where
  hom := swap
  inv := swap
  hom_inv_id := swap_comp_swap
  inv_hom_id := swap_comp_swap
  isFrobeniusHom := swap_isFrobeniusHom

/-- The model is not the identity isomorphism — in contrast with the unit object, whose
only Frobenius automorphism is the identity (`FrobeniusIso.hom_eq_id_of_tensorUnit`). -/
theorem swapFrobeniusIso_hom_ne_id : swapFrobeniusIso.hom ≠ 𝟙 Pair := swap_ne_id

/-- The model's forward map is `swap`, `swapFrobeniusIso.hom e₁ = e₂`. -/
theorem swapFrobeniusIso_hom_e₁ : swapFrobeniusIso.hom e₁ = e₂ := by
  show swapLin e₁ = e₂
  simp [e₁, e₂]

/-- The inverse of the model is again a Frobenius isomorphism `Pair → Pair`, as
`FrobeniusIso.nonempty_iso_frob` asserts in general: here it is the swap itself. -/
theorem swapFrobeniusIso_inv_eq_hom : swapFrobeniusIso.inv = swapFrobeniusIso.hom := rfl

end QT.Witnesses.CategoryTheory.Monoidal.Frobenius.Object

end
