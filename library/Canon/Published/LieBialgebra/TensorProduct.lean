/-
The tensor product of Drinfeld–Yetter modules over a Lie bialgebra.
-/
import Canon.Published.LieBialgebra.DrinfeldYetter

/-!
# Tensor products of Drinfeld–Yetter modules

The tensor product of two Drinfeld–Yetter modules over a Lie bialgebra `L` is again one: an element
of `L` acts on both factors by the Leibniz rule, and the coaction is the sum of the coactions of
the factors. When `L` is finite free this is the tensor product of modules of the Drinfeld double.

## Main definitions

* `Published.LieBialgebra.DrinfeldYetterModule.tensor`: the tensor product.

If the Lie algebra acts on one factor by zero and the coaction of that factor is zero, the structure
on the tensor product is that of the other factor.
-/

noncomputable section

open TensorProduct

namespace Published.LieBialgebra

variable {R L V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

namespace DrinfeldYetterModule

/-- The sum of the coactions `ρ` and `σ` of the two factors of a tensor product: with
`ρ v = ∑ v₁ ⊗ v₀` and `σ w = ∑ w₁ ⊗ w₀` it sends `v ⊗ w` to
`∑ v₁ ⊗ (v₀ ⊗ w) + ∑ w₁ ⊗ (v ⊗ w₀)`. -/
def tensorCoaction (ρ : V →ₗ[R] L ⊗[R] V) (σ : W →ₗ[R] L ⊗[R] W) :
    V ⊗[R] W →ₗ[R] L ⊗[R] (V ⊗[R] W) :=
  (TensorProduct.assoc R L V W).toLinearMap ∘ₗ ρ.rTensor W +
    (TensorProduct.leftComm R V L W).toLinearMap ∘ₗ σ.lTensor V

/-- The coaction of a tensor product on `v ⊗ w`. -/
theorem tensorCoaction_tmul (ρ : V →ₗ[R] L ⊗[R] V) (σ : W →ₗ[R] L ⊗[R] W) (v : V) (w : W) :
    tensorCoaction ρ σ (v ⊗ₜ w) = TensorProduct.assoc R L V W (ρ v ⊗ₜ w) +
      TensorProduct.leftComm R V L W (v ⊗ₜ σ w) :=
  rfl

section Comodule

variable (ρ : V →ₗ[R] L ⊗[R] V) (σ : W →ₗ[R] L ⊗[R] W) (δ : L →ₗ[R] L ⊗[R] L)

/-- The reassociation `(x ⊗ (y ⊗ v)) ⊗ w ↦ x ⊗ (y ⊗ (v ⊗ w))`. -/
def assocLeft (L V W : Type*) [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] :
    (L ⊗[R] (L ⊗[R] V)) ⊗[R] W →ₗ[R] L ⊗[R] (L ⊗[R] (V ⊗[R] W)) :=
  (TensorProduct.assoc R L V W).toLinearMap.lTensor L ∘ₗ
    (TensorProduct.assoc R L (L ⊗[R] V) W).toLinearMap

/-- The reassociation `v ⊗ (x ⊗ (y ⊗ w)) ↦ x ⊗ (y ⊗ (v ⊗ w))`. -/
def assocRight (L V W : Type*) [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] :
    V ⊗[R] (L ⊗[R] (L ⊗[R] W)) →ₗ[R] L ⊗[R] (L ⊗[R] (V ⊗[R] W)) :=
  (TensorProduct.leftComm R V L W).toLinearMap.lTensor L ∘ₗ
    (TensorProduct.leftComm R V L (L ⊗[R] W)).toLinearMap

/-- The reassociation `(x ⊗ v) ⊗ (y ⊗ w) ↦ x ⊗ (y ⊗ (v ⊗ w))`. -/
def assocMiddle (L V W : Type*) [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] :
    (L ⊗[R] V) ⊗[R] (L ⊗[R] W) →ₗ[R] L ⊗[R] (L ⊗[R] (V ⊗[R] W)) :=
  (TensorProduct.leftComm R V L W).toLinearMap.lTensor L ∘ₗ
    (TensorProduct.assoc R L V (L ⊗[R] W)).toLinearMap

/-- The coaction of the tensor product, applied after that of the first factor. -/
theorem lTensor_tensorCoaction_assoc (s : L ⊗[R] V) (w : W) :
    (tensorCoaction ρ σ).lTensor L (TensorProduct.assoc R L V W (s ⊗ₜ w)) =
      assocLeft L V W (ρ.lTensor L s ⊗ₜ[R] w) + assocMiddle L V W (s ⊗ₜ[R] σ w) := by
  induction s with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]; abel
  | tmul a v => simp [tensorCoaction, assocLeft, assocMiddle]

/-- The coaction of the tensor product, applied after that of the second factor. -/
theorem lTensor_tensorCoaction_leftComm (v : V) (t : L ⊗[R] W) :
    (tensorCoaction ρ σ).lTensor L (TensorProduct.leftComm R V L W (v ⊗ₜ t)) =
      TensorProduct.leftComm R L L (V ⊗[R] W) (assocMiddle L V W (ρ v ⊗ₜ[R] t)) +
        assocRight L V W (v ⊗ₜ[R] σ.lTensor L t) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]; abel
  | tmul b w =>
    have h (s : L ⊗[R] V) : b ⊗ₜ[R] TensorProduct.assoc R L V W (s ⊗ₜ w) =
        TensorProduct.leftComm R L L (V ⊗[R] W) (assocMiddle L V W (s ⊗ₜ[R] (b ⊗ₜ[R] w))) := by
      induction s with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, tmul_add, hx, hy]
      | tmul a v => simp [assocMiddle]
    simp [tensorCoaction, assocRight, h]

/-- The cobracket, applied after the coaction of the first factor. -/
theorem assoc_rTensor_assoc (s : L ⊗[R] V) (w : W) :
    TensorProduct.assoc R L L (V ⊗[R] W)
        (δ.rTensor (V ⊗[R] W) (TensorProduct.assoc R L V W (s ⊗ₜ w))) =
      assocLeft L V W (TensorProduct.assoc R L L V (δ.rTensor V s) ⊗ₜ[R] w) := by
  induction s with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | tmul a v =>
    simp only [assoc_tmul, LinearMap.rTensor_tmul]
    generalize δ a = d
    induction d with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul a b => simp [assocLeft]

/-- The cobracket, applied after the coaction of the second factor. -/
theorem assoc_rTensor_leftComm (v : V) (t : L ⊗[R] W) :
    TensorProduct.assoc R L L (V ⊗[R] W)
        (δ.rTensor (V ⊗[R] W) (TensorProduct.leftComm R V L W (v ⊗ₜ t))) =
      assocRight L V W (v ⊗ₜ[R] TensorProduct.assoc R L L W (δ.rTensor W t)) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul b w =>
    simp only [leftComm_tmul, LinearMap.rTensor_tmul]
    generalize δ b = d
    induction d with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, tmul_add, map_add, hx, hy]
    | tmul a b => simp [assocRight]

/-- The flip of the first two factors passes through the reassociation of the first factor. -/
theorem leftComm_assocLeft (s : L ⊗[R] (L ⊗[R] V)) (w : W) :
    TensorProduct.leftComm R L L (V ⊗[R] W) (assocLeft L V W (s ⊗ₜ[R] w)) =
      assocLeft L V W (TensorProduct.leftComm R L L V s ⊗ₜ[R] w) := by
  induction s with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | tmul a s =>
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, tmul_add, map_add, hx, hy]
    | tmul b v => simp [assocLeft]

/-- The flip of the first two factors passes through the reassociation of the second factor. -/
theorem leftComm_assocRight (v : V) (t : L ⊗[R] (L ⊗[R] W)) :
    TensorProduct.leftComm R L L (V ⊗[R] W) (assocRight L V W (v ⊗ₜ[R] t)) =
      assocRight L V W (v ⊗ₜ[R] TensorProduct.leftComm R L L W t) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul a s =>
    induction s with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul b w => simp [assocRight]

/-- The flip of the first two factors is an involution. -/
theorem leftComm_leftComm (u : L ⊗[R] (L ⊗[R] V)) :
    TensorProduct.leftComm R L L V (TensorProduct.leftComm R L L V u) = u := by
  induction u with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
    induction s with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul b v => simp

end Comodule

section Action

variable [LieRingModule L V] [LieModule R L V] [LieRingModule L W] [LieModule R L W]

/-- The contraction `x ⊗ y ↦ x ⊗ y · (v ⊗ w)` is the sum of those of the factors. -/
theorem lTensor_actionMap_tmul (d : L ⊗[R] L) (v : V) (w : W) :
    (actionMap R L (V ⊗[R] W)).lTensor L (TensorProduct.assoc R L L _ (d ⊗ₜ (v ⊗ₜ w))) =
      TensorProduct.assoc R L V W
          ((actionMap R L V).lTensor L (TensorProduct.assoc R L L V (d ⊗ₜ v)) ⊗ₜ w) +
        TensorProduct.leftComm R V L W
          (v ⊗ₜ (actionMap R L W).lTensor L (TensorProduct.assoc R L L W (d ⊗ₜ w))) := by
  induction d with
  | zero => simp
  | add x y hx hy =>
    simp only [add_tmul, tmul_add, map_add, hx, hy]
    abel
  | tmul a b => simp [actionMap, tmul_add]

/-- The action on `L ⊗ (V ⊗ W)` in terms of that on `L ⊗ V` and on `W`. -/
theorem lie_assoc_tmul (x : L) (s : L ⊗[R] V) (w : W) :
    ⁅x, TensorProduct.assoc R L V W (s ⊗ₜ w)⁆ =
      TensorProduct.assoc R L V W (⁅x, s⁆ ⊗ₜ w) + TensorProduct.assoc R L V W (s ⊗ₜ ⁅x, w⁆) := by
  induction s with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, lie_add, ha, hb]; abel
  | tmul a v =>
    simp only [assoc_tmul, TensorProduct.LieModule.lie_tmul_right, add_tmul, tmul_add, map_add]
    abel

/-- The action on `L ⊗ (V ⊗ W)` in terms of that on `V` and on `L ⊗ W`. -/
theorem lie_leftComm_tmul (x : L) (v : V) (t : L ⊗[R] W) :
    ⁅x, TensorProduct.leftComm R V L W (v ⊗ₜ t)⁆ =
      TensorProduct.leftComm R V L W (⁅x, v⁆ ⊗ₜ t) +
        TensorProduct.leftComm R V L W (v ⊗ₜ ⁅x, t⁆) := by
  induction t with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, lie_add, ha, hb]; abel
  | tmul a w =>
    simp only [leftComm_tmul, TensorProduct.LieModule.lie_tmul_right, tmul_add, map_add]
    abel

variable {B : LieBialgebra R L}

/-- The tensor product of two Drinfeld–Yetter modules is a comodule of the Lie coalgebra. -/
theorem comodule_tensorCoaction (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) :
    (TensorProduct.assoc R L L (V ⊗[R] W)).toLinearMap ∘ₗ B.cobracket.rTensor (V ⊗[R] W) ∘ₗ
        tensorCoaction M.coaction N.coaction =
      (TensorProduct.leftComm R L L (V ⊗[R] W)).toLinearMap ∘ₗ
          (tensorCoaction M.coaction N.coaction).lTensor L ∘ₗ
            tensorCoaction M.coaction N.coaction -
        (tensorCoaction M.coaction N.coaction).lTensor L ∘ₗ
          tensorCoaction M.coaction N.coaction := by
  refine TensorProduct.ext' fun v w => ?_
  have hM := LinearMap.congr_fun M.comodule v
  have hN := LinearMap.congr_fun N.comodule w
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe] at hM hN ⊢
  simp only [tensorCoaction_tmul, map_add, assoc_rTensor_assoc, assoc_rTensor_leftComm,
    lTensor_tensorCoaction_assoc, lTensor_tensorCoaction_leftComm, leftComm_assocLeft,
    leftComm_assocRight, leftComm_leftComm, hM, hN, sub_tmul, tmul_sub, map_sub]
  abel

/-- The action and the coaction of a tensor product of Drinfeld–Yetter modules are compatible. -/
theorem tensorCoaction_lie (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) (x : L)
    (t : V ⊗[R] W) : tensorCoaction M.coaction N.coaction ⁅x, t⁆ =
      ⁅x, tensorCoaction M.coaction N.coaction t⁆ - (actionMap R L (V ⊗[R] W)).lTensor L
        (TensorProduct.assoc R L L (V ⊗[R] W) (B.cobracket x ⊗ₜ t)) := by
  induction t with
  | zero => simp
  | add s t hs ht =>
    simp only [lie_add, map_add, tmul_add, hs, ht]
    abel
  | tmul v w =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, tensorCoaction_tmul, tensorCoaction_tmul,
      tensorCoaction_tmul, M.coaction_lie, N.coaction_lie, lie_add, lie_assoc_tmul,
      lie_leftComm_tmul, lTensor_actionMap_tmul]
    simp only [sub_tmul, tmul_sub, map_sub]
    abel

/-- The tensor product of two Drinfeld–Yetter modules `V` and `W` over a Lie bialgebra: the Lie
algebra acts on `V ⊗ W` by `x · (v ⊗ w) = (x · v) ⊗ w + v ⊗ (x · w)`, and the coaction sends
`v ⊗ w` to `∑ v₁ ⊗ (v₀ ⊗ w) + ∑ w₁ ⊗ (v ⊗ w₀)`, where the coactions of the factors send `v` to
`∑ v₁ ⊗ v₀` and `w` to `∑ w₁ ⊗ w₀`.

See more: standard notion (Etingof–Kazhdan, Quantization of Lie bialgebras, II) -/
def tensor (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) :
    DrinfeldYetterModule B (V ⊗[R] W) where
  coaction := tensorCoaction M.coaction N.coaction
  comodule := comodule_tensorCoaction M N
  coaction_lie := tensorCoaction_lie M N

end Action

end DrinfeldYetterModule

end Published.LieBialgebra
