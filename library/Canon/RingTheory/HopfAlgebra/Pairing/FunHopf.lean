import Canon.RingTheory.HopfAlgebra.Pairing

universe u v

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

namespace PairingPlumbing

section ConvDual
variable (k : Type u) [CommRing k] {C D : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup D] [Module k D] [Coalgebra k D]

omit [Coalgebra k C] [Coalgebra k D] in
/-- On a pure tensor, the straight map `dualDistrib` is `μ ∘ (f ⊗ g)`, `μ : k ⊗ k → k`. -/
theorem dualDistrib_tmul_eq (f : Module.Dual k C) (g : Module.Dual k D) :
    dualDistrib k C D (f ⊗ₜ g) = LinearMap.mul' k k ∘ₗ TensorProduct.map f g :=
  TensorProduct.ext' fun x y => by
    rw [dualDistrib_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- For any two coalgebras `C`, `D`, the straight map `C* ⊗ D* → (C ⊗ D)*` is multiplicative from
the tensor square of the convolution algebras to the convolution algebra of the coalgebra `C ⊗ D`
(`Δ(x ⊗ y) = (x₁ ⊗ y₁) ⊗ (x₂ ⊗ y₂)`), on pure tensors: `(f f') ⊗ (g g') ↦ (f ⊗ g) ⋆ (f' ⊗ g')`. -/
theorem dualDistrib_convMul (f f' : WithConv (Module.Dual k C))
    (g g' : WithConv (Module.Dual k D)) :
    toConv (dualDistrib k C D ((f * f').ofConv ⊗ₜ (g * g').ofConv)) =
      toConv (dualDistrib k C D (f.ofConv ⊗ₜ g.ofConv)) *
        toConv (dualDistrib k C D (f'.ofConv ⊗ₜ g'.ofConv)) := by
  have hμ : (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap = LinearMap.mul' k k :=
    Algebra.TensorProduct.lmul'_toLinearMap
  rw [dualDistrib_tmul_eq, dualDistrib_tmul_eq, dualDistrib_tmul_eq, ← hμ]
  have h := LinearMap.algHom_comp_convMul_distrib (Algebra.TensorProduct.lmul' k (S := k))
    (toConv (TensorProduct.map f.ofConv g.ofConv)) (toConv (TensorProduct.map f'.ofConv g'.ofConv))
  rw [TensorProduct.map_convMul_map] at h
  exact congrArg toConv h

/-- The unit half: `ε ⊗ ε ↦ ε_{C ⊗ D}`, i.e. `ε(x) ε(y) = ε(x ⊗ y)`. -/
theorem dualDistrib_convOne :
    dualDistrib k C D ((1 : WithConv (Module.Dual k C)).ofConv ⊗ₜ
      (1 : WithConv (Module.Dual k D)).ofConv) =
      ofConv (1 : WithConv (Module.Dual k (C ⊗[k] D))) := by
  refine TensorProduct.ext' fun x y => ?_
  rw [dualDistrib_apply, LinearMap.convOne_apply, LinearMap.convOne_apply,
    LinearMap.convOne_apply, TensorProduct.counit_tmul, Algebra.algebraMap_self,
    RingHom.id_apply, RingHom.id_apply, RingHom.id_apply, smul_eq_mul]
  exact mul_comm _ _

end ConvDual

end PairingPlumbing

variable (k : Type u) [Field k] (H : Type v) [Ring H]

section Bialgebra
variable [Bialgebra k H]

/-- `Fun = (H°)^op`: the carrier of the finite dual `finiteDual k H`, as its own type, with the
algebra structure of `H°` (convolution, unit `ε`) and the opposite coproduct of `H°`,
`⟨x ⊗ y, Δf⟩ = f(y x)` (`Fun.instCoalgebra`). It is a type of its own so that the opposite
coproduct does not sit on the subalgebra `finiteDual k H` itself.
This is the source's function Hopf algebra; `(H°)^op` is the notation here for the printed
`(H°)_op`.
Regime: the source has a ribbon Hopf algebra, whose antipode is bijective (see
`antipode_bijective_of_isRibbon`); here any bialgebra;
only `Fun.hopfAlgebra` asks a bijective antipode.
The source's assumption that `H` has enough finite-dimensional modules for `H ⊗ H° → k` to be
non-degenerate is unused here; users that need it carry it.
Not claimed: non-degeneracy of `H ⊗ Fun → k`, or the equivalence `H-mod ≃ Fun-comod`.
See more: lyubashenko-invariants-mcg, §3.3, p. 14.
Catalogue: qt-def-the-function-hopf-algebra-fun. -/
def Fun : Type (max u v) := ↥(finiteDual k H)

/-- The ring structure of `Fun`: that of the subalgebra `finiteDual k H` (convolution). -/
noncomputable instance : Ring (Fun k H) := inferInstanceAs (Ring ↥(finiteDual k H))

/-- The `k`-algebra structure of `Fun`: that of the subalgebra `finiteDual k H`. -/
noncomputable instance : Algebra k (Fun k H) := inferInstanceAs (Algebra k ↥(finiteDual k H))

namespace Fun

/-- `ι₁ : Fun → H*`, the pairing `⟨x, f⟩ = f(x)` of `H` with `Fun`. -/
noncomputable def ι₁ : Fun k H →ₗ[k] Module.Dual k H :=
  (WithConv.linearEquiv k _).toLinearMap ∘ₗ (finiteDual k H).val.toLinearMap

/-- `ι₂ : Fun ⊗ Fun → (H ⊗ H)*`, the straight (uncrossed) pairing, leg by leg:
`⟨x ⊗ y, g ⊗ h⟩ = ⟨x, g⟩ ⟨y, h⟩`. -/
noncomputable def ι₂ : Fun k H ⊗[k] Fun k H →ₗ[k] Module.Dual k (H ⊗[k] H) :=
  dualDistrib k H H ∘ₗ TensorProduct.map (ι₁ k H) (ι₁ k H)

/-- `ι₃ : Fun ⊗ (Fun ⊗ Fun) → (H ⊗ (H ⊗ H))*`, the straight pairing, leg by leg. -/
noncomputable def ι₃ :
    Fun k H ⊗[k] (Fun k H ⊗[k] Fun k H) →ₗ[k] Module.Dual k (H ⊗[k] (H ⊗[k] H)) :=
  dualDistrib k H (H ⊗[k] H) ∘ₗ TensorProduct.map (ι₁ k H) (ι₂ k H)

/-- `ι₁ : Fun → H*` is injective (a subtype inclusion). -/
theorem ι₁_injective : Function.Injective (ι₁ k H) := by
  intro f g h
  exact Subtype.ext ((WithConv.linearEquiv k _).injective h)

/-- `ι₂ : Fun ⊗ Fun → (H ⊗ H)*` is injective (`dualDistrib_map_finiteDual_injective`). -/
theorem ι₂_injective : Function.Injective (ι₂ k H) := dualDistrib_map_finiteDual_injective

/-- `ι₃ : Fun ⊗ (Fun ⊗ Fun) → (H ⊗ (H ⊗ H))*` is injective: general `dualDistrib` injectivity
over a field after `ι₁ ⊗ ι₂`, which is injective by flatness. -/
theorem ι₃_injective : Function.Injective (ι₃ k H) :=
  (PairingPlumbing.dualDistrib_injective H (H ⊗[k] H)).comp
    (TensorProduct.map_injective_of_flat_flat _ _ (ι₁_injective k H) (ι₂_injective k H))

/-- `ι₂` on a pure tensor: `ι₂ (a ⊗ b) = dualDistrib (ι₁ a ⊗ ι₁ b)`. -/
theorem ι₂_tmul (a b : Fun k H) :
    ι₂ k H (a ⊗ₜ b) = dualDistrib k H H (ι₁ k H a ⊗ₜ ι₁ k H b) := rfl

/-- `ι₂ (a ⊗ b) (x ⊗ y) = a(x) b(y)`. -/
theorem ι₂_tmul_apply (a b : Fun k H) (x y : H) :
    ι₂ k H (a ⊗ₜ b) (x ⊗ₜ y) = ι₁ k H a x * ι₁ k H b y := by
  simp only [ι₂, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.dualDistrib_apply]

/-- `ι₃ (a ⊗ u) (x ⊗ w) = a(x) ι₂(u)(w)`. -/
theorem ι₃_tmul_apply (a : Fun k H) (u : Fun k H ⊗[k] Fun k H) (x : H) (w : H ⊗[k] H) :
    ι₃ k H (a ⊗ₜ u) (x ⊗ₜ w) = ι₁ k H a x * ι₂ k H u w := by
  simp only [ι₃, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.dualDistrib_apply]

variable {k H} in
/-- `funComul g (x ⊗ y) = g(y x)`. -/
theorem funComul_tmul (g : Module.Dual k H) (x y : H) : funComul g (x ⊗ₜ y) = g (y * x) := by
  simp only [funComul, LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, LinearMap.mul'_apply]

/-- The coproduct `Δ : Fun → Fun ⊗ Fun`, `⟨x ⊗ y, Δf⟩ = f(y x)`: the lift `funComulLift` of
`Pairing`, reused and typed on `Fun`. It is the linear lift through the injective straight map
`H° ⊗ H° → (H ⊗ H)*` (`LinearEquiv.ofInjective … .symm`), pinned by `ι₂_funΔ`.
This is the coproduct of the source's function Hopf algebra, taken as the opposite coproduct.
See more: lyubashenko-invariants-mcg, §3.3, p. 14.
Catalogue: qt-def-the-function-hopf-algebra-fun. -/
noncomputable def funΔ : Fun k H →ₗ[k] Fun k H ⊗[k] Fun k H := funComulLift

/-- The counit `ε : Fun → k`, `f ↦ f(1)`, built directly (evaluation at `1` after `ι₁`). -/
noncomputable def funε : Fun k H →ₗ[k] k := Module.Dual.eval k H 1 ∘ₗ ι₁ k H

/-- The spec of `funΔ`: `ι₂ (Δ f) = funComul (ι₁ f)`, i.e. `f₍₁₎(x) f₍₂₎(y) = f(y x)`. -/
theorem ι₂_funΔ (f : Fun k H) : ι₂ k H (funΔ k H f) = funComul (ι₁ k H f) :=
  dualDistrib_funComulLift f

/-- The spec of `funε`: `ε f = f(1)`. -/
theorem funε_apply (f : Fun k H) : funε k H f = ι₁ k H f 1 := rfl

/-- `ι₂ (Δ f) (x ⊗ y) = f(y x)`. -/
theorem ι₂_funΔ_tmul (f : Fun k H) (x y : H) :
    ι₂ k H (funΔ k H f) (x ⊗ₜ y) = ι₁ k H f (y * x) := by
  rw [ι₂_funΔ, funComul_tmul]

/-- Slice through `id ⊗ Δ`: `ι₃ ((id ⊗ Δ) t) (x ⊗ (y ⊗ z)) = ι₂ t (x ⊗ z y)`. -/
theorem ι₃_lTensor_funΔ (t : Fun k H ⊗[k] Fun k H) (x y z : H) :
    ι₃ k H ((funΔ k H).lTensor (Fun k H) t) (x ⊗ₜ (y ⊗ₜ z)) = ι₂ k H t (x ⊗ₜ (z * y)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b => rw [LinearMap.lTensor_tmul, ι₃_tmul_apply, ι₂_funΔ_tmul, ι₂_tmul_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- `ι₃ (assoc (u ⊗ c)) (x ⊗ (y ⊗ z)) = ι₂ u (x ⊗ y) · c(z)`. -/
theorem ι₃_assoc_tmul (u : Fun k H ⊗[k] Fun k H) (c : Fun k H) (x y z : H) :
    ι₃ k H (TensorProduct.assoc k (Fun k H) (Fun k H) (Fun k H) (u ⊗ₜ c)) (x ⊗ₜ (y ⊗ₜ z)) =
      ι₂ k H u (x ⊗ₜ y) * ι₁ k H c z := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply, zero_mul]
  | tmul a b =>
    rw [TensorProduct.assoc_tmul, ι₃_tmul_apply, ι₂_tmul_apply, ι₂_tmul_apply, mul_assoc]
  | add s t hs ht =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hs, ht, add_mul]

/-- Slice through `Δ ⊗ id`, then `assoc`:
`ι₃ (assoc ((Δ ⊗ id) t)) (x ⊗ (y ⊗ z)) = ι₂ t (y x ⊗ z)`. -/
theorem ι₃_assoc_rTensor_funΔ (t : Fun k H ⊗[k] Fun k H) (x y z : H) :
    ι₃ k H (TensorProduct.assoc k (Fun k H) (Fun k H) (Fun k H)
      ((funΔ k H).rTensor (Fun k H) t)) (x ⊗ₜ (y ⊗ₜ z)) = ι₂ k H t ((y * x) ⊗ₜ z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b => rw [LinearMap.rTensor_tmul, ι₃_assoc_tmul, ι₂_funΔ_tmul, ι₂_tmul_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- Slice through `ε ⊗ id`: `ι₁ (lid ((ε ⊗ id) t)) y = ι₂ t (1 ⊗ y)`. -/
theorem ι₁_lid_rTensor_funε (t : Fun k H ⊗[k] Fun k H) (y : H) :
    ι₁ k H (TensorProduct.lid k (Fun k H) ((funε k H).rTensor (Fun k H) t)) y =
      ι₂ k H t (1 ⊗ₜ y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, funε_apply, ι₂_tmul_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- Slice through `id ⊗ ε`: `ι₁ (rid ((id ⊗ ε) t)) x = ι₂ t (x ⊗ 1)`. -/
theorem ι₁_rid_lTensor_funε (t : Fun k H ⊗[k] Fun k H) (x : H) :
    ι₁ k H (TensorProduct.rid k (Fun k H) ((funε k H).lTensor (Fun k H) t)) x =
      ι₂ k H t (x ⊗ₜ 1) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, funε_apply, ι₂_tmul_apply]
    exact mul_comm _ _
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- Coassociativity of `funΔ`, through `ι₃`: both sides give `f(z y x)` at `x ⊗ (y ⊗ z)`. -/
theorem funΔ_coassoc :
    (TensorProduct.assoc k (Fun k H) (Fun k H) (Fun k H)).toLinearMap ∘ₗ
      (funΔ k H).rTensor (Fun k H) ∘ₗ funΔ k H = (funΔ k H).lTensor (Fun k H) ∘ₗ funΔ k H := by
  refine LinearMap.ext fun f => ι₃_injective k H (TensorProduct.ext_threefold' fun x y z => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ι₃_assoc_rTensor_funΔ, ι₃_lTensor_funΔ, ι₂_funΔ_tmul, ι₂_funΔ_tmul, mul_assoc]

/-- The left counit law, through `ι₂`: `ι₂ (Δ f) (1 ⊗ y) = f(y)`. -/
theorem funε_rTensor_comp_funΔ :
    (funε k H).rTensor (Fun k H) ∘ₗ funΔ k H = TensorProduct.mk k k (Fun k H) 1 := by
  refine LinearMap.ext fun f => (TensorProduct.lid k (Fun k H)).injective
    (ι₁_injective k H (LinearMap.ext fun y => ?_))
  rw [LinearMap.comp_apply, ι₁_lid_rTensor_funε, ι₂_funΔ_tmul, mul_one, TensorProduct.mk_apply,
    TensorProduct.lid_tmul, one_smul]

/-- The right counit law, through `ι₂`: `ι₂ (Δ f) (x ⊗ 1) = f(x)`. -/
theorem funε_lTensor_comp_funΔ :
    (funε k H).lTensor (Fun k H) ∘ₗ funΔ k H = (TensorProduct.mk k (Fun k H) k).flip 1 := by
  refine LinearMap.ext fun f => (TensorProduct.rid k (Fun k H)).injective
    (ι₁_injective k H (LinearMap.ext fun x => ?_))
  rw [LinearMap.comp_apply, ι₁_rid_lTensor_funε, ι₂_funΔ_tmul, one_mul, LinearMap.flip_apply,
    TensorProduct.mk_apply, TensorProduct.rid_tmul, one_smul]

/-- `Fun = (H°)^op` is a coalgebra: the opposite coproduct of `H°`, `⟨x ⊗ y, Δf⟩ = f(y x)`, and
the counit `f ↦ f(1)`. Any bialgebra `H` over a field; no antipode is used.
See more: lyubashenko-invariants-mcg, §3.3, prose (p. 14).
Catalogue: qt-def-the-function-hopf-algebra-fun. -/
noncomputable instance instCoalgebra : Coalgebra k (Fun k H) where
  comul := funΔ k H
  counit := funε k H
  coassoc := funΔ_coassoc k H
  rTensor_counit_comp_comul := funε_rTensor_comp_funΔ k H
  lTensor_counit_comp_comul := funε_lTensor_comp_funΔ k H

/-- The coproduct of `Fun` is `funΔ` (`rfl`). -/
theorem comul_def : (comul : Fun k H →ₗ[k] Fun k H ⊗[k] Fun k H) = funΔ k H := rfl

/-- The counit of `Fun` is `funε` (`rfl`). -/
theorem counit_def : (counit : Fun k H →ₗ[k] k) = funε k H := rfl

/-- Specification of the coproduct of `Fun`: `ι₂ (Δ f) = funComul (ι₁ f)`, i.e.
`⟨x ⊗ y, Δf⟩ = f(y x)`, the opposite coproduct of `H°`: the printed
`⟨x y, f⟩ = ⟨x, f₍₂₎⟩ ⟨y, f₍₁₎⟩` with `x`, `y` exchanged, under the straight pairing `ι₂`.
With `ι₂_injective`, it determines `Δ`.
`(H°)^op` is the notation here for the printed `(H°)_op`.
See more: lyubashenko-invariants-mcg, §3.3, p. 14. -/
theorem ι₂_comul (f : Fun k H) : ι₂ k H (comul f) = funComul (ι₁ k H f) := ι₂_funΔ k H f

/-- SPEC of the counit of `Fun`: `ε f = f(1)`. -/
theorem counit_apply (f : Fun k H) : (counit f : k) = ι₁ k H f 1 := rfl

/-- `ι₁` turns the product of `Fun` into convolution: `ι₁ (a b) = ι₁ a ⋆ ι₁ b`. -/
theorem ι₁_mul (a b : Fun k H) :
    ι₁ k H (a * b) = ofConv (toConv (ι₁ k H a) * toConv (ι₁ k H b)) := rfl

/-- The product of `Fun` read through `ι₁`, pointwise: `(a b)(x) = a(x₍₁₎) b(x₍₂₎)`. -/
theorem ι₁_mul_apply (a b : Fun k H) (x : H) :
    ι₁ k H (a * b) x =
      LinearMap.mul' k k (TensorProduct.map (ι₁ k H a) (ι₁ k H b) (comul x)) := rfl

/-- `ι₁ 1 = ε`: the unit of `Fun` pairs as the counit of `H`. -/
theorem ι₁_one : ι₁ k H 1 = ofConv (1 : WithConv (Module.Dual k H)) := rfl

/-- `ι₁ 1 = ε`, pointwise. -/
theorem ι₁_one_apply (x : H) : ι₁ k H 1 x = counit x := by
  rw [ι₁_one, LinearMap.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- A scalar of `Fun` read through `ι₁`: `(c · 1)(x) = c ε(x)`. -/
theorem ι₁_algebraMap_apply (c : k) (x : H) :
    ι₁ k H (algebraMap k (Fun k H) c) x = c * counit x := rfl

/-- `ι₂` is multiplicative on pure tensors. -/
theorem ι₂_mul_tmul (a b a' b' : Fun k H) :
    toConv (ι₂ k H ((a ⊗ₜ b) * (a' ⊗ₜ b'))) =
      toConv (ι₂ k H (a ⊗ₜ b)) * toConv (ι₂ k H (a' ⊗ₜ b')) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, ι₂_tmul, ι₂_tmul, ι₂_tmul, ι₁_mul, ι₁_mul]
  exact PairingPlumbing.dualDistrib_convMul k (toConv (ι₁ k H a)) (toConv (ι₁ k H a'))
    (toConv (ι₁ k H b)) (toConv (ι₁ k H b'))

/-- `ι₂` is multiplicative, from the algebra `Fun ⊗ Fun` to the convolution algebra of the
coalgebra `H ⊗ H`. -/
theorem ι₂_mul (s t : Fun k H ⊗[k] Fun k H) :
    toConv (ι₂ k H (s * t)) = toConv (ι₂ k H s) * toConv (ι₂ k H t) := by
  induction s using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, WithConv.toConv_zero, zero_mul]
  | add a b ha hb =>
    rw [add_mul, map_add, WithConv.toConv_add, ha, hb, map_add, WithConv.toConv_add, add_mul]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, WithConv.toConv_zero, mul_zero]
    | add c d hc hd =>
      rw [mul_add, map_add, WithConv.toConv_add, hc, hd, map_add, WithConv.toConv_add, mul_add]
    | tmul a' b' => exact ι₂_mul_tmul k H a b a' b'

/-- `ι₂ 1 = ε_{H ⊗ H}`, i.e. `ε(x) ε(y)`. -/
theorem ι₂_one : ι₂ k H 1 = ofConv (1 : WithConv (Module.Dual k (H ⊗[k] H))) := by
  rw [Algebra.TensorProduct.one_def, ι₂_tmul, ι₁_one]
  exact PairingPlumbing.dualDistrib_convOne k

/-- The opposite multiplication `x ⊗ y ↦ y x` of a bialgebra, as a coalgebra map `H ⊗ H → H`. -/
noncomputable def opMulCoalgHom : H ⊗[k] H →ₗc[k] H :=
  (Bialgebra.mulCoalgHom k H).comp
    (Bialgebra.TensorProduct.comm k H H).toCoalgEquiv.toCoalgHom

/-- `funComul f` is `f` composed with the coalgebra map `x ⊗ y ↦ y x`. -/
theorem funComul_eq_comp (f : Module.Dual k H) :
    funComul f = f ∘ₗ (opMulCoalgHom k H).toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

/-- `funComul (f ⋆ g) = funComul f ⋆ funComul g` for all `f, g ∈ H*`. -/
theorem funComul_convMul (f g : WithConv (Module.Dual k H)) :
    toConv (funComul (ofConv (f * g))) =
      toConv (funComul (ofConv f)) * toConv (funComul (ofConv g)) := by
  rw [funComul_eq_comp, funComul_eq_comp, funComul_eq_comp,
    LinearMap.convMul_comp_coalgHom_distrib]

/-- `funComul ε = ε_{H ⊗ H}` (`ε(y x) = ε(x) ε(y)`). -/
theorem funComul_one :
    funComul (ofConv (1 : WithConv (Module.Dual k H))) =
      ofConv (1 : WithConv (Module.Dual k (H ⊗[k] H))) := by
  rw [funComul_eq_comp, LinearMap.convOne_def, LinearMap.convOne_def, ofConv_toConv,
    ofConv_toConv, LinearMap.comp_assoc, (opMulCoalgHom k H).counit_comp]

/-- `Δ (a b) = Δ a Δ b`, through `ι₂`. -/
theorem funΔ_mul (a b : Fun k H) : funΔ k H (a * b) = funΔ k H a * funΔ k H b := by
  refine ι₂_injective k H (WithConv.toConv_injective ?_)
  rw [ι₂_mul k H, ι₂_funΔ, ι₂_funΔ, ι₂_funΔ, ι₁_mul]
  exact funComul_convMul k H (toConv (ι₁ k H a)) (toConv (ι₁ k H b))

/-- `Δ 1 = 1`, through `ι₂`: `funComul ε = ε_{H ⊗ H} = ι₂ 1`. -/
theorem funΔ_one : funΔ k H 1 = 1 := by
  refine ι₂_injective k H ?_
  rw [ι₂_funΔ, ι₂_one, ι₁_one]
  exact funComul_one k H

/-- `ε (a b) = ε a ε b`: `(a b)(1) = a(1) b(1)`, as `Δ 1 = 1 ⊗ 1` in `H`. -/
theorem funε_mul (a b : Fun k H) : funε k H (a * b) = funε k H a * funε k H b := by
  rw [funε_apply, funε_apply, funε_apply, ι₁_mul, LinearMap.convMul_apply, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- `ε 1 = 1`: `1(1) = ε(1) = 1`. -/
theorem funε_one : funε k H 1 = 1 := by
  rw [funε_apply, ι₁_one_apply, Bialgebra.counit_one]

/-- `Fun = (H°)^op` is a bialgebra: its own algebra (that of `H°`), the opposite coproduct and the
counit `f ↦ f(1)`. Any bialgebra `H` over a field, with no hypothesis; no antipode is used.
See more: lyubashenko-invariants-mcg, §3.3, prose (p. 14).
Catalogue: qt-def-the-function-hopf-algebra-fun. -/
noncomputable instance instBialgebra : Bialgebra k (Fun k H) :=
  Bialgebra.mk' k (Fun k H) (funε_one k H) (fun {a b} => funε_mul k H a b) (funΔ_one k H)
    (fun {a b} => funΔ_mul k H a b)

variable {k H} in
/-- If `P`, `Q` read through `ι₁` as the transposes of `A`, `B`, then
`ι₁ (m ((P ⊗ Q) t)) (x) = ι₂ t ((A ⊗ B) Δx)`, for every `t ∈ Fun ⊗ Fun`. -/
theorem ι₁_mul'_map (P Q : Fun k H →ₗ[k] Fun k H) (A B : H →ₗ[k] H)
    (hP : ∀ f, ι₁ k H (P f) = ι₁ k H f ∘ₗ A) (hQ : ∀ f, ι₁ k H (Q f) = ι₁ k H f ∘ₗ B)
    (t : Fun k H ⊗[k] Fun k H) (x : H) :
    ι₁ k H (LinearMap.mul' k (Fun k H) (TensorProduct.map P Q t)) x =
      ι₂ k H t (TensorProduct.map A B (comul x)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, ι₁_mul_apply, hP, hQ, ι₂_tmul,
      PairingPlumbing.dualDistrib_tmul_eq, TensorProduct.map_comp]
    rfl

end Fun

end Bialgebra

section Hopf
variable {k H} [HopfAlgebra k H] (hS : Function.Bijective (antipode k : H →ₗ[k] H))

namespace Fun

/-- `S⁻¹ : H → H`, the inverse of a bijective antipode. -/
noncomputable def antipodeInv : H →ₗ[k] H :=
  (LinearEquiv.ofBijective (antipode k) hS).symm.toLinearMap

/-- `S (S⁻¹ a) = a`. -/
theorem antipode_antipodeInv (a : H) : antipode k (antipodeInv hS a) = a :=
  (LinearEquiv.ofBijective (antipode k) hS).apply_symm_apply a

/-- `S⁻¹ 1 = 1`. -/
theorem antipodeInv_one : antipodeInv hS 1 = 1 :=
  hS.1 (by rw [antipode_antipodeInv, antipode_one])

/-- `S⁻¹ (a b) = S⁻¹ b · S⁻¹ a`: `S⁻¹` reverses products, as `S` does. -/
theorem antipodeInv_mul (a b : H) : antipodeInv hS (a * b) = antipodeInv hS b * antipodeInv hS a :=
  hS.1 (by rw [antipode_antipodeInv, antipode_mul_antidistrib, antipode_antipodeInv,
    antipode_antipodeInv])

/-- The `S⁻¹`-twisted dual representation on `Dual k X`: `(u • φ)(x) = φ(S⁻¹(u) • x)`, i.e.
`ρ′(u) = ρ(S⁻¹ u)ᵀ`; `FDRep.dual` with `S` replaced by `S⁻¹`. -/
noncomputable def dualAntipodeInv (X : FDRep k H) : FDRep k H where
  carrier := Module.Dual k X
  ρ :=
    { toFun (a : H) := (X.ρ (antipodeInv hS a)).dualMap
      map_one' := LinearMap.ext fun φ : Module.Dual k X => LinearMap.ext fun x : X => by
        simp only [antipodeInv_one, map_one, LinearMap.dualMap_apply, Module.End.one_apply]
      map_mul' (a b : H) := LinearMap.ext fun φ : Module.Dual k X =>
        LinearMap.ext fun x : X => by
        simp only [antipodeInv_mul, map_mul, LinearMap.dualMap_apply, Module.End.mul_apply]
      map_zero' := LinearMap.ext fun φ : Module.Dual k X => LinearMap.ext fun x : X => by
        simp only [map_zero, LinearMap.dualMap_apply, LinearMap.zero_apply]
      map_add' (a b : H) := LinearMap.ext fun φ : Module.Dual k X =>
        LinearMap.ext fun x : X => by
        simp only [map_add, LinearMap.dualMap_apply, LinearMap.add_apply]
      commutes' (c : k) := LinearMap.ext fun φ : Module.Dual k X =>
        LinearMap.ext fun x : X => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, antipodeInv_one, map_one,
          LinearMap.dualMap_apply, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul] }

/-- `H°` is closed under `(S⁻¹)^T`: if `f(u) = φ(ρ(u) v)` on `X`, then `f(S⁻¹ u) = ev_v(ρ′(u) φ)`
on the `S⁻¹`-twisted dual `dualAntipodeInv X`. -/
theorem antipodeInv_mem (f : Fun k H) :
    toConv (ι₁ k H f ∘ₗ antipodeInv hS) ∈ finiteDual k H := by
  obtain ⟨X, v, φ, hf⟩ := f.2
  refine ⟨dualAntipodeInv hS X, φ, Module.Dual.eval k X v, ofConv_injective
    (LinearMap.ext fun u => ?_)⟩
  show Module.Dual.eval k X v ((X.ρ (antipodeInv hS u)).dualMap φ) = ofConv f.1 (antipodeInv hS u)
  rw [← hf]
  rfl

/-- The antipode `γ : Fun → Fun` of `Fun = (H°)^op`, `f ↦ f ∘ S⁻¹ = (S⁻¹)^T f`, built directly
(the closure `antipodeInv_mem` is a proof, not data). It is `S⁻¹` and not `S` that is transposed,
`Fun` having the opposite coproduct of `H°`.
Regime: the source has a ribbon Hopf algebra, whose antipode is bijective (proved as
`antipode_bijective_of_isRibbon`); here any Hopf algebra with bijective antipode; the coalgebra
and bialgebra need no antipode.
See more: lyubashenko-invariants-mcg, §3.3, prose (p. 14).
Catalogue: qt-def-the-function-hopf-algebra-fun. -/
noncomputable def funγ : Fun k H →ₗ[k] Fun k H where
  toFun f := ⟨toConv (ι₁ k H f ∘ₗ antipodeInv hS), antipodeInv_mem hS f⟩
  map_add' _ _ := Subtype.ext (congrArg toConv (LinearMap.ext fun _ => rfl))
  map_smul' _ _ := Subtype.ext (congrArg toConv (LinearMap.ext fun _ => rfl))

/-- The spec of `funγ`: `ι₁ (γ f) = ι₁ f ∘ S⁻¹`. -/
theorem ι₁_funγ (f : Fun k H) : ι₁ k H (funγ hS f) = ι₁ k H f ∘ₗ antipodeInv hS := rfl

omit hS in
/-- `S ∘ (η ∘ ε) = η ∘ ε` on `H`. -/
theorem antipode_comp_algebraMap_counit :
    antipode k ∘ₗ (Algebra.linearMap k H ∘ₗ (counit : H →ₗ[k] k)) =
      Algebra.linearMap k H ∘ₗ (counit : H →ₗ[k] k) := by
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply,
    Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]

/-- `x₍₂₎ S⁻¹(x₍₁₎) = ε(x) 1 = S⁻¹(x₍₂₎) x₍₁₎`, for every Hopf algebra with bijective antipode. -/
theorem antipodeInv_laws :
    LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
        TensorProduct.map (antipodeInv hS) LinearMap.id ∘ₗ comul =
      Algebra.linearMap k H ∘ₗ counit ∧
    LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (antipodeInv hS) ∘ₗ comul =
      Algebra.linearMap k H ∘ₗ counit := by
  have cancel : ∀ f g : H →ₗ[k] H, antipode k ∘ₗ f = antipode k ∘ₗ g → f = g := fun f g h =>
    LinearMap.ext fun x => hS.1 (LinearMap.congr_fun h x)
  constructor
  · refine cancel _ _ ?_
    rw [antipode_comp_algebraMap_counit, ← mul_antipode_lTensor_comul (R := k) (A := H)]
    have : antipode k ∘ₗ LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
        TensorProduct.map (antipodeInv hS) LinearMap.id =
        LinearMap.mul' k H ∘ₗ (antipode k : H →ₗ[k] H).lTensor H := by
      refine TensorProduct.ext' fun a b => ?_
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        TensorProduct.map_tmul, LinearMap.id_coe, id_eq, comm_tmul, LinearMap.mul'_apply,
        antipode_mul_antidistrib, antipode_antipodeInv, LinearMap.lTensor_tmul]
    exact congrArg (fun F => F ∘ₗ (comul : H →ₗ[k] H ⊗[k] H)) this
  · refine cancel _ _ ?_
    rw [antipode_comp_algebraMap_counit, ← mul_antipode_rTensor_comul (R := k) (A := H)]
    have : antipode k ∘ₗ LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (antipodeInv hS) =
        LinearMap.mul' k H ∘ₗ (antipode k : H →ₗ[k] H).rTensor H := by
      refine TensorProduct.ext' fun a b => ?_
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        TensorProduct.map_tmul, LinearMap.id_coe, id_eq, comm_tmul, LinearMap.mul'_apply,
        antipode_mul_antidistrib, antipode_antipodeInv, LinearMap.rTensor_tmul]
    exact congrArg (fun F => F ∘ₗ (comul : H →ₗ[k] H ⊗[k] H)) this

/-- The antipode law `m ∘ (γ ⊗ id) ∘ Δ = η ∘ ε` of `Fun`: at `x`,
`f(x₍₂₎ S⁻¹(x₍₁₎)) = ε(x) f(1)`. -/
theorem funγ_rTensor_law :
    LinearMap.mul' k (Fun k H) ∘ₗ (funγ hS).rTensor (Fun k H) ∘ₗ funΔ k H =
      Algebra.linearMap k (Fun k H) ∘ₗ funε k H := by
  refine LinearMap.ext fun f => ι₁_injective k H (LinearMap.ext fun x => ?_)
  have key : LinearMap.mul' k H (TensorProduct.comm k H H
      (TensorProduct.map (antipodeInv hS) LinearMap.id (comul x))) = algebraMap k H (counit x) :=
    LinearMap.congr_fun (antipodeInv_laws hS).1 x
  show ι₁ k H (LinearMap.mul' k (Fun k H) (TensorProduct.map (funγ hS) LinearMap.id
    (funΔ k H f))) x = ι₁ k H (algebraMap k (Fun k H) (funε k H f)) x
  rw [ι₁_mul'_map (funγ hS) LinearMap.id (antipodeInv hS) LinearMap.id (ι₁_funγ hS)
    (fun g => (LinearMap.comp_id _).symm), ι₂_funΔ, funComul, LinearMap.dualMap_apply]
  show ι₁ k H f (LinearMap.mul' k H (TensorProduct.comm k H H
    (TensorProduct.map (antipodeInv hS) LinearMap.id (comul x)))) = _
  rw [key, ι₁_algebraMap_apply, funε_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    smul_eq_mul, mul_comm]

/-- The antipode law `m ∘ (id ⊗ γ) ∘ Δ = η ∘ ε` of `Fun`: at `x`,
`f(S⁻¹(x₍₂₎) x₍₁₎) = ε(x) f(1)`. -/
theorem funγ_lTensor_law :
    LinearMap.mul' k (Fun k H) ∘ₗ (funγ hS).lTensor (Fun k H) ∘ₗ funΔ k H =
      Algebra.linearMap k (Fun k H) ∘ₗ funε k H := by
  refine LinearMap.ext fun f => ι₁_injective k H (LinearMap.ext fun x => ?_)
  have key : LinearMap.mul' k H (TensorProduct.comm k H H
      (TensorProduct.map LinearMap.id (antipodeInv hS) (comul x))) = algebraMap k H (counit x) :=
    LinearMap.congr_fun (antipodeInv_laws hS).2 x
  show ι₁ k H (LinearMap.mul' k (Fun k H) (TensorProduct.map LinearMap.id (funγ hS)
    (funΔ k H f))) x = ι₁ k H (algebraMap k (Fun k H) (funε k H f)) x
  rw [ι₁_mul'_map LinearMap.id (funγ hS) LinearMap.id (antipodeInv hS)
    (fun g => (LinearMap.comp_id _).symm) (ι₁_funγ hS), ι₂_funΔ, funComul,
    LinearMap.dualMap_apply]
  show ι₁ k H f (LinearMap.mul' k H (TensorProduct.comm k H H
    (TensorProduct.map LinearMap.id (antipodeInv hS) (comul x)))) = _
  rw [key, ι₁_algebraMap_apply, funε_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    smul_eq_mul, mul_comm]

/-- `Fun = (H°)^op` is a Hopf algebra: the global bialgebra `Fun.instBialgebra` (the algebra of
`H°`, the opposite coproduct `⟨x ⊗ y, Δf⟩ = f(y x)`, the counit `f ↦ f(1)`) with the antipode
`(S⁻¹)^T`, `f ↦ f ∘ S⁻¹`. A `def`, as instance search cannot find `hS`.
This is the source's function Hopf algebra; `(H°)^op` is the notation here for the printed
`(H°)_op`.
Regime: the source has a ribbon Hopf algebra, whose antipode is bijective (see
`antipode_bijective_of_isRibbon`); here any Hopf algebra with bijective antipode; the coalgebra
and bialgebra need no antipode.
For a quasitriangular Hopf algebra the bijectivity is `antipode_bijective_of_isQuasitriangular`;
see also `hopfAlgebraOfIsRibbon` and `hopfAlgebraSweedler`.
Not claimed: non-degeneracy of `H ⊗ Fun → k`; `H-mod ≃ Fun-comod`.
See more: lyubashenko-invariants-mcg, §3.3, p. 14.
Catalogue: qt-def-the-function-hopf-algebra-fun. -/
@[instance_reducible]
noncomputable def hopfAlgebra : HopfAlgebra k (Fun k H) where
  toBialgebra := inferInstance
  antipode := funγ hS
  mul_antipode_rTensor_comul := funγ_rTensor_law hS
  mul_antipode_lTensor_comul := funγ_lTensor_law hS

/-- The antipode of `Fun.hopfAlgebra hS` is `funγ hS` (`rfl`). -/
theorem hopfAlgebra_antipode : (hopfAlgebra hS).antipode = funγ hS := rfl

/-- SPEC of the antipode of `Fun`: `ι₁ (S f) = ι₁ f ∘ S⁻¹`, i.e. `⟨x, S f⟩ = f(S⁻¹ x)`. -/
theorem ι₁_antipode (f : Fun k H) :
    ι₁ k H ((hopfAlgebra hS).antipode f) = ι₁ k H f ∘ₗ antipodeInv hS := rfl

end Fun

end Hopf

end HopfAlgebra
