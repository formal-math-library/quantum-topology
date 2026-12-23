import Canon.RingTheory.Coalgebra.Comodule
import Canon.RingTheory.HopfAlgebra.Pointed.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution

noncomputable section

open Coalgebra TensorProduct WithConv
universe u v w

/-- A (left-left) Yetter–Drinfeld module over the Hopf algebra `H`: a left `H`-module
`act : H → End V` and left `H`-comodule `δ v = v₍₋₁₎ ⊗ v₍₀₎` with
`δ(h.v) = h₍₁₎ v₍₋₁₎ S(h₍₃₎) ⊗ h₍₂₎.v₍₀₎`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
structure YetterDrinfeldModule (k : Type u) (H : Type v) (V : Type w) [CommRing k] [Ring H]
    [HopfAlgebra k H] [AddCommGroup V] [Module k V] extends LeftComodule k H V where
  /-- The action `h ↦ (v ↦ h.v)`. -/
  act : H →ₐ[k] Module.End k V
  /-- The Yetter–Drinfeld compatibility `δ(h.v) = h₍₁₎ v₍₋₁₎ S(h₍₃₎) ⊗ h₍₂₎.v₍₀₎`. -/
  coact_act : coact ∘ₗ lift act.toLinearMap =
    (LinearMap.mul' k H).rTensor V ∘ₗ (TensorProduct.assoc k H H V).symm.toLinearMap ∘ₗ
      map (LinearMap.mul' k H) (map (HopfAlgebra.antipode k) (lift act.toLinearMap) ∘ₗ
        (TensorProduct.assoc k H H V).toLinearMap ∘ₗ
          (TensorProduct.comm k H H).toLinearMap.rTensor V) ∘ₗ
      (tensorTensorTensorComm k H (H ⊗[k] H) H V).toLinearMap ∘ₗ
      map ((comul (R := k) (A := H)).lTensor H ∘ₗ comul) coact

namespace YetterDrinfeldModule

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (Y : YetterDrinfeldModule k H V) (Y' : YetterDrinfeldModule k H W)

/-- A morphism in `H_H YD`: a linear map preserving both the action and the coaction.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
@[ext]
structure Hom where
  /-- The underlying linear map. -/
  toLinearMap : V →ₗ[k] W
  map_act : ∀ h v, toLinearMap (Y.act h v) = Y'.act h (toLinearMap v)
  map_coact : ∀ v, toLinearMap.lTensor H (Y.coact v) = Y'.coact (toLinearMap v)

/-- The action of `H` on `V ⊗ W`, `h.(v ⊗ w) = h₍₁₎.v ⊗ h₍₂₎.w`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def tensorAct : H ⊗[k] (V ⊗[k] W) →ₗ[k] V ⊗[k] W :=
  map (lift Y.act.toLinearMap) (lift Y'.act.toLinearMap) ∘ₗ
    (tensorTensorTensorComm k H H V W).toLinearMap ∘ₗ (comul (R := k) (A := H)).rTensor (V ⊗[k] W)

/-- The coaction of `H` on `V ⊗ W`, `δ(v ⊗ w) = v₍₋₁₎ w₍₋₁₎ ⊗ v₍₀₎ ⊗ w₍₀₎`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def tensorCoact : V ⊗[k] W →ₗ[k] H ⊗[k] (V ⊗[k] W) :=
  (LinearMap.mul' k H).rTensor (V ⊗[k] W) ∘ₗ (tensorTensorTensorComm k H V H W).toLinearMap ∘ₗ
    map Y.coact Y'.coact

/-- The braiding of `H_H YD`, `c_{M,N}(m ⊗ n) = m₍₋₁₎.n ⊗ m₍₀₎`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def braiding : V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  map (lift Y'.act.toLinearMap) LinearMap.id ∘ₗ (TensorProduct.assoc k H W V).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k V W).toLinearMap.lTensor H ∘ₗ (TensorProduct.assoc k H V W).toLinearMap ∘ₗ
      Y.coact.rTensor W

/-- An algebra in `H_H YD`: the product `μ : R ⊗ R → R` and unit `u : k → R` of the `k`-algebra
`R` are YD morphisms (in a general monoidal category: Mathlib's `CategoryTheory.MonObj`).
See more: andruskiewitsch-schneider-pointed-hopf, §1.3, unnumbered (p. 9, prose).
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.13, unnumbered (basic notation list).
See more: gaitsgory-rozenblyum-vol1, §3.2.5.
Catalogue: rt-def-algebra-object-monoidal-category. -/
structure IsAlgebra {R : Type*} [Ring R] [Algebra k R] (Y : YetterDrinfeldModule k H R) : Prop where
  mul_act : LinearMap.mul' k R ∘ₗ Y.tensorAct Y =
    lift Y.act.toLinearMap ∘ₗ (LinearMap.mul' k R).lTensor H
  mul_coact : Y.coact ∘ₗ LinearMap.mul' k R = (LinearMap.mul' k R).lTensor H ∘ₗ Y.tensorCoact Y
  act_one : ∀ h, Y.act h 1 = algebraMap k R (counit h)
  coact_one : Y.coact 1 = 1 ⊗ₜ 1

/-- A coalgebra in `H_H YD`: the coproduct `Δ : R → R ⊗ R` and counit `ε : R → k` of the
`k`-coalgebra `R` are YD morphisms (in a general monoidal category: `CategoryTheory.ComonObj`).
See more: andruskiewitsch-schneider-pointed-hopf, §1.3, unnumbered (p. 9, prose).
Catalogue: rt-def-coalgebra-object-monoidal-category. -/
structure IsCoalgebra {R : Type*} [AddCommGroup R] [Module k R] [Coalgebra k R]
    (Y : YetterDrinfeldModule k H R) : Prop where
  comul_act : comul ∘ₗ lift Y.act.toLinearMap = Y.tensorAct Y ∘ₗ (comul (R := k) (A := R)).lTensor H
  comul_coact : Y.tensorCoact Y ∘ₗ comul = (comul (R := k) (A := R)).lTensor H ∘ₗ Y.coact
  counit_act : counit ∘ₗ lift Y.act.toLinearMap =
    LinearMap.mul' k k ∘ₗ map (counit (R := k) (A := H)) (counit (R := k) (A := R))
  counit_coact : (TensorProduct.rid k H).toLinearMap ∘ₗ (counit (R := k) (A := R)).lTensor H ∘ₗ
    Y.coact = Algebra.linearMap k H ∘ₗ counit

variable {R : Type*} [Ring R] [Algebra k R]

/-- The product of the braided tensor product algebra `R ⊗̲ R`, `(μ ⊗ μ)(id ⊗ c ⊗ id)`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.7.
Catalogue: rt-def-braided-hopf-algebra. -/
def braidedMul (Y : YetterDrinfeldModule k H R) : (R ⊗[k] R) ⊗[k] (R ⊗[k] R) →ₗ[k] R ⊗[k] R :=
  map (LinearMap.mul' k R) (LinearMap.mul' k R) ∘ₗ
    (TensorProduct.assoc k R R (R ⊗[k] R)).symm.toLinearMap ∘ₗ
    ((TensorProduct.assoc k R R R).toLinearMap ∘ₗ (Y.braiding Y).rTensor R ∘ₗ
      (TensorProduct.assoc k R R R).symm.toLinearMap).lTensor R ∘ₗ
    (TensorProduct.assoc k R R (R ⊗[k] R)).toLinearMap

/-- The braided commutator `[x, y]_c = μ(id − c)(x ⊗ y)`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.5, unnumbered, eq. (1.20).
Catalogue: rt-not-braided-commutator. -/
def braidedCommutator (Y : YetterDrinfeldModule k H R) (x y : R) : R :=
  x * y - LinearMap.mul' k R (Y.braiding Y (x ⊗ₜ y))

variable [Coalgebra k R]

/-- A braided bialgebra in `H_H YD`: an algebra and a coalgebra in `H_H YD` with `Δ : R → R ⊗̲ R`,
`u` and `ε` algebra maps.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.7.
Catalogue: rt-def-braided-hopf-algebra. -/
structure IsBraidedBialgebra (Y : YetterDrinfeldModule k H R) : Prop where
  isAlgebra : Y.IsAlgebra
  isCoalgebra : Y.IsCoalgebra
  comul_mul : comul ∘ₗ LinearMap.mul' k R = Y.braidedMul ∘ₗ map comul comul
  comul_one : comul (R := k) (1 : R) = 1 ⊗ₜ 1
  counit_mul : ∀ x y : R, counit (R := k) (x * y) = counit x * counit y
  counit_one : counit (R := k) (1 : R) = 1

/-- A braided Hopf algebra in `H_H YD`: a braided bialgebra whose identity is invertible in the
convolution algebra `End(R)`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.7.
Catalogue: rt-def-braided-hopf-algebra. -/
structure IsBraidedHopfAlgebra (Y : YetterDrinfeldModule k H R) : Prop
    extends Y.IsBraidedBialgebra where
  isUnit_id : IsUnit (toConv (LinearMap.id : R →ₗ[k] R))

/-- The antipode `S_R` of a braided Hopf algebra: the convolution inverse of `id`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.7.
Catalogue: rt-def-braided-hopf-algebra. -/
def IsBraidedHopfAlgebra.antipode {Y : YetterDrinfeldModule k H R} (hY : Y.IsBraidedHopfAlgebra) :
    R →ₗ[k] R :=
  ((hY.isUnit_id.unit⁻¹ : (WithConv (R →ₗ[k] R))ˣ) : WithConv (R →ₗ[k] R)).ofConv

/-- A graded braided Hopf algebra: `R = ⊕_{n ≥ 0} R(n)` by Yetter–Drinfeld submodules, a graded
algebra and a graded coalgebra (`Δ R(n) ⊆ ⊕_{i+j=n} R(i) ⊗ R(j)`, `ε R(n) = 0` for `n > 0`).
See more: andruskiewitsch-schneider-pointed-hopf, §1.3, unnumbered, following Definition 1.7
(p. 9, prose).
Catalogue: rt-def-graded-braided-hopf-algebra. -/
structure IsGradedBraidedHopfAlgebra (Y : YetterDrinfeldModule k H R) (𝒜 : ℕ → Submodule k R) :
    Prop extends Y.IsBraidedHopfAlgebra where
  isInternal : DirectSum.IsInternal 𝒜
  gradedMonoid : SetLike.GradedMonoid 𝒜
  act_mem : ∀ n h x, x ∈ 𝒜 n → Y.act h x ∈ 𝒜 n
  coact_mem : ∀ n x, x ∈ 𝒜 n → Y.coact x ∈ LinearMap.range ((𝒜 n).subtype.lTensor H)
  comul_mem : ∀ n x, x ∈ 𝒜 n → comul x ∈
    ⨆ (i : ℕ) (j : ℕ) (_ : i + j = n), LinearMap.range (map (𝒜 i).subtype (𝒜 j).subtype)
  counit_eq_zero : ∀ n x, x ∈ 𝒜 (n + 1) → counit (R := k) x = 0

/-- The braided adjoint representation `ad_c x (y) = μ(μ ⊗ S_R)(id ⊗ c)(Δ_R ⊗ id)(x ⊗ y)`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.5, unnumbered.
Catalogue: rt-def-braided-adjoint-representation. -/
def IsBraidedHopfAlgebra.braidedAdjoint {Y : YetterDrinfeldModule k H R}
    (hY : Y.IsBraidedHopfAlgebra) : R →ₗ[k] Module.End k R :=
  TensorProduct.curry (LinearMap.mul' k R ∘ₗ map (LinearMap.mul' k R) hY.antipode ∘ₗ
    (TensorProduct.assoc k R R R).symm.toLinearMap ∘ₗ (Y.braiding Y).lTensor R ∘ₗ
      (TensorProduct.assoc k R R R).toLinearMap ∘ₗ (comul (R := k) (A := R)).rTensor R)

end YetterDrinfeldModule

/-- The category `H_H YD` of Yetter–Drinfeld modules over `H`: bundled `k`-modules with a
`YetterDrinfeldModule` structure, morphisms `YetterDrinfeldModule.Hom`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
structure YetterDrinfeldModuleCat (k : Type u) (H : Type v) [CommRing k] [Ring H]
    [HopfAlgebra k H] where
  /-- The underlying module. -/
  carrier : Type w
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module k carrier]
  /-- The Yetter–Drinfeld structure. -/
  str : YetterDrinfeldModule k H carrier

attribute [instance] YetterDrinfeldModuleCat.isAddCommGroup YetterDrinfeldModuleCat.isModule

/-- `H_H YD` is a category.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
instance YetterDrinfeldModuleCat.instCategory (k : Type u) (H : Type v) [CommRing k] [Ring H]
    [HopfAlgebra k H] : CategoryTheory.Category.{w} (YetterDrinfeldModuleCat.{u, v, w} k H) where
  Hom X Y := X.str.Hom Y.str
  id _ := ⟨LinearMap.id, fun _ _ => rfl, fun _ => by rw [LinearMap.lTensor_id]; rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun _ _ => by
    simp only [LinearMap.comp_apply, f.map_act, g.map_act],
    fun _ => by rw [LinearMap.lTensor_comp_apply, f.map_coact, g.map_coact]; rfl⟩
  id_comp _ := YetterDrinfeldModule.Hom.ext rfl
  comp_id _ := YetterDrinfeldModule.Hom.ext rfl
  assoc _ _ _ := YetterDrinfeldModule.Hom.ext rfl

namespace YetterDrinfeldModule

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (Y : YetterDrinfeldModule k H V) (Y' : YetterDrinfeldModule k H W)

/-- The action of `H` on `V ⊗ W` as an algebra map, `h ↦ h₍₁₎ ⊗ h₍₂₎` acting factorwise.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def tensorActHom : H →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    ((Algebra.TensorProduct.map Y.act Y'.act).comp (Bialgebra.comulAlgHom k H))

/-- The tail of the Yetter–Drinfeld compatibility, `a ⊗ (x ⊗ v) ↦ a₍₁₎ x S(a₍₃₎) ⊗ a₍₂₎.v`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private def ydTail {X : Type*} [AddCommGroup X] [Module k X] (ρ : H →ₗ[k] Module.End k X) :
    H ⊗[k] (H ⊗[k] X) →ₗ[k] H ⊗[k] X :=
  (LinearMap.mul' k H).rTensor X ∘ₗ (TensorProduct.assoc k H H X).symm.toLinearMap ∘ₗ
    map (LinearMap.mul' k H) (map (HopfAlgebra.antipode k) (lift ρ) ∘ₗ
      (TensorProduct.assoc k H H X).toLinearMap ∘ₗ
        (TensorProduct.comm k H H).toLinearMap.rTensor X) ∘ₗ
    (tensorTensorTensorComm k H (H ⊗[k] H) H X).toLinearMap ∘ₗ
    map ((comul (R := k) (A := H)).lTensor H ∘ₗ comul) LinearMap.id

local macro "tind " t:term : tactic => `(tactic| (
  induction $t:term using TensorProduct.induction_on
  · simp only [map_zero, zero_tmul, tmul_zero, LinearMap.zero_apply, smul_zero]
  rotate_left
  · rename_i h₁ h₂
    simp only [map_add, add_tmul, tmul_add, add_mul, mul_add, LinearMap.add_apply, smul_add, h₁,
      h₂]))

section Conv

local notation "𝔸" => H ⊗[k] (H ⊗[k] H)

/-- `tensorActHom` is the algebra-map form of `tensorAct`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem lift_tensorActHom : lift (Y.tensorActHom Y').toLinearMap = Y.tensorAct Y' := by
  ext h v w
  simp only [tensorActHom, tensorAct, AlgHom.toLinearMap_apply, AlgHom.coe_comp,
    Function.comp_apply, Bialgebra.comulAlgHom_apply, AlgebraTensorModule.curry_apply,
    curry_apply, LinearMap.coe_restrictScalars, lift.tmul, LinearMap.coe_comp,
    LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_tmul]
  | tmul a b => simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      AlgebraTensorModule.map_tmul, tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
      lift.tmul, AlgHom.toLinearMap_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_tmul, hs, ht]

/-- `tensorCoact` is coassociative.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem tensorCoact_coassoc :
    TensorProduct.assoc k H H (V ⊗[k] W) ∘ₗ (comul (R := k) (A := H)).rTensor (V ⊗[k] W) ∘ₗ
      Y.tensorCoact Y' = (Y.tensorCoact Y').lTensor H ∘ₗ Y.tensorCoact Y' := by
  ext v w
  have hv := LinearMap.congr_fun Y.coassoc v
  have hw := LinearMap.congr_fun Y'.coassoc w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hv hw
  simp only [tensorCoact, AlgebraTensorModule.curry_apply, curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.map_tmul]
  have keyA : ∀ (s : H ⊗[k] V) (t : H ⊗[k] W),
      TensorProduct.assoc k H H (V ⊗[k] W) ((comul (R := k) (A := H)).rTensor (V ⊗[k] W)
        ((LinearMap.mul' k H).rTensor (V ⊗[k] W) (tensorTensorTensorComm k H V H W (s ⊗ₜ t)))) =
      ((LinearMap.mul' k H).rTensor (V ⊗[k] W) ∘ₗ
          (tensorTensorTensorComm k H V H W).toLinearMap).lTensor H
        ((LinearMap.mul' k H).rTensor _ (tensorTensorTensorComm k H (H ⊗[k] V) H (H ⊗[k] W)
          (TensorProduct.assoc k H H V ((comul (R := k) (A := H)).rTensor V s) ⊗ₜ
            TensorProduct.assoc k H H W ((comul (R := k) (A := H)).rTensor W t)))) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add s s' hs hs' => simp only [add_tmul, map_add, hs, hs']
    | tmul x v =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero, LinearMap.rTensor_tmul]
      | add t t' ht ht' => simp only [tmul_add, map_add, ht, ht']
      | tmul y w =>
        simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          Bialgebra.comul_mul]
        induction comul (R := k) x using TensorProduct.induction_on with
        | zero => simp only [zero_mul, zero_tmul, map_zero]
        | add s s' hs hs' => simp only [add_tmul, add_mul, map_add, hs, hs']
        | tmul x₁ x₂ =>
          induction comul (R := k) y using TensorProduct.induction_on with
          | zero => simp only [mul_zero, zero_tmul, map_zero, TensorProduct.assoc_tmul,
              tmul_zero]
          | add t t' ht ht' => simp only [tmul_add, mul_add, add_tmul, map_add, ht, ht']
          | tmul y₁ y₂ => simp only [Algebra.TensorProduct.tmul_mul_tmul,
              TensorProduct.assoc_tmul, tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
              LinearMap.mul'_apply, LinearMap.lTensor_tmul, LinearMap.coe_comp,
              LinearEquiv.coe_coe, Function.comp_apply]
  have keyB : ∀ (s : H ⊗[k] V) (t : H ⊗[k] W),
      ((LinearMap.mul' k H).rTensor (V ⊗[k] W) ∘ₗ (tensorTensorTensorComm k H V H W).toLinearMap ∘ₗ
          map Y.coact Y'.coact).lTensor H
        ((LinearMap.mul' k H).rTensor (V ⊗[k] W) (tensorTensorTensorComm k H V H W (s ⊗ₜ t))) =
      ((LinearMap.mul' k H).rTensor (V ⊗[k] W) ∘ₗ
          (tensorTensorTensorComm k H V H W).toLinearMap).lTensor H
        ((LinearMap.mul' k H).rTensor _ (tensorTensorTensorComm k H (H ⊗[k] V) H (H ⊗[k] W)
          (Y.coact.lTensor H s ⊗ₜ Y'.coact.lTensor H t))) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add s s' hs hs' => simp only [add_tmul, map_add, hs, hs']
    | tmul x v =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul]
      | add t t' ht ht' => simp only [tmul_add, map_add, ht, ht']
      | tmul y w => simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, LinearMap.lTensor_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, TensorProduct.map_tmul]
  rw [keyA, hv, hw, keyB]

/-- `tensorCoact` is counital.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem tensorCoact_counit : TensorProduct.lid k (V ⊗[k] W) ∘ₗ
    (counit (R := k) (A := H)).rTensor (V ⊗[k] W) ∘ₗ Y.tensorCoact Y' = LinearMap.id := by
  ext v w
  have hv := LinearMap.congr_fun Y.counit_coact v
  have hw := LinearMap.congr_fun Y'.counit_coact w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at hv hw
  simp only [tensorCoact, AlgebraTensorModule.curry_apply, curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.map_tmul, LinearMap.id_apply]
  have key : ∀ (s : H ⊗[k] V) (t : H ⊗[k] W),
      TensorProduct.lid k (V ⊗[k] W) ((counit (R := k) (A := H)).rTensor (V ⊗[k] W)
        ((LinearMap.mul' k H).rTensor (V ⊗[k] W) (tensorTensorTensorComm k H V H W (s ⊗ₜ t)))) =
      TensorProduct.lid k V ((counit (R := k) (A := H)).rTensor V s) ⊗ₜ
        TensorProduct.lid k W ((counit (R := k) (A := H)).rTensor W t) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add s s' hs hs' => simp only [add_tmul, map_add, hs, hs']
    | tmul x v =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      | add t t' ht ht' => simp only [tmul_add, map_add, ht, ht']
      | tmul y w => simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, Bialgebra.counit_mul, TensorProduct.lid_tmul, smul_tmul',
          tmul_smul, smul_smul, mul_comm]
  rw [key, hv, hw]

/-- `tensorAct` and `tensorCoact` satisfy the Yetter–Drinfeld compatibility.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem tensor_coact_act : Y.tensorCoact Y' ∘ₗ Y.tensorAct Y' =
    (LinearMap.mul' k H).rTensor (V ⊗[k] W) ∘ₗ
      (TensorProduct.assoc k H H (V ⊗[k] W)).symm.toLinearMap ∘ₗ
      map (LinearMap.mul' k H) (map (HopfAlgebra.antipode k) (Y.tensorAct Y') ∘ₗ
        (TensorProduct.assoc k H H (V ⊗[k] W)).toLinearMap ∘ₗ
          (TensorProduct.comm k H H).toLinearMap.rTensor (V ⊗[k] W)) ∘ₗ
      (tensorTensorTensorComm k H (H ⊗[k] H) H (V ⊗[k] W)).toLinearMap ∘ₗ
      map ((comul (R := k) (A := H)).lTensor H ∘ₗ comul) (Y.tensorCoact Y') := by
  have convMul_const : ∀ {A : Type v} [Ring A] [Algebra k A] (f : WithConv (H →ₗ[k] A)) (z : A),
      f * toConv (LinearMap.toSpanSingleton k A z ∘ₗ counit) =
        toConv (LinearMap.mulRight k z ∘ₗ f.ofConv) := by
    intro A _ _ f z
    ext a
    rw [LinearMap.convMul_apply, ofConv_toConv, ← LinearMap.map_comp_lTensor, LinearMap.comp_apply,
      Coalgebra.lTensor_counit_comul]
    simp only [TensorProduct.map_tmul, LinearMap.toSpanSingleton_apply, one_smul,
        LinearMap.mul'_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply]
  have const_convMul : ∀ {A : Type v} [Ring A] [Algebra k A] (f : WithConv (H →ₗ[k] A)) (z : A),
      toConv (LinearMap.toSpanSingleton k A z ∘ₗ counit) * f =
        toConv (LinearMap.mulLeft k z ∘ₗ f.ofConv) := by
    intro A _ _ f z
    ext a
    rw [LinearMap.convMul_apply, ofConv_toConv, ← LinearMap.map_comp_rTensor, LinearMap.comp_apply,
      Coalgebra.rTensor_counit_comul]
    simp only [TensorProduct.map_tmul, LinearMap.toSpanSingleton_apply, one_smul,
        LinearMap.mul'_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
  have antipode_convMul_algHom : ∀ {A : Type v} [Ring A] [Algebra k A] (ι : H →ₐ[k] A),
      toConv (ι.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv ι.toLinearMap = 1 := by
    intro A _ _ ι
    ext a
    rw [LinearMap.convMul_apply, ofConv_toConv, ofConv_toConv, ← LinearMap.map_comp_rTensor,
      LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.mul' k A), ← AlgHom.comp_mul']
    simp only [LinearMap.comp_apply]
    exact (congrArg ι (HopfAlgebra.mul_antipode_rTensor_comul_apply a)).trans (ι.commutes _)
  have conv_key : ∀ {A : Type v} [Ring A] [Algebra k A] (ι₁ ι₂ ι₃ : H →ₐ[k] A) (x y : A),
      (∀ a, y * ι₂ a = ι₂ a * y) →
    (toConv (LinearMap.mulRight k x ∘ₗ ι₁.toLinearMap) *
        (toConv ι₂.toLinearMap * toConv (ι₁.toLinearMap ∘ₗ HopfAlgebra.antipode k))) *
      (toConv (LinearMap.mulRight k y ∘ₗ ι₁.toLinearMap) *
        (toConv ι₃.toLinearMap * toConv (ι₁.toLinearMap ∘ₗ HopfAlgebra.antipode k))) =
    toConv (LinearMap.mulRight k (x * y) ∘ₗ ι₁.toLinearMap) *
      ((toConv ι₂.toLinearMap * toConv ι₃.toLinearMap) *
        toConv (ι₁.toLinearMap ∘ₗ HopfAlgebra.antipode k)) := by
    intro A _ _ ι₁ ι₂ ι₃ x y hy
    have e : ∀ z, toConv (LinearMap.mulRight k z ∘ₗ ι₁.toLinearMap) = toConv ι₁.toLinearMap *
        toConv (LinearMap.toSpanSingleton k A z ∘ₗ counit (R := k) (A := H)) :=
      fun z => (convMul_const (toConv ι₁.toLinearMap) z).symm
    rw [e, e, e]
    set I1 : WithConv (H →ₗ[k] A) := toConv ι₁.toLinearMap
    set I2 : WithConv (H →ₗ[k] A) := toConv ι₂.toLinearMap
    set I3 : WithConv (H →ₗ[k] A) := toConv ι₃.toLinearMap
    set Sc : WithConv (H →ₗ[k] A) := toConv (ι₁.toLinearMap ∘ₗ HopfAlgebra.antipode k)
    have F1 : Sc * I1 = 1 := antipode_convMul_algHom ι₁
    have F2 : toConv (LinearMap.toSpanSingleton k A y ∘ₗ counit) * I2 =
        I2 * toConv (LinearMap.toSpanSingleton k A y ∘ₗ counit) := by
      rw [const_convMul I2 y, convMul_const I2 y]
      congr 1
      ext a
      simp only [LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
          LinearMap.mulLeft_apply, hy, LinearMap.mulRight_apply, I2]
    have F3 : toConv (LinearMap.toSpanSingleton k A x ∘ₗ counit (R := k) (A := H)) *
        toConv (LinearMap.toSpanSingleton k A y ∘ₗ counit (R := k) (A := H)) =
        toConv (LinearMap.toSpanSingleton k A (x * y) ∘ₗ counit (R := k) (A := H)) := by
      rw [convMul_const _ y]
      congr 1
      ext a
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
          map_smul, LinearMap.mulRight_apply]
    rw [← F3]
    simp only [mul_assoc]
    rw [← mul_assoc Sc, F1, one_mul, ← mul_assoc I2, ← F2]
    simp only [mul_assoc]
  have hY : ∀ a v, Y.coact (Y.act a v) = ydTail Y.act.toLinearMap (a ⊗ₜ Y.coact v) :=
    fun a v => by  simpa only [ydTail, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, lift.tmul,
        AlgHom.toLinearMap_apply] using LinearMap.congr_fun Y.coact_act (a ⊗ₜ v)
  have hY' : ∀ b w, Y'.coact (Y'.act b w) = ydTail Y'.act.toLinearMap (b ⊗ₜ Y'.coact w) :=
    fun b w => by  simpa only [ydTail, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, lift.tmul,
        AlgHom.toLinearMap_apply] using LinearMap.congr_fun Y'.coact_act (b ⊗ₜ w)
  ext h v w
  simp only [tensorCoact, tensorAct, AlgebraTensorModule.curry_apply, curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.map_tmul, LinearMap.rTensor_tmul]
  have L1 : ∀ t : H ⊗[k] H, (LinearMap.mul' k H).rTensor (V ⊗[k] W)
      (tensorTensorTensorComm k H V H W (map Y.coact Y'.coact
        (map (lift Y.act.toLinearMap) (lift Y'.act.toLinearMap)
          (tensorTensorTensorComm k H H V W (t ⊗ₜ (v ⊗ₜ w)))))) =
      (LinearMap.mul' k H).rTensor (V ⊗[k] W) (tensorTensorTensorComm k H V H W
        (map (ydTail Y.act.toLinearMap) (ydTail Y'.act.toLinearMap)
          (tensorTensorTensorComm k H H (H ⊗[k] V) (H ⊗[k] W)
            (t ⊗ₜ (Y.coact v ⊗ₜ Y'.coact w))))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
    | tmul a b => simp only [tensorTensorTensorComm_tmul, TensorProduct.map_tmul, lift.tmul,
        AlgHom.toLinearMap_apply, hY, hY']
  rw [L1]
  generalize Y.coact v = s
  generalize Y'.coact w = u
  tind s
  rename_i x v'
  tind u
  rename_i y w'
  let ι₁ : H →ₐ[k] 𝔸 := Algebra.TensorProduct.includeLeft
  let ι₂ : H →ₐ[k] 𝔸 := (Algebra.TensorProduct.includeRight).comp
    Algebra.TensorProduct.includeLeft
  let ι₃ : H →ₐ[k] 𝔸 := (Algebra.TensorProduct.includeRight).comp
    Algebra.TensorProduct.includeRight
  let ev : 𝔸 →ₗ[k] H ⊗[k] (V ⊗[k] W) := map LinearMap.id
    (map (LinearMap.applyₗ v' ∘ₗ Y.act.toLinearMap) (LinearMap.applyₗ w' ∘ₗ Y'.act.toLinearMap))
  have key := conv_key ι₁ ι₂ ι₃ (x ⊗ₜ 1) (y ⊗ₜ 1) (by
    intro a
    simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, ι₂])
  refine (?_ : _ = ev _).trans ((congrArg (fun F => ev (F.ofConv h)) key).trans ?_)
  · rw [LinearMap.convMul_apply]
    generalize comul (R := k) h = t
    tind t
    rename_i a b
    simp only [LinearMap.convMul_def, ofConv_toConv]
    simp only [ydTail, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, tensorTensorTensorComm_tmul]
    tind comul (R := k) a
    rename_i a₁ a₂
    tind comul (R := k) b
    rename_i b₁ b₂
    simp only [LinearMap.lTensor_tmul, tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
      LinearMap.coe_comp, Function.comp_apply]
    tind comul (R := k) a₂
    tind comul (R := k) b₂
    simp only [LinearMap.mul'_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, comm_tmul,
        TensorProduct.assoc_tmul, TensorProduct.map_tmul, lift.tmul, AlgHom.toLinearMap_apply,
        TensorProduct.assoc_symm_tmul, mul_assoc, tensorTensorTensorComm_tmul,
        Algebra.TensorProduct.toLinearMap_includeLeft, LinearMap.flip_apply,
        AlgebraTensorModule.mk_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, AlgHom.comp_toLinearMap,
        Algebra.TensorProduct.toLinearMap_includeRight, LinearMap.coe_comp, Function.comp_apply,
        one_mul, LinearMap.id_coe, id_eq, AlgHom.coe_toLinearMap, LinearMap.applyₗ_apply_apply,
        ev, ι₁, ι₂, ι₃]
  · simp only [LinearMap.convMul_def, ofConv_toConv, LinearMap.coe_comp, Function.comp_apply]
    generalize comul (R := k) h = t
    tind t
    rename_i a b
    simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.coe_comp,
      Function.comp_apply]
    tind comul (R := k) b
    rename_i b₁ b₂
    simp only [tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
      TensorProduct.assoc_tmul, TensorProduct.comm_tmul]
    tind comul (R := k) b₁
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        Algebra.TensorProduct.toLinearMap_includeLeft, LinearMap.flip_apply,
        AlgebraTensorModule.mk_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulRight_apply,
        AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_includeRight,
        TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
        one_mul, mul_assoc, LinearMap.id_coe, id_eq, AlgHom.coe_toLinearMap,
        LinearMap.applyₗ_apply_apply, tensorTensorTensorComm_tmul, lift.tmul,
        AlgHom.toLinearMap_apply, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, ev, ι₁,
        ι₂, ι₃]

/-- The tensor product `V ⊗ W` of Yetter–Drinfeld modules.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def tensor : YetterDrinfeldModule k H (V ⊗[k] W) where
  coact := Y.tensorCoact Y'
  coassoc := Y.tensorCoact_coassoc Y'
  counit_coact := Y.tensorCoact_counit Y'
  act := Y.tensorActHom Y'
  coact_act := by rw [lift_tensorActHom]; exact Y.tensor_coact_act Y'

/-- The unit object: `k` with `h.a = ε(h) a` and `δ a = 1 ⊗ a`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def unit : YetterDrinfeldModule k H k where
  coact := TensorProduct.mk k H k 1
  coassoc := by ext; simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      mk_apply, LinearMap.rTensor_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.assoc_tmul, LinearMap.lTensor_comp_mk]
  counit_coact := by ext; simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      mk_apply, LinearMap.rTensor_tmul, Bialgebra.counit_one, TensorProduct.lid_tmul, smul_eq_mul,
      mul_one, LinearMap.id_coe, id_eq]
  act := (Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k H)
  coact_act := by
    have hS : toConv (LinearMap.id : H →ₗ[k] H) *
        (1 * toConv (HopfAlgebra.antipode k (A := H))) = 1 := by
      rw [one_mul]
      ext a
      exact HopfAlgebra.mul_antipode_lTensor_comul_apply a
    ext h
    have e := congrArg (fun F => F.ofConv h ⊗ₜ[k] (1 : k)) hS
    simp only [LinearMap.convMul_def, ofConv_toConv, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.convOne_def] at e
    simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.map_tmul]
    refine (?_ : _ = Algebra.linearMap k H (counit h) ⊗ₜ[k] (1 : k)).trans (e.symm.trans ?_)
    ·  simp only [AlgHom.comp_toLinearMap, Bialgebra.toLinearMap_counitAlgHom, lift.tmul,
        LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply, Algebra.ofId_apply,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul,
        mul_one, mk_apply, Algebra.linearMap_apply, smul_tmul]
    · generalize comul (R := k) h = t
      tind t
      rename_i a b
      simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.id_apply]
      tind comul (R := k) b
      simp only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
          Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, smul_tmul, tmul_smul, map_smul,
          LinearMap.mul'_apply, one_mul, smul_eq_mul, mul_one, AlgHom.comp_toLinearMap,
          Bialgebra.toLinearMap_counitAlgHom, mk_apply, tensorTensorTensorComm_tmul,
          LinearEquiv.coe_coe, LinearMap.rTensor_tmul, comm_tmul, TensorProduct.assoc_tmul,
          lift.tmul, AlgHom.coe_toLinearMap, Algebra.ofId_apply, LinearMap.smul_apply,
          Module.End.one_apply, TensorProduct.assoc_symm_tmul]

/-- The braiding as a morphism `c : V ⊗ W → W ⊗ V` of Yetter–Drinfeld modules.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def braidingHom : (Y.tensor Y').Hom (Y'.tensor Y) where
  toLinearMap := Y.braiding Y'
  map_act h t := by
    have hA1 : (Y.tensor Y').act h t = Y.tensorAct Y' (h ⊗ₜ t) := by
      have e : lift (Y.tensorActHom Y').toLinearMap = Y.tensorAct Y' := by
        ext h v w
        simp only [tensorActHom, tensorAct, AlgHom.toLinearMap_apply, AlgHom.coe_comp,
          Function.comp_apply, Bialgebra.comulAlgHom_apply, AlgebraTensorModule.curry_apply,
          curry_apply, LinearMap.coe_restrictScalars, lift.tmul, LinearMap.coe_comp,
          LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
        induction comul (R := k) h using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply, zero_tmul]
        | tmul a b => simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
            AlgebraTensorModule.map_tmul, tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
            lift.tmul, AlgHom.toLinearMap_apply]
        | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_tmul, hs, ht]
      rw [← e, lift.tmul]
      rfl
    have hA2 : (Y'.tensor Y).act h (Y.braiding Y' t) = Y'.tensorAct Y (h ⊗ₜ Y.braiding Y' t) := by
      have e : lift (Y'.tensorActHom Y).toLinearMap = Y'.tensorAct Y := by
        ext h w v
        simp only [tensorActHom, tensorAct, AlgHom.toLinearMap_apply, AlgHom.coe_comp,
          Function.comp_apply, Bialgebra.comulAlgHom_apply, AlgebraTensorModule.curry_apply,
          curry_apply, LinearMap.coe_restrictScalars, lift.tmul, LinearMap.coe_comp,
          LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
        induction comul (R := k) h using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply, zero_tmul]
        | tmul a b => simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
            AlgebraTensorModule.map_tmul, tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
            lift.tmul, AlgHom.toLinearMap_apply]
        | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_tmul, hs, ht]
      rw [← e, lift.tmul]
      rfl
    rw [hA1, hA2]
    clear hA1 hA2
    have hY : ∀ a v, Y.coact (Y.act a v) = ydTail Y.act.toLinearMap (a ⊗ₜ Y.coact v) :=
      fun a v => by  simpa only [ydTail, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, lift.tmul,
          AlgHom.toLinearMap_apply] using LinearMap.congr_fun Y.coact_act (a ⊗ₜ v)
    induction t using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add s t hs ht => simp only [map_add, tmul_add, hs, ht]
    | tmul v w =>
    simp only [braiding, tensorAct, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.rTensor_tmul]
    have L1 : ∀ t : H ⊗[k] H, Y.coact.rTensor W (map (lift Y.act.toLinearMap)
        (lift Y'.act.toLinearMap) (tensorTensorTensorComm k H H V W (t ⊗ₜ (v ⊗ₜ w)))) =
        map (ydTail Y.act.toLinearMap) (lift Y'.act.toLinearMap)
          (tensorTensorTensorComm k H H (H ⊗[k] V) W (t ⊗ₜ (Y.coact v ⊗ₜ w))) := by
      intro t
      tind t
      simp only [tensorTensorTensorComm_tmul, TensorProduct.map_tmul, lift.tmul,
          AlgHom.toLinearMap_apply, LinearMap.rTensor_tmul, hY]
    rw [L1]
    generalize Y.coact v = s
    tind s
    rename_i x v'
    let ι₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
    let ι₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
    let ev : H ⊗[k] H →ₗ[k] W ⊗[k] V := map (LinearMap.applyₗ w ∘ₗ Y'.act.toLinearMap)
      (LinearMap.applyₗ v' ∘ₗ Y.act.toLinearMap)
    have hS : toConv (ι₁.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv ι₁.toLinearMap = 1 := by
      ext a
      rw [LinearMap.convMul_apply, ofConv_toConv, ofConv_toConv, ← LinearMap.map_comp_rTensor,
        LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.mul' k (H ⊗[k] H)),
        ← AlgHom.comp_mul']
      simp only [LinearMap.comp_apply]
      exact (congrArg ι₁ (HopfAlgebra.mul_antipode_rTensor_comul_apply a)).trans (ι₁.commutes _)
    have key : toConv (LinearMap.mulRight k (x ⊗ₜ 1) ∘ₗ ι₁.toLinearMap) *
        (toConv ι₂.toLinearMap * toConv (ι₁.toLinearMap ∘ₗ HopfAlgebra.antipode k)) *
          toConv ι₁.toLinearMap =
        toConv (LinearMap.mulRight k (x ⊗ₜ 1) ∘ₗ ι₁.toLinearMap) * toConv ι₂.toLinearMap := by
      rw [mul_assoc, mul_assoc, hS, mul_one]
    refine (?_ : _ = ev _).trans ((congrArg (fun F => ev (F.ofConv h)) key).trans ?_)
    · simp only [LinearMap.convMul_def, ofConv_toConv, LinearMap.coe_comp, Function.comp_apply]
      generalize comul (R := k) h = t
      tind t
      rename_i a b
      simp only [ydTail, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, tensorTensorTensorComm_tmul]
      tind comul (R := k) a
      rename_i a₁ a₂
      simp only [LinearMap.lTensor_tmul, tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
        LinearMap.coe_comp, Function.comp_apply]
      tind comul (R := k) a₂
      simp only [LinearMap.mul'_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, comm_tmul,
          TensorProduct.assoc_tmul, TensorProduct.map_tmul, lift.tmul, AlgHom.toLinearMap_apply,
          TensorProduct.assoc_symm_tmul, mul_assoc, LinearMap.lTensor_tmul, map_mul,
          Module.End.mul_apply, LinearMap.id_coe, id_eq,
          Algebra.TensorProduct.toLinearMap_includeLeft, LinearMap.flip_apply,
          AlgebraTensorModule.mk_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          Algebra.TensorProduct.toLinearMap_includeRight, LinearMap.coe_comp, Function.comp_apply,
          one_mul, AlgHom.coe_toLinearMap, LinearMap.applyₗ_apply_apply, ev, ι₁, ι₂]
    · simp only [LinearMap.convMul_def, ofConv_toConv, LinearMap.coe_comp, Function.comp_apply]
      generalize comul (R := k) h = t
      tind t
      simp only [Algebra.TensorProduct.toLinearMap_includeLeft,
          Algebra.TensorProduct.toLinearMap_includeRight, AlgebraTensorModule.mk_apply,
          TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.mul'_apply, one_mul,
          AlgHom.coe_toLinearMap, map_mul, LinearMap.applyₗ_apply_apply, Module.End.mul_apply,
          TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, comm_tmul,
          TensorProduct.assoc_symm_tmul, lift.tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe,
          id_eq, tensorTensorTensorComm_tmul, ev, ι₁, ι₂]
  map_coact t := by
    have hY' : ∀ b w, Y'.coact (Y'.act b w) = ydTail Y'.act.toLinearMap (b ⊗ₜ Y'.coact w) :=
      fun b w => by  simpa only [ydTail, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, lift.tmul,
          AlgHom.toLinearMap_apply] using LinearMap.congr_fun Y'.coact_act (b ⊗ₜ w)
    simp only [tensor]
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v w =>
    have hv := LinearMap.congr_fun Y.coassoc v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hv
    simp only [tensorCoact, braiding, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul]
    have SR : ∀ s : H ⊗[k] V, (LinearMap.mul' k H).rTensor (W ⊗[k] V)
        (tensorTensorTensorComm k H W H V (map Y'.coact Y.coact (map (lift Y'.act.toLinearMap)
          LinearMap.id ((TensorProduct.assoc k H W V).symm
            ((TensorProduct.comm k V W).toLinearMap.lTensor H
              (TensorProduct.assoc k H V W (s ⊗ₜ w))))))) =
        (LinearMap.mul' k H).rTensor (W ⊗[k] V) (tensorTensorTensorComm k H W H V
          (map (ydTail Y'.act.toLinearMap) LinearMap.id (TensorProduct.rightComm k H (H ⊗[k] V)
            (H ⊗[k] W) (Y.coact.lTensor H s ⊗ₜ Y'.coact w)))) := by
      intro s
      tind s
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, comm_tmul,
          TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, lift.tmul,
          AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq, hY', rightComm_tmul]
    rw [SR]
    generalize Y'.coact w = u
    tind u
    rename_i y w'
    have SL : ∀ s : H ⊗[k] V, (map (lift Y'.act.toLinearMap) LinearMap.id ∘ₗ
        (TensorProduct.assoc k H W V).symm.toLinearMap ∘ₗ
        (TensorProduct.comm k V W).toLinearMap.lTensor H ∘ₗ
        (TensorProduct.assoc k H V W).toLinearMap ∘ₗ Y.coact.rTensor W).lTensor H
        ((LinearMap.mul' k H).rTensor (V ⊗[k] W)
          (tensorTensorTensorComm k H V H W (s ⊗ₜ (y ⊗ₜ w')))) =
        map (LinearMap.mulRight k y) (map (lift Y'.act.toLinearMap) LinearMap.id ∘ₗ
          (TensorProduct.assoc k H W V).symm.toLinearMap ∘ₗ
          (TensorProduct.comm k V W).toLinearMap.lTensor H ∘ₗ
          (TensorProduct.assoc k H V W).toLinearMap ∘ₗ
          (TensorProduct.mk k (H ⊗[k] V) W).flip w') (Y.coact.lTensor H s) := by
      intro s
      tind s
      simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          LinearMap.lTensor_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.flip_apply, mk_apply]
    rw [SL, ← hv]
    generalize Y.coact v = s
    tind s
    rename_i x v''
    let ι₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
    let ι₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
    let ev : H ⊗[k] H →ₗ[k] H ⊗[k] (W ⊗[k] V) := map LinearMap.id
      ((TensorProduct.mk k W V).flip v'' ∘ₗ LinearMap.applyₗ w' ∘ₗ Y'.act.toLinearMap)
    have hS : toConv (ι₁.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv ι₁.toLinearMap = 1 := by
      ext a
      rw [LinearMap.convMul_apply, ofConv_toConv, ofConv_toConv, ← LinearMap.map_comp_rTensor,
        LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.mul' k (H ⊗[k] H)),
        ← AlgHom.comp_mul']
      simp only [LinearMap.comp_apply]
      exact (congrArg ι₁ (HopfAlgebra.mul_antipode_rTensor_comul_apply a)).trans (ι₁.commutes _)
    have key : toConv (LinearMap.mulRight k (y ⊗ₜ 1) ∘ₗ ι₁.toLinearMap) *
        (toConv ι₂.toLinearMap * toConv (ι₁.toLinearMap ∘ₗ HopfAlgebra.antipode k)) *
          toConv ι₁.toLinearMap =
        toConv (LinearMap.mulRight k (y ⊗ₜ 1) ∘ₗ ι₁.toLinearMap) * toConv ι₂.toLinearMap := by
      rw [mul_assoc, mul_assoc, hS, mul_one]
    refine (?_ : _ = ev _).trans ((congrArg (fun F => ev (F.ofConv x)) key).symm.trans ?_)
    · simp only [LinearMap.convMul_def, ofConv_toConv, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.rTensor_tmul]
      generalize comul (R := k) x = t
      tind t
      simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.mulRight_apply,
          LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply,
          mk_apply, LinearMap.lTensor_tmul, comm_tmul, TensorProduct.assoc_symm_tmul, lift.tmul,
          AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
          Algebra.TensorProduct.toLinearMap_includeLeft,
          Algebra.TensorProduct.toLinearMap_includeRight, AlgebraTensorModule.mk_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          LinearMap.mul'_apply, one_mul, AlgHom.coe_toLinearMap, LinearMap.applyₗ_apply_apply, ev,
          ι₁, ι₂]
    · simp only [LinearMap.convMul_def, ofConv_toConv, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.rTensor_tmul]
      generalize comul (R := k) x = t
      tind t
      rename_i a b
      simp only [ydTail, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul,
        TensorProduct.rightComm_tmul]
      tind comul (R := k) a
      rename_i a₁ a₂
      simp only [LinearMap.lTensor_tmul, tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
        LinearMap.coe_comp, Function.comp_apply]
      tind comul (R := k) a₂
      simp only [Algebra.TensorProduct.toLinearMap_includeLeft, LinearMap.flip_apply,
          AlgebraTensorModule.mk_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          Algebra.TensorProduct.toLinearMap_includeRight, TensorProduct.map_tmul,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply, one_mul, mul_assoc,
          LinearMap.id_coe, id_eq, AlgHom.coe_toLinearMap, LinearMap.applyₗ_apply_apply, mk_apply,
          LinearMap.rTensor_tmul, LinearEquiv.coe_coe, comm_tmul, TensorProduct.assoc_tmul,
          lift.tmul, AlgHom.toLinearMap_apply, TensorProduct.assoc_symm_tmul,
          tensorTensorTensorComm_tmul, ev, ι₁, ι₂]

end Conv

variable {V₁ W₁ : Type*} [AddCommGroup V₁] [Module k V₁] [AddCommGroup W₁] [Module k W₁]
  {Y₁ : YetterDrinfeldModule k H V₁} {Y₁' : YetterDrinfeldModule k H W₁}

/-- The tensor product `f ⊗ g` of morphisms of Yetter–Drinfeld modules.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def tensorHom (f : Y.Hom Y₁) (g : Y'.Hom Y₁') : (Y.tensor Y').Hom (Y₁.tensor Y₁') where
  toLinearMap := map f.toLinearMap g.toLinearMap
  map_act h t := by
    simp only [tensor, tensorActHom, AlgHom.coe_comp, Function.comp_apply,
      Bialgebra.comulAlgHom_apply]
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v w =>
      induction comul (R := k) h using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.map_tmul]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
      | tmul a b => simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
          AlgebraTensorModule.map_tmul, TensorProduct.map_tmul, f.map_act, g.map_act]
  map_coact t := by
    simp only [tensor, tensorCoact]
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v w =>
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        TensorProduct.map_tmul, ← f.map_coact, ← g.map_coact]
      induction Y.coact v using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add s t hs ht => simp only [map_add, add_tmul, hs, ht]
      | tmul x v' =>
        induction Y'.coact w using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul]
        | add s t hs ht => simp only [map_add, tmul_add, hs, ht]
        | tmul y w' => simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
            LinearMap.mul'_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul]

section Monoidal

variable {Z : Type*} [AddCommGroup Z] [Module k Z] (Y'' : YetterDrinfeldModule k H Z)

/-- `h.(v ⊗ w) = h₍₁₎.v ⊗ h₍₂₎.w` on pure tensors.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem tensor_act_tmul (h : H) (v : V) (w : W) :
    (Y.tensor Y').act h (v ⊗ₜ w) = map (LinearMap.applyₗ v ∘ₗ Y.act.toLinearMap)
      (LinearMap.applyₗ w ∘ₗ Y'.act.toLinearMap) (comul h) := by
  simp only [tensor, tensorActHom, AlgHom.coe_comp, Function.comp_apply,
    Bialgebra.comulAlgHom_apply]
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul a b => simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      AlgebraTensorModule.map_tmul, TensorProduct.map_tmul, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, Function.comp_apply, LinearMap.applyₗ_apply_apply]

/-- `δ(v ⊗ w) = v₍₋₁₎ w₍₋₁₎ ⊗ v₍₀₎ ⊗ w₍₀₎` on pure tensors.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem tensor_coact_tmul (v : V) (w : W) :
    (Y.tensor Y').coact (v ⊗ₜ w) = (LinearMap.mul' k H).rTensor (V ⊗[k] W)
      (tensorTensorTensorComm k H V H W (Y.coact v ⊗ₜ Y'.coact w)) := rfl

/-- `h ↦ h.(v ⊗ w)` is `h ↦ h₍₁₎.v ⊗ h₍₂₎.w`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem applyₗ_comp_tensor_act (v : V) (w : W) :
    LinearMap.applyₗ (v ⊗ₜ w) ∘ₗ (Y.tensor Y').act.toLinearMap =
      map (LinearMap.applyₗ v ∘ₗ Y.act.toLinearMap) (LinearMap.applyₗ w ∘ₗ Y'.act.toLinearMap) ∘ₗ
        comul :=
  LinearMap.ext fun h => tensor_act_tmul Y Y' h v w

/-- The associator `(U ⊗ V) ⊗ W ≅ U ⊗ (V ⊗ W)` commutes with the actions.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem assoc_act (h : H) (t : (V ⊗[k] W) ⊗[k] Z) :
    TensorProduct.assoc k V W Z (((Y.tensor Y').tensor Y'').act h t) =
      (Y.tensor (Y'.tensor Y'')).act h (TensorProduct.assoc k V W Z t) := by
  refine LinearMap.congr_fun (?_ : (TensorProduct.assoc k V W Z).toLinearMap ∘ₗ
    ((Y.tensor Y').tensor Y'').act h = (Y.tensor (Y'.tensor Y'')).act h ∘ₗ
      (TensorProduct.assoc k V W Z).toLinearMap) t
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.assoc_tmul, tensor_act_tmul, applyₗ_comp_tensor_act]
  conv_lhs => rw [← LinearMap.map_rTensor]
  conv_rhs => rw [← LinearMap.map_lTensor]
  rw [← Coalgebra.coassoc_apply, map_map_assoc]

/-- The associator `(U ⊗ V) ⊗ W ≅ U ⊗ (V ⊗ W)` commutes with the coactions.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem assoc_coact (t : (V ⊗[k] W) ⊗[k] Z) :
    (TensorProduct.assoc k V W Z).toLinearMap.lTensor H (((Y.tensor Y').tensor Y'').coact t) =
      (Y.tensor (Y'.tensor Y'')).coact (TensorProduct.assoc k V W Z t) := by
  refine LinearMap.congr_fun (?_ : (TensorProduct.assoc k V W Z).toLinearMap.lTensor H ∘ₗ
    ((Y.tensor Y').tensor Y'').coact = (Y.tensor (Y'.tensor Y'')).coact ∘ₗ
      (TensorProduct.assoc k V W Z).toLinearMap) t
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.assoc_tmul, tensor_coact_tmul]
  tind Y.coact x
  tind Y'.coact y
  tind Y''.coact z
  simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_assoc,
    LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]

/-- The left unitor `k ⊗ V ≅ V` commutes with the actions.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem lid_act (h : H) (t : k ⊗[k] V) :
    TensorProduct.lid k V ((unit.tensor Y).act h t) = Y.act h (TensorProduct.lid k V t) := by
  refine LinearMap.congr_fun (?_ : (TensorProduct.lid k V).toLinearMap ∘ₗ (unit.tensor Y).act h =
    Y.act h ∘ₗ (TensorProduct.lid k V).toLinearMap) t
  refine TensorProduct.ext' fun a x => ?_
  have key : ∀ s : H ⊗[k] H, TensorProduct.lid k V (map (LinearMap.applyₗ a ∘ₗ
      (unit (k := k) (H := H)).act.toLinearMap) (LinearMap.applyₗ x ∘ₗ Y.act.toLinearMap) s) =
      a • Y.act (TensorProduct.lid k H ((counit (R := k) (A := H)).rTensor H s)) x := by
    intro s
    tind s
    simp only [unit, AlgHom.comp_toLinearMap, Bialgebra.toLinearMap_counitAlgHom,
      TensorProduct.map_tmul, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
      Algebra.ofId_apply, LinearMap.applyₗ_apply_apply, Module.algebraMap_end_apply, smul_eq_mul,
      mul_comm, TensorProduct.lid_tmul, LinearMap.rTensor_tmul, map_smul, LinearMap.smul_apply,
      smul_smul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensor_act_tmul, key,
    Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul, map_smul]

/-- The right unitor `V ⊗ k ≅ V` commutes with the actions.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem rid_act (h : H) (t : V ⊗[k] k) :
    TensorProduct.rid k V ((Y.tensor unit).act h t) = Y.act h (TensorProduct.rid k V t) := by
  refine LinearMap.congr_fun (?_ : (TensorProduct.rid k V).toLinearMap ∘ₗ (Y.tensor unit).act h =
    Y.act h ∘ₗ (TensorProduct.rid k V).toLinearMap) t
  refine TensorProduct.ext' fun x a => ?_
  have key : ∀ s : H ⊗[k] H, TensorProduct.rid k V (map (LinearMap.applyₗ x ∘ₗ Y.act.toLinearMap)
      (LinearMap.applyₗ a ∘ₗ (unit (k := k) (H := H)).act.toLinearMap) s) =
      a • Y.act (TensorProduct.rid k H ((counit (R := k) (A := H)).lTensor H s)) x := by
    intro s
    tind s
    simp only [unit, AlgHom.comp_toLinearMap, Bialgebra.toLinearMap_counitAlgHom,
      TensorProduct.map_tmul, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
      LinearMap.applyₗ_apply_apply, Algebra.ofId_apply, Module.algebraMap_end_apply, smul_eq_mul,
      mul_comm, TensorProduct.rid_tmul, LinearMap.lTensor_tmul, map_smul, LinearMap.smul_apply,
      smul_smul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensor_act_tmul, key,
    Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul, map_smul]

/-- The left unitor `k ⊗ V ≅ V` commutes with the coactions.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem lid_coact (t : k ⊗[k] V) :
    (TensorProduct.lid k V).toLinearMap.lTensor H ((unit.tensor Y).coact t) =
      Y.coact (TensorProduct.lid k V t) := by
  refine LinearMap.congr_fun (?_ : (TensorProduct.lid k V).toLinearMap.lTensor H ∘ₗ
    (unit.tensor Y).coact = Y.coact ∘ₗ (TensorProduct.lid k V).toLinearMap) t
  refine TensorProduct.ext' fun a x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensor_coact_tmul,
    TensorProduct.lid_tmul, map_smul]
  tind Y.coact x
  simp only [unit, mk_apply, tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, one_mul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, tmul_smul, smul_tmul']

/-- The right unitor `V ⊗ k ≅ V` commutes with the coactions.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem rid_coact (t : V ⊗[k] k) :
    (TensorProduct.rid k V).toLinearMap.lTensor H ((Y.tensor unit).coact t) =
      Y.coact (TensorProduct.rid k V t) := by
  refine LinearMap.congr_fun (?_ : (TensorProduct.rid k V).toLinearMap.lTensor H ∘ₗ
    (Y.tensor unit).coact = Y.coact ∘ₗ (TensorProduct.rid k V).toLinearMap) t
  refine TensorProduct.ext' fun x a => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensor_coact_tmul,
    TensorProduct.rid_tmul, map_smul]
  tind Y.coact x
  simp only [unit, mk_apply, tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, mul_one, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, tmul_smul, smul_tmul']

/-- `c(v ⊗ w) = v₍₋₁₎.w ⊗ v₍₀₎` on pure tensors.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem braiding_tmul (v : V) (w : W) :
    Y.braiding Y' (v ⊗ₜ w) =
      map (LinearMap.applyₗ w ∘ₗ Y'.act.toLinearMap) LinearMap.id (Y.coact v) := by
  simp only [braiding, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.rTensor_tmul]
  tind Y.coact v
  simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, comm_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, lift.tmul, AlgHom.toLinearMap_apply,
      LinearMap.id_coe, id_eq, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
      LinearMap.applyₗ_apply_apply]

/-- Naturality of the braiding in its second argument.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem braiding_naturality_right (g : Y'.Hom Y'') :
    Y.braiding Y'' ∘ₗ map LinearMap.id g.toLinearMap =
      map g.toLinearMap LinearMap.id ∘ₗ Y.braiding Y' := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    braiding_tmul]
  tind Y.coact x
  simp only [TensorProduct.map_tmul, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
      Function.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.id_coe, id_eq, g.map_act]

/-- Naturality of the braiding in its first argument.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem braiding_naturality_left (f : Y.Hom Y'') :
    Y''.braiding Y' ∘ₗ map f.toLinearMap LinearMap.id =
      map LinearMap.id f.toLinearMap ∘ₗ Y.braiding Y' := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    braiding_tmul, ← f.map_coact]
  tind Y.coact x
  simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, Function.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.id_coe,
      id_eq]

/-- The first hexagon identity, `c_{U, V ⊗ W} = (id ⊗ c_{U,W})(c_{U,V} ⊗ id)`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem hexagon_forward :
    (TensorProduct.assoc k W Z V).toLinearMap ∘ₗ (Y.braiding (Y'.tensor Y'') ∘ₗ
      (TensorProduct.assoc k V W Z).toLinearMap) =
    map LinearMap.id (Y.braiding Y'') ∘ₗ ((TensorProduct.assoc k W V Z).toLinearMap ∘ₗ
      map (Y.braiding Y') LinearMap.id) := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  have hx := LinearMap.congr_fun Y.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply, braiding_tmul,
    applyₗ_comp_tensor_act]
  conv_lhs => rw [← LinearMap.map_rTensor, ← map_map_assoc, hx]
  tind Y.coact x
  simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, Function.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.id_coe,
      id_eq, TensorProduct.assoc_tmul, braiding_tmul]

/-- The second hexagon identity, `c_{U ⊗ V, W} = (c_{U,W} ⊗ id)(id ⊗ c_{V,W})`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem hexagon_reverse :
    (TensorProduct.assoc k Z V W).symm.toLinearMap ∘ₗ ((Y.tensor Y').braiding Y'' ∘ₗ
      (TensorProduct.assoc k V W Z).symm.toLinearMap) =
    map (Y.braiding Y'') LinearMap.id ∘ₗ ((TensorProduct.assoc k V Z W).symm.toLinearMap ∘ₗ
      map LinearMap.id (Y'.braiding Y'')) := by
  refine TensorProduct.ext_threefold' fun x y z => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply, braiding_tmul,
    tensor_coact_tmul]
  tind Y'.coact y
  simp only [LinearMap.map_rTensor, TensorProduct.map_tmul, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, Function.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.id_coe,
      id_eq, TensorProduct.assoc_symm_tmul, braiding_tmul]
  tind Y.coact x
  simp only [tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, Function.comp_apply, LinearMap.mul'_apply, map_mul,
      LinearMap.applyₗ_apply_apply, Module.End.mul_apply, LinearMap.id_coe, id_eq,
      TensorProduct.assoc_symm_tmul]

section Inverse

variable [Fact (HopfAlgebra.HasBijectiveAntipode k H)]

variable (k H) in
/-- The inverse `S⁻¹` of a bijective antipode.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private def antipodeInv : H →ₗ[k] H :=
  (LinearEquiv.ofBijective (HopfAlgebra.antipode k)
    (Fact.out : HopfAlgebra.HasBijectiveAntipode k H)).symm.toLinearMap

/-- `S(S⁻¹ h) = h`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem antipode_antipodeInv (h : H) : HopfAlgebra.antipode k (antipodeInv k H h) = h :=
  (LinearEquiv.ofBijective _ (Fact.out : HopfAlgebra.HasBijectiveAntipode k H)).apply_symm_apply h

omit [Fact (HopfAlgebra.HasBijectiveAntipode k H)] in
/-- `S(c • 1) = c • 1`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem antipode_algebraMap (c : k) :
    HopfAlgebra.antipode k (algebraMap k H c) = algebraMap k H c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]

/-- `h₍₂₎ S⁻¹(h₍₁₎) = ε(h) 1`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem mul_lTensor_antipodeInv_comm_comul (h : H) :
    LinearMap.mul' k H (map LinearMap.id (antipodeInv k H) (TensorProduct.comm k H H (comul h))) =
      algebraMap k H (counit h) := by
  have hS : Function.Injective (HopfAlgebra.antipode k : H →ₗ[k] H) :=
    (Fact.out : HopfAlgebra.HasBijectiveAntipode k H).1
  apply hS
  rw [antipode_algebraMap, ← HopfAlgebra.mul_antipode_lTensor_comul_apply]
  tind comul (R := k) h
  simp only [comm_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.mul'_apply,
      HopfAlgebra.antipode_mul_antidistrib, antipode_antipodeInv, LinearMap.lTensor_tmul]

/-- `S⁻¹(h₍₂₎) h₍₁₎ = ε(h) 1`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem mul_rTensor_antipodeInv_comm_comul (h : H) :
    LinearMap.mul' k H (map (antipodeInv k H) LinearMap.id (TensorProduct.comm k H H (comul h))) =
      algebraMap k H (counit h) := by
  have hS : Function.Injective (HopfAlgebra.antipode k : H →ₗ[k] H) :=
    (Fact.out : HopfAlgebra.HasBijectiveAntipode k H).1
  apply hS
  rw [antipode_algebraMap, ← HopfAlgebra.mul_antipode_rTensor_comul_apply]
  tind comul (R := k) h
  simp only [comm_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.mul'_apply,
      HopfAlgebra.antipode_mul_antidistrib, antipode_antipodeInv, LinearMap.rTensor_tmul]

/-- The inverse of the braiding, `c⁻¹(n ⊗ m) = m₍₀₎ ⊗ S⁻¹(m₍₋₁₎).n`, when the antipode
`S` of `H` is bijective.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def braidingInv : W ⊗[k] V →ₗ[k] V ⊗[k] W :=
  (TensorProduct.comm k W V).toLinearMap ∘ₗ
    (lift (Y'.act.toLinearMap ∘ₗ antipodeInv k H)).rTensor V ∘ₗ
    (TensorProduct.comm k W H).toLinearMap.rTensor V ∘ₗ
    (TensorProduct.assoc k W H V).symm.toLinearMap ∘ₗ Y.coact.lTensor W

/-- `c⁻¹(w ⊗ v) = v₍₀₎ ⊗ S⁻¹(v₍₋₁₎).w` on pure tensors.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem braidingInv_tmul (w : W) (v : V) :
    Y.braidingInv Y' (w ⊗ₜ v) = map LinearMap.id
      (LinearMap.applyₗ w ∘ₗ Y'.act.toLinearMap ∘ₗ antipodeInv k H)
        (TensorProduct.comm k H V (Y.coact v)) := by
  simp only [braidingInv, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul]
  tind Y.coact v
  simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, comm_tmul,
      lift.tmul, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
      TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.applyₗ_apply_apply]

/-- `c ∘ c⁻¹ = id`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem braiding_comp_braidingInv : Y.braiding Y' ∘ₗ Y.braidingInv Y' = LinearMap.id := by
  refine TensorProduct.ext' fun w v => ?_
  have hv := LinearMap.congr_fun Y.coassoc v
  have hc := LinearMap.congr_fun Y.counit_coact v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at hv hc
  simp only [LinearMap.comp_apply, LinearMap.id_apply, braidingInv_tmul]
  have step : ∀ s : H ⊗[k] V, Y.braiding Y' (map LinearMap.id
      (LinearMap.applyₗ w ∘ₗ Y'.act.toLinearMap ∘ₗ antipodeInv k H) (TensorProduct.comm k H V s)) =
      (map (LinearMap.applyₗ w ∘ₗ Y'.act.toLinearMap) LinearMap.id ∘ₗ
        (LinearMap.mul' k H ∘ₗ map LinearMap.id (antipodeInv k H) ∘ₗ
          (TensorProduct.comm k H H).toLinearMap).rTensor V ∘ₗ
        (TensorProduct.assoc k H H V).symm.toLinearMap) (Y.coact.lTensor H s) := by
    intro s
    tind s
    simp only [comm_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
        AlgHom.coe_toLinearMap, Function.comp_apply, LinearMap.applyₗ_apply_apply, braiding_tmul,
        LinearMap.lTensor_tmul, LinearEquiv.coe_coe, LinearMap.map_rTensor]
    tind Y.coact (by assumption : V)
    simp only [TensorProduct.map_tmul, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
        Function.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.id_coe, id_eq,
        TensorProduct.assoc_symm_tmul, LinearEquiv.coe_coe, comm_tmul, LinearMap.mul'_apply,
        map_mul, Module.End.mul_apply]
  rw [step, ← hv]
  conv_rhs => rw [← hc]
  generalize Y.coact v = s
  tind s
  simp only [LinearMap.rTensor_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, mul_lTensor_antipodeInv_comm_comul, TensorProduct.map_tmul,
      AlgHom.coe_toLinearMap, AlgHom.commutes, LinearMap.applyₗ_apply_apply,
      Module.algebraMap_end_apply, LinearMap.id_coe, id_eq, smul_tmul, tmul_smul,
      TensorProduct.lid_tmul]

/-- `c⁻¹ ∘ c = id`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private theorem braidingInv_comp_braiding : Y.braidingInv Y' ∘ₗ Y.braiding Y' = LinearMap.id := by
  refine TensorProduct.ext' fun v w => ?_
  have hv := LinearMap.congr_fun Y.coassoc v
  have hc := LinearMap.congr_fun Y.counit_coact v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at hv hc
  simp only [LinearMap.comp_apply, LinearMap.id_apply, braiding_tmul]
  have step : ∀ s : H ⊗[k] V,
      Y.braidingInv Y' (map (LinearMap.applyₗ w ∘ₗ Y'.act.toLinearMap) LinearMap.id s) =
      ((TensorProduct.comm k W V).toLinearMap ∘ₗ
        map (LinearMap.applyₗ w ∘ₗ Y'.act.toLinearMap) LinearMap.id ∘ₗ
        (LinearMap.mul' k H ∘ₗ map (antipodeInv k H) LinearMap.id ∘ₗ
          (TensorProduct.comm k H H).toLinearMap).rTensor V ∘ₗ
        (TensorProduct.assoc k H H V).symm.toLinearMap) (Y.coact.lTensor H s) := by
    intro s
    tind s
    simp only [TensorProduct.map_tmul, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
        Function.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.id_coe, id_eq,
        braidingInv_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, LinearMap.map_rTensor]
    tind Y.coact (by assumption : V)
    simp only [comm_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
        AlgHom.coe_toLinearMap, Function.comp_apply, LinearMap.applyₗ_apply_apply,
        TensorProduct.assoc_symm_tmul, LinearEquiv.coe_coe, LinearMap.mul'_apply, map_mul,
        Module.End.mul_apply]
  rw [step, ← hv]
  conv_rhs => rw [← hc]
  generalize Y.coact v = s
  tind s
  simp only [LinearMap.rTensor_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, mul_rTensor_antipodeInv_comm_comul, TensorProduct.map_tmul,
      AlgHom.coe_toLinearMap, AlgHom.commutes, LinearMap.applyₗ_apply_apply,
      Module.algebraMap_end_apply, LinearMap.id_coe, id_eq, smul_tmul, tmul_smul, map_smul,
      comm_tmul, TensorProduct.lid_tmul]

end Inverse

end Monoidal

end YetterDrinfeldModule

namespace YetterDrinfeldModuleCat

open CategoryTheory MonoidalCategory

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The tensor product `X ⊗ Y` in `H_H YD`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def tensorObj (X Y : YetterDrinfeldModuleCat.{u, v, w} k H) :
    YetterDrinfeldModuleCat.{u, v, w} k H where
  carrier := X.carrier ⊗[k] Y.carrier
  str := X.str.tensor Y.str

/-- The unit object `k` of `H_H YD`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def tensorUnit : YetterDrinfeldModuleCat.{u, v, u} k H where
  carrier := k
  str := YetterDrinfeldModule.unit

/-- The tensor product `f ⊗ g` of morphisms in `H_H YD`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def tensorHom {X X' Y Y' : YetterDrinfeldModuleCat.{u, v, w} k H} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' :=
  YetterDrinfeldModule.tensorHom X.str Y.str f g

/-- The braiding `c_{X,Y} : X ⊗ Y ⟶ Y ⊗ X` in `H_H YD`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def braiding (X Y : YetterDrinfeldModuleCat.{u, v, w} k H) : tensorObj X Y ⟶ tensorObj Y X :=
  X.str.braidingHom Y.str

/-- A linear equivalence commuting with the actions and coactions is an isomorphism in `H_H YD`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
private def isoOfLinearEquiv {X Y : YetterDrinfeldModuleCat.{u, v, w} k H}
    (e : X.carrier ≃ₗ[k] Y.carrier) (map_act : ∀ h x, e (X.str.act h x) = Y.str.act h (e x))
    (map_coact : ∀ x, e.toLinearMap.lTensor H (X.str.coact x) = Y.str.coact (e x)) : X ≅ Y where
  hom := ⟨e.toLinearMap, map_act, map_coact⟩
  inv := ⟨e.symm.toLinearMap, fun h y => by
      apply e.injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_act,
        LinearEquiv.apply_symm_apply],
    fun y => by
      apply (LinearEquiv.lTensor H e).injective
      change e.toLinearMap.lTensor H _ = e.toLinearMap.lTensor H _
      rw [← LinearMap.lTensor_comp_apply, LinearEquiv.comp_symm, LinearMap.lTensor_id,
        LinearMap.id_apply, map_coact, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]⟩
  hom_inv_id := YetterDrinfeldModule.Hom.ext (LinearMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := YetterDrinfeldModule.Hom.ext (LinearMap.ext fun x => e.apply_symm_apply x)

section Monoidal

variable (X Y Z : YetterDrinfeldModuleCat.{u, v, u} k H)

/-- The associator `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` of `H_H YD` (that of `ModuleCat`).
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def associator : tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoOfLinearEquiv (TensorProduct.assoc k X.carrier Y.carrier Z.carrier)
    (X.str.assoc_act Y.str Z.str) (X.str.assoc_coact Y.str Z.str)

/-- The left unitor `k ⊗ X ≅ X` of `H_H YD` (that of `ModuleCat`).
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def leftUnitor : tensorObj tensorUnit X ≅ X :=
  isoOfLinearEquiv (TensorProduct.lid k X.carrier) X.str.lid_act X.str.lid_coact

/-- The right unitor `X ⊗ k ≅ X` of `H_H YD` (that of `ModuleCat`).
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def rightUnitor : tensorObj X tensorUnit ≅ X :=
  isoOfLinearEquiv (TensorProduct.rid k X.carrier) X.str.rid_act X.str.rid_coact

variable (k H) in
/-- The forgetful functor `H_H YD ⥤ ModuleCat k`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def forget : YetterDrinfeldModuleCat.{u, v, w} k H ⥤ ModuleCat.{w} k where
  obj X := ModuleCat.of k X.carrier
  map f := ModuleCat.ofHom f.toLinearMap

/-- The forgetful functor `H_H YD ⥤ ModuleCat k` is faithful.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
instance : (forget k H).Faithful where
  map_injective h := YetterDrinfeldModule.Hom.ext (ModuleCat.hom_ext_iff.1 h)

/-- The monoidal data of `H_H YD`: `tensorObj`, `tensorUnit`, `tensorHom`, the
associator and the unitors.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (YetterDrinfeldModuleCat.{u, v, u} k H) where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- `H_H YD` is a monoidal category, induced from `ModuleCat k` along the faithful forgetful
functor.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
instance instMonoidalCategory : MonoidalCategory (YetterDrinfeldModuleCat.{u, v, u} k H) :=
  Monoidal.induced (forget k H)
    { μIso _ _ := .refl _
      εIso := .refl _
      whiskerLeft_eq _ _ _ _ := by ext1; exact TensorProduct.ext' fun _ _ => rfl
      whiskerRight_eq _ _ := by ext1; exact TensorProduct.ext' fun _ _ => rfl
      tensorHom_eq _ _ := by ext1; exact TensorProduct.ext' fun _ _ => rfl
      associator_eq _ _ _ := by ext1; exact TensorProduct.ext (TensorProduct.ext rfl)
      leftUnitor_eq _ := by ext1; exact TensorProduct.ext' fun _ _ => rfl
      rightUnitor_eq _ := by ext1; exact TensorProduct.ext' fun _ _ => rfl }

/-- The braiding `c_{X,Y} : X ⊗ Y ≅ Y ⊗ X` of `H_H YD` as an isomorphism, for `H` with
bijective antipode.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
def braidingIso [Fact (HopfAlgebra.HasBijectiveAntipode k H)]
    (X Y : YetterDrinfeldModuleCat.{u, v, w} k H) :
    tensorObj X Y ≅ tensorObj Y X :=
  isoOfLinearEquiv (LinearEquiv.ofLinearMap (X.str.braiding Y.str) (X.str.braidingInv Y.str)
      (X.str.braiding_comp_braidingInv Y.str) (X.str.braidingInv_comp_braiding Y.str))
    (X.str.braidingHom Y.str).map_act (X.str.braidingHom Y.str).map_coact

/-- `H_H YD` is a braided monoidal category with braiding `c(m ⊗ n) = m₍₋₁₎.n ⊗ m₍₀₎`, when the
antipode of `H` is bijective.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.5) and
surrounding prose (p. 6).
Catalogue: rt-con-category-yetter-drinfeld-modules. -/
instance instBraidedCategory [Fact (HopfAlgebra.HasBijectiveAntipode k H)] :
    BraidedCategory (YetterDrinfeldModuleCat.{u, v, u} k H) where
  braiding := braidingIso
  braiding_naturality_right X _ _ g :=
    YetterDrinfeldModule.Hom.ext (X.str.braiding_naturality_right _ _ g)
  braiding_naturality_left f Z :=
    YetterDrinfeldModule.Hom.ext (YetterDrinfeldModule.braiding_naturality_left _ Z.str _ f)
  hexagon_forward X Y Z := YetterDrinfeldModule.Hom.ext (X.str.hexagon_forward Y.str Z.str)
  hexagon_reverse X Y Z := YetterDrinfeldModule.Hom.ext (X.str.hexagon_reverse Y.str Z.str)

end Monoidal

end YetterDrinfeldModuleCat
