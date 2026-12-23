import Canon.RingTheory.HopfAlgebra.Pointed.Bosonization
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorAlgebra.Grading
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open Coalgebra TensorProduct

namespace TensorAlgebra

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The braiding `c_{V,T(V)} : V ⊗ T(V) → T(V) ⊗ V` extending `c`, `c_{V,XY} = (id ⊗ c_{V,Y})
(c_{V,X} ⊗ id)`: `x ↦ (a ⊗ v ↦ (a ⊗ 1)·c(v ⊗ x))` into `End(T(V) ⊗ V)ᵐᵒᵖ`, evaluated at `1 ⊗ v`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.1, unnumbered.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
def braidingLeft (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    V ⊗[k] TensorAlgebra k V →ₗ[k] TensorAlgebra k V ⊗[k] V :=
  TensorProduct.lift (((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
    (lift k ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ (TensorProduct.curry
      ((LinearMap.mul' k (TensorAlgebra k V)).rTensor V ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) (TensorAlgebra k V) V).symm.toLinearMap ∘ₗ
        ((ι k).rTensor V ∘ₗ c).lTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) V V).toLinearMap)).flip :
      V →ₗ[k] (Module.End k (TensorAlgebra k V ⊗[k] V))ᵐᵒᵖ)).toLinearMap).compl₂
    (TensorProduct.mk k (TensorAlgebra k V) V 1)).flip

/-- The comultiplication of the braided Hopf algebra `T(V)`: the algebra map `T(V) → T(V) ⊗̲ T(V)`
with `Δ(v) = v ⊗ 1 + 1 ⊗ v`, as `Δ(x) = L_x(1 ⊗ 1)`, `L_v(a ⊗ b) = va ⊗ b + a' ⊗ v'b` where
`c_{V,T(V)}(v ⊗ a) = a' ⊗ v'`; e.g. `Δ(xy) = xy ⊗ 1 + x ⊗ y + c(x ⊗ y) + 1 ⊗ xy`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.1, unnumbered.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
def braidedComul (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    TensorAlgebra k V →ₗ[k] TensorAlgebra k V ⊗[k] TensorAlgebra k V :=
  LinearMap.applyₗ (1 ⊗ₜ 1) ∘ₗ (lift k (TensorProduct.curry
    ((LinearMap.mul' k (TensorAlgebra k V) ∘ₗ map (ι k) LinearMap.id).rTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k V (TensorAlgebra k V) (TensorAlgebra k V)).symm.toLinearMap +
      (LinearMap.mul' k (TensorAlgebra k V) ∘ₗ map (ι k) LinearMap.id).lTensor
          (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) V (TensorAlgebra k V)).toLinearMap ∘ₗ
        (braidingLeft c).rTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k V (TensorAlgebra k V) (TensorAlgebra k V)).symm.toLinearMap) :
      V →ₗ[k] Module.End k (TensorAlgebra k V ⊗[k] TensorAlgebra k V))).toLinearMap

/-- The class `S`: homogeneous two-sided ideals `I ⊆ T(V)` generated in degrees `≥ 2` (no
component in degrees `0`, `1`) which are coideals, `Δ(I) ⊆ I ⊗ T(V) + T(V) ⊗ I`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.1, unnumbered.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
structure IsBraidedHopfIdeal (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (I : Submodule k (TensorAlgebra k V)) :
    Prop where
  mul_mem_left : ∀ a x, x ∈ I → a * x ∈ I
  mul_mem_right : ∀ a x, x ∈ I → x * a ∈ I
  proj_mem : ∀ n x, x ∈ I →
    GradedAlgebra.proj (LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ ·) n x ∈ I
  le_ker_counit : I ≤ LinearMap.ker (algebraMapInv : TensorAlgebra k V →ₐ[k] k).toLinearMap
  le_ker_ιInv : I ≤ LinearMap.ker (ιInv : TensorAlgebra k V →ₗ[k] V)
  comul_mem : ∀ x ∈ I, braidedComul c x ∈ LinearMap.range (I.subtype.rTensor (TensorAlgebra k V)) ⊔
    LinearMap.range (I.subtype.lTensor (TensorAlgebra k V))

/-- The largest ideal `I(V) = Σ_{I ∈ S} I` of the class `S`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.1, unnumbered.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
def nicholsIdeal (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) : Submodule k (TensorAlgebra k V) :=
  sSup {I | IsBraidedHopfIdeal c I}

end TensorAlgebra

/-- The Nichols algebra `B(V) = T(V)/I(V)` of `(V, c)`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.1, unnumbered.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
abbrev NicholsAlgebra {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :=
  RingQuot fun x y : TensorAlgebra k V => x ∈ TensorAlgebra.nicholsIdeal c ∧ y = 0

namespace YetterDrinfeldModule

variable {k H V : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  (Y : YetterDrinfeldModule k H V)

/-- The action of `H` on `T(V)`, `h·(v₁ ⋯ vₙ) = (h₍₁₎·v₁) ⋯ (h₍ₙ₎·vₙ)`: the algebra map
`T(V) → WithConv (H →ₗ T(V))` (convolution product) extending `v ↦ (h ↦ h·v)`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.1, unnumbered.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
def tensorAlgebraAct : H →ₗ[k] Module.End k (TensorAlgebra k V) :=
  ((WithConv.linearEquiv k (H →ₗ[k] TensorAlgebra k V)).toLinearMap ∘ₗ
    (TensorAlgebra.lift k ((WithConv.linearEquiv k (H →ₗ[k] TensorAlgebra k V)).symm.toLinearMap ∘ₗ
      (Y.act.toLinearMap.flip.compr₂ (TensorAlgebra.ι k)))).toLinearMap).flip

/-- The coaction of `H` on `T(V)`, `δ(v₁ ⋯ vₙ) = v₁₍₋₁₎ ⋯ vₙ₍₋₁₎ ⊗ v₁₍₀₎ ⋯ vₙ₍₀₎`: the algebra
map `T(V) → H ⊗ T(V)` extending the coaction of `V`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.1, unnumbered.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
def tensorAlgebraCoact : TensorAlgebra k V →ₐ[k] H ⊗[k] TensorAlgebra k V :=
  TensorAlgebra.lift k ((TensorAlgebra.ι k).lTensor H ∘ₗ Y.coact)

/-- The class `S̃ ⊆ S` of ideals of `S` (for the Yetter–Drinfeld braiding) which are
Yetter–Drinfeld submodules of `T(V)`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.1, unnumbered.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
structure IsTensorAlgebraHopfIdeal (I : Submodule k (TensorAlgebra k V)) : Prop
    extends TensorAlgebra.IsBraidedHopfIdeal (Y.braiding Y) I where
  act_mem : ∀ h x, x ∈ I → Y.tensorAlgebraAct h x ∈ I
  coact_mem : ∀ x ∈ I, Y.tensorAlgebraCoact x ∈ LinearMap.range (I.subtype.lTensor H)

/-- The largest ideal `Ĩ(V) = Σ_{J ∈ S̃} J` of the class `S̃`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.1, unnumbered.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
def nicholsIdealYD : Submodule k (TensorAlgebra k V) :=
  sSup {I | Y.IsTensorAlgebraHopfIdeal I}

/-- The generator `kX` of the quantum line `k[X] = T(kX)`: the Yetter–Drinfeld module over
`k[Γ]`, `Γ = Multiplicative ℤ` with generator `g`, with `g·X = qX` and `δX = g ⊗ X`.
See more: andruskiewitsch-schneider-pointed-hopf, Example 2.6.
Catalogue: rt-con-quantum-line. -/
def quantumLineGenerator {k : Type*} [CommRing k] (q : kˣ) :
    YetterDrinfeldModule k (MonoidAlgebra k (Multiplicative ℤ)) k where
  coact := TensorProduct.mk k _ k (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)
  coassoc := by
    ext
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, mk_apply,
      LinearMap.rTensor_tmul, MonoidAlgebra.isGroupLikeElem_single_one,
      IsGroupLikeElem.comul_eq_tmul_self, TensorProduct.assoc_tmul, LinearMap.lTensor_comp_mk]
  counit_coact := by
    ext
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, mk_apply,
      LinearMap.rTensor_tmul, MonoidAlgebra.isGroupLikeElem_single_one,
      IsGroupLikeElem.counit_eq_one, TensorProduct.lid_tmul, smul_eq_mul, mul_one,
      LinearMap.id_coe, id_eq]
  act := MonoidAlgebra.lift k (Module.End k k) (Multiplicative ℤ)
    ((algebraMap k (Module.End k k)).toMonoidHom.comp ((Units.coeHom k).comp (zpowersHom kˣ q)))
  coact_act := by
    ext
    simp only [RingHom.toMonoidHom_eq_coe, LinearMap.coe_comp, Function.comp_apply,
      MonoidAlgebra.lsingle_apply, AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
      curry_apply, lift.tmul, AlgHom.toLinearMap_apply, MonoidAlgebra.lift_single,
      MonoidHom.coe_comp, MonoidHom.coe_coe, zpowersHom_apply, Units.coeHom_apply, one_smul,
      Module.algebraMap_end_apply, smul_eq_mul, mul_one, mk_apply, LinearEquiv.coe_coe,
      TensorProduct.map_tmul, MonoidAlgebra.isGroupLikeElem_single_one,
      IsGroupLikeElem.comul_eq_tmul_self, LinearMap.lTensor_tmul, tensorTensorTensorComm_tmul,
      LinearMap.mul'_apply, MonoidAlgebra.single_mul_single, LinearMap.rTensor_tmul, comm_tmul,
      TensorProduct.assoc_tmul, MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id,
      LinearMap.id_coe, id_eq, TensorProduct.assoc_symm_tmul, mul_inv_cancel_comm]

end YetterDrinfeldModule

namespace Submodule

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The braiding `c|_U : U ⊗ U → U ⊗ U` of a braided subspace `U ⊆ V`, `c(U ⊗ U) ⊆ U ⊗ U`; the
Nichols algebra of `U` is `B(U) = NicholsAlgebra (U.restrictBraiding c hU)`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.1, unnumbered.
Catalogue: rt-con-nichols-algebra-braided-subspace. -/
def restrictBraiding (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (U : Submodule k V)
    (hU : ∀ x ∈ LinearMap.range (TensorProduct.map U.subtype U.subtype),
      c x ∈ LinearMap.range (TensorProduct.map U.subtype U.subtype)) :
    U ⊗[k] U →ₗ[k] U ⊗[k] U :=
  (LinearEquiv.ofInjective _ (TensorProduct.map_injective_of_flat_flat _ _
      U.injective_subtype U.injective_subtype)).symm.toLinearMap ∘ₗ c.restrict hU ∘ₗ
    (LinearEquiv.ofInjective _ (TensorProduct.map_injective_of_flat_flat _ _
      U.injective_subtype U.injective_subtype)).toLinearMap

end Submodule
