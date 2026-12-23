import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Canon.RingTheory.HopfAlgebra.Reconstruction
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Trace


open TensorProduct Coalgebra

universe u v w

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]

section Star

variable [StarRing k] [StarRing H] [StarModule k H]

def tensorStar (x : H ⊗[k] H) : H ⊗[k] H := TensorProduct.comm k H H (star x)

structure IsQuasitriangularStar (R : H ⊗[k] H) : Prop where
  isQuasitriangular : IsQuasitriangular R
  counit_star (x : H) : counit (R := k) (star x) = star (counit (R := k) x)
  comul_star (x : H) : comul (R := k) (star x) = tensorStar (comul (R := k) x)
  antipode_star (x : H) : antipode k (star x) = star (antipode k x)
  tensorStar_mul_self : tensorStar R * R = 1

structure IsRibbonStar (R : H ⊗[k] H) (v : H) : Prop where
  isQuasitriangularStar : IsQuasitriangularStar R
  isRibbon : IsRibbon R v
  mul_self_eq : v * v = drinfeldElement R * antipode k (drinfeldElement R)
  counit_eq : counit (R := k) v = 1
  star_mul_self : star v * v = 1

structure StarTwistEquiv {H' : Type w} [Ring H'] [HopfAlgebra k H'] [StarRing H']
    [StarModule k H'] (R : H ⊗[k] H) (v : H) (R' : H' ⊗[k] H') (v' : H') where
  toAlgEquiv : H ≃ₐ[k] H'
  map_star (x : H) : toAlgEquiv (star x) = star (toAlgEquiv x)
  twist : H' ⊗[k] H'
  tensorStar_twist_mul : tensorStar twist * twist = 1
  twist_mul_tensorStar : twist * tensorStar twist = 1
  counit_apply (x : H) : counit (R := k) (toAlgEquiv x) = counit (R := k) x
  antipode_apply (x : H) : toAlgEquiv (antipode k x) = antipode k (toAlgEquiv x)
  comul_apply (x : H) : twist * Algebra.TensorProduct.map toAlgEquiv.toAlgHom
      toAlgEquiv.toAlgHom (comul (R := k) x) = comul (R := k) (toAlgEquiv x) * twist
  map_rMatrix : TensorProduct.comm k H' H' twist *
      Algebra.TensorProduct.map toAlgEquiv.toAlgHom toAlgEquiv.toAlgHom R = R' * twist
  map_ribbon : toAlgEquiv v = v'

end Star

variable {V : Type w} {W : Type*} {U : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup U] [Module k U]

noncomputable def dualRep (τ : H →ₐ[k] Module.End k V) : H →ₐ[k] Module.End k (Module.Dual k V) :=
  AlgHom.ofLinearMap (Module.Dual.transpose (R := k) ∘ₗ τ.toLinearMap ∘ₗ antipode k)
    (by simp only [LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply, antipode_one,
      map_one, Module.End.one_eq_id, ← LinearMap.dualMap_def, LinearMap.dualMap_id])
    (fun x y => by
      simp only [LinearMap.comp_apply, antipode_mul_antidistrib, map_mul, AlgHom.toLinearMap_apply,
        ← LinearMap.dualMap_def, Module.End.mul_eq_comp, LinearMap.dualMap_comp_dualMap])

def IsConjugateRep (τ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) : Prop :=
  ∃ e : W ≃ₗ[k] Module.Dual k V, ∀ x, e.toLinearMap ∘ₗ σ x = dualRep τ x ∘ₗ e.toLinearMap

noncomputable def clebschGordanSpace (τ₁ : H →ₐ[k] Module.End k V) (τ₂ : H →ₐ[k] Module.End k W)
    (τ₃ : H →ₐ[k] Module.End k U) : Submodule k (V ⊗[k] W →ₗ[k] U) where
  carrier := {C | ∀ x, C ∘ₗ Bialgebra.tensorRep τ₁ τ₂ x = τ₃ x ∘ₗ C}
  add_mem' ha hb x := by simp only [LinearMap.add_comp, LinearMap.comp_add, ha x, hb x]
  zero_mem' x := by simp only [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' c C hC x := by simp only [LinearMap.smul_comp, LinearMap.comp_smul, hC x]

noncomputable def fusionRule (τ₁ : H →ₐ[k] Module.End k V) (τ₂ : H →ₐ[k] Module.End k W)
    (τ₃ : H →ₐ[k] Module.End k U) : ℕ :=
  Module.finrank k (clebschGordanSpace τ₁ τ₂ τ₃)

def IsRibbonEigenvalue (τ : H →ₐ[k] Module.End k V) (v : H) (c : k) : Prop :=
  τ v = algebraMap k (Module.End k V) c

def IsRibbonSquareRoot (τ : H →ₐ[k] Module.End k V) (v : H) (κ : k) : Prop :=
  IsRibbonEigenvalue τ v (κ ^ 2)

def IsCentralRibbonSquareRoot {ι : Type*} {V' : ι → Type*} [∀ J, AddCommGroup (V' J)]
    [∀ J, Module k (V' J)] (τ : ∀ J, H →ₐ[k] Module.End k (V' J)) (κ : ι → k) (c : H) : Prop :=
  (∀ x, Commute c x) ∧ ∀ J, τ J c = algebraMap k (Module.End k (V' J)) (κ J)

end HopfAlgebra

namespace HopfAlgebra

variable {k : Type u} {H : Type v} {V : Type w} [CommRing k] [Ring H] [Algebra k H] [AddCommGroup V]
  [Module k V]

noncomputable def quasiQuantumDimension (S : H →ₗ[k] H) (α β u : H) (v : Hˣ)
    (τ : H →ₐ[k] Module.End k V) : k :=
  LinearMap.trace k V (τ (S (β * u) * ↑v⁻¹ * α))

end HopfAlgebra

namespace HopfAlgebra

variable {𝕜 : Type*} {H : Type*} {V : Type*} [RCLike 𝕜] [Semiring H] [Algebra 𝕜 H] [Star H]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

def IsUnitaryRep (τ : H →ₐ[𝕜] Module.End 𝕜 V) : Prop :=
  ∀ x, τ (star x) = LinearMap.adjoint (τ x)

end HopfAlgebra
