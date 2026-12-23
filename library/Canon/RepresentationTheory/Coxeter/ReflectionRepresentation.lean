import Canon.GroupTheory.Coxeter.Basic
import Canon.RepresentationTheory.Coxeter.Realization
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Localization.Defs

open Module
namespace CoxeterMatrix.Realization
variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)

def IsBalancedOn (N : Set ℕ) : Prop :=
  ∀ s t, s ≠ t → M s t ≠ 0 → M s t ∈ N →
    twoColorQuantum (-P.root t (P.coroot s)) (-P.root s (P.coroot t)) (M s t - 1) = (1, 1)

def IsBalanced : Prop := P.IsBalancedOn Set.univ
end CoxeterMatrix.Realization
namespace SymmetricAlgebra
variable (k M : Type*) [CommRing k] [AddCommGroup M] [Module k M]

def doubledGrading (n : ℕ) : Submodule k (SymmetricAlgebra k M) :=
  if Even n then LinearMap.range (ι k M) ^ (n / 2) else ⊥

def augmentationIdeal : Ideal (SymmetricAlgebra k M) :=
  RingHom.ker (algebraMapInv (R := k) (M := M))
end SymmetricAlgebra

namespace Representation
variable {k W V : Type*} [Field k] [Group W] [AddCommGroup V] [Module k V]
  (ρ : Representation k W V)

def IsHyperplaneEquation (w : W) (α : Dual k V) : Prop :=
  α ≠ 0 ∧ LinearMap.ker α = LinearMap.ker (ρ w - 1)

noncomputable def polynomialAction :
    W →* (SymmetricAlgebra k (Dual k V) →ₐ[k] SymmetricAlgebra k (Dual k V)) where
  toFun w := SymmetricAlgebra.lift (SymmetricAlgebra.ι k (Dual k V) ∘ₗ ρ.dual w)
  map_one' := SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ by
    simp only [map_one, SymmetricAlgebra.lift_comp_ι, LinearMap.coe_comp, Function.comp_apply,
      End.one_apply, LinearMap.coe_coe, AlgHom.one_apply])
  map_mul' w w' := SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ by
    simp only [map_mul, SymmetricAlgebra.lift_comp_ι, LinearMap.coe_comp, Function.comp_apply,
      End.mul_apply, LinearMap.coe_coe, AlgHom.mul_apply, SymmetricAlgebra.lift_ι_apply])

def polynomialInvariants (X : Set W) : Subalgebra k (SymmetricAlgebra k (Dual k V)) where
  carrier := {r | ∀ w ∈ X, ρ.polynomialAction w r = r}
  mul_mem' ha hb w hw := by rw [map_mul, ha w hw, hb w hw]
  add_mem' ha hb w hw := by rw [map_add, ha w hw, hb w hw]
  algebraMap_mem' c w _ := AlgHom.commutes _ c

def nonvanishingOn (U : Submodule k V) : Submonoid (SymmetricAlgebra k (Dual k V)) where
  carrier := {f | (∃ n, f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k V)) ^ n) ∧
    SymmetricAlgebra.lift (SymmetricAlgebra.ι k (Dual k U) ∘ₗ U.subtype.dualMap) f ≠ 0}
  mul_mem' := by
    rintro f g ⟨⟨m, hm⟩, hf⟩ ⟨⟨n, hn⟩, hg⟩
    exact ⟨⟨m + n, by rw [pow_add]; exact Submodule.mul_mem_mul hm hn⟩,
      by rw [map_mul]; exact mul_ne_zero hf hg⟩
  one_mem' := ⟨⟨0, by rw [pow_zero]; exact Submodule.mem_one.2 ⟨1, map_one _⟩⟩,
    by rw [map_one]; exact one_ne_zero⟩

abbrev hyperplaneLocalization (w : W) : Type _ :=
  Localization (nonvanishingOn (LinearMap.ker (ρ w - 1)))
end Representation

namespace CoxeterSystem
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def inversionProduct {R : Type*} [CommMonoid R] (f : W → R) (y : W) : R :=
  ∏ᶠ (t : W) (_ : cs.IsRightInversion y t), f t

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def IsReflectionFaithful (ρ : Representation k W V) : Prop :=
  FiniteDimensional k V ∧ ringChar k ≠ 2 ∧ Function.Injective ρ ∧
    ∀ x, finrank k (V ⧸ LinearMap.ker (ρ x - 1)) = 1 ↔ x ∈ cs.reflections

def IsReflectionVectorFaithful (ρ : Representation k W V) : Prop :=
  FiniteDimensional k V ∧ ringChar k ≠ 2 ∧
    (∀ t ∈ cs.reflections, finrank k (LinearMap.ker (ρ t + 1)) = 1 ∧
      finrank k (V ⧸ LinearMap.ker (ρ t - 1)) = 1) ∧
    ∀ t ∈ cs.reflections, ∀ t' ∈ cs.reflections,
      LinearMap.ker (ρ t + 1) = LinearMap.ker (ρ t' + 1) → t = t'

structure PolynomialRealization (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  ρ : Representation k W V
  isReflectionFaithful : cs.IsReflectionFaithful ρ
  root : B → Dual k V
  isHyperplaneEquation (s : B) : ρ.IsHyperplaneEquation (cs.simple s) (root s)
  diagramAut : W ≃* W
  diagramPerm : B ≃ B
  diagramAut_simple (s : B) : diagramAut (cs.simple s) = cs.simple (diagramPerm s)
  dualAut : Dual k V ≃ₗ[k] Dual k V
  dualAut_dual (w : W) (ξ : Dual k V) :
    dualAut (ρ.dual w ξ) = ρ.dual (diagramAut w) (dualAut ξ)
  dualAut_root (s : B) : dualAut (root s) = root (diagramPerm s)
  order : ℕ
  order_pos : 0 < order
  diagramAut_pow : diagramAut ^ order = 1
  dualAut_pow : dualAut ^ order = 1

noncomputable def PolynomialRealization.polynomialAut {cs : CoxeterSystem M W}
    (P : cs.PolynomialRealization k V) :
    SymmetricAlgebra k (Dual k V) →ₐ[k] SymmetricAlgebra k (Dual k V) :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι k (Dual k V) ∘ₗ P.dualAut.toLinearMap)
end CoxeterSystem

namespace MvPolynomial
variable (σ k : Type*) [CommRing k]

noncomputable def permRepresentation : Representation k (Equiv.Perm σ) (MvPolynomial σ k) where
  toFun g := (rename g).toLinearMap
  map_one' := LinearMap.ext fun p ↦ by
    simp only [Equiv.Perm.coe_one, rename_id, AlgHom.toLinearMap_id, LinearMap.id_coe, id_eq,
      End.one_apply]
  map_mul' g g' := LinearMap.ext fun p ↦ by
    simp only [Equiv.Perm.coe_mul, AlgHom.toLinearMap_apply, End.mul_apply, rename_rename]

def permInvariants (X : Set (Equiv.Perm σ)) : Subalgebra k (MvPolynomial σ k) where
  carrier := {f | ∀ g ∈ X, rename g f = f}
  mul_mem' ha hb g hg := by rw [map_mul, ha g hg, hb g hg]
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  algebraMap_mem' c g _ := AlgHom.commutes _ c

def adjacentInvariants (n : ℕ) (I : Set (Fin n)) : Subalgebra k (MvPolynomial (Fin (n + 1)) k) :=
  permInvariants (Fin (n + 1)) k {g | ∃ i ∈ I, g = Equiv.swap i.castSucc i.succ}
end MvPolynomial
