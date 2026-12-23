import Canon.Other.Proofs.Category.Frobenius.Basic
import Canon.Other.Proofs.Manifold.Morse
import Canon.Other.Proofs.TQFT.LabelledTensor
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Elementary operators of a Morse decomposition

Let `f` be a Morse function on a compact surface and `C` a commutative Frobenius algebra. Between
two regular values `a < b` with at most one critical point in between, the slab
`f ⁻¹' [a, b]` consists of cylinders, each joining one circle at height `a` to one at height `b`,
and of at most one further component, which is a cap, a cup, a pair of pants or a reversed pair of
pants. The operator of the slab is the identity along the cylinders and the unit, counit,
multiplication or comultiplication of `C` on the further component.

Only the connected components of the two levels and of the slab enter, so levels and slab are
taken as subspaces of the surface.

## Main definitions

* `IsMorseSubdivision I f t`: regular values from `0` to `1` separating the critical points.
* `IsElementaryOperator C f a b U`: `U` is the operator of the slab between `a` and `b`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped TensorProduct MonObj ComonObj Manifold ContDiff

namespace Canon

section Subdivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A subdivision of the unit interval for a function `f`: numbers `0 = t₀ < ⋯ < tₘ = 1`, none of
them a critical value, with all critical values between `0` and `1`, such that each open interval
between neighbours contains the value of exactly one critical point, or `m = 1` and there is no
critical point at all.


-/
structure IsMorseSubdivision (f : M → ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) : Prop where
  /-- The numbers increase strictly. -/
  strictMono : StrictMono t
  /-- The first number is `0`. -/
  first : t 0 = 0
  /-- The last number is `1`. -/
  last : t (Fin.last m) = 1
  /-- None of the numbers is a critical value. -/
  regular : ∀ i x, IsCriticalPoint I f x → f x ≠ t i
  /-- All critical values lie in the unit interval. -/
  mem_Icc : ∀ x, IsCriticalPoint I f x → f x ∈ Icc (0 : ℝ) 1
  /-- Each interval holds exactly one critical point, unless there is none at all. -/
  separates : (m = 1 ∧ ∀ x, ¬ IsCriticalPoint I f x) ∨
    ∀ i : Fin m, ∃! x, IsCriticalPoint I f x ∧ f x ∈ Ioo (t i.castSucc) (t i.succ)

end Subdivision

namespace TQFT

universe u v

variable {k : Type u} [CommRing k] (C : CommFrobeniusAlgebra k)

/-- A tensor of two factors as an element of the second tensor power. -/
def tensorPowerTwo (V : Type u) [AddCommGroup V] [Module k V] :
    V ⊗[k] V ≃ₗ[k] ⨂[k]^2 V :=
  (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm).trans TensorPower.mulEquiv

/-- The unit, as a map from the empty tensor power to the first. -/
def unitPower : ⨂[k]^0 C.obj.X →ₗ[k] ⨂[k]^1 C.obj.X :=
  (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm.toLinearMap ∘ₗ
    η[C.obj.X].hom ∘ₗ (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap

/-- The counit, as a map from the first tensor power to the empty one. -/
def counitPower : ⨂[k]^1 C.obj.X →ₗ[k] ⨂[k]^0 C.obj.X :=
  (PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toLinearMap ∘ₗ
    ε[C.obj.X].hom ∘ₗ (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap

/-- The multiplication, as a map from the second tensor power to the first. -/
def mulPower : ⨂[k]^2 C.obj.X →ₗ[k] ⨂[k]^1 C.obj.X :=
  (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm.toLinearMap ∘ₗ
    μ[C.obj.X].hom ∘ₗ (tensorPowerTwo C.obj.X).symm.toLinearMap

/-- The comultiplication, as a map from the first tensor power to the second. -/
def comulPower : ⨂[k]^1 C.obj.X →ₗ[k] ⨂[k]^2 C.obj.X :=
  (tensorPowerTwo C.obj.X).toLinearMap ∘ₗ
    Δ[C.obj.X].hom ∘ₗ (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap

variable {M N S : Type v} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace S]
  [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

/-- `U` is the identity on `r` cylinders and `op` on one more component: for suitable labellings
of the components of the bottom `M`, of the top `N` and of `S`, the components numbered below `r`
of `M` and of `N` lie in the component of `S` with the same number, the last `p` of `M` and the
last `q` of `N` lie in the component numbered `r` (which is absent if `p = q = 0`), and `U` is
`id ⊗ op` in these labellings. -/
def ActsByPiece {i : M → S} {j : N → S} (hi : Continuous i) (hj : Continuous j) (r p q : ℕ)
    (op : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X)
    (U : labelledTensor k C.obj.X M →ₗ[k] labelledTensor k C.obj.X N) : Prop :=
  componentCount S = r + (if p + q = 0 then 0 else 1) ∧
  ∃ (hM : componentCount M = r + p) (hN : componentCount N = r + q)
    (φ : Labelling M) (ψ : Labelling N) (σ : Labelling S),
    (∀ x, (σ.symm (hi.connectedComponentsMap (φ x)) : ℕ) = min (x : ℕ) r) ∧
    (∀ y, (σ.symm (hj.connectedComponentsMap (ψ y)) : ℕ) = min (y : ℕ) r) ∧
    ∀ a, (U a).1 ψ = TensorPower.cast k C.obj.X hN.symm
      (TensorPower.mulEquiv (LinearMap.lTensor (⨂[k]^r C.obj.X) op
        (TensorPower.mulEquiv.symm (TensorPower.cast k C.obj.X hM (a.1 φ)))))

/-- `U` is the operator of a union of cylinders, possibly with one of a cap (unit), a cup
(counit), a pair of pants (multiplication) or a reversed pair of pants (comultiplication). -/
def IsPieceOperator {i : M → S} {j : N → S} (hi : Continuous i) (hj : Continuous j)
    (U : labelledTensor k C.obj.X M →ₗ[k] labelledTensor k C.obj.X N) : Prop :=
  ∃ r : ℕ, ActsByPiece C hi hj r 0 0 LinearMap.id U ∨
    ActsByPiece C hi hj r 0 1 (unitPower C) U ∨ ActsByPiece C hi hj r 1 0 (counitPower C) U ∨
    ActsByPiece C hi hj r 2 1 (mulPower C) U ∨ ActsByPiece C hi hj r 1 2 (comulPower C) U

theorem preimage_singleton_subset_Icc_left {W : Type v} (f : W → ℝ) {a b : ℝ} (h : a ≤ b) :
    f ⁻¹' {a} ⊆ f ⁻¹' Icc a b :=
  preimage_mono (singleton_subset_iff.2 (left_mem_Icc.2 h))

theorem preimage_singleton_subset_Icc_right {W : Type v} (f : W → ℝ) {a b : ℝ} (h : a ≤ b) :
    f ⁻¹' {b} ⊆ f ⁻¹' Icc a b :=
  preimage_mono (singleton_subset_iff.2 (right_mem_Icc.2 h))

variable {W : Type v} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) W]

/-- `U` is the operator which `C` gives to the slab of `f` between the heights `a` and `b`, from
the labelled tensors on the level at `a` to those on the level at `b`: `f` is a Morse function on
the compact surface, `a < b` are not critical values, at most one critical point lies between
them, `f` takes finitely many values on the boundary, none of them between `a` and `b`, so that
levels and slab are bounded by circles, both levels lie in the closure of the open slab, so that
neither is only an end of the surface reached from outside the slab, passing a critical point
changes the number of circles (as it does on every orientable surface), and `U` is the identity on
the components of the slab joining one circle to one circle and the unit, counit, multiplication or
comultiplication on the remaining component, according as it has no circle at `a` and one at `b`,
one and none, two and one, or one and two.


-/
def IsElementaryOperator [CompactSpace W] [T2Space W] [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ W]
    (f : W → ℝ) (a b : ℝ) [Finite (ConnectedComponents (f ⁻¹' {a}))]
    [Finite (ConnectedComponents (f ⁻¹' {b}))]
    (U : labelledTensor k C.obj.X (f ⁻¹' {a}) →ₗ[k] labelledTensor k C.obj.X (f ⁻¹' {b})) :
    Prop :=
  IsMorseFunction ((𝓡 1).prod (𝓡∂ 1)) f ∧
  (∀ x, IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) f x → f x ≠ a ∧ f x ≠ b) ∧
  ({x | IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) f x ∧ f x ∈ Ioo a b}.Subsingleton ∧
    ({x | IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) f x ∧ f x ∈ Ioo a b}.Nonempty →
      componentCount (f ⁻¹' {a}) ≠ componentCount (f ⁻¹' {b}))) ∧
  ((f '' ((𝓡 1).prod (𝓡∂ 1)).boundary W).Finite ∧
    Disjoint (f '' ((𝓡 1).prod (𝓡∂ 1)).boundary W) (Ioo a b)) ∧
  f ⁻¹' {a} ∪ f ⁻¹' {b} ⊆ closure (f ⁻¹' Ioo a b) ∧
  ∃ h : a < b,
    IsPieceOperator C (continuous_inclusion (preimage_singleton_subset_Icc_left f h.le))
      (continuous_inclusion (preimage_singleton_subset_Icc_right f h.le)) U

end TQFT

end Canon
