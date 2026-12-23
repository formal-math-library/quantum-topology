import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Datum
import Canon.Algebra.Lie.Free
import Canon.RepresentationTheory.QuantumGroup.Forms
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open scoped TensorProduct DirectSum

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]

namespace FreeAlgebra


variable (R I) in
def weightSpace (ν : I →₀ ℤ) : Submodule R (FreeAlgebra R I) :=
  Submodule.span R {x | ∃ w : List I, (w.map fun i => Finsupp.single i 1).sum = ν ∧
    (w.map (ι R)).prod = x}


instance weightSpace.gradedMonoid : SetLike.GradedMonoid (weightSpace R I) where
  one_mem := Submodule.subset_span ⟨[], by simp only [List.map_nil, List.sum_nil],
    by simp only [List.map_nil, List.prod_nil]⟩
  mul_mem := by
    intro μ ν x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    simp only [weightSpace, Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨w, rfl, rfl⟩, _, ⟨w', rfl, rfl⟩, rfl⟩
    exact ⟨w ++ w', by simp only [List.map_append, List.sum_append],
      by simp only [List.map_append, List.prod_append]⟩


variable (R I) in
def weightDecompose : FreeAlgebra R I →ₐ[R] ⨁ ν, weightSpace R I ν :=
  lift R fun i => DirectSum.of (fun ν => weightSpace R I ν) (Finsupp.single i 1)
    ⟨ι R i, Submodule.subset_span ⟨[i],
      by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero],
      by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]⟩⟩

instance weightSpace.gradedAlgebra : GradedAlgebra (weightSpace R I) :=
  GradedAlgebra.ofAlgHom _ (weightDecompose R I)
    (by
      ext i
      simp only [weightDecompose, AlgHom.coe_comp, Function.comp_apply, lift_ι_apply,
        DirectSum.coeAlgHom_of, AlgHom.coe_id, id_eq]) fun ν x => by
    have key : ∀ w : List I, weightDecompose R I (w.map (ι R)).prod =
        DirectSum.of (fun ν => weightSpace R I ν) _
          ⟨(w.map (ι R)).prod, Submodule.subset_span ⟨w, rfl, rfl⟩⟩ := by
      intro w
      induction w with
      | nil => simp only [List.map_nil, List.prod_nil, map_one]; rfl
      | cons i w ih =>
        show weightDecompose R I (ι R i * (w.map (ι R)).prod) = _
        rw [map_mul, ih, weightDecompose, lift_ι_apply, DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl rfl)
    obtain ⟨x, hx⟩ := x
    dsimp only
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨w, rfl, rfl⟩ := hx; exact key w
    | zero => exact (map_zero _).trans (map_zero (DirectSum.of (fun i => weightSpace R I i) ν)).symm
    | add x y _ _ hx hy => rw [map_add, hx, hy, ← map_add]; rfl
    | smul r x _ hx => rw [map_smul, hx, ← DirectSum.of_smul]; rfl

end FreeAlgebra

namespace GradedAlgebra

variable {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Rˣ)
  (𝒜 : (I →₀ ℤ) → Submodule R A) [GradedAlgebra 𝒜] (ℬ : (I →₀ ℤ) → Submodule R B)
  [GradedAlgebra ℬ]

def twistedBraid : B →ₗ[R] A →ₗ[R] A ⊗[R] B :=
  ((DirectSum.toModule R (I →₀ ℤ) _ fun μ => (DirectSum.toModule R (I →₀ ℤ) _ fun ν =>
      ((q ^ (-β μ ν) : Rˣ) : R) •
        ((TensorProduct.mk R A B).compl₂ (ℬ μ).subtype ∘ₗ (𝒜 ν).subtype)).flip) ∘ₗ
    (DirectSum.decomposeLinearEquiv ℬ).toLinearMap).compl₂
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

def twistedMul : A ⊗[R] B →ₗ[R] A ⊗[R] B →ₗ[R] A ⊗[R] B :=
  TensorProduct.curry <| TensorProduct.map (LinearMap.mul' R A) (LinearMap.mul' R B) ∘ₗ
    (TensorProduct.assoc R A A (B ⊗[R] B)).symm.toLinearMap ∘ₗ
    (TensorProduct.assoc R A B B).toLinearMap.lTensor A ∘ₗ
    ((TensorProduct.lift (twistedBraid β q 𝒜 ℬ)).rTensor B).lTensor A ∘ₗ
    (TensorProduct.assoc R B A B).symm.toLinearMap.lTensor A ∘ₗ
    (TensorProduct.assoc R A B (A ⊗[R] B)).toLinearMap

end GradedAlgebra

namespace QuantumGroup

open FreeAlgebra GradedAlgebra

variable (β : LinearMap.BilinForm ℤ (I →₀ ℤ))

def lusztigComul (q : Rˣ) : FreeAlgebra R I →ₗ[R] FreeAlgebra R I ⊗[R] FreeAlgebra R I :=
  LinearMap.applyₗ (R := R) (1 ⊗ₜ 1) ∘ₗ (lift R (A := Module.End R (FreeAlgebra R I ⊗[R] _))
    fun i => twistedMul β q (weightSpace R I) (weightSpace R I)
      (ι R i ⊗ₜ 1 + 1 ⊗ₜ ι R i)).toLinearMap

variable {K : Type*} [Field K]

def coeffGen (i : I) : FreeAlgebra K I →ₗ[K] K :=
  TrivSqZeroExt.sndHom (R := K) (M := K) ∘ₗ
    (lift K fun j => if j = i then (DualNumber.eps : DualNumber K) else 0).toLinearMap

def lusztigBilinForm (q : Kˣ) : LinearMap.BilinForm K (FreeAlgebra K I) :=
  (((MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ (lift K fun i =>
    MulOpposite.op ((1 - ((q ^ β (Finsupp.single i 1) (Finsupp.single i 1) : Kˣ) : K))⁻¹ •
      ((TensorProduct.lid K _).toLinearMap ∘ₗ (coeffGen i).rTensor _ ∘ₗ lusztigComul β q))
    : FreeAlgebra K I →ₐ[K] (Module.End K (FreeAlgebra K I))ᵐᵒᵖ).toLinearMap).compr₂
    (algebraMapInv (R := K) (X := I)).toLinearMap).flip

def lusztigRadical (q : Kˣ) : Submodule K (FreeAlgebra K I) :=
  LinearMap.ker (lusztigBilinForm β q)

def serreRel (G : SimpleGraph I) (q : Rˣ) (x y : FreeAlgebra R I) : Prop :=
  ∃ i j, i ≠ j ∧ ((¬G.Adj i j ∧ x = ι R i * ι R j ∧ y = ι R j * ι R i) ∨
    (G.Adj i j ∧ x = ((q : R) + ((q⁻¹ : Rˣ) : R)) • (ι R i * ι R j * ι R i) ∧
      y = ι R i * ι R i * ι R j + ι R j * ι R i * ι R i))

abbrev NegativeHalf (G : SimpleGraph I) (q : Rˣ) := RingQuot (serreRel G q)

def bar (σ : R →+* R) : FreeAlgebra R I →+* FreeAlgebra R I :=
  (equivMonoidAlgebraFreeMonoid (R := R) (X := I)).symm.toRingEquiv.toRingHom.comp <|
    (MonoidAlgebra.mapRingHom (FreeMonoid I) σ).comp
      (equivMonoidAlgebraFreeMonoid (R := R) (X := I)).toRingEquiv.toRingHom

def dividedPower {A : Type*} [Ring A] [Algebra K A] (q : Kˣ) (x : A) (a : ℕ) : A :=
  (balancedFactorial q a : K)⁻¹ • x ^ a

end QuantumGroup
