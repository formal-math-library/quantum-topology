import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic.HopfStructure
import Mathlib.RingTheory.PowerSeries.Exp

noncomputable section

open PowerSeries

namespace QuantumSl2

def vUnit : ℚ⟦X⟧ˣ where
  val := rescale (1 / 2 : ℚ) (exp ℚ)
  inv := rescale (-1 / 2 : ℚ) (exp ℚ)
  val_inv := by rw [exp_mul_exp_eq_exp_add]; norm_num [constantCoeff_exp]
  inv_val := by rw [exp_mul_exp_eq_exp_add]; norm_num [constantCoeff_exp]

def qUnit : ℚ⟦X⟧ˣ := vUnit ^ 2

def laurentRing : Subalgebra ℤ ℚ⟦X⟧ :=
  Algebra.adjoin ℤ {(qUnit : ℚ⟦X⟧), ((qUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)}

variable {n : ℕ}

def scaledE (i : Fin n) : TensorPower n :=
  ((vUnit : ℚ⟦X⟧) - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) • gen i .E

def dividedF (i : Fin n) (m : ℕ) : TensorPower n :=
  (balancedFactorial vUnit m)⁻¹ • gen i .F ^ m

def dividedFTilde (i : Fin n) (m : ℕ) : TensorPower n :=
  (qFactorial qUnit m)⁻¹ • (gen i .F ^ m * K i ^ m)

def integralGenerators (ev : Bool) (i : Fin n) : Set (TensorPower n) :=
  {K i ^ (if ev then 2 else 1), Kinv i ^ (if ev then 2 else 1), scaledE i} ∪
    Set.range fun m : ℕ => dividedFTilde i (m + 1)

def integralTensorPower (ev : Fin n → Bool) : Subalgebra laurentRing (TensorPower n) :=
  Algebra.adjoin laurentRing (⋃ i, integralGenerators (ev i) i)

abbrev Uq : Subalgebra laurentRing Uh := integralTensorPower fun _ => false

abbrev UqEv : Subalgebra laurentRing Uh := integralTensorPower fun _ => true

def UqParity (j : ZMod 2) : Submodule laurentRing Uh :=
  if j = 0 then Subalgebra.toSubmodule UqEv
  else (Subalgebra.toSubmodule UqEv).map (LinearMap.mulLeft laurentRing (K 0))

structure IntegralHopfStructure (S : HopfStructure) where
  iterComul (n : ℕ) : Uq →ₐ[laurentRing] integralTensorPower fun _ : Fin n => false
  antipode : Uq →ₐ[laurentRing] (↥Uq)ᵐᵒᵖ
  coe_iterComul (n : ℕ) (x : Uq) : (iterComul n x : TensorPower n) = S.iterComul n (x : Uh)
  coe_antipode (x : Uq) : ((antipode x).unop : Uh) = (S.antipode (x : Uh)).unop

def filtration (A : Subalgebra laurentRing (TensorPower n)) (p : ℕ) : TwoSidedIdeal A :=
  TwoSidedIdeal.span {x | (∃ i, (x : TensorPower n) = scaledE i ^ p) ∨ (p = 0 ∧ x = 1)}

def completion (A : Subalgebra laurentRing (TensorPower n)) :
    Subalgebra laurentRing (TensorPower n) where
  carrier := {x | ∃ y : ℕ → A, (∀ p, ∃ w ∈ filtration A p,
      (w : TensorPower n) = y (p + 1) - y p) ∧
    ∀ p, ∃ z : TensorPower n, (X ^ p : ℚ⟦X⟧) • z = x - y p}
  mul_mem' := by
    rintro a b ⟨y, hy, ha⟩ ⟨y', hy', hb⟩
    refine ⟨fun p => y p * y' p, fun p => ?_, fun p => ?_⟩
    · obtain ⟨w, hw, hw'⟩ := hy p
      obtain ⟨w', hw2, hw2'⟩ := hy' p
      refine ⟨w * y' (p + 1) + y p * w', add_mem ((filtration A p).mul_mem_right _ _ hw)
        ((filtration A p).mul_mem_left _ _ hw2), ?_⟩
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
      rw [hw', hw2', sub_mul, mul_sub]
      abel
    · obtain ⟨z, hz⟩ := ha p
      obtain ⟨z', hz'⟩ := hb p
      refine ⟨z * b + (y p : TensorPower n) * z', ?_⟩
      rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, hz, hz', Subalgebra.coe_mul, sub_mul,
        mul_sub]
      abel
  add_mem' := by
    rintro a b ⟨y, hy, ha⟩ ⟨y', hy', hb⟩
    refine ⟨fun p => y p + y' p, fun p => ?_, fun p => ?_⟩
    · obtain ⟨w, hw, hw'⟩ := hy p
      obtain ⟨w', hw2, hw2'⟩ := hy' p
      refine ⟨w + w', add_mem hw hw2, ?_⟩
      simp only [Subalgebra.coe_add]
      rw [hw', hw2']
      abel
    · obtain ⟨z, hz⟩ := ha p
      obtain ⟨z', hz'⟩ := hb p
      refine ⟨z + z', ?_⟩
      rw [smul_add, hz, hz', Subalgebra.coe_add]
      abel
  algebraMap_mem' r := ⟨fun _ => algebraMap laurentRing A r,
    fun _ => ⟨0, zero_mem _, by rw [sub_self]; rfl⟩,
    fun p => ⟨0, by rw [smul_zero, Subalgebra.coe_algebraMap, sub_self]⟩⟩

def casimir : Uh :=
  ((vUnit : ℚ⟦X⟧) - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) ^ 2 • (gen 0 .F * gen 0 .E) +
    (vUnit : ℚ⟦X⟧) • K 0 + ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • Kinv 0

def casimirSigma (p : ℕ) : Uh :=
  ((List.range p).map fun i => casimir ^ 2 - algebraMap ℚ⟦X⟧ Uh
    ((qUnit ^ (i + 1) : ℚ⟦X⟧ˣ) + 2 + (((qUnit ^ (i + 1))⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧))).prod

end QuantumSl2

end
