import Canon.RingTheory.HopfAlgebra.Nichols.Basic
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

namespace Given_0cf862ec

namespace GivenExample

def target : Prop :=
    (∃ (k : Type)
      (V : Type)
      (inst2 : CommRing.{0} k)
      (inst3 : AddCommGroup.{0} V)
      (inst4 : _root_.Module.{0, 0} k V)
      (c : LinearMap.{0, 0, 0, 0} (RingHom.id.{0} k) (TensorProduct.{0, 0, 0} k V V) (TensorProduct.{0, 0, 0} k V V))
      (I : Submodule.{0, 0} k (TensorAlgebra.{0, 0} k V)),
      Nontrivial.{0} k ∧
      Nontrivial.{0} V ∧
      I ≠ ⊥ ∧
      TensorAlgebra.IsBraidedHopfIdeal.{0, 0} c I) ∧
    (∃ (k : Type)
      (V : Type)
      (inst2 : CommRing.{0} k)
      (inst3 : AddCommGroup.{0} V)
      (inst4 : _root_.Module.{0, 0} k V)
      (c : LinearMap.{0, 0, 0, 0} (RingHom.id.{0} k) (TensorProduct.{0, 0, 0} k V V) (TensorProduct.{0, 0, 0} k V V))
      (I : Submodule.{0, 0} k (TensorAlgebra.{0, 0} k V)),
      Nontrivial.{0} k ∧
      Nontrivial.{0} V ∧
      ¬ (TensorAlgebra.IsBraidedHopfIdeal.{0, 0} c I))

end GivenExample

namespace GivenExample
namespace Sol

open TensorAlgebra TensorProduct

noncomputable section

variable {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]

/-- `R : T → End(T ⊗ V)ᵐᵒᵖ` -/
def Rhom (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    TensorAlgebra k V →ₐ[k] (Module.End k (TensorAlgebra k V ⊗[k] V))ᵐᵒᵖ :=
  lift k ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ (TensorProduct.curry
      ((LinearMap.mul' k (TensorAlgebra k V)).rTensor V ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) (TensorAlgebra k V) V).symm.toLinearMap ∘ₗ
        ((ι k).rTensor V ∘ₗ c).lTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) V V).toLinearMap)).flip)

theorem braidingLeft_tmul (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (v : V) (x : TensorAlgebra k V) :
    braidingLeft c (v ⊗ₜ x) = (Rhom c x).unop (1 ⊗ₜ v) := rfl

/-- `L : T → End(T ⊗ T)` -/
def Lhom (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    TensorAlgebra k V →ₐ[k] Module.End k (TensorAlgebra k V ⊗[k] TensorAlgebra k V) :=
  lift k (TensorProduct.curry
    ((LinearMap.mul' k (TensorAlgebra k V) ∘ₗ map (ι k) LinearMap.id).rTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k V (TensorAlgebra k V) (TensorAlgebra k V)).symm.toLinearMap +
      (LinearMap.mul' k (TensorAlgebra k V) ∘ₗ map (ι k) LinearMap.id).lTensor
          (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) V (TensorAlgebra k V)).toLinearMap ∘ₗ
        (braidingLeft c).rTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k V (TensorAlgebra k V) (TensorAlgebra k V)).symm.toLinearMap) :
      V →ₗ[k] Module.End k (TensorAlgebra k V ⊗[k] TensorAlgebra k V))

theorem braidedComul_eq (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (x : TensorAlgebra k V) :
    braidedComul c x = Lhom c x (1 ⊗ₜ 1) := rfl

/-- `ψ_b : T ⊗ V → T ⊗ T`, `a ⊗ w ↦ a ⊗ (w b)`. -/
def psi (b : TensorAlgebra k V) :
    TensorAlgebra k V ⊗[k] V →ₗ[k] TensorAlgebra k V ⊗[k] TensorAlgebra k V :=
  (LinearMap.mul' k (TensorAlgebra k V) ∘ₗ map (ι k) LinearMap.id).lTensor (TensorAlgebra k V) ∘ₗ
    (TensorProduct.assoc k (TensorAlgebra k V) V (TensorAlgebra k V)).toLinearMap ∘ₗ
    (TensorProduct.mk k (TensorAlgebra k V ⊗[k] V) (TensorAlgebra k V)).flip b

theorem psi_tmul (b a : TensorAlgebra k V) (w : V) :
    psi b (a ⊗ₜ[k] w) = a ⊗ₜ[k] (ι k w * b) := rfl

theorem Lhom_ι_tmul (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (v : V) (a b : TensorAlgebra k V) :
    Lhom c (ι k v) (a ⊗ₜ[k] b) = (ι k v * a) ⊗ₜ[k] b + psi b (braidingLeft c (v ⊗ₜ[k] a)) := by
  rw [Lhom, lift_ι_apply]
  rfl

theorem Rhom_ι_tmul (u v : V) (a : TensorAlgebra k V) :
    (Rhom (-LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) (ι k u)).unop (a ⊗ₜ[k] v)
      = -((a * ι k v) ⊗ₜ[k] u) := by
  rw [Rhom, lift_ι_apply]
  simp

theorem Rhom_mulLeft (x a : TensorAlgebra k V) :
    ∀ t : TensorAlgebra k V ⊗[k] V,
    (Rhom (-LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) x).unop
        ((LinearMap.mulLeft k a).rTensor V t)
      = (LinearMap.mulLeft k a).rTensor V
        ((Rhom (-LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) x).unop t) := by
  induction x using TensorAlgebra.induction with
  | algebraMap r =>
    intro t
    simp [Algebra.algebraMap_eq_smul_one]
  | ι u =>
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a' v' => simp [Rhom_ι_tmul, mul_assoc]
    | add t1 t2 h1 h2 => simp [h1, h2]
  | mul x y hx hy =>
    intro t
    rw [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hy]
  | add x y hx hy =>
    intro t
    simp [hx, hy]

theorem braidingLeft_ι_mul (v w : V) (a : TensorAlgebra k V) :
    braidingLeft (-LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) (v ⊗ₜ[k] (ι k w * a))
      = -((LinearMap.mulLeft k (ι k v)).rTensor V
          (braidingLeft (-LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) (w ⊗ₜ[k] a))) := by
  rw [braidingLeft_tmul, braidingLeft_tmul, map_mul, MulOpposite.unop_mul, Module.End.mul_apply,
    Rhom_ι_tmul, one_mul, map_neg, ← Rhom_mulLeft]
  simp

variable (k V) in
/-- The ideal of elements of degree `≥ 2`. -/
def Iex : Submodule k (TensorAlgebra k V) :=
  ⨆ n : ℕ, LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ (n + 2)

theorem Iex_mul_mem_left (a x : TensorAlgebra k V) (hx : x ∈ Iex k V) : a * x ∈ Iex k V := by
  induction a using TensorAlgebra.induction generalizing x with
  | algebraMap r =>
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx
  | ι u =>
    refine Submodule.iSup_induction _ (motive := fun x => ι k u * x ∈ Iex k V) hx ?_ ?_ ?_
    · intro n y hy
      refine Submodule.mem_iSup_of_mem (n + 1) ?_
      have : ι k u * y ∈ LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) *
          LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ (n + 2) :=
        Submodule.mul_mem_mul (LinearMap.mem_range_self _ u) hy
      rwa [← pow_succ'] at this
    · simp
    · intro y z hy hz
      rw [mul_add]
      exact Submodule.add_mem _ hy hz
  | mul a b ha hb =>
    rw [mul_assoc]
    exact ha _ (hb _ hx)
  | add a b ha hb =>
    rw [add_mul]
    exact Submodule.add_mem _ (ha _ hx) (hb _ hx)

theorem Iex_mul_mem_right (a x : TensorAlgebra k V) (hx : x ∈ Iex k V) : x * a ∈ Iex k V := by
  induction a using TensorAlgebra.induction generalizing x with
  | algebraMap r =>
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx
  | ι u =>
    refine Submodule.iSup_induction _ (motive := fun x => x * ι k u ∈ Iex k V) hx ?_ ?_ ?_
    · intro n y hy
      refine Submodule.mem_iSup_of_mem (n + 1) ?_
      have : y * ι k u ∈ LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ (n + 2) *
          LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) :=
        Submodule.mul_mem_mul hy (LinearMap.mem_range_self _ u)
      rwa [← pow_succ] at this
    · simp
    · intro y z hy hz
      rw [add_mul]
      exact Submodule.add_mem _ hy hz
  | mul a b ha hb =>
    rw [← mul_assoc]
    exact hb _ (ha _ hx)
  | add a b ha hb =>
    rw [mul_add]
    exact Submodule.add_mem _ (ha _ hx) (hb _ hx)

theorem ι_mul_ι_mem (v w : V) : ι k v * ι k w ∈ Iex k V := by
  refine Submodule.mem_iSup_of_mem 0 ?_
  rw [zero_add, pow_two]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) (LinearMap.mem_range_self _ w)

theorem ι_mul_ι_mul_mem (v w : V) (y : TensorAlgebra k V) : ι k v * (ι k w * y) ∈ Iex k V := by
  rw [← mul_assoc]
  exact Iex_mul_mem_right _ _ (ι_mul_ι_mem v w)

theorem Iex_induction {C : TensorAlgebra k V → Prop}
    (hmul : ∀ (v w : V) (y : TensorAlgebra k V), C (ι k v * (ι k w * y)))
    (hadd : ∀ x y, C x → C y → C (x + y)) : ∀ x ∈ Iex k V, C x := by
  have h0 : C 0 := by simpa using hmul 0 0 0
  intro x hx
  refine Submodule.iSup_induction _ (motive := C) hx ?_ h0 hadd
  intro n y hy
  rw [pow_succ', pow_succ'] at hy
  refine Submodule.mul_induction_on hy ?_ hadd
  rintro _ ⟨v, rfl⟩ z hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · rintro _ ⟨w, rfl⟩ y _
    exact hmul v w y
  · intro y z hy hz
    rw [mul_add]
    exact hadd _ _ hy hz

variable (k V) in
/-- `I ⊗ T + T ⊗ I` -/
def Jex : Submodule k (TensorAlgebra k V ⊗[k] TensorAlgebra k V) :=
  LinearMap.range ((Iex k V).subtype.rTensor (TensorAlgebra k V)) ⊔
    LinearMap.range ((Iex k V).subtype.lTensor (TensorAlgebra k V))

theorem tmul_mem_Jex_left (x b : TensorAlgebra k V) (hx : x ∈ Iex k V) :
    x ⊗ₜ[k] b ∈ Jex k V :=
  Submodule.mem_sup_left ⟨(⟨x, hx⟩ : Iex k V) ⊗ₜ[k] b, rfl⟩

theorem tmul_mem_Jex_right (a x : TensorAlgebra k V) (hx : x ∈ Iex k V) :
    a ⊗ₜ[k] x ∈ Jex k V :=
  Submodule.mem_sup_right ⟨a ⊗ₜ[k] (⟨x, hx⟩ : Iex k V), rfl⟩

theorem psi_mem (w : V) (b : TensorAlgebra k V) (t : TensorAlgebra k V ⊗[k] V) :
    psi (ι k w * b) t ∈ Jex k V := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [psi_tmul]
    exact tmul_mem_Jex_right _ _ (ι_mul_ι_mul_mem v w b)
  | add t1 t2 h1 h2 =>
    rw [map_add]
    exact Submodule.add_mem _ h1 h2

theorem Lhom_psi (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (v : V) (b : TensorAlgebra k V)
    (t : TensorAlgebra k V ⊗[k] V) :
    Lhom c (ι k v) (psi b t) - psi b ((LinearMap.mulLeft k (ι k v)).rTensor V t) ∈ Jex k V := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    rw [psi_tmul, Lhom_ι_tmul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, psi_tmul,
      add_sub_cancel_left]
    exact psi_mem _ _ _
  | add t1 t2 h1 h2 =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact Submodule.add_mem _ h1 h2

theorem Lhom_Lhom_mem (v w : V) (z : TensorAlgebra k V ⊗[k] TensorAlgebra k V) :
    Lhom (-LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) (ι k v)
      (Lhom (-LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) (ι k w) z) ∈ Jex k V := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Lhom_ι_tmul, map_add, Lhom_ι_tmul, braidingLeft_ι_mul, map_neg, add_assoc, neg_add_eq_sub]
    exact Submodule.add_mem _ (tmul_mem_Jex_left _ _ (ι_mul_ι_mul_mem v w a)) (Lhom_psi _ _ _ _)
  | add t1 t2 h1 h2 =>
    simp only [map_add]
    exact Submodule.add_mem _ h1 h2

theorem braidedComul_mem (x : TensorAlgebra k V) (hx : x ∈ Iex k V) :
    braidedComul (-LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) x ∈ Jex k V := by
  refine Iex_induction (C := fun x =>
    braidedComul (-LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) x ∈ Jex k V) ?_ ?_ x hx
  · intro v w y
    rw [braidedComul_eq, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact Lhom_Lhom_mem _ _ _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem Iex_proj_mem (n : ℕ) (x : TensorAlgebra k V) (hx : x ∈ Iex k V) :
    GradedAlgebra.proj (LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ ·) n x ∈ Iex k V := by
  refine Submodule.iSup_induction _ (motive := fun x =>
    GradedAlgebra.proj (LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ ·) n x ∈ Iex k V)
    hx ?_ ?_ ?_
  · intro m y hy
    rw [GradedAlgebra.proj_apply]
    by_cases h : m + 2 = n
    · subst h
      rw [DirectSum.decompose_of_mem_same (ℳ := (LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ ·)) hy]
      exact Submodule.mem_iSup_of_mem m hy
    · rw [DirectSum.decompose_of_mem_ne (ℳ := (LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ ·)) hy h]
      exact Submodule.zero_mem _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

theorem Iex_le_ker_counit :
    Iex k V ≤ LinearMap.ker (algebraMapInv : TensorAlgebra k V →ₐ[k] k).toLinearMap := by
  intro x hx
  rw [LinearMap.mem_ker]
  refine Iex_induction (C := fun x =>
    (algebraMapInv : TensorAlgebra k V →ₐ[k] k).toLinearMap x = 0) ?_ ?_ x hx
  · intro v w y
    simp [algebraMapInv]
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

theorem Iex_le_ker_ιInv :
    Iex k V ≤ LinearMap.ker (ιInv : TensorAlgebra k V →ₗ[k] V) := by
  intro x hx
  rw [LinearMap.mem_ker]
  refine Iex_induction (C := fun x => (ιInv : TensorAlgebra k V →ₗ[k] V) x = 0) ?_ ?_ x hx
  · intro v w y
    let _i1 : Module kᵐᵒᵖ V := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
    have _i2 : IsCentralScalar k V := ⟨fun r m => rfl⟩
    have h : (toTrivSqZeroExt (ι k v * (ι k w * y)) : TrivSqZeroExt k V) = 0 := by
      rw [← mul_assoc, map_mul, map_mul, toTrivSqZeroExt_ι, toTrivSqZeroExt_ι,
        TrivSqZeroExt.inr_mul_inr, zero_mul]
    change (TrivSqZeroExt.sndHom k V) (toTrivSqZeroExt (ι k v * (ι k w * y))) = 0
    rw [h, map_zero]
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

theorem Iex_isBraidedHopfIdeal :
    IsBraidedHopfIdeal (-LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) (Iex k V) where
  mul_mem_left := Iex_mul_mem_left
  mul_mem_right := fun a x hx => Iex_mul_mem_right a x hx
  proj_mem := Iex_proj_mem
  le_ker_counit := Iex_le_ker_counit
  le_ker_ιInv := Iex_le_ker_ιInv
  comul_mem := braidedComul_mem

theorem Iex_ne_bot : Iex ℤ ℤ ≠ ⊥ := by
  intro h
  have h1 : ι ℤ (1 : ℤ) * ι ℤ (1 : ℤ) ∈ Iex ℤ ℤ := ι_mul_ι_mem 1 1
  rw [h, Submodule.mem_bot] at h1
  have h2 := congrArg (lift ℤ (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) h1
  simp at h2

theorem top_not_isBraidedHopfIdeal :
    ¬ IsBraidedHopfIdeal (0 : ℤ ⊗[ℤ] ℤ →ₗ[ℤ] ℤ ⊗[ℤ] ℤ) (⊤ : Submodule ℤ (TensorAlgebra ℤ ℤ)) := by
  intro h
  have h1 := h.le_ker_counit (Submodule.mem_top : (1 : TensorAlgebra ℤ ℤ) ∈ ⊤)
  simp at h1

end

end Sol

theorem solution : GivenExample.target :=
  ⟨⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, -LinearMap.id, Sol.Iex ℤ ℤ,
      inferInstance, inferInstance, Sol.Iex_ne_bot, Sol.Iex_isBraidedHopfIdeal⟩,
    ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, 0, ⊤,
      inferInstance, inferInstance, Sol.top_not_isBraidedHopfIdeal⟩⟩

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for
`IsBraidedHopfIdeal`, read off its proof term and written out; Lean checks it. -/
theorem example_IsBraidedHopfIdeal : TensorAlgebra.IsBraidedHopfIdeal (-LinearMap.id) (GivenExample.Sol.Iex ℤ ℤ) :=
  GivenExample.Sol.Iex_isBraidedHopfIdeal

end Given_0cf862ec

namespace Given_47bed868

namespace GivenExample

def target : Prop :=
    (∃ (k : Type)
      (H : Type)
      (V : Type)
      (inst3 : CommRing.{0} k)
      (inst4 : Ring.{0} H)
      (inst5 : HopfAlgebra.{0, 0} k H)
      (inst6 : AddCommGroup.{0} V)
      (inst7 : _root_.Module.{0, 0} k V)
      (Y : YetterDrinfeldModule.{0, 0, 0} k H V)
      (I : Submodule.{0, 0} k (TensorAlgebra.{0, 0} k V)),
      Nontrivial.{0} k ∧
      Nontrivial.{0} H ∧
      Nontrivial.{0} V ∧
      (¬ Function.Bijective (algebraMap k H)) ∧
      (∃ (v : V), (∃ (h : H), Y.act h v ≠ Coalgebra.counit (R := k) h • v) ∧ Y.coact v ≠ TensorProduct.tmul k (1 : H) v) ∧
      I ≠ ⊥ ∧
      YetterDrinfeldModule.IsTensorAlgebraHopfIdeal.{0, 0, 0} Y I) ∧
    (∃ (k : Type)
      (H : Type)
      (V : Type)
      (inst3 : CommRing.{0} k)
      (inst4 : Ring.{0} H)
      (inst5 : HopfAlgebra.{0, 0} k H)
      (inst6 : AddCommGroup.{0} V)
      (inst7 : _root_.Module.{0, 0} k V)
      (Y : YetterDrinfeldModule.{0, 0, 0} k H V)
      (I : Submodule.{0, 0} k (TensorAlgebra.{0, 0} k V)),
      Nontrivial.{0} k ∧
      Nontrivial.{0} H ∧
      Nontrivial.{0} V ∧
      ¬ (YetterDrinfeldModule.IsTensorAlgebraHopfIdeal.{0, 0, 0} Y I))

end GivenExample

namespace GivenExample
namespace Sol

open TensorProduct TensorAlgebra Coalgebra

noncomputable section

section General

variable {k : Type} [CommRing k] {V : Type} [AddCommGroup V] [Module k V]

/-- The degree one part. -/
abbrev T1 (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] :
    Submodule k (TensorAlgebra k V) :=
  LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V)

/-- The ideal of elements of degree at least two. -/
def I2 (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] :
    Submodule k (TensorAlgebra k V) :=
  ⨆ n : ℕ, T1 k V ^ (n + 2)

lemma mem_I2_of_mem_pow {n : ℕ} {x : TensorAlgebra k V} (hx : x ∈ T1 k V ^ (n + 2)) :
    x ∈ I2 k V :=
  Submodule.mem_iSup_of_mem n hx

lemma I2_induction {motive : TensorAlgebra k V → Prop} {x : TensorAlgebra k V}
    (hx : x ∈ I2 k V) (h1 : ∀ (n : ℕ), ∀ y ∈ T1 k V ^ (n + 2), motive y) (h0 : motive 0)
    (hadd : ∀ y z, motive y → motive z → motive (y + z)) : motive x :=
  Submodule.iSup_induction (motive := motive) _ hx h1 h0 hadd

lemma I2_mul_mem_left (a : TensorAlgebra k V) : ∀ x ∈ I2 k V, a * x ∈ I2 k V := by
  induction a using TensorAlgebra.induction with
  | algebraMap r =>
    intro x hx
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ r hx
  | ι v =>
    intro x hx
    refine I2_induction (motive := fun x => ι k v * x ∈ I2 k V) hx ?_ ?_ ?_
    · intro n y hy
      refine mem_I2_of_mem_pow (n := n + 1) ?_
      rw [pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) hy
    · rw [mul_zero]; exact zero_mem _
    · intro y z hy hz
      rw [mul_add]
      exact add_mem hy hz
  | mul a b ha hb =>
    intro x hx
    rw [mul_assoc]
    exact ha _ (hb _ hx)
  | add a b ha hb =>
    intro x hx
    rw [add_mul]
    exact add_mem (ha _ hx) (hb _ hx)

lemma I2_mul_mem_right (a : TensorAlgebra k V) : ∀ x ∈ I2 k V, x * a ∈ I2 k V := by
  induction a using TensorAlgebra.induction with
  | algebraMap r =>
    intro x hx
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r hx
  | ι v =>
    intro x hx
    refine I2_induction (motive := fun x => x * ι k v ∈ I2 k V) hx ?_ ?_ ?_
    · intro n y hy
      refine mem_I2_of_mem_pow (n := n + 1) ?_
      rw [pow_succ]
      exact Submodule.mul_mem_mul hy (LinearMap.mem_range_self _ v)
    · rw [zero_mul]; exact zero_mem _
    · intro y z hy hz
      rw [add_mul]
      exact add_mem hy hz
  | mul a b ha hb =>
    intro x hx
    rw [← mul_assoc]
    exact hb _ (ha _ hx)
  | add a b ha hb =>
    intro x hx
    rw [mul_add]
    exact add_mem (ha _ hx) (hb _ hx)

lemma I2_proj_mem (n : ℕ) (x : TensorAlgebra k V) (hx : x ∈ I2 k V) :
    GradedAlgebra.proj (LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ ·) n x ∈ I2 k V := by
  refine I2_induction (motive := fun x => GradedAlgebra.proj
    (LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ ·) n x ∈ I2 k V) hx ?_ ?_ ?_
  · intro m y hy
    rw [GradedAlgebra.proj_apply]
    by_cases h : m + 2 = n
    · subst h
      rw [DirectSum.decompose_of_mem_same _ hy]
      exact mem_I2_of_mem_pow hy
    · rw [DirectSum.decompose_of_mem_ne _ hy h]
      exact zero_mem _
  · rw [map_zero]; exact zero_mem _
  · intro y z hy hz
    rw [map_add]
    exact add_mem hy hz

lemma I2_le_ker_counit :
    I2 k V ≤ LinearMap.ker (algebraMapInv : TensorAlgebra k V →ₐ[k] k).toLinearMap := by
  intro x hx
  rw [LinearMap.mem_ker]
  refine I2_induction
    (motive := fun x => (algebraMapInv : TensorAlgebra k V →ₐ[k] k).toLinearMap x = 0) hx ?_ ?_ ?_
  · intro n y hy
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · rintro _ ⟨v, rfl⟩ z _
      simp [algebraMapInv]
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]
  · rw [map_zero]
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]

lemma ιInv_ι_mul_ι_mul (u v : V) (w : TensorAlgebra k V) :
    (ιInv : TensorAlgebra k V →ₗ[k] V) (ι k u * (ι k v * w)) = 0 := by
  let _ : Module kᵐᵒᵖ V := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
  have : IsCentralScalar k V := ⟨fun r m => rfl⟩
  show TrivSqZeroExt.snd (toTrivSqZeroExt (ι k u * (ι k v * w))) = 0
  rw [← mul_assoc, map_mul, map_mul, toTrivSqZeroExt_ι, toTrivSqZeroExt_ι,
    TrivSqZeroExt.inr_mul_inr, zero_mul]
  rfl

lemma I2_le_ker_ιInv : I2 k V ≤ LinearMap.ker (ιInv : TensorAlgebra k V →ₗ[k] V) := by
  intro x hx
  rw [LinearMap.mem_ker]
  refine I2_induction
    (motive := fun x => (ιInv : TensorAlgebra k V →ₗ[k] V) x = 0) hx ?_ ?_ ?_
  · intro n y hy
    rw [pow_succ', pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · rintro _ ⟨u, rfl⟩ z hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · rintro _ ⟨v, rfl⟩ w _
        exact ιInv_ι_mul_ι_mul u v w
      · intro a b ha hb
        rw [mul_add, map_add, ha, hb, add_zero]
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]
  · rw [map_zero]
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]

end General

section YD

variable {k : Type} [CommRing k] {H : Type} [Ring H] [HopfAlgebra k H] {V : Type}
  [AddCommGroup V] [Module k V] (Y : YetterDrinfeldModule k H V)

/-- The algebra map underlying `tensorAlgebraAct`. -/
def actHom : TensorAlgebra k V →ₐ[k] WithConv (H →ₗ[k] TensorAlgebra k V) :=
  TensorAlgebra.lift k ((WithConv.linearEquiv k (H →ₗ[k] TensorAlgebra k V)).symm.toLinearMap ∘ₗ
      (Y.act.toLinearMap.flip.compr₂ (TensorAlgebra.ι k)))

lemma tensorAlgebraAct_apply (h : H) (x : TensorAlgebra k V) :
    Y.tensorAlgebraAct h x = (actHom Y x).ofConv h := rfl

lemma actHom_ι (v : V) (h : H) : (actHom Y (ι k v)).ofConv h = ι k (Y.act h v) := by
  simp [actHom]

lemma actHom_algebraMap (r : k) (h : H) :
    (actHom Y (algebraMap k (TensorAlgebra k V) r)).ofConv h =
      r • algebraMap k (TensorAlgebra k V) (counit h) := by
  rw [AlgHom.commutes]
  rfl

lemma actHom_mul (x y : TensorAlgebra k V) (h : H) :
    (actHom Y (x * y)).ofConv h = LinearMap.mul' k (TensorAlgebra k V)
      (TensorProduct.map (actHom Y x).ofConv (actHom Y y).ofConv (comul h)) := by
  rw [map_mul]
  rfl

lemma mul'_map_mem {M N : Submodule k (TensorAlgebra k V)} (f g : H →ₗ[k] TensorAlgebra k V)
    (hf : ∀ h, f h ∈ M) (hg : ∀ h, g h ∈ N) (t : H ⊗[k] H) :
    LinearMap.mul' k (TensorAlgebra k V) (TensorProduct.map f g t) ∈ M * N := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | tmul a b =>
    rw [map_tmul, LinearMap.mul'_apply]
    exact Submodule.mul_mem_mul (hf a) (hg b)
  | add x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy

lemma act_pow_mem {n : ℕ} {x : TensorAlgebra k V} (hx : x ∈ T1 k V ^ n) :
    ∀ h : H, Y.tensorAlgebraAct h x ∈ T1 k V ^ n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    intro h
    rw [tensorAlgebraAct_apply, actHom_algebraMap, pow_zero]
    exact Submodule.smul_mem _ _ (Submodule.algebraMap_mem _)
  | add x y i hx hy ihx ihy =>
    intro h
    rw [map_add]
    exact add_mem (ihx h) (ihy h)
  | mem_mul m hm i x hx ih =>
    intro h
    obtain ⟨v, rfl⟩ := hm
    rw [tensorAlgebraAct_apply, actHom_mul, pow_succ']
    refine mul'_map_mem _ _ ?_ ?_ _
    · intro h'
      rw [actHom_ι]
      exact LinearMap.mem_range_self _ _
    · intro h'
      exact ih h'

lemma act_mem_I2 (h : H) (x : TensorAlgebra k V) (hx : x ∈ I2 k V) :
    Y.tensorAlgebraAct h x ∈ I2 k V := by
  refine I2_induction (motive := fun x => Y.tensorAlgebraAct h x ∈ I2 k V) hx ?_ ?_ ?_
  · intro n y hy
    exact mem_I2_of_mem_pow (act_pow_mem Y hy h)
  · rw [map_zero]; exact zero_mem _
  · intro y z hy hz
    rw [map_add]
    exact add_mem hy hz

lemma coact_pow (g : H) (hco : ∀ v, Y.coact v = g ⊗ₜ[k] v) {n : ℕ} {x : TensorAlgebra k V}
    (hx : x ∈ T1 k V ^ n) : Y.tensorAlgebraCoact x = (g ^ n) ⊗ₜ[k] x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, pow_zero, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
  | add x y i hx hy ihx ihy => rw [map_add, ihx, ihy, tmul_add]
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    have h1 : Y.tensorAlgebraCoact (ι k v) = g ⊗ₜ[k] ι k v := by
      simp [YetterDrinfeldModule.tensorAlgebraCoact, hco]
    rw [map_mul, ih, h1, Algebra.TensorProduct.tmul_mul_tmul, pow_succ']

lemma coact_mem_I2 (g : H) (hco : ∀ v, Y.coact v = g ⊗ₜ[k] v) (x : TensorAlgebra k V)
    (hx : x ∈ I2 k V) :
    Y.tensorAlgebraCoact x ∈ LinearMap.range ((I2 k V).subtype.lTensor H) := by
  refine I2_induction (motive := fun x => Y.tensorAlgebraCoact x ∈
    LinearMap.range ((I2 k V).subtype.lTensor H)) hx ?_ ?_ ?_
  · intro n y hy
    rw [coact_pow Y g hco hy]
    exact ⟨(g ^ (n + 2)) ⊗ₜ[k] ⟨y, mem_I2_of_mem_pow hy⟩, rfl⟩
  · rw [map_zero]; exact zero_mem _
  · intro y z hy hz
    rw [map_add]
    exact add_mem hy hz

end YD

section Comul

variable {k : Type} [CommRing k] {V : Type} [AddCommGroup V] [Module k V]

def sgn (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] :
    TensorAlgebra k V →ₐ[k] TensorAlgebra k V :=
  TensorAlgebra.lift k (-(ι k))

lemma sgn_ι (v : V) : sgn k V (ι k v) = -ι k v := by
  simp [sgn]

lemma sgn_pow_mem {n : ℕ} {x : TensorAlgebra k V} (hx : x ∈ T1 k V ^ n) :
    sgn k V x ∈ T1 k V ^ n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, pow_zero]
    exact Submodule.algebraMap_mem _
  | add x y i hx hy ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, sgn_ι, pow_succ']
    exact Submodule.mul_mem_mul (neg_mem (LinearMap.mem_range_self _ v)) ih

lemma sgn_mem_I2 {x : TensorAlgebra k V} (hx : x ∈ I2 k V) : sgn k V x ∈ I2 k V := by
  refine I2_induction (motive := fun x => sgn k V x ∈ I2 k V) hx ?_ ?_ ?_
  · intro n y hy
    exact mem_I2_of_mem_pow (sgn_pow_mem hy)
  · rw [map_zero]; exact zero_mem _
  · intro y z hy hz
    rw [map_add]
    exact add_mem hy hz

variable (c : V ⊗[k] V →ₗ[k] V ⊗[k] V)

/-- The algebra map underlying `braidingLeft`. -/
def RHom : TensorAlgebra k V →ₐ[k] (Module.End k (TensorAlgebra k V ⊗[k] V))ᵐᵒᵖ :=
  lift k ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ (TensorProduct.curry
      ((LinearMap.mul' k (TensorAlgebra k V)).rTensor V ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) (TensorAlgebra k V) V).symm.toLinearMap ∘ₗ
        ((ι k).rTensor V ∘ₗ c).lTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) V V).toLinearMap)).flip)

lemma braidingLeft_apply (v : V) (x : TensorAlgebra k V) :
    braidingLeft c (v ⊗ₜ[k] x) = (RHom c x).unop (1 ⊗ₜ[k] v) := rfl

variable {c}

lemma RHom_apply (hc : ∀ u v : V, c (u ⊗ₜ[k] v) = -(v ⊗ₜ[k] u)) (x : TensorAlgebra k V) :
    ∀ (a : TensorAlgebra k V) (v : V),
      (RHom c x).unop (a ⊗ₜ[k] v) = (a * sgn k V x) ⊗ₜ[k] v := by
  induction x using TensorAlgebra.induction with
  | algebraMap r =>
    intro a v
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, MulOpposite.unop_smul, MulOpposite.unop_one,
      LinearMap.smul_apply, Module.End.one_apply, mul_smul_comm, mul_one, smul_tmul']
  | ι u =>
    intro a v
    simp [RHom, hc, sgn_ι, tmul_neg, neg_tmul]
  | mul x y hx hy =>
    intro a v
    rw [map_mul, map_mul, MulOpposite.unop_mul, Module.End.mul_apply, hx, hy, mul_assoc]
  | add x y hx hy =>
    intro a v
    rw [map_add, map_add, MulOpposite.unop_add, LinearMap.add_apply, hx, hy, mul_add, add_tmul]

variable (c)

/-- The algebra map underlying `braidedComul`. -/
def LHom : TensorAlgebra k V →ₐ[k] Module.End k (TensorAlgebra k V ⊗[k] TensorAlgebra k V) :=
  lift k (TensorProduct.curry
    ((LinearMap.mul' k (TensorAlgebra k V) ∘ₗ map (ι k) LinearMap.id).rTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k V (TensorAlgebra k V) (TensorAlgebra k V)).symm.toLinearMap +
      (LinearMap.mul' k (TensorAlgebra k V) ∘ₗ map (ι k) LinearMap.id).lTensor
          (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) V (TensorAlgebra k V)).toLinearMap ∘ₗ
        (braidingLeft c).rTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k V (TensorAlgebra k V) (TensorAlgebra k V)).symm.toLinearMap))

lemma braidedComul_apply (x : TensorAlgebra k V) :
    braidedComul c x = LHom c x (1 ⊗ₜ[k] 1) := rfl

variable {c}

lemma LHom_ι_apply (hc : ∀ u v : V, c (u ⊗ₜ[k] v) = -(v ⊗ₜ[k] u)) (v : V)
    (a b : TensorAlgebra k V) :
    LHom c (ι k v) (a ⊗ₜ[k] b) = (ι k v * a) ⊗ₜ[k] b + sgn k V a ⊗ₜ[k] (ι k v * b) := by
  simp [LHom, braidingLeft_apply, RHom_apply hc]

/-- The submodule `I ⊗ T + T ⊗ I`. -/
def J2 (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] :
    Submodule k (TensorAlgebra k V ⊗[k] TensorAlgebra k V) :=
  LinearMap.range ((I2 k V).subtype.rTensor (TensorAlgebra k V)) ⊔
    LinearMap.range ((I2 k V).subtype.lTensor (TensorAlgebra k V))

lemma tmul_mem_J2_left {a : TensorAlgebra k V} (b : TensorAlgebra k V) (ha : a ∈ I2 k V) :
    a ⊗ₜ[k] b ∈ J2 k V :=
  Submodule.mem_sup_left ⟨(⟨a, ha⟩ : I2 k V) ⊗ₜ[k] b, rfl⟩

lemma tmul_mem_J2_right (a : TensorAlgebra k V) {b : TensorAlgebra k V} (hb : b ∈ I2 k V) :
    a ⊗ₜ[k] b ∈ J2 k V :=
  Submodule.mem_sup_right ⟨a ⊗ₜ[k] (⟨b, hb⟩ : I2 k V), rfl⟩

lemma LHom_ι_mem_J2 (hc : ∀ u v : V, c (u ⊗ₜ[k] v) = -(v ⊗ₜ[k] u)) (v : V)
    {z : TensorAlgebra k V ⊗[k] TensorAlgebra k V} (hz : z ∈ J2 k V) :
    LHom c (ι k v) z ∈ J2 k V := by
  obtain ⟨z1, ⟨w1, rfl⟩, z2, ⟨w2, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
  clear hz
  rw [map_add]
  refine add_mem ?_ ?_
  · induction w1 using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, LHom_ι_apply hc]
      exact add_mem (tmul_mem_J2_left _ (I2_mul_mem_left _ _ a.2))
        (tmul_mem_J2_left _ (sgn_mem_I2 a.2))
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
  · induction w2 using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, LHom_ι_apply hc]
      exact add_mem (tmul_mem_J2_right _ b.2)
        (tmul_mem_J2_right _ (I2_mul_mem_left _ _ b.2))
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy

lemma comul_pow_mem (hc : ∀ u v : V, c (u ⊗ₜ[k] v) = -(v ⊗ₜ[k] u))
    (hsymm : ∀ u v : V, u ⊗ₜ[k] v = v ⊗ₜ[k] u) {n : ℕ} {x : TensorAlgebra k V}
    (hx : x ∈ T1 k V ^ n) : 2 ≤ n → LHom c x (1 ⊗ₜ[k] 1) ∈ J2 k V := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    intro h
    omega
  | add x y i hx hy ihx ihy =>
    intro h
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ihx h) (ihy h)
  | mem_mul m hm i x hx ih =>
    intro h
    obtain ⟨u, rfl⟩ := hm
    rw [map_mul, Module.End.mul_apply]
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · have hi : i = 1 := by omega
      subst hi
      rw [pow_one] at hx
      obtain ⟨v, rfl⟩ := hx
      have h3 : (ι k v) ⊗ₜ[k] (ι k u) = (ι k u) ⊗ₜ[k] (ι k v) := by
        have h4 := congrArg (TensorProduct.map (ι k) (ι k)) (hsymm v u)
        rwa [map_tmul, map_tmul] at h4
      have h5 : ι k u * ι k v ∈ I2 k V := by
        refine mem_I2_of_mem_pow (n := 0) ?_
        rw [zero_add, pow_two]
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ u) (LinearMap.mem_range_self _ v)
      have h6 : LHom c (ι k u) (LHom c (ι k v) (1 ⊗ₜ[k] 1)) =
          (ι k u * ι k v) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] (ι k u * ι k v) := by
        rw [LHom_ι_apply hc, map_add, LHom_ι_apply hc, LHom_ι_apply hc]
        simp only [mul_one, map_one, sgn_ι, neg_tmul, h3]
        abel
      rw [h6]
      exact add_mem (tmul_mem_J2_left _ h5) (tmul_mem_J2_right _ h5)
    · exact LHom_ι_mem_J2 hc u (ih h2)

lemma comul_mem_I2 (hc : ∀ u v : V, c (u ⊗ₜ[k] v) = -(v ⊗ₜ[k] u))
    (hsymm : ∀ u v : V, u ⊗ₜ[k] v = v ⊗ₜ[k] u) (x : TensorAlgebra k V) (hx : x ∈ I2 k V) :
    braidedComul c x ∈ J2 k V := by
  refine I2_induction (motive := fun x => braidedComul c x ∈ J2 k V) hx ?_ ?_ ?_
  · intro n y hy
    rw [braidedComul_apply]
    exact comul_pow_mem hc hsymm hy (by omega)
  · rw [map_zero]; exact zero_mem _
  · intro y z hy hz
    rw [map_add]
    exact add_mem hy hz

end Comul

section Main

variable {k : Type} [CommRing k] {H : Type} [Ring H] [HopfAlgebra k H] {V : Type}
  [AddCommGroup V] [Module k V] (Y : YetterDrinfeldModule k H V)

lemma braiding_apply (g : H) (hco : ∀ v, Y.coact v = g ⊗ₜ[k] v) (hact : ∀ v, Y.act g v = -v)
    (u v : V) : Y.braiding Y (u ⊗ₜ[k] v) = -(v ⊗ₜ[k] u) := by
  simp [YetterDrinfeldModule.braiding, hco, hact, neg_tmul]

theorem isHopfIdeal_I2 (g : H) (hco : ∀ v, Y.coact v = g ⊗ₜ[k] v) (hact : ∀ v, Y.act g v = -v)
    (hsymm : ∀ u v : V, u ⊗ₜ[k] v = v ⊗ₜ[k] u) : Y.IsTensorAlgebraHopfIdeal (I2 k V) where
  mul_mem_left := I2_mul_mem_left
  mul_mem_right := fun a x hx => I2_mul_mem_right a x hx
  proj_mem := I2_proj_mem
  le_ker_counit := I2_le_ker_counit
  le_ker_ιInv := I2_le_ker_ιInv
  comul_mem := comul_mem_I2 (braiding_apply Y g hco hact) hsymm
  act_mem := act_mem_I2 Y
  coact_mem := coact_mem_I2 Y g hco

end Main

section Example

variable {k : Type} [CommRing k] {G : Type} [CommGroup G] (g : G) (χ : G →* k)

/-- The character as an algebra map. -/
def chi : MonoidAlgebra k G →ₐ[k] k := MonoidAlgebra.lift k k G χ

lemma chi_single (a : G) (r : k) : chi χ (MonoidAlgebra.single a r) = r * χ a := by
  simp [chi]

/-- The one-dimensional Yetter-Drinfeld module. -/
def exY : YetterDrinfeldModule k (MonoidAlgebra k G) k where
  coact := TensorProduct.mk k (MonoidAlgebra k G) k (MonoidAlgebra.single g 1)
  coassoc := by
    ext
    simp
  counit_coact := by
    ext
    simp
  act := (Algebra.ofId k (Module.End k k)).comp (chi χ)
  coact_act := by
    ext a
    simp

lemma exY_coact (v : k) : (exY g χ).coact v = MonoidAlgebra.single g 1 ⊗ₜ[k] v := rfl

lemma exY_act (h : MonoidAlgebra k G) (v : k) : (exY g χ).act h v = chi χ h * v := by
  simp [exY]

lemma tmul_comm_self (u v : k) : u ⊗ₜ[k] v = v ⊗ₜ[k] u := by
  have h : ∀ a b : k, a ⊗ₜ[k] b = (b * a) ⊗ₜ[k] (1 : k) := by
    intro a b
    rw [← smul_eq_mul, smul_tmul, smul_eq_mul, mul_one]
  rw [h u v, h v u, mul_comm]

lemma I2_ne_bot [Nontrivial k] : I2 k k ≠ ⊥ := by
  intro h
  have h1 : ι k (1 : k) * ι k (1 : k) ∈ I2 k k := by
    refine mem_I2_of_mem_pow (n := 0) ?_
    rw [zero_add, pow_two]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  rw [h, Submodule.mem_bot] at h1
  have h2 := congrArg (TensorAlgebra.lift k (LinearMap.id : k →ₗ[k] k)) h1
  rw [map_mul, lift_ι_apply, LinearMap.id_apply, mul_one, map_zero] at h2
  exact one_ne_zero h2

lemma not_bijective (h1 : χ g ≠ 1) :
    ¬ Function.Bijective (algebraMap k (MonoidAlgebra k G)) := by
  intro hb
  obtain ⟨r, hr⟩ := hb.2 (MonoidAlgebra.single g 1)
  have e1 : r = χ g := by
    have h2 := congrArg (chi χ) hr
    rwa [AlgHom.commutes, chi_single, one_mul] at h2
  have e2 : r = 1 := by
    have h2 := congrArg (chi (1 : G →* k)) hr
    rwa [AlgHom.commutes, chi_single, one_mul] at h2
  exact h1 (e1.symm.trans e2)

lemma moved (h1 : χ g ≠ 1) :
    ∃ v : k, (∃ h : MonoidAlgebra k G, (exY g χ).act h v ≠ Coalgebra.counit (R := k) h • v) ∧
      (exY g χ).coact v ≠ TensorProduct.tmul k (1 : MonoidAlgebra k G) v := by
  refine ⟨1, ⟨MonoidAlgebra.single g 1, ?_⟩, ?_⟩
  · rw [exY_act, chi_single]
    simpa using h1
  · intro h
    rw [exY_coact] at h
    have h2 := congrArg ((TensorProduct.lid k k).toLinearMap ∘ₗ (chi χ).toLinearMap.rTensor k) h
    simp [chi_single] at h2
    exact h1 h2

end Example

end

end Sol

theorem solution : GivenExample.target := by
  have hχ : (Units.coeHom ℤ) (-1 : ℤˣ) ≠ 1 := by decide
  unfold GivenExample.target
  refine ⟨⟨ℤ, MonoidAlgebra ℤ ℤˣ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Sol.exY (-1 : ℤˣ) (Units.coeHom ℤ), Sol.I2 ℤ ℤ, inferInstance, inferInstance,
    inferInstance, Sol.not_bijective _ _ hχ, Sol.moved _ _ hχ, Sol.I2_ne_bot, ?_⟩,
    ⟨ℤ, MonoidAlgebra ℤ ℤˣ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Sol.exY (-1 : ℤˣ) (Units.coeHom ℤ), ⊤, inferInstance, inferInstance,
    inferInstance, ?_⟩⟩
  · refine Sol.isHopfIdeal_I2 _ (MonoidAlgebra.single (-1 : ℤˣ) 1) (Sol.exY_coact _ _) ?_
      Sol.tmul_comm_self
    intro v
    rw [Sol.exY_act, Sol.chi_single]
    simp
  · intro h
    have h1 := h.le_ker_counit (Submodule.mem_top : (1 : TensorAlgebra ℤ ℤ) ∈ ⊤)
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_one] at h1
    exact one_ne_zero h1

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for
`IsTensorAlgebraHopfIdeal`, read off its proof term and written out; Lean checks it. -/
theorem example_IsTensorAlgebraHopfIdeal : type_of% (And.right (And.right (And.right (And.right (And.right (And.right (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (And.left (GivenExample.solution)))))))))))))))))) :=
  And.right (And.right (And.right (And.right (And.right (And.right (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (And.left (GivenExample.solution)))))))))))))))))

end Given_47bed868

noncomputable section

open Coalgebra TensorProduct TensorAlgebra

namespace NicholsSanity

section QuantumInteger

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- On `n : ℕ`, `balancedInt q n = Σ_{i<n} q^{n−1−2i}` (the sign is `1`). -/
theorem balancedInt_natCast (n : ℕ) :
    balancedInt q n = ∑ i ∈ Finset.range n, ((q ^ ((n : ℤ) - 1 - 2 * i) : Rˣ) : R) := by
  rcases n with _ | n
  · simp only [balancedInt, Nat.cast_zero, Int.sign_zero, Int.cast_zero, zero_mul,
      Finset.range_zero, Finset.sum_empty]
  · rw [balancedInt, Int.natAbs_natCast,
      show ((n + 1 : ℕ) : ℤ).sign = 1 from Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul]

/-- `[1]_q = 1`.
Catalogue: rt-not-quantum-integer. -/
theorem balancedInt_one : balancedInt q 1 = 1 :=
  (balancedInt_natCast q 1).trans (by simp)

/-- `[2]_q = q + q⁻¹` (symmetric, not `1 + q`).
Catalogue: rt-not-quantum-integer. -/
theorem balancedInt_two : balancedInt q 2 = q + ((q⁻¹ : Rˣ) : R) :=
  (balancedInt_natCast q 2).trans (by norm_num [Finset.sum_range_succ])

/-- Characterisation: `(q − q⁻¹)[n]_q = q^n − q^{−n}` for every `n : ℕ`.
Catalogue: rt-not-quantum-integer. -/
theorem sub_inv_mul_balancedInt (n : ℕ) :
    ((q : R) - ((q⁻¹ : Rˣ) : R)) * balancedInt q n =
      ((q ^ (n : ℤ) : Rˣ) : R) - ((q ^ (-(n : ℤ)) : Rˣ) : R) := by
  have h : ∀ i : ℕ, ((q : R) - ((q⁻¹ : Rˣ) : R)) * ((q ^ ((n : ℤ) - 1 - 2 * i) : Rˣ) : R) =
      ((q ^ ((n : ℤ) - 2 * (i : ℤ)) : Rˣ) : R) -
        ((q ^ ((n : ℤ) - 2 * ((i + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
    intro i
    rw [sub_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_one_add, ← zpow_neg_one, ← zpow_add,
      show (1 : ℤ) + ((n : ℤ) - 1 - 2 * i) = (n : ℤ) - 2 * (i : ℤ) by ring,
      show (-1 : ℤ) + ((n : ℤ) - 1 - 2 * i) = (n : ℤ) - 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
  rw [balancedInt_natCast, Finset.mul_sum, Finset.sum_congr rfl (fun i _ => h i),
    Finset.sum_range_sub' (fun i : ℕ => ((q ^ ((n : ℤ) - 2 * (i : ℤ)) : Rˣ) : R))]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  rw [show (n : ℤ) - 2 * (n : ℤ) = -(n : ℤ) by ring]

/-- Degenerate case `q = 1`: `[n]_1 = n`.
Catalogue: rt-not-quantum-integer. -/
theorem balancedInt_one_left (n : ℕ) : balancedInt (1 : Rˣ) n = n := by
  simp [balancedInt_natCast]

end QuantumInteger

section TensorAlgebra

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Degenerate case: `c_{V,T(V)}(v ⊗ 1) = 1 ⊗ v`.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
theorem braidingLeft_one (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (v : V) :
    braidingLeft c (v ⊗ₜ 1) = 1 ⊗ₜ v := by
  simp [braidingLeft, MulOpposite.coe_opLinearEquiv_symm]

/-- Characterisation: on generators `c_{V,T(V)}` is `c`, `c_{V,T(V)}(v ⊗ w) = v' ⊗ w'` when
`c(v ⊗ w) = v' ⊗ w'`.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
theorem braidingLeft_ι_of_eq (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) {v w v' w' : V}
    (hc : c (v ⊗ₜ w) = v' ⊗ₜ w') : braidingLeft c (v ⊗ₜ ι k w) = ι k v' ⊗ₜ w' := by
  simp [braidingLeft, hc, MulOpposite.coe_opLinearEquiv_symm, MulOpposite.coe_opLinearEquiv]

/-- Characterisation (hexagon, order of composition): for the flip,
`c_{V,T(V)}(v ⊗ wu) = wu ⊗ v` (not `uw ⊗ v`).
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
theorem braidingLeft_comm_ι_mul_ι (v w u : V) :
    braidingLeft (TensorProduct.comm k V V).toLinearMap (v ⊗ₜ (ι k w * ι k u)) =
      (ι k w * ι k u) ⊗ₜ v := by
  simp [braidingLeft, MulOpposite.coe_opLinearEquiv_symm, MulOpposite.coe_opLinearEquiv]

/-- Degenerate case: `Δ(1) = 1 ⊗ 1`.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
theorem braidedComul_one (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    braidedComul c 1 = (1 : TensorAlgebra k V) ⊗ₜ 1 := by
  simp [braidedComul]

/-- Characterisation: elements of `V` are primitive, `Δ(v) = v ⊗ 1 + 1 ⊗ v`.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
theorem braidedComul_ι (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (v : V) :
    braidedComul c (ι k v) = ι k v ⊗ₜ 1 + 1 ⊗ₜ ι k v := by
  simp [braidedComul, braidingLeft_one]

/-- Test (the source's example): `Δ(xy) = xy ⊗ 1 + c(x ⊗ y) + x ⊗ y + 1 ⊗ xy`, here when
`c(x ⊗ y) = x' ⊗ y'`.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
theorem braidedComul_ι_mul_ι_of_eq (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) {x y x' y' : V}
    (hc : c (x ⊗ₜ y) = x' ⊗ₜ y') :
    braidedComul c (ι k x * ι k y) =
      (ι k x * ι k y) ⊗ₜ 1 + ι k x' ⊗ₜ ι k y' + ι k x ⊗ₜ ι k y + 1 ⊗ₜ (ι k x * ι k y) := by
  simp [braidedComul, braidingLeft_one, braidingLeft_ι_of_eq c hc, TensorProduct.tmul_add,
    add_assoc]
  abel

variable {H : Type*} [Ring H] [HopfAlgebra k H] (Y : YetterDrinfeldModule k H V)

/-- Characterisation: the action of `H` on `T(V)` extends that on `V`, `h·ι(v) = ι(h·v)`.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
theorem tensorAlgebraAct_ι (h : H) (v : V) :
    Y.tensorAlgebraAct h (ι k v) = ι k (Y.act h v) := by
  simp [YetterDrinfeldModule.tensorAlgebraAct]

/-- Characterisation: `T(V)` is a module algebra, `h·1 = ε(h)1`.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
theorem tensorAlgebraAct_one (h : H) :
    Y.tensorAlgebraAct h 1 = algebraMap k (TensorAlgebra k V) (counit (R := k) h) := by
  simp [YetterDrinfeldModule.tensorAlgebraAct]

/-- Characterisation: a group-like `g` acts by algebra maps, `g·(xy) = (g·x)(g·y)`.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
theorem tensorAlgebraAct_mul_of_comul (g : H) (hg : comul (R := k) g = g ⊗ₜ g)
    (x y : TensorAlgebra k V) :
    Y.tensorAlgebraAct g (x * y) = Y.tensorAlgebraAct g x * Y.tensorAlgebraAct g y := by
  simp [YetterDrinfeldModule.tensorAlgebraAct, hg]

/-- Characterisation: the coaction of `T(V)` extends that of `V`.
Catalogue: rt-con-braided-hopf-algebra-structure-tensor-algebra-yetter-drinfel. -/
theorem tensorAlgebraCoact_ι (v : V) :
    Y.tensorAlgebraCoact (ι k v) = (ι k).lTensor H (Y.coact v) := by
  simp [YetterDrinfeldModule.tensorAlgebraCoact]

/-- `xy` (`x, y ∈ V`) has no degree-one component. -/
theorem ιInv_ι_mul_ι (x y : V) : (ιInv : TensorAlgebra k V →ₗ[k] V) (ι k x * ι k y) = 0 := by
  simp [ιInv]

/-- Degenerate case: the zero ideal is in `S`.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem isBraidedHopfIdeal_bot (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    IsBraidedHopfIdeal c (⊥ : Submodule k (TensorAlgebra k V)) where
  mul_mem_left a x hx := by rw [Submodule.mem_bot] at hx ⊢; simp [hx]
  mul_mem_right a x hx := by rw [Submodule.mem_bot] at hx ⊢; simp [hx]
  proj_mem n x hx := by rw [Submodule.mem_bot] at hx ⊢; simp [hx]
  le_ker_counit := bot_le
  le_ker_ιInv := bot_le
  comul_mem x hx := by rw [Submodule.mem_bot] at hx; simp [hx]

/-- Non-instance: `T(V)` itself is not in `S` (it contains `1`, of degree `0`).
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem not_isBraidedHopfIdeal_top [Nontrivial k] (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    ¬ IsBraidedHopfIdeal c (⊤ : Submodule k (TensorAlgebra k V)) := by
  intro h
  have h1 := h.le_ker_counit (Submodule.mem_top (x := (1 : TensorAlgebra k V)))
  simp at h1

/-- Characterisation: `I(V)` contains every ideal of `S` (it is the largest).
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem le_nicholsIdeal {c : V ⊗[k] V →ₗ[k] V ⊗[k] V} {I : Submodule k (TensorAlgebra k V)}
    (h : IsBraidedHopfIdeal c I) : I ≤ nicholsIdeal c :=
  le_sSup h

/-- Characterisation: `I(V)` has no component in degree `0`, `ε(I(V)) = 0`.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem nicholsIdeal_le_ker_counit (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    nicholsIdeal c ≤ LinearMap.ker (algebraMapInv : TensorAlgebra k V →ₐ[k] k).toLinearMap :=
  sSup_le fun _ h => h.le_ker_counit

/-- Characterisation: `I(V)` has no component in degree `1`.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem nicholsIdeal_le_ker_ιInv (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    nicholsIdeal c ≤ LinearMap.ker (ιInv : TensorAlgebra k V →ₗ[k] V) :=
  sSup_le fun _ h => h.le_ker_ιInv

/-- Characterisation: `B(V)` is augmented, `ε` factors through `T(V) → B(V)`.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem nicholsAlgebra_counit (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    ∃ f : NicholsAlgebra c →ₐ[k] k, f.comp (RingQuot.mkAlgHom k _) = algebraMapInv :=
  ⟨RingQuot.liftAlgHom k ⟨algebraMapInv, fun x y ⟨hx, hy⟩ => by
      rw [hy, map_zero]; exact LinearMap.mem_ker.mp (nicholsIdeal_le_ker_counit c hx)⟩,
    AlgHom.ext fun x => RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _⟩

/-- Characterisation: `B(V)(1) = V`, i.e. `V → B(V)` is injective.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem nicholsAlgebra_ι_injective (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    Function.Injective fun v : V => (RingQuot.mkAlgHom k _ (ι k v) : NicholsAlgebra c) := by
  let _ : Module kᵐᵒᵖ V := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
  have _ : IsCentralScalar k V := ⟨fun r m => rfl⟩
  have hfst : (TrivSqZeroExt.fstHom k k V).comp toTrivSqZeroExt =
      (algebraMapInv : TensorAlgebra k V →ₐ[k] k) :=
    hom_ext (LinearMap.ext fun v => by simp [algebraMapInv])
  have hw : ∀ ⦃x y : TensorAlgebra k V⦄, (x ∈ nicholsIdeal c ∧ y = 0) →
      toTrivSqZeroExt x = toTrivSqZeroExt (M := V) y := by
    rintro x y ⟨hx, rfl⟩
    rw [map_zero]
    refine TrivSqZeroExt.ext ?_ ?_
    · exact (congrArg (fun F : TensorAlgebra k V →ₐ[k] k => F x) hfst).trans
        (LinearMap.mem_ker.mp (nicholsIdeal_le_ker_counit c hx))
    · exact LinearMap.mem_ker.mp (nicholsIdeal_le_ker_ιInv c hx)
  intro v w hvw
  have := congrArg (RingQuot.liftAlgHom k ⟨toTrivSqZeroExt, hw⟩) hvw
  exact TrivSqZeroExt.inr_injective (by simpa [RingQuot.liftAlgHom_mkAlgHom_apply] using this)

/-- Characterisation: `S̃ ⊆ S` for the Yetter–Drinfeld braiding `c(v ⊗ w) = v₍₋₁₎·w ⊗ v₍₀₎`.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem isTensorAlgebraHopfIdeal_isBraidedHopfIdeal {I : Submodule k (TensorAlgebra k V)}
    (h : Y.IsTensorAlgebraHopfIdeal I) : IsBraidedHopfIdeal (Y.braiding Y) I :=
  h.toIsBraidedHopfIdeal

/-- Degenerate case: the zero ideal is in `S̃`.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem isTensorAlgebraHopfIdeal_bot : Y.IsTensorAlgebraHopfIdeal ⊥ where
  toIsBraidedHopfIdeal := isBraidedHopfIdeal_bot _
  act_mem h x hx := by rw [Submodule.mem_bot] at hx ⊢; simp [hx]
  coact_mem x hx := by rw [Submodule.mem_bot] at hx; simp [hx]

/-- Characterisation: `Ĩ(V)` contains every ideal of `S̃`.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem le_nicholsIdealYD {I : Submodule k (TensorAlgebra k V)}
    (h : Y.IsTensorAlgebraHopfIdeal I) : I ≤ Y.nicholsIdealYD :=
  le_sSup h

/-- Characterisation: `Ĩ(V) ⊆ I(V)`.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem nicholsIdealYD_le_nicholsIdeal : Y.nicholsIdealYD ≤ nicholsIdeal (Y.braiding Y) :=
  sSup_le fun _ h => le_sSup h.toIsBraidedHopfIdeal

end TensorAlgebra

/-- Non-instance: for `V = ℚ` with the flip (`T(V) = ℚ[X]`, `Δ(X²) = X² ⊗ 1 + 2X ⊗ X + 1 ⊗ X²`),
no ideal of `S` contains `X²`.
Catalogue: rt-con-classes-s-s-defining-ideals-t-largest-ideals-i. -/
theorem ι_mul_ι_not_mem_of_isBraidedHopfIdeal_comm (I : Submodule ℚ (TensorAlgebra ℚ ℚ))
    (h : IsBraidedHopfIdeal (TensorProduct.comm ℚ ℚ ℚ).toLinearMap I) :
    ι ℚ (1 : ℚ) * ι ℚ 1 ∉ I := by
  intro hx
  let Φ : TensorAlgebra ℚ ℚ ⊗[ℚ] TensorAlgebra ℚ ℚ →ₗ[ℚ] ℚ :=
    LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map ιInv ιInv
  have hI : ∀ x ∈ I, (ιInv : TensorAlgebra ℚ ℚ →ₗ[ℚ] ℚ) x = 0 :=
    fun x hx => LinearMap.mem_ker.mp (h.le_ker_ιInv hx)
  have hle : LinearMap.range (I.subtype.rTensor (TensorAlgebra ℚ ℚ)) ⊔
      LinearMap.range (I.subtype.lTensor (TensorAlgebra ℚ ℚ)) ≤ LinearMap.ker Φ := by
    refine sup_le ?_ ?_ <;> rw [LinearMap.range_le_ker_iff]
    · exact TensorProduct.ext' fun x y => by simp [Φ, hI _ x.2]
    · exact TensorProduct.ext' fun y x => by simp [Φ, hI _ x.2]
  have h0 := hle (h.comul_mem _ hx)
  rw [LinearMap.mem_ker, braidedComul_ι_mul_ι_of_eq _ (TensorProduct.comm_tmul ℚ ℚ ℚ 1 1)] at h0
  have h1 : (ιInv : TensorAlgebra ℚ ℚ →ₗ[ℚ] ℚ) (ι ℚ 1) = 1 := ι_leftInverse (R := ℚ) (1 : ℚ)
  norm_num [Φ, h1, ιInv_ι_mul_ι] at h0

section Subspace

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Characterisation: `c|_U` is the restriction of `c`,
`c ∘ (U ⊗ U ↪ V ⊗ V) = (U ⊗ U ↪ V ⊗ V) ∘ c|_U`.
Catalogue: rt-con-nichols-algebra-braided-subspace. -/
theorem map_restrictBraiding (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (U : Submodule k V)
    (hU : ∀ x ∈ LinearMap.range (TensorProduct.map U.subtype U.subtype),
      c x ∈ LinearMap.range (TensorProduct.map U.subtype U.subtype)) (z : U ⊗[k] U) :
    TensorProduct.map U.subtype U.subtype (U.restrictBraiding c hU z) =
      c (TensorProduct.map U.subtype U.subtype z) := by
  simp only [Submodule.restrictBraiding, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg Subtype.val ((LinearEquiv.ofInjective _ _).apply_symm_apply _)

/-- Agreement: the restriction of the flip of `V ⊗ V` to any subspace is the flip of `U ⊗ U`.
Catalogue: rt-con-nichols-algebra-braided-subspace. -/
theorem restrictBraiding_comm (U : Submodule k V)
    (hU : ∀ x ∈ LinearMap.range (TensorProduct.map U.subtype U.subtype),
      (TensorProduct.comm k V V).toLinearMap x ∈
        LinearMap.range (TensorProduct.map U.subtype U.subtype)) (z : U ⊗[k] U) :
    U.restrictBraiding (TensorProduct.comm k V V).toLinearMap hU z =
      TensorProduct.comm k U U z := by
  apply TensorProduct.map_injective_of_flat_flat _ _ U.injective_subtype U.injective_subtype
  rw [map_restrictBraiding]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Subspace

section QuantumLine

variable {k : Type*} [CommRing k] (q : kˣ)

/-- Characterisation: the braiding of `kX` is `c(X ⊗ X) = q X ⊗ X` (`g·X = qX`, `δX = g ⊗ X`).
Catalogue: rt-con-quantum-line. -/
theorem quantumLineGenerator_braiding (a b : k) :
    (YetterDrinfeldModule.quantumLineGenerator q).braiding
      (YetterDrinfeldModule.quantumLineGenerator q) (a ⊗ₜ b) = ((q : k) * b) ⊗ₜ a := by
  simp [YetterDrinfeldModule.braiding, YetterDrinfeldModule.quantumLineGenerator]

/-- In the quantum line `Δ(X²) = X² ⊗ 1 + (1 + q) X ⊗ X + 1 ⊗ X²`.
Catalogue: rt-con-quantum-line. -/
theorem quantumLine_comul_X_sq :
    braidedComul ((YetterDrinfeldModule.quantumLineGenerator q).braiding
        (YetterDrinfeldModule.quantumLineGenerator q)) (ι k (1 : k) * ι k 1) =
      (ι k (1 : k) * ι k 1) ⊗ₜ 1 + (1 + (q : k)) • (ι k (1 : k) ⊗ₜ ι k (1 : k)) +
        1 ⊗ₜ (ι k (1 : k) * ι k 1) := by
  rw [braidedComul_ι_mul_ι_of_eq _ (quantumLineGenerator_braiding q 1 1)]
  have hq : ι k ((q : k) * 1) = (q : k) • ι k (1 : k) := by rw [← map_smul, smul_eq_mul]
  rw [hq, ← TensorProduct.smul_tmul', add_smul, one_smul]
  abel

/-- Characterisation: the coaction of the quantum line, `δ(X²) = g² ⊗ X²`.
Catalogue: rt-con-quantum-line. -/
theorem quantumLine_coact_X_sq :
    (YetterDrinfeldModule.quantumLineGenerator q).tensorAlgebraCoact (ι k (1 : k) * ι k 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd 1) (1 : k) ⊗ₜ
        (ι k (1 : k) * ι k 1) := by
  simp [YetterDrinfeldModule.tensorAlgebraCoact, YetterDrinfeldModule.quantumLineGenerator,
    MonoidAlgebra.single_mul_single]

end QuantumLine

end NicholsSanity

