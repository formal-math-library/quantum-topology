import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericSpecialisation
import Canon.Other.Proofs.QuantumGroup.WeightModule
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Modules of the specialisation as modules of the quantum group at the parameter

At a transcendental parameter the specialised form is a quotient of the quantum group over the
field at that parameter, so its modules are modules of that quantum group, with the same
submodules and, in finite dimension and type one, the same weight spaces.

## Main definitions

* `Canon.LusztigSpecialisation.fieldHom`: the surjection from the quantum group at `ζ`.
* `Canon.LusztigSpecialisation.quantumGroupModule`: a module pulled back along it.
-/

noncomputable section

open Finsupp

namespace Canon

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

namespace LusztigSpecialisation

variable (hζ : Function.Injective (evalLaurent ζ))

lemma genericHom_quantumSerre (x : I → GenericQuantumGroup D) (i j : I) :
    genericHom D hζ (D.quantumSerre qVar x i j) =
      D.quantumSerre ζ (fun l => genericHom D hζ (x l)) i j := by
  simp only [CartanDatum.quantumSerre, map_sum, genericHom_smul, map_mul, map_pow, map_neg,
    map_one, map_qBinom]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 4
  exact Units.ext (ratHom_qVar hζ)

variable (D) in
/-- The map from the quantum group over `k` at `ζ` onto the specialised form. -/
def fieldHom : QuantumGroup D.rootLattice ζ →ₐ[k] LusztigSpecialisation D ζ :=
  QuantumGroup.lift (fun i => genericHom D hζ (QuantumGroup.E i))
    (fun i => genericHom D hζ (QuantumGroup.F i)) (fun γ => genericHom D hζ (QuantumGroup.K γ))
    fun a b h => by
      cases h with
      | K_zero => rw [QuantumGroup.K_zero, map_one]
      | K_add γ δ => rw [← map_mul, QuantumGroup.K_mul_K]
      | K_mul_E γ i =>
        rw [← map_mul, QuantumGroup.K_mul_E, genericHom_smul, map_mul, map_qVar_zpow]
      | K_mul_F γ i =>
        rw [← map_mul, QuantumGroup.K_mul_F, genericHom_smul, map_mul, map_qVar_zpow]
      | E_mul_F_self i =>
        rw [← map_mul, ← map_mul, ← map_sub, QuantumGroup.E_mul_F_self, genericHom_smul,
          map_sub, QuantumGroup.Ki_eq]
        congr 1
        have e : ratHom hζ RatFunc.X = (ζ : k) := by rw [← coe_qVar]; exact ratHom_qVar hζ
        simp [map_inv₀, map_sub, e]
      | E_mul_F_ne i j h => rw [← map_mul, ← map_mul, QuantumGroup.E_mul_F_of_ne h]
      | serre_E i j h =>
        rw [← genericHom_quantumSerre, QuantumGroup.quantumSerre_E h, map_zero]
      | serre_F i j h =>
        rw [← genericHom_quantumSerre, QuantumGroup.quantumSerre_F h, map_zero]

@[simp] lemma fieldHom_E (i : I) :
    fieldHom D hζ (QuantumGroup.E i) = genericHom D hζ (QuantumGroup.E i) :=
  QuantumGroup.lift_E ..

@[simp] lemma fieldHom_F (i : I) :
    fieldHom D hζ (QuantumGroup.F i) = genericHom D hζ (QuantumGroup.F i) :=
  QuantumGroup.lift_F ..

@[simp] lemma fieldHom_K (γ : I →₀ ℤ) :
    fieldHom D hζ (QuantumGroup.K γ) = genericHom D hζ (QuantumGroup.K γ) :=
  QuantumGroup.lift_K ..

/-- The specialised form is a quotient of the quantum group at the parameter. -/
lemma fieldHom_surjective : Function.Surjective (fieldHom D hζ) := by
  have hgen : ∀ x : GenericQuantumGroup D, genericHom D hζ x ∈ (fieldHom D hζ).range := by
    intro x
    have hx : x ∈ Algebra.adjoin (RatFunc ℚ)
        (Set.range (QuantumGroup.E (R := D.rootLattice) (q := qVar)) ∪
          Set.range QuantumGroup.F ∪ Set.range QuantumGroup.K) := by
      rw [QuantumGroup.adjoin_generators]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩
      exacts [⟨_, fieldHom_E hζ i⟩, ⟨_, fieldHom_F hζ i⟩, ⟨_, fieldHom_K hζ γ⟩]
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, genericHom_smul, map_one]
      exact Subalgebra.smul_mem _ (one_mem _) _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  intro y
  have hy : y ∈ Submodule.span k (Set.range (ofForm D ζ)) := by
    rw [span_range_ofForm]; trivial
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    rw [← genericHom_coe hζ]
    exact hgen u
  | zero => exact ⟨0, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | smul c a _ ha =>
    obtain ⟨a', rfl⟩ := ha
    exact ⟨c • a', map_smul _ _ _⟩

variable (V : Type*) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]

variable (D) in
/-- A module of the specialised form as a module of the quantum group at the parameter. -/
abbrev quantumGroupModule : Module (QuantumGroup D.rootLattice ζ) V :=
  Module.compHom V (fieldHom D hζ).toRingHom

/-- The pulled back structure is compatible with the scalars. -/
lemma isScalarTower_quantumGroupModule [IsScalarTower k (LusztigSpecialisation D ζ) V] :
    letI := quantumGroupModule D hζ V
    IsScalarTower k (QuantumGroup D.rootLattice ζ) V := by
  let _ := quantumGroupModule D hζ V
  refine ⟨fun c x v => ?_⟩
  change fieldHom D hζ (c • x) • v = c • fieldHom D hζ x • v
  rw [map_smul, smul_assoc]

omit [Module k V] in
/-- Simplicity is inherited by the pulled back structure. -/
lemma isSimpleModule_quantumGroupModule [IsSimpleModule (LusztigSpecialisation D ζ) V] :
    letI := quantumGroupModule D hζ V
    IsSimpleModule (QuantumGroup D.rootLattice ζ) V := by
  let _ := quantumGroupModule D hζ V
  have : RingHomSurjective (fieldHom D hζ).toRingHom := ⟨fieldHom_surjective hζ⟩
  let f : V →ₛₗ[(fieldHom D hζ).toRingHom] V :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (f.isSimpleModule_iff_of_bijective Function.bijective_id).2 ‹_›

variable {V} [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]

/-- The weight spaces are those of the quantum group. -/
lemma weightSpace_quantumGroupModule (hV : IsTypeOne D ζ V) (μ : I → ℤ) :
    letI := quantumGroupModule D hζ V
    haveI : IsScalarTower k (QuantumGroup D.rootLattice ζ) V :=
      isScalarTower_quantumGroupModule (D := D) hζ V
    QuantumGroup.weightSpace D ζ V μ = weightSpace D ζ V μ := by
  let _ := quantumGroupModule D hζ V
  have := isScalarTower_quantumGroupModule (D := D) hζ V
  have hK : ∀ i (v : V), (QuantumGroup.Ki i : QuantumGroup D.rootLattice ζ) • v =
      ofForm D ζ (lusztigForm.K D (single i 1)) • v := fun i v => by
    rw [← genericAction_K hζ]
    change fieldHom D hζ (QuantumGroup.K _) • v = _
    rw [fieldHom_K]
    rfl
  refine le_antisymm (fun v hv => mem_weightSpace_of_K_smul hζ hV fun i => ?_) fun v hv =>
    QuantumGroup.mem_weightSpace.2 fun i => ?_
  · rw [← hK, QuantumGroup.mem_weightSpace.1 hv i]
  · rw [hK, (mem_weightSpace.1 hv).1 i]

/-- Type one is type one for the quantum group. -/
lemma isTypeOne_quantumGroupModule (hV : IsTypeOne D ζ V) :
    letI := quantumGroupModule D hζ V
    haveI : IsScalarTower k (QuantumGroup D.rootLattice ζ) V :=
      isScalarTower_quantumGroupModule (D := D) hζ V
    QuantumGroup.IsTypeOne D ζ V := by
  let _ := quantumGroupModule D hζ V
  have := isScalarTower_quantumGroupModule (D := D) hζ V
  simp only [QuantumGroup.IsTypeOne, weightSpace_quantumGroupModule hζ hV]
  exact hV

end LusztigSpecialisation

end Canon

end
