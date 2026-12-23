import Canon.QuantumGroup.HadicWeightRepDual
import Canon.QuantumGroup.HadicWeightRep.Sanity
import Canon.QuantumGroup.HadicWeightRepBraiding
import Mathlib.LinearAlgebra.Contraction

/-!
# Tests for the dual of a weight representation

* the evaluation `dual M ⊗ M → ℂ⟦X⟧` commutes with the action of the quantum group through the
  coproduct, so that it is a morphism to the trivial representation: the dual is the left dual;
* the pairing of forms and vectors is invariant under `K`, and weights of the dual are negated;
* on the fundamental representation of `sl₂` the operators of the dual are computed, and
  the evaluation in the other order, of `M ⊗ dual M`, does not commute with `E`.
-/

namespace QuantumGroup.HadicWeightRep

open PowerSeries CategoryTheory MonoidalCategory TensorProduct

noncomputable section

section General

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  (M : HadicWeightRep Λ B α)

/-- A vector of the dual representation as a linear form. -/
abbrev evalDual (φ : (dual M).M) : Module.Dual ℂ⟦X⟧ M.M :=
  φ

theorem dual_H_eval (x : 𝔥) (φ : Module.Dual ℂ⟦X⟧ M.M) (v : M.M) :
    evalDual M ((dual M).H x φ) v + φ (M.H x v) = 0 :=
  neg_add_cancel (φ (M.H x v))

theorem dual_E_eval (i : ι) (φ : Module.Dual ℂ⟦X⟧ M.M) (v : M.M) :
    evalDual M ((dual M).E i φ) (M.K (α i) v) + φ (M.E i v) = 0 := by
  change -φ (M.E i (M.K (-α i) (M.K (α i) v))) + φ (M.E i v) = 0
  rw [← Module.End.mul_apply (M.K (-α i)), ← K_add, neg_add_cancel, K_zero,
    Module.End.one_apply, neg_add_cancel]

theorem dual_F_eval (i : ι) (φ : Module.Dual ℂ⟦X⟧ M.M) (v : M.M) :
    evalDual M ((dual M).F i φ) v +
      evalDual M ((dual M).K (-α i) φ) (M.F i v) = 0 := by
  change -φ (M.K (α i) (M.F i v)) + φ (M.K (- -α i) (M.F i v)) = 0
  rw [neg_neg, neg_add_cancel]

theorem dual_K_eval (μ : Module.Dual ℂ 𝔥) (φ : Module.Dual ℂ⟦X⟧ M.M) (v : M.M) :
    evalDual M ((dual M).K μ φ) (M.K μ v) = φ v := by
  change φ (M.K (-μ) (M.K μ v)) = φ v
  rw [← Module.End.mul_apply, ← K_add, neg_add_cancel, K_zero, Module.End.one_apply]

theorem dual_H_apply_of_mem_weightSpace {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) (x : 𝔥) (φ : Module.Dual ℂ⟦X⟧ M.M) :
    evalDual M ((dual M).H x φ) v = C (-l x) • φ v := by
  change -φ (M.H x v) = _
  rw [mem_weightSpace.mp hv x, map_smul, map_neg, neg_smul]

/-- The evaluation of the dual is a morphism to the trivial representation. -/
theorem exists_evaluation_dual : ∃ ev : dual M ⊗ M ⟶ 𝟙_ (HadicWeightRep Λ B α),
    ∀ (φ : Module.Dual ℂ⟦X⟧ M.M) (v : M.M),
      (ev.hom (φ ⊗ₜ[ℂ⟦X⟧] v) : ℂ⟦X⟧) = φ v := by
  refine ⟨⟨contractLeft ℂ⟦X⟧ M.M, fun x => ?_, fun i => ?_, fun i => ?_⟩, fun _ _ => rfl⟩ <;>
    refine TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ M.M) v => ?_
  · change contractLeft ℂ⟦X⟧ M.M (evalDual M ((dual M).H x φ) ⊗ₜ v + φ ⊗ₜ M.H x v) = 0
    rw [map_add, contractLeft_apply, contractLeft_apply]
    exact dual_H_eval M x φ v
  · change contractLeft ℂ⟦X⟧ M.M
      (evalDual M ((dual M).E i φ) ⊗ₜ M.K (α i) v + φ ⊗ₜ M.E i v) = 0
    rw [map_add, contractLeft_apply, contractLeft_apply]
    exact dual_E_eval M i φ v
  · change contractLeft ℂ⟦X⟧ M.M (evalDual M ((dual M).F i φ) ⊗ₜ v +
      evalDual M ((dual M).K (-α i) φ) ⊗ₜ M.F i v) = 0
    rw [map_add, contractLeft_apply, contractLeft_apply]
    exact dual_F_eval M i φ v

end General

section SlTwo

/-- The coordinate forms of the fundamental representation of `sl₂`. -/
def fundForm (j : Fin 2) : Module.Dual ℂ⟦X⟧ sl2Fund.M :=
  LinearMap.proj (R := ℂ⟦X⟧) (φ := fun _ : Fin 2 => ℂ⟦X⟧) j

theorem dual_sl2Fund_E_fundForm (v : Fin 2 → ℂ⟦X⟧) :
    evalDual sl2Fund ((dual sl2Fund).E () (fundForm 0)) v =
      -((hadicPow 1 : ℂ⟦X⟧) * v 1) := by
  change -((fundE (fundK (-sl2Root ()) v)) 0) = _
  simp [fundE_apply, fundK_apply, sl2Root_apply]

theorem dual_sl2Fund_E_fundForm_one (v : Fin 2 → ℂ⟦X⟧) :
    evalDual sl2Fund ((dual sl2Fund).E () (fundForm 1)) v = 0 := by
  change -((fundE (fundK (-sl2Root ()) v)) 1) = _
  simp [fundE_apply]

theorem dual_sl2Fund_F_fundForm (v : Fin 2 → ℂ⟦X⟧) :
    evalDual sl2Fund ((dual sl2Fund).F () (fundForm 1)) v =
      -((hadicPow (-1) : ℂ⟦X⟧) * v 0) := by
  change -((fundK (sl2Root ()) (fundF v)) 1) = _
  simp [fundF_apply, fundK_apply, sl2Root_apply]

/-- The evaluation in the other order does not commute with `E`: the dual is not the right
dual. -/
theorem right_evaluation_sl2Fund_E_ne :
    evalDual sl2Fund ((dual sl2Fund).E () (fundForm 0)) ![0, 1] +
      evalDual sl2Fund ((dual sl2Fund).K (sl2Root ()) (fundForm 0))
        (sl2Fund.E () ![0, 1]) ≠ 0 := by
  intro h
  rw [dual_sl2Fund_E_fundForm] at h
  change -((hadicPow 1 : ℂ⟦X⟧) * ![0, (1 : ℂ⟦X⟧)] 1) +
    fundK (-sl2Root ()) (fundE ![0, 1]) 0 = 0 at h
  simp [fundE_apply, fundK_apply, sl2Root_apply] at h
  have h2 := congrArg (PowerSeries.coeff 1) h
  simp [hadicPow, PowerSeries.coeff_exp] at h2

end SlTwo

namespace DualModel

/-- The form on the dual of the line `ℂ` with `(l, m) = l 1 * m 1 / 2`. -/
def sl2Form : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ) :=
  ((1 / 2 : ℂ) • LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (1 : ℂ)) (LinearMap.applyₗ (1 : ℂ))

theorem sl2Form_apply (l m : Module.Dual ℂ ℂ) : sl2Form l m = l 1 * m 1 / 2 := by
  simp [sl2Form]
  ring

/-- The simple root of `sl₂`: the linear form `x ↦ 2 x` on the line. -/
def sl2Root : Unit → Module.Dual ℂ ℂ := fun _ => (2 : ℂ) • LinearMap.id

/-- The weights of `sl₂`: the linear forms with integer value at `1`. -/
def sl2Lattice : AddSubgroup (Module.Dual ℂ ℂ) where
  carrier := {l | ∃ k : ℤ, l 1 = k}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro l m ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' := by
    rintro l ⟨a, ha⟩
    exact ⟨-a, by simp [ha]⟩

/-- The simple root of `sl₂` is an integral weight. -/
instance fact_sl2Root_mem : Fact (∀ i, sl2Root i ∈ sl2Lattice) :=
  ⟨fun _ => ⟨2, by simp [sl2Root]⟩⟩

/-- The operators of the fundamental representation on `ℂ⟦X⟧²`, as matrices. -/
def fundH (x : ℂ) : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) := Matrix.toLin' !![C x, 0; 0, -C x]

def fundE : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) := Matrix.toLin' !![0, 1; 0, 0]

def fundF : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) := Matrix.toLin' !![0, 0; 1, 0]

def fundK (μ : Module.Dual ℂ ℂ) : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) :=
  Matrix.toLin' !![(hadicPow (μ 1 / 2) : ℂ⟦X⟧), 0; 0, (hadicPow (-(μ 1 / 2)) : ℂ⟦X⟧)]

theorem fundH_apply (x : ℂ) (v : Fin 2 → ℂ⟦X⟧) : fundH x v = ![C x * v 0, -(C x * v 1)] := by
  ext i
  fin_cases i <;> simp [fundH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem fundE_apply (v : Fin 2 → ℂ⟦X⟧) : fundE v = ![v 1, 0] := by
  ext i
  fin_cases i <;> simp [fundE, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem fundF_apply (v : Fin 2 → ℂ⟦X⟧) : fundF v = ![0, v 0] := by
  ext i
  fin_cases i <;> simp [fundF, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem fundK_apply (μ : Module.Dual ℂ ℂ) (v : Fin 2 → ℂ⟦X⟧) :
    fundK μ v = ![(hadicPow (μ 1 / 2) : ℂ⟦X⟧) * v 0, (hadicPow (-(μ 1 / 2)) : ℂ⟦X⟧) * v 1] := by
  ext i
  fin_cases i <;> simp [fundK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem dual_apply_eq (l : Module.Dual ℂ ℂ) (x : ℂ) : l x = x * l 1 := by
  have h := l.map_smul x 1
  rw [smul_eq_mul, mul_one, smul_eq_mul] at h
  exact h

theorem mem_weightSpace_iff {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {M : Type*}
    [AddCommGroup M] [Module ℂ⟦X⟧ M] {H : 𝔥 → Module.End ℂ⟦X⟧ M} {l : Module.Dual ℂ 𝔥} {v : M} :
    v ∈ weightSpace H l ↔ ∀ x, H x v = C (l x) • v := by
  simp [weightSpace, Submodule.mem_iInf, sub_eq_zero]

theorem mem_weightSpace_fundH {l : Module.Dual ℂ ℂ} {v : Fin 2 → ℂ⟦X⟧} :
    v ∈ weightSpace fundH l ↔ (v 0 = 0 ∨ l 1 = 1) ∧ (v 1 = 0 ∨ l 1 = -1) := by
  rw [mem_weightSpace_iff]
  constructor
  · intro h
    have h1 := h 1
    rw [fundH_apply] at h1
    have h0 := congrFun h1 0
    have h1' := congrFun h1 1
    simp only [map_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      smul_eq_mul] at h0 h1'
    constructor
    · by_cases hv : v 0 = 0
      · exact Or.inl hv
      · right
        have : (C (l 1) - 1) * v 0 = 0 := by rw [sub_mul, one_mul, ← h0, sub_self]
        have h2 := (mul_eq_zero.mp this).resolve_right hv
        have h3 : C (l 1) = (C 1 : ℂ⟦X⟧) := (sub_eq_zero.mp h2).trans (map_one C).symm
        exact PowerSeries.C_injective h3
    · by_cases hv : v 1 = 0
      · exact Or.inl hv
      · right
        have : (C (l 1) + 1) * v 1 = 0 := by rw [add_mul, one_mul, ← h1', neg_add_cancel]
        have h2 := (mul_eq_zero.mp this).resolve_right hv
        have h3 : C (l 1) = (C (-1) : ℂ⟦X⟧) :=
          (eq_neg_of_add_eq_zero_left h2).trans (by rw [map_neg C, map_one C])
        exact PowerSeries.C_injective h3
  · rintro ⟨h0, h1⟩ x
    rw [fundH_apply]
    ext i
    fin_cases i
    · rcases h0 with h0 | h0
      · simp [h0]
      · simp [dual_apply_eq l x, h0]
    · rcases h1 with h1 | h1
      · simp [h1]
      · simp [dual_apply_eq l x, h1]

theorem sl2Root_apply (i : Unit) (x : ℂ) : sl2Root i x = 2 * x := by
  simp [sl2Root]

theorem pairing_sl2Form (l m : Module.Dual ℂ ℂ) : pairing sl2Form l m = l 1 * m 1 / 2 := by
  rw [pairing, sl2Form_apply, sl2Form_apply]
  ring

/-- The datum of `sl₂` is that of the Cartan matrix `(2)`. -/
instance isCartanForm_sl2 : IsCartanForm sl2Form sl2Root where
  isSymm := ⟨fun l m => by rw [sl2Form_apply, sl2Form_apply, mul_comm]⟩
  linearIndependent := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h := LinearMap.congr_fun hc (1 : ℂ)
    simpa [sl2Root_apply] using h
  root_self_ne_zero i := by
    rw [sl2Form_apply, sl2Root_apply]
    norm_num
  exists_coroot i := exists_coroot_of_finiteDimensional _ (by
    rw [sl2Form_apply, sl2Root_apply]
    norm_num)
  cartan_nonpos i j hij := absurd (Subsingleton.elim i j) hij

/-- The fundamental representation of the h-adic quantum group of `sl₂` on `ℂ⟦X⟧²`: `H x` acts by
`diag (x, -x)`, `E` sends the second basis vector to the first, `F` the first to the second, and
`K μ` acts by `diag (q ^ (μ 1 / 2), q ^ (-(μ 1 / 2)))`. -/
def sl2Fund : HadicWeightRep sl2Lattice sl2Form sl2Root where
  M := Fin 2 → ℂ⟦X⟧
  H :=
    { toFun := fundH
      map_add' := fun x y => LinearMap.ext fun v => funext fun i => by
        fin_cases i <;> simp [fundH_apply, add_mul, add_comm]
      map_smul' := fun c x => LinearMap.ext fun v => funext fun i => by
        fin_cases i <;> simp [fundH_apply, mul_assoc] }
  E := fun _ => fundE
  F := fun _ => fundF
  K := fundK
  iSup_weightSpace := by
    refine eq_top_iff.mpr fun v _ => ?_
    have hv : v = ![v 0, 0] + ![0, v 1] := by
      funext i
      fin_cases i <;> simp
    rw [hv]
    refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem LinearMap.id ?_)
      (Submodule.mem_iSup_of_mem (-LinearMap.id) ?_)
    · exact mem_weightSpace_fundH.mpr ⟨Or.inr rfl, Or.inl rfl⟩
    · exact mem_weightSpace_fundH.mpr ⟨Or.inl rfl, Or.inr (by simp)⟩
  mem_of_weightSpace_ne_bot := by
    intro l hl
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hl
    obtain ⟨h0, h1⟩ := mem_weightSpace_fundH.mp hv
    by_cases hv00 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro hv1
        apply hv0
        funext i
        fin_cases i
        · exact hv00
        · exact hv1
      exact ⟨-1, by rw [h1.resolve_left hv1]; simp⟩
    · exact ⟨1, by rw [h0.resolve_left hv00]; simp⟩
  K_apply := by
    intro μ l v hv
    obtain ⟨h0, h1⟩ := mem_weightSpace_fundH.mp hv
    rw [fundK_apply, pairing_sl2Form]
    funext i
    fin_cases i
    · rcases h0 with h0 | h0
      · simp [h0]
      · simp [h0]
    · rcases h1 with h1 | h1
      · simp [h1]
      · simp [h1, neg_div]
  lie_H_E := by
    intro x i
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, fundH_apply,
      fundE_apply, sl2Root_apply]
    have hC2 : (C : ℂ →+* ℂ⟦X⟧) 2 = 2 := map_ofNat C 2
    funext j
    fin_cases j
    · simp [hC2]
      ring
    · simp
  lie_H_F := by
    intro x i
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, fundH_apply, fundF_apply, sl2Root_apply]
    have hC2 : (C : ℂ →+* ℂ⟦X⟧) 2 = 2 := map_ofNat C 2
    funext j
    fin_cases j
    · simp
    · simp [hC2]
      ring
  lie_E_F := by
    intro i j
    rw [if_pos (Subsingleton.elim i j)]
    have hB : sl2Form (sl2Root i) (sl2Root i) / 2 = 1 := by
      rw [sl2Form_apply, sl2Root_apply]
      norm_num
    have h1 : sl2Root i 1 / 2 = 1 := by
      rw [sl2Root_apply]
      norm_num
    have h2 : (-sl2Root i) 1 / 2 = -1 := by
      rw [LinearMap.neg_apply, sl2Root_apply]
      norm_num
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, fundE_apply,
      fundF_apply, fundK_apply, hB, h1, h2, neg_neg]
    funext k
    fin_cases k
    · simp
      ring
    · simp
      ring
  serre_E := fun i j hij => absurd (Subsingleton.elim i j) hij
  serre_F := fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The coordinate forms of the fundamental representation of `sl₂`. -/
def fundForm (j : Fin 2) : Module.Dual ℂ⟦X⟧ sl2Fund.M :=
  LinearMap.proj (R := ℂ⟦X⟧) (φ := fun _ : Fin 2 => ℂ⟦X⟧) j

/-- On the model `E` sends the first coordinate form to minus `q` times the second. -/
theorem dual_fund_E_fundForm : ∀ v : Fin 2 → ℂ⟦X⟧,
    evalDual sl2Fund ((dual sl2Fund).E () (fundForm 0)) v = -((hadicPow 1 : ℂ⟦X⟧) * v 1) := by
  intro v
  change -((fundE (fundK (-sl2Root ()) v)) 0) = _
  simp [fundE_apply, fundK_apply, sl2Root_apply]

end DualModel

end

end QuantumGroup.HadicWeightRep
