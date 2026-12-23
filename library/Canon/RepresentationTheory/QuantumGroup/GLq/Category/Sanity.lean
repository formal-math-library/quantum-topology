import Canon.RepresentationTheory.QuantumGroup.GLq.Category
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

universe u

open scoped TensorProduct

namespace QuantumGroup.Sanity

open QuantumGroup

section Tensor

variable {k : Type u} [Field k] {A : Type*} [Ring A] [Algebra k A]
variable {M N P M' N' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P] [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']

/-- A tensor product of intertwiners intertwines the actions of `A ⊗ A`. -/
theorem act₂_map_comp {ρ₁ : A →ₐ[k] Module.End k M} {ρ₂ : A →ₐ[k] Module.End k N}
    {ρ₁' : A →ₐ[k] Module.End k M'} {ρ₂' : A →ₐ[k] Module.End k N'} {f : M →ₗ[k] M'}
    {g : N →ₗ[k] N'} (hf : ∀ a, f ∘ₗ ρ₁ a = ρ₁' a ∘ₗ f) (hg : ∀ a, g ∘ₗ ρ₂ a = ρ₂' a ∘ₗ g)
    (t : A ⊗[k] A) :
    TensorProduct.map f g ∘ₗ act₂ ρ₁ ρ₂ t = act₂ ρ₁' ρ₂' t ∘ₗ TensorProduct.map f g := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul a b =>
    rw [act₂_tmul, act₂_tmul, ← TensorProduct.map_comp, ← TensorProduct.map_comp, hf, hg]
  | add s t hs ht => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

/-- The associator of `M ⊗ N ⊗ P` intertwines the two actions of `A ⊗ A ⊗ A`. -/
theorem act₂_act₂_assoc (ρ₁ : A →ₐ[k] Module.End k M) (ρ₂ : A →ₐ[k] Module.End k N)
    (ρ₃ : A →ₐ[k] Module.End k P) (u : (A ⊗[k] A) ⊗[k] A) :
    (TensorProduct.assoc k M N P).toLinearMap ∘ₗ act₂ (act₂ ρ₁ ρ₂) ρ₃ u =
      act₂ ρ₁ (act₂ ρ₂ ρ₃) (TensorProduct.assoc k A A A u) ∘ₗ
        (TensorProduct.assoc k M N P).toLinearMap := by
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | add u u' h h' =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, h, h']
  | tmul w c =>
    induction w using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, LinearMap.comp_zero,
        LinearMap.zero_comp]
    | add w w' h h' =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.comp_add,
        LinearMap.add_comp, h, h']
    | tmul a b =>
      rw [TensorProduct.assoc_tmul, act₂_tmul, act₂_tmul, act₂_tmul, act₂_tmul]
      exact (TensorProduct.map_map_comp_assoc_eq _ _ _).symm

end Tensor

section Hq

variable {k : Type u} [Field k] {q : kˣ}

theorem g_mul_E : (Hq.gen .g : Hq k q) * Hq.gen .E = (q : k) • (Hq.gen .E * Hq.gen .g) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (HqRel.g_E (k := k) (q := q))

theorem g_mul_gInv : (Hq.gen .g : Hq k q) * Hq.gen .gInv = 1 := Hq.gUnit.val_inv

theorem gInv_mul_g : (Hq.gen .gInv : Hq k q) * Hq.gen .g = 1 := Hq.gUnit.inv_val

/-- Test (EO §5): `S²(E) = g E g⁻¹ = q E`. -/
theorem antipode_antipode_E :
    (Hq.antipode (Hq.antipode (Hq.gen .E : Hq k q)).unop).unop = (q : k) • Hq.gen .E := by
  simp only [Hq.antipode, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    MulOpposite.unop_op, map_smul, map_mul, MulOpposite.unop_smul,
    MulOpposite.unop_mul, mul_smul_comm, smul_smul]
  rw [← mul_assoc, g_mul_E, smul_mul_assoc, mul_assoc, g_mul_gInv, mul_one, smul_smul]
  norm_num

/-- The antipode axiom on `E`: `m (S ⊗ id) Δ(E) = ε(E) 1 = 0`, with the counit `character 1`. -/
theorem antipode_axiom_E :
    LinearMap.mul' k (Hq k q) (TensorProduct.map
      ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ Hq.antipode.toLinearMap) LinearMap.id
      (Hq.comul (Hq.gen .E))) = algebraMap k (Hq k q) (Hq.character 1 (Hq.gen .E : Hq k q)) := by
  simp only [Hq.comul, Hq.antipode, Hq.character, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, map_add, TensorProduct.map_tmul, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply, map_one, LinearMap.id_coe, id_eq,
    LinearMap.mul'_apply, map_zero]
  simp only [LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_op,
    MulOpposite.unop_one, one_mul, smul_mul_assoc, mul_assoc, gInv_mul_g, mul_one]
  rw [show ((-1 : k) • (Hq.gen .E : Hq k q)) + Hq.gen .E = ((-1 : k) + 1) • Hq.gen .E by
    rw [add_smul, one_smul], neg_add_cancel, zero_smul]

/-- The counit axiom on `g`: `(ε ⊗ id) Δ(g) = g`, with the counit `character 1`. -/
theorem counit_axiom_g :
    TensorProduct.lid k (Hq k q) (TensorProduct.map (Hq.character 1).toLinearMap LinearMap.id
      (Hq.comul (Hq.gen .g))) = Hq.gen .g := by
  simp [Hq.comul, Hq.character]

/-- Degenerate `q = 1`: `H_1` is commutative on generators, `g E = E g`. -/
theorem Hq_one_g_comm_E : (Hq.gen .g : Hq k 1) * Hq.gen .E = Hq.gen .E * Hq.gen .g := by
  rw [g_mul_E, Units.val_one, one_smul]

/-- `χ = character q` determines `q`: `q ↦ character q` is injective (so `χ ≠ ε` for `q ≠ 1`). -/
theorem character_injective :
    Function.Injective (fun a : kˣ => (Hq.character a : Hq k q →ₐ[k] k)) := fun a b h => by
  have h' := congrArg (fun χ : Hq k q →ₐ[k] k => χ (Hq.gen .g)) h
  simp only [Hq.character, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply] at h'
  exact Units.ext h'

/-- `χ = character q` descends to `H_q/(g^n - 1)` exactly when `q^n = 1`. -/
theorem character_descends_iff (n : ℕ) :
    (∃ χ : HqRoot k q n →ₐ[k] k, χ.comp (HqRoot.mk n) = Hq.character q) ↔ q ^ n = 1 := by
  have hg : Hq.character q (Hq.gen .g : Hq k q) = q := by
    simp only [Hq.character, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  constructor
  · rintro ⟨χ, hχ⟩
    have h := congrArg χ (HqRoot.mk_g_pow (k := k) (q := q) (n := n))
    rw [map_one, ← AlgHom.comp_apply, hχ, map_pow, hg] at h
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
  · intro hq
    have hq' : (q : k) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hq, Units.val_one]
    refine ⟨RingQuot.liftAlgHom k ⟨Hq.character q, ?_⟩, ?_⟩
    · rintro _ _ ⟨rfl, rfl⟩
      rw [map_pow, hg, hq', map_one]
    · exact AlgHom.ext fun x => RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The representation `g ↦ diag(q, 1)`, `g⁻¹ ↦ diag(q⁻¹, 1)`, `E ↦ e₁₂` of `H_q` on `k²`. -/
noncomputable def twoDim : Hq k q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .g => !![(q : k), 0; 0, 1] | .gInv => !![((q⁻¹ : kˣ) : k), 0; 0, 1] | .E => !![0, 1; 0, 0], by
    rintro _ _ ⟨⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The lower-triangular `2 × 2` matrices. -/
def lowerTri : Subalgebra k (Matrix (Fin 2) (Fin 2) k) where
  carrier := {M | M 0 1 = 0}
  mul_mem' {a b} (ha : a 0 1 = 0) (hb : b 0 1 = 0) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  add_mem' {a b} (ha : a 0 1 = 0) (hb : b 0 1 = 0) := by simp [ha, hb]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- Non-instance: `E ∉ K_q` (for `n ≥ 2`): `K_q` is generated by `g^{±1}` and `E^n`, not `E`. -/
theorem E_not_mem_Kq (n : ℕ) (hn : 2 ≤ n) : (Hq.gen .E : Hq k q) ∉ Hq.Kq n := by
  intro h
  have hE : (twoDim (q := q) (Hq.gen .E)) ^ n = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add]
    have : (twoDim (q := q) (Hq.gen .E)) ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [twoDim, sq, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, zero_mul]
  have hle : Hq.Kq (k := k) (q := q) n ≤ lowerTri.comap twoDim := by
    refine Algebra.adjoin_le ?_
    rintro x (rfl | rfl | rfl)
    · show (twoDim (Hq.gen .g)) 0 1 = 0
      simp [twoDim]
    · show (twoDim (Hq.gen .gInv)) 0 1 = 0
      simp [twoDim]
    · show (twoDim (Hq.gen .E ^ n)) 0 1 = 0
      rw [map_pow, hE]; rfl
  have h01 : (twoDim (q := q) (Hq.gen .E)) 0 1 = 0 := hle h
  simp [twoDim] at h01

/-- `g E^n = q^n E^n g` in `H_q`. -/
theorem g_mul_E_pow (n : ℕ) :
    (Hq.gen .g : Hq k q) * Hq.gen .E ^ n = ((q : k) ^ n) • (Hq.gen .E ^ n * Hq.gen .g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (Hq.gen .g : Hq k q) * Hq.gen .E ^ (n + 1) = (Hq.gen .g * Hq.gen .E ^ n) * Hq.gen .E := by
          rw [pow_succ, mul_assoc]
      _ = ((q : k) ^ n) • (Hq.gen .E ^ n * (Hq.gen .g * Hq.gen .E)) := by
          rw [ih, smul_mul_assoc, mul_assoc]
      _ = ((q : k) ^ (n + 1)) • (Hq.gen .E ^ (n + 1) * Hq.gen .g) := by
          rw [g_mul_E, mul_smul_comm, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]

/-- Test (EO §5.2, `K_q` commutative): for `q^n = 1`, `g` commutes with `E^n`. -/
theorem g_comm_E_pow (n : ℕ) (hq : q ^ n = 1) :
    (Hq.gen .g : Hq k q) * Hq.gen .E ^ n = Hq.gen .E ^ n * Hq.gen .g := by
  rw [g_mul_E_pow, ← Units.val_pow_eq_pow_val, hq, Units.val_one, one_smul]

/-- Degenerate `n = 0`: `K_q 0 = k[g^{±1}]`. -/
theorem Kq_zero : Hq.Kq (k := k) (q := q) 0 = Algebra.adjoin k {Hq.gen .g, Hq.gen .gInv} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
  · rintro x (rfl | rfl | rfl)
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    · rw [pow_zero]; exact one_mem _
  · rintro x (rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- `g^n E = q^n E g^n` in `H_q`. -/
theorem g_pow_mul_E (n : ℕ) :
    (Hq.gen .g : Hq k q) ^ n * Hq.gen .E = ((q : k) ^ n) • (Hq.gen .E * Hq.gen .g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (Hq.gen .g : Hq k q) ^ (n + 1) * Hq.gen .E = Hq.gen .g ^ n * (Hq.gen .g * Hq.gen .E) := by
          rw [pow_succ, mul_assoc]
      _ = (q : k) • (Hq.gen .g ^ n * Hq.gen .E * Hq.gen .g) := by
          rw [g_mul_E, mul_smul_comm, mul_assoc]
      _ = _ := by
          rw [ih, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ, mul_comm (q : k), ← pow_succ]

end Hq

section GLqCq

variable {k : Type u} [Field k] {q : kˣ}

/-- The one-dimensional object of `C_q` on which `g` acts by `q^m` and `E` by `0`. -/
noncomputable def charObj (m : ℤ) : GLqCq k q where
  V := k
  ρ := (Algebra.ofId k (Module.End k k)).comp (Hq.character (q ^ m))
  iSup_eigenspace := by
    rintro s rfl
    refine eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem m (Module.End.mem_eigenspace_iff.2 ?_)
    simp [Hq.character]

/-- `C_q` contains an object on which `g` has the eigenvalue `q⁻¹` (eigenvalues range over `q^ℤ`,
not only `q^ℕ`). -/
theorem Cq_has_inv_eigenvalue :
    ∃ X : GLqCq k q, ∃ v : X.V, v ≠ 0 ∧ X.ρ (Hq.gen .g) v = (q : k)⁻¹ • v := by
  refine ⟨charObj (-1), (1 : k), one_ne_zero (α := k), ?_⟩
  show (Algebra.ofId k (Module.End k k)).comp (Hq.character (q ^ (-1 : ℤ))) (Hq.gen .g) (1 : k) =
    (q : k)⁻¹ • (1 : k)
  simp [Hq.character]

/-- `g` acts on `charObj a ⊗ charObj b` (tensor product through `Δ g = g ⊗ g`) by `q^(a+b)`. -/
theorem tensorObj_charObj_g (a b : ℤ) :
    (GLqCq.tensorObj (charObj (k := k) (q := q) a) (charObj b)).ρ (Hq.gen .g) =
      ((q : k) ^ (a + b)) • LinearMap.id := by
  refine TensorProduct.ext' fun x y => ?_
  change act₂ (charObj (k := k) (q := q) a).ρ (charObj b).ρ
    (Bialgebra.comulAlgHom k (Hq k q) (Hq.gen .g)) (x ⊗ₜ y) = _
  rw [show Bialgebra.comulAlgHom k (Hq k q) (Hq.gen .g) = Hq.gen .g ⊗ₜ Hq.gen .g from
    Hq.isGroupLikeElem_g.comul_eq_tmul_self, act₂_tmul, TensorProduct.map_tmul]
  have hc : ∀ m : ℤ, (charObj (k := k) (q := q) m).ρ (Hq.gen .g) = ((q : k) ^ m) • LinearMap.id :=
    fun m => LinearMap.ext fun z => by
      change (Algebra.ofId k (Module.End k k)).comp (Hq.character (q ^ m)) (Hq.gen .g) z =
        ((q : k) ^ m) • z
      simp [Hq.character]
      rfl
  rw [hc a, hc b, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.id_apply, TensorProduct.smul_tmul_smul, ← zpow_add₀ (Units.ne_zero q)]
  rfl

/-- The unit object of `C_q`: `g` acts by `1` and `E` by `0` (through the counit). -/
theorem tensorUnit_g_E :
    (GLqCq.tensorUnit k q).ρ (Hq.gen .g) = 1 ∧ (GLqCq.tensorUnit k q).ρ (Hq.gen .E) = 0 := by
  constructor
  · change Algebra.ofId k (Module.End k k) (Hq.character 1 (Hq.gen .g)) = 1
    simp only [Hq.character, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Units.val_one, map_one]
  · change Algebra.ofId k (Module.End k k) (Hq.character 1 (Hq.gen .E)) = 0
    simp only [Hq.character, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      map_zero]

end GLqCq

/-- `q = 2` in `ℚ`. -/
noncomputable def q2 : ℚˣ := Units.mk0 2 two_ne_zero

/-- In a weight representation at `q = 2` over `ℚ`, no `s ∈ S` has the eigenvalue `-1`. -/
theorem eq_zero_of_neg_one_eigen {A : Type*} [Ring A] [Algebra ℚ A] {S : Set A}
    (X : WeightRep ℚ q2 A S) {s : A} (hs : s ∈ S) {v : X.V} (hv : X.ρ s v = (-1 : ℚ) • v) :
    v = 0 := by
  have hle : ⨆ m : ℤ, Module.End.eigenspace (X.ρ s) ((q2 : ℚ) ^ m) ≤
      ⨆ (μ : ℚ) (_ : μ ≠ -1), Module.End.eigenspace (X.ρ s) μ := by
    refine iSup_le fun m => le_iSup₂_of_le ((q2 : ℚ) ^ m) ?_ le_rfl
    have : (0 : ℚ) < (q2 : ℚ) ^ m := zpow_pos (by simp [q2]) m
    intro h; linarith
  have h2 : v ∈ ⨆ (μ : ℚ) (_ : μ ≠ -1), Module.End.eigenspace (X.ρ s) μ :=
    hle (by rw [X.iSup_eigenspace s hs]; exact Submodule.mem_top)
  exact Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (X.ρ s) (-1)) v
    (Module.End.mem_eigenspace_iff.2 hv) h2

/-- Non-instance (C_q): `g` never has the eigenvalue `-1 ∉ 2^ℤ` on an object of `C_q` at `q = 2`. -/
theorem Cq_no_neg_one_eigenvalue (X : GLqCq ℚ q2) (v : X.V)
    (hv : X.ρ (Hq.gen .g) v = (-1 : ℚ) • v) : v = 0 :=
  eq_zero_of_neg_one_eigen X rfl hv

/-- Test (pivotal structure given by `g`): on the object where `g` acts by `2` (`q = 2`), the
pivotal map sends `1` to `φ ↦ φ(2)`, so the pivotal dimension is `2`, not `2⁻¹`. -/
theorem pivotal_charObj :
    (GLqCq.pivotal (charObj (k := ℚ) (q := q2) 1) (1 : ℚ)) LinearMap.id = 2 := by
  change (Algebra.ofId ℚ (Module.End ℚ ℚ)).comp (Hq.character (q2 ^ (1 : ℤ))) (Hq.gen .g)
    (1 : ℚ) = 2
  simp [Hq.character]
  rfl

/-- At `q = 1` every weight element acts by the identity on every `WeightRep`. -/
theorem weightRep_one {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {S : Set A}
    (X : WeightRep k 1 A S) {s : A} (hs : s ∈ S) : X.ρ s = 1 := by
  have h := X.iSup_eigenspace s hs
  simp only [Units.val_one, one_zpow, iSup_const] at h
  ext v
  have hv : v ∈ (X.ρ s).eigenspace 1 := h ▸ Submodule.mem_top
  rw [Module.End.mem_eigenspace_iff, one_smul] at hv
  simpa using hv

/-- Degenerate `q = 1`: the pivotal components are the canonical evaluation `Module.evalEquiv`. -/
theorem pivotal_q_one {k : Type u} [Field k] (X : GLqCq k 1) :
    GLqCq.pivotal X = Module.evalEquiv k X.V := by
  refine LinearEquiv.ext fun v => ?_
  change Module.evalEquiv k X.V (X.ρ (Hq.gen .g) v) = _
  rw [weightRep_one X (Set.mem_singleton _)]
  rfl

/-- Degenerate `q = 1`: the `[e, f]` relation of `U_q(gl₂)` reads `[e, f] = 0`. -/
theorem uqgl2_ef_q_one :
    RingQuot.mkAlgHom ℚ (Uqgl2Rel ℚ 1) (FreeAlgebra.ι ℚ .e) *
        RingQuot.mkAlgHom ℚ (Uqgl2Rel ℚ 1) (FreeAlgebra.ι ℚ .f) =
      RingQuot.mkAlgHom ℚ (Uqgl2Rel ℚ 1) (FreeAlgebra.ι ℚ .f) *
        RingQuot.mkAlgHom ℚ (Uqgl2Rel ℚ 1) (FreeAlgebra.ι ℚ .e) := by
  have h := RingQuot.mkAlgHom_rel ℚ (Uqgl2Rel.e_f (k := ℚ) (q := 1))
  simp only [map_sub, map_mul, map_zero, inv_one, Units.val_one, sub_self, inv_zero,
    zero_smul] at h
  exact sub_eq_zero.1 h

section GLq2

/-- The counit axiom on `e` for the coproduct of `U_q(gl₂)`: `(ε ⊗ id) Δ(e) = e`, where
`Δ e = e ⊗ g₁g₂⁻¹ + 1 ⊗ e`. -/
theorem Uqgl2.counit_comul_e {k : Type u} [Field k] {q : kˣ} :
    TensorProduct.lid k (Uqgl2 k q) (TensorProduct.map Uqgl2.counit.toLinearMap LinearMap.id
      (Uqgl2.comul (Uqgl2.gen .e))) = Uqgl2.gen .e := by
  simp only [Uqgl2.comul, Uqgl2.counit, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, map_add, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    map_one, map_zero, LinearMap.id_coe, id_eq, TensorProduct.lid_tmul, zero_smul, one_smul,
    zero_add]

/-- The antipode axiom on `e`: `m (S ⊗ id) Δ(e) = ε(e) 1 = 0`, with `Δ e = e ⊗ g₁g₂⁻¹ + 1 ⊗ e` and
`S e = -e g₂g₁⁻¹`. -/
theorem Uqgl2.antipode_axiom_e {k : Type u} [Field k] {q : kˣ} :
    LinearMap.mul' k (Uqgl2 k q) (TensorProduct.map
      ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ Uqgl2.antipode.toLinearMap) LinearMap.id
      (Uqgl2.comul (Uqgl2.gen .e))) =
      algebraMap k (Uqgl2 k q) (Uqgl2.counit (Uqgl2.gen .e : Uqgl2 k q)) := by
  have h1 : (Uqgl2.gen .g₁Inv : Uqgl2 k q) * Uqgl2.gen .g₁ = 1 := by
    simpa only [map_mul, map_one] using RingQuot.mkAlgHom_rel k (Uqgl2Rel.inv_g₁ (k := k) (q := q))
  have h2 : (Uqgl2.gen .g₂ : Uqgl2 k q) * Uqgl2.gen .g₂Inv = 1 := by
    simpa only [map_mul, map_one] using RingQuot.mkAlgHom_rel k (Uqgl2Rel.g₂_inv (k := k) (q := q))
  simp only [Uqgl2.comul, Uqgl2.antipode, Uqgl2.counit, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, map_add, TensorProduct.map_tmul, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply, map_one, LinearMap.id_coe, id_eq,
    LinearMap.mul'_apply, map_zero]
  simp only [LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_op,
    MulOpposite.unop_one, one_mul, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc (Uqgl2.gen .g₁Inv), h1, one_mul, h2, mul_one,
    show ((-1 : k) • (Uqgl2.gen .e : Uqgl2 k q)) + Uqgl2.gen .e = ((-1 : k) + 1) • Uqgl2.gen .e by
      rw [add_smul, one_smul], neg_add_cancel, zero_smul]

/-- `Δ` at work on `Rep GL_q(2)`: on the natural representation tensored with itself (`q = 2`),
`e (v₁ ⊗ v₁) = e v₁ ⊗ g₁g₂⁻¹ v₁ + v₁ ⊗ e v₁`, computed through `Δ e = e ⊗ g₁g₂⁻¹ + 1 ⊗ e`. -/
theorem Uqgl2.tensor_e_apply (x y : RepGLq2 ℚ q2) (v w : _) :
    (RepGLq2.tensorObj x y).ρ (Uqgl2.gen .e) (v ⊗ₜ w) =
      x.ρ (Uqgl2.gen .e) v ⊗ₜ y.ρ (Uqgl2.gen .g₁ * Uqgl2.gen .g₂Inv) w +
        v ⊗ₜ y.ρ (Uqgl2.gen .e) w := by
  change act₂ x.ρ y.ρ (Uqgl2.comul (Uqgl2.gen .e)) (v ⊗ₜ w) = _
  simp only [Uqgl2.comul, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, map_add,
    act₂_tmul, LinearMap.add_apply, TensorProduct.map_tmul, map_one, Module.End.one_apply]
  rfl

/-- The matrices of the natural representation of `U_q(gl₂)` at `q = 2`: `g₁ = diag(2, 1)`,
`g₂ = diag(1, 2)`, `e = e₁₂`, `f = e₂₁`. -/
noncomputable def natGen : Uqgl2Gen → Matrix (Fin 2) (Fin 2) ℚ
  | .g₁ => !![2, 0; 0, 1] | .g₁Inv => !![1 / 2, 0; 0, 1]
  | .g₂ => !![1, 0; 0, 2] | .g₂Inv => !![1, 0; 0, 1 / 2]
  | .e => !![0, 1; 0, 0] | .f => !![0, 0; 1, 0]

/-- The natural matrices satisfy the relations of `U_q(gl₂)` at `q = 2`; in particular
`[e, f] = diag(1, -1) = (g₁ g₂⁻¹ - g₂ g₁⁻¹) / (q - q⁻¹)`. -/
theorem natGen_rel ⦃x y : FreeAlgebra ℚ Uqgl2Gen⦄ (h : Uqgl2Rel ℚ q2 x y) :
    FreeAlgebra.lift ℚ natGen x = FreeAlgebra.lift ℚ natGen y := by
  cases h <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [natGen, Matrix.mul_apply, Fin.sum_univ_two, q2]

/-- The natural representation of `U_q(gl₂)` at `q = 2`. -/
noncomputable def natRep : Uqgl2 ℚ q2 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ natGen, natGen_rel⟩

theorem iSup_eigenspace_of_basis {T : Module.End ℚ (Fin 2 → ℚ)} (a b : ℤ)
    (h0 : T (Pi.single 0 1) = (2 : ℚ) ^ a • Pi.single 0 1)
    (h1 : T (Pi.single 1 1) = (2 : ℚ) ^ b • Pi.single 1 1) :
    ⨆ m : ℤ, Module.End.eigenspace T ((q2 : ℚ) ^ m) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hx]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem a ?_))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem b ?_)) <;>
    simpa [Module.End.mem_eigenspace_iff, q2]

/-- The natural representation as an object of `Rep GL_q(2)` at `q = 2`. -/
noncomputable def natObj : RepGLq2 ℚ q2 where
  V := Fin 2 → ℚ
  ρ := Matrix.toLinAlgEquiv'.toAlgHom.comp natRep
  iSup_eigenspace := by
    rintro s (rfl | rfl)
    · refine iSup_eigenspace_of_basis 1 0 ?_ ?_ <;> ext i <;> fin_cases i <;>
        simp [natRep, natGen, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    · refine iSup_eigenspace_of_basis 0 1 ?_ ?_ <;> ext i <;> fin_cases i <;>
        simp [natRep, natGen, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]

/-- The natural two-dimensional representation (`[e, f] = diag(1, -1)`) is an object of
`Rep GL_q(2)` at `q = 2`, with `e` acting nontrivially. -/
theorem RepGLq2_natural : ∃ X : RepGLq2 ℚ q2, Module.finrank ℚ X.V = 2 ∧
    X.ρ (RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ .e)) ≠ 0 := by
  refine ⟨natObj, Module.finrank_fin_fun ℚ, fun h => ?_⟩
  have h' : Matrix.toLin' (natRep (RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ .e))) (Pi.single 1 1) 0
      = 0 := congrArg (fun T : Module.End ℚ (Fin 2 → ℚ) => T (Pi.single 1 1) 0) h
  simp [natRep, natGen, Matrix.toLin'_apply] at h'

/-- Non-instance: `g₁` never has the eigenvalue `-1` on an object of `Rep GL_q(2)` (`q = 2`). -/
theorem RepGLq2_g₁_no_neg_one (X : RepGLq2 ℚ q2) (v : X.V)
    (hv : X.ρ (RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ .g₁)) v = (-1 : ℚ) • v) : v = 0 :=
  eq_zero_of_neg_one_eigen X (Set.mem_insert _ _) hv

/-- Non-instance: `g₂` never has the eigenvalue `-1` on an object of `Rep GL_q(2)` (`q = 2`). -/
theorem RepGLq2_g₂_no_neg_one (X : RepGLq2 ℚ q2) (v : X.V)
    (hv : X.ρ (RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ .g₂)) v = (-1 : ℚ) • v) : v = 0 :=
  eq_zero_of_neg_one_eigen X (Set.mem_insert_of_mem _ rfl) hv

end GLq2

section TwoDimCq

/-- The two-dimensional object of `C_q` at `q = 2` over `ℚ` (Etingof–Ostrik §5, p. 21): `g` acts by
`diag(2, 1)` (eigenvalues `q^1`, `q^0`) and `E` by `e₁₂`, a non-split extension of the character
`g ↦ 1` by `g ↦ 2`. Catalogue: rt-def-category-c-q-pivotal-structure. -/
noncomputable def twoDimObj : WeightRep ℚ q2 (Hq ℚ q2) {Hq.gen .g} where
  V := Fin 2 → ℚ
  ρ := Matrix.toLinAlgEquiv'.toAlgHom.comp twoDim
  iSup_eigenspace := by
    rintro s rfl
    have hg : twoDim (Hq.gen .g : Hq ℚ q2) = !![(q2 : ℚ), 0; 0, 1] := by simp [twoDim]
    refine iSup_eigenspace_of_basis 1 0 ?_ ?_ <;>
      change Matrix.toLin' (twoDim (Hq.gen .g : Hq ℚ q2)) _ = _ <;> rw [hg] <;> ext i <;>
      fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, q2]

/-- `E` acts nontrivially on `twoDimObj` (it is not a sum of characters). -/
theorem twoDimObj_E_ne_zero : twoDimObj.ρ (Hq.gen .E) ≠ 0 := fun h => by
  have hE : twoDim (Hq.gen .E : Hq ℚ q2) = !![0, 1; 0, 0] := by simp [twoDim]
  have h' : Matrix.toLin' (twoDim (Hq.gen .E : Hq ℚ q2)) (Pi.single 1 1) 0 = 0 :=
    congrArg (fun T : Module.End ℚ (Fin 2 → ℚ) => T (Pi.single 1 1) 0) h
  simp [hE, Matrix.toLin'_apply] at h'

end TwoDimCq

section Root

variable {k : Type u} [Field k] {q : kˣ}

/-- In `H_q/(g^n - 1)`, `g^n = 1`. -/
theorem HqRoot_g_pow (n : ℕ) :
    (RingQuot.mkAlgHom k _ (Hq.gen .g : Hq k q) : HqRoot k q n) ^ n = 1 := by
  exact (map_pow (RingQuot.mkAlgHom k (fun a b : Hq k q => a = Hq.gen .g ^ n ∧ b = 1))
    (Hq.gen .g) n).symm.trans ((RingQuot.mkAlgHom_rel k
      (s := fun a b : Hq k q => a = Hq.gen .g ^ n ∧ b = 1) (x := Hq.gen .g ^ n) (y := 1)
      ⟨rfl, rfl⟩).trans (map_one _))

/-- Every `g`-eigenvalue on an object of `Rep(H_q/(g^n - 1))` is an `n`-th root of unity. -/
theorem CqRoot_eigenvalue_pow (n : ℕ) (X : CqRoot k q n) {μ : k} {v : X.V} (hv0 : v ≠ 0)
    (hv : X.ρ (RingQuot.mkAlgHom k _ (Hq.gen .g : Hq k q)) v = μ • v) : μ ^ n = 1 := by
  have hpow : ∀ j : ℕ, (X.ρ (RingQuot.mkAlgHom k _ (Hq.gen .g : Hq k q)) ^ j) v = μ ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]
  have hg : X.ρ (RingQuot.mkAlgHom k _ (Hq.gen .g : Hq k q)) ^ n = 1 :=
    (map_pow X.ρ _ n).symm.trans ((congrArg X.ρ (HqRoot_g_pow n)).trans (map_one X.ρ))
  have h1 := hpow n
  rw [hg, Module.End.one_apply] at h1
  have : (μ ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv0)

/-- For `q^n = 1`, the character `g ↦ q` is an object of `Rep(H_q/(g^n - 1))`. -/
theorem CqRoot_has_q_eigenvalue (n : ℕ) (hq : q ^ n = 1) :
    ∃ X : CqRoot k q n, ∃ v : X.V, v ≠ 0 ∧
      X.ρ (RingQuot.mkAlgHom k _ (Hq.gen .g : Hq k q)) v = (q : k) • v := by
  have hq' : (q : k) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hq, Units.val_one]
  let χ : HqRoot k q n →ₐ[k] k := RingQuot.liftAlgHom k
    (⟨Hq.character q, by rintro _ _ ⟨rfl, rfl⟩; simp [Hq.character, hq']⟩ :
      {f : Hq k q →ₐ[k] k // ∀ ⦃x y : Hq k q⦄, (x = Hq.gen .g ^ n ∧ y = 1) → f x = f y})
  refine ⟨{ V := k, ρ := (Algebra.ofId k _).comp χ, iSup_eigenspace := fun _ h => False.elim h },
    (1 : k), one_ne_zero (α := k), ?_⟩
  show (Algebra.ofId k (Module.End k k)).comp χ (RingQuot.mkAlgHom k _ (Hq.gen .g : Hq k q))
    (1 : k) = (q : k) • (1 : k)
  simp [χ, Hq.character]

/-- Degenerate `q^n ≠ 1`: `E` acts by `0` on every object of `Rep(H_q/(g^n - 1))`. -/
theorem CqRoot_E_acts_zero (n : ℕ) (hq : (q : k) ^ n ≠ 1) (X : CqRoot k q n) :
    X.ρ (HqRoot.mk n (Hq.gen .E : Hq k q)) = 0 := by
  have h := congrArg (fun x => X.ρ (HqRoot.mk (k := k) (q := q) n x))
    (g_pow_mul_E (k := k) (q := q) n)
  simp only [map_mul, map_smul, HqRoot.mk_g_pow, map_one, one_mul, mul_one] at h
  have h2 : (1 - (q : k) ^ n) • X.ρ (HqRoot.mk n (Hq.gen .E : Hq k q)) = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hq))

/-- The forgetful functor from weight representations to `k`-vector spaces is faithful. -/
instance weightRep_forget_faithful {A : Type*} [Ring A] [Algebra k A] {S : Set A} :
    (WeightRep.forget (k := k) (q := q) (A := A) (S := S)).Faithful where
  map_injective h := Subtype.ext (congrArg ModuleCat.Hom.hom h)

/-- For `q^n = 1`, `HqRep.toCqRoot : C_q ⥤ Rep(H_q/(g^n - 1))` is faithful. -/
instance toCqRoot_faithful {n : ℕ} (hq : q ^ n = 1) : (HqRep.toCqRoot hq).Faithful where
  map_injective {X Y} _ _ h := by
    apply Subtype.ext; ext v
    exact congrArg (fun φ : (HqRep.toCqRoot hq).obj X ⟶ (HqRep.toCqRoot hq).obj Y => φ.1 v) h

/-- For `q^n = 1`, `HqRep.toCqRoot` is full: a map commuting with the images of `g` and `E` is a
map in `C_q`. -/
instance toCqRoot_full {n : ℕ} (hq : q ^ n = 1) : (HqRep.toCqRoot hq).Full where
  map_surjective {X Y} φ := by
    have hρ : ∀ (Z : HqRep k q) (x : HqGen), (HqRep.toCqRootObj hq Z).ρ (HqRoot.mk n (Hq.gen x)) =
        (GLqCq.ofHqRep Z).ρ (Hq.gen x) := fun _ _ => RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _
    have hg' : ∀ Z : HqRep k q, (GLqCq.ofHqRep Z).ρ (Hq.gen .g) = Z.g := fun _ =>
      (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
    have hE' : ∀ Z : HqRep k q, (GLqCq.ofHqRep Z).ρ (Hq.gen .E) = Z.E := fun _ =>
      (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
    have hg : φ.1 ∘ₗ (HqRep.toCqRootObj hq X).ρ (HqRoot.mk n (Hq.gen .g)) =
        (HqRep.toCqRootObj hq Y).ρ (HqRoot.mk n (Hq.gen .g)) ∘ₗ φ.1 := φ.2 _
    have hE : φ.1 ∘ₗ (HqRep.toCqRootObj hq X).ρ (HqRoot.mk n (Hq.gen .E)) =
        (HqRep.toCqRootObj hq Y).ρ (HqRoot.mk n (Hq.gen .E)) ∘ₗ φ.1 := φ.2 _
    rw [hρ, hρ, hg', hg'] at hg
    rw [hρ, hρ, hE', hE'] at hE
    exact ⟨⟨φ.1, hg, hE⟩, rfl⟩

/-- `E^n` lies in the image `K_q/(g^n - 1)` of `K_q`. -/
theorem E_pow_mem_HqRoot_Kq (n : ℕ) : HqRoot.mk n (Hq.gen .E ^ n : Hq k q) ∈ HqRoot.Kq n :=
  Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)), rfl⟩

end Root

/-- Degenerate: the unit object `V(0, 1)` has `ν = 0` (`n = 3`). -/
theorem nu_unit : CqRoot.nu 3 ⟨(0, 1), by decide⟩ = 0 := by decide

/-- `ν(V(1, 2)) = 2·1 - 2 + 1 = 1` in `ℤ/6` (`n = 3`). -/
theorem nu_one_two : CqRoot.nu 3 ⟨(1, 2), by decide⟩ = 1 := by decide

/-- Additivity on invertibles: `V(2,1) ⊗ V(2,1) = V(1,1)` (`n = 3`), and `ν` adds in `ℤ/6`. -/
theorem nu_additive_invertible :
    CqRoot.nu 3 ⟨(2, 1), by decide⟩ + CqRoot.nu 3 ⟨(2, 1), by decide⟩ =
      CqRoot.nu 3 ⟨(1, 1), by decide⟩ := by decide

/-- The unit `V(0, 1)` lies in `C_q^0` (`n = 3`). -/
theorem trivialPart_unit : (⟨(0, 1), by decide⟩ : {p : Fin 3 × ℕ // ¬ 3 ∣ p.2}) ∈
    CqRoot.trivialLabels 3 := by
  change CqRoot.nu 3 _ = 0; decide

/-- `V(2, 5)` (`ν = 4 - 5 + 1 = 0`) lies in `C_q^0` (`n = 3`). -/
theorem trivialPart_two_five : (⟨(2, 5), by decide⟩ : {p : Fin 3 × ℕ // ¬ 3 ∣ p.2}) ∈
    CqRoot.trivialLabels 3 := by
  change CqRoot.nu 3 _ = 0; decide

/-- Non-instance: `V(2, 2)` (`ν = 3 ≢ 0 mod 6`, though `≡ 0 mod 3`) is not in `C_q^0`. -/
theorem trivialPart_not_two_two : (⟨(2, 2), by decide⟩ : {p : Fin 3 × ℕ // ¬ 3 ∣ p.2}) ∉
    CqRoot.trivialLabels 3 := by
  change ¬ CqRoot.nu 3 _ = 0; decide

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `q = 2` in `ZMod 7`, a root of unity of order `3`. -/
def q7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- `V(0, 1)` (the unit) is an object of `C_q^0` at the root of unity `q = 2` of order `3` in
`ZMod 7`: a split summand `V(m, d)` of it has `d = 1` and `q^m = 1`, so `(m, d) = (0, 1)`. -/
theorem trivialPart_unit_obj :
    CqRoot.trivialPart (ZMod 7) q7 3 (HqRep.rootOfUnitySimple q7 3 ⟨(0, 1), by decide⟩) := by
  rintro ⟨⟨m, d⟩, hd⟩ i r hir
  have hri : ∀ x, r.1 (i.1 x) = x := fun x =>
    congrArg (fun φ : HqRep.rootOfUnitySimple q7 3 ⟨(m, d), hd⟩ ⟶ _ => φ.1 x) hir
  have hinj : Function.Injective i.1 := fun x y h => by rw [← hri x, ← hri y, h]
  have hd1 : d = 1 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [HqRep.rootOfUnitySimple, HqRep.block] at h1
    erw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    have : d ≠ 0 := fun h => hd (h ▸ dvd_zero 3)
    omega
  subst hd1
  have hX : (HqRep.rootOfUnitySimple q7 3 ⟨(0, 1), by decide⟩).g = LinearMap.id :=
    LinearMap.ext fun x => funext fun j => by
      fin_cases j; simp [HqRep.rootOfUnitySimple, HqRep.block]; rfl
  have hg : i.1 ((HqRep.rootOfUnitySimple q7 3 ⟨(m, 1), hd⟩).g (Pi.single 0 1)) =
      i.1 (Pi.single 0 1) := by
    have h := LinearMap.congr_fun i.2.1 (Pi.single 0 1)
    rw [hX] at h
    exact h
  have h0 := congrFun (hinj hg) 0
  simp only [HqRep.rootOfUnitySimple, HqRep.block] at h0
  fin_cases m
  · exact trivialPart_unit
  · change (2 : ZMod 7) * (Pi.single (0 : Fin 1) (1 : ZMod 7) : Fin 1 → ZMod 7) 0 = 1 at h0
    exact absurd h0 (by decide)
  · change (4 : ZMod 7) * (Pi.single (0 : Fin 1) (1 : ZMod 7) : Fin 1 → ZMod 7) 0 = 1 at h0
    exact absurd h0 (by decide)

/-- Non-instance at a genuine root of unity (`q = 2` of order `3` in `ZMod 7`): `V(2, 2)`
(`ν = 3 ≠ 0` in `ℤ/6`) is not an object of `C_q^0`; it is a split summand of itself. -/
theorem not_trivialPart_two_two_obj :
    ¬ CqRoot.trivialPart (ZMod 7) q7 3 (HqRep.rootOfUnitySimple q7 3 ⟨(2, 2), by decide⟩) :=
  fun h => trivialPart_not_two_two (h _ (CategoryTheory.CategoryStruct.id _)
    (CategoryTheory.CategoryStruct.id _) (CategoryTheory.Category.comp_id _))

/-- Every `V(m, d)` is a labelled object of `C_q`. -/
theorem isLabelled_rootOfUnitySimple (p : {p : Fin 3 × ℕ // ¬ 3 ∣ p.2}) :
    CqRoot.IsLabelled ℚ q2 3 (HqRep.rootOfUnitySimple q2 3 p) :=
  ⟨p, ⟨CategoryTheory.Iso.refl _⟩⟩

/-- An isomorphism of objects of `C_q` preserves the dimension. -/
theorem finrank_eq_of_iso {k : Type u} [Field k] {q : kˣ} {X Y : HqRep k q} (e : X ≅ Y) :
    Module.finrank k X.V = Module.finrank k Y.V := by
  have hri : ∀ x, e.inv.1 (e.hom.1 x) = x := fun x =>
    congrArg (fun φ : X ⟶ X => φ.1 x) e.hom_inv_id
  have hir : ∀ y, e.hom.1 (e.inv.1 y) = y := fun y =>
    congrArg (fun φ : Y ⟶ Y => φ.1 y) e.inv_hom_id
  exact LinearEquiv.finrank_eq
    (LinearEquiv.ofLinear e.hom.1 e.inv.1 (LinearMap.ext hir) (LinearMap.ext hri))

/-- The underlying map of an isomorphism of objects of `C_q` is injective. -/
theorem iso_hom_injective {k : Type u} [Field k] {q : kˣ} {X Y : HqRep k q} (e : X ≅ Y) :
    Function.Injective e.hom.1 := fun x y h => by
  have hri : ∀ x, e.inv.1 (e.hom.1 x) = x := fun x =>
    congrArg (fun φ : X ⟶ X => φ.1 x) e.hom_inv_id
  rw [← hri x, ← hri y, h]

/-- Every label `p` of `V(1, 2)` at `q = 2` of order `3` in `ZMod 7` has `ν(p) = 1`: the dimension
fixes `d = 2`, and the top vector (`E v = 0`, `g v = 2 v`) fixes `q^m = 2`, so `m = 1`. -/
theorem nu_of_iso_one_two (p : {p : Fin 3 × ℕ // ¬ 3 ∣ p.2})
    (e : HqRep.rootOfUnitySimple q7 3 ⟨(1, 2), by decide⟩ ≅ HqRep.rootOfUnitySimple q7 3 p) :
    CqRoot.nu 3 p = 1 := by
  obtain ⟨⟨m, d⟩, hd⟩ := p
  have hd2 : d = 2 := by
    have h := finrank_eq_of_iso e
    simp only [HqRep.rootOfUnitySimple, HqRep.block] at h
    erw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  subst hd2
  have hinj := iso_hom_injective e
  have hE0 : (HqRep.rootOfUnitySimple q7 3 ⟨(1, 2), by decide⟩).E (Pi.single 1 1) = 0 := by
    funext j; fin_cases j <;>
      simp [HqRep.rootOfUnitySimple, HqRep.block] <;> rfl
  have hg : (HqRep.rootOfUnitySimple q7 3 ⟨(1, 2), by decide⟩).g (Pi.single 1 1) =
      (2 : ZMod 7) • Pi.single 1 1 := by
    funext j; fin_cases j <;>
      simp [HqRep.rootOfUnitySimple, HqRep.block, q7] <;> rfl
  have hE : e.hom.1 0 = (HqRep.rootOfUnitySimple q7 3 ⟨(m, 2), hd⟩).E (e.hom.1 (Pi.single 1 1)) :=
    (congrArg e.hom.1 hE0).symm.trans (LinearMap.congr_fun e.hom.2.2 (Pi.single 1 1))
  have hG : e.hom.1 ((2 : ZMod 7) • Pi.single 1 1) =
      (HqRep.rootOfUnitySimple q7 3 ⟨(m, 2), hd⟩).g (e.hom.1 (Pi.single 1 1)) :=
    (congrArg e.hom.1 hg).symm.trans (LinearMap.congr_fun e.hom.2.1 (Pi.single 1 1))
  rw [map_zero] at hE
  replace hG : (2 : ZMod 7) • e.hom.1 (Pi.single 1 1) =
      (HqRep.rootOfUnitySimple q7 3 ⟨(m, 2), hd⟩).g (e.hom.1 (Pi.single 1 1)) :=
    (map_smul e.hom.1 _ _).symm.trans hG
  have hy0 : (0 : ZMod 7) = e.hom.1 (Pi.single 1 1) 0 := congrFun hE 1
  have hy1 : (2 : ZMod 7) * e.hom.1 (Pi.single 1 1) 1 = (q7 : ZMod 7) ^ (((m : ℕ) : ℤ) -
      ((2 : ℕ) : ℤ) + 1 + (((1 : Fin 2) : ℕ) : ℤ)) * e.hom.1 (Pi.single 1 1) 1 := congrFun hG 1
  have hne : e.hom.1 (Pi.single 1 1) 1 ≠ 0 := fun h => by
    have h0 : e.hom.1 (Pi.single 1 1) = 0 := funext fun j => by
      fin_cases j
      exacts [hy0.symm, h]
    exact absurd (congrFun (hinj (h0.trans (map_zero _).symm)) 1) (by decide)
  have h2 := mul_right_cancel₀ hne hy1
  fin_cases m
  · exact absurd h2 (by decide)
  · exact nu_one_two
  · exact absurd h2 (by decide)

/-- Test (object level): `ν(V(1, 2)) = 1` at `q = 2` of order `3` in `ZMod 7`, whatever label
`CqRoot.nuObj` chooses. -/
theorem nuObj_one_two :
    CqRoot.nuObj 3 (HqRep.rootOfUnitySimple q7 3 ⟨(1, 2), by decide⟩)
      ⟨_, ⟨CategoryTheory.Iso.refl _⟩⟩ = 1 := by
  have key : ∀ hX : CqRoot.IsLabelled (ZMod 7) q7 3
      (HqRep.rootOfUnitySimple q7 3 ⟨(1, 2), by decide⟩),
      CqRoot.nuObj 3 _ hX = 1 := fun hX =>
    nu_of_iso_one_two _ (Classical.choice (Exists.choose_spec hX))
  exact key _

/-- Non-instance: the block `q 0 3` of dimension `n = 3` is not labelled (`n ∣ 3`). -/
theorem not_isLabelled_block_three :
    ¬ CqRoot.IsLabelled (ZMod 7) q7 3 (HqRep.block q7 0 3) := by
  rintro ⟨⟨⟨m, d⟩, hd⟩, ⟨e⟩⟩
  have h := finrank_eq_of_iso e
  simp only [HqRep.rootOfUnitySimple, HqRep.block] at h
  erw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  exact hd (h ▸ dvd_refl 3)


end QuantumGroup.Sanity
