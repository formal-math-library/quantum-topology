import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSl2
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Casimir
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Weights of modules of type 1

The quantum `sl₂` actions on a module, weight vectors in submodules and quotients of modules of
type 1, singular vectors of finite-dimensional modules, and the exponent by which the Casimir
operator acts below a highest weight.
-/

noncomputable section

open Finsupp

namespace Canon

namespace CartanDatum

variable {I : Type*} {D : CartanDatum I}

lemma weightPairing_add_left (μ μ' : I → ℤ) (x : I →₀ ℤ) :
    D.weightPairing (μ + μ') x = D.weightPairing μ x + D.weightPairing μ' x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]; ring
  | single i n => simp; ring

lemma weightPairing_sub_left (μ μ' : I → ℤ) (x : I →₀ ℤ) :
    D.weightPairing (μ - μ') x = D.weightPairing μ x - D.weightPairing μ' x := by
  rw [eq_sub_iff_add_eq, ← weightPairing_add_left, sub_add_cancel]

/-- The exponent `2 (l + ρ, η) - (η, η)`; the Casimir operator acts on the weight `l - η` of a
module of highest weight `l` by `q` to minus this power. -/
def levelExponent (D : CartanDatum I) (l : I → ℤ) (η : I →₀ ℤ) : ℤ :=
  2 * D.weightPairing (l + D.weylVector) η - D.form η η

@[simp] lemma levelExponent_zero (l : I → ℤ) : D.levelExponent l 0 = 0 := by simp [levelExponent]

lemma levelExponent_add (l : I → ℤ) (ζ η : I →₀ ℤ) :
    D.levelExponent l (ζ + η) =
      D.levelExponent l ζ + D.levelExponent (l - D.weightLattice.rootHom ζ) η := by
  simp only [levelExponent, map_add, LinearMap.add_apply, weightPairing_add_left,
    weightPairing_sub_left, weightPairing_rootHom]
  rw [D.form_comm η ζ]
  ring

lemma levelExponent_single (l : I → ℤ) (i : I) :
    D.levelExponent l (single i 1) = 2 * ((D.d i : ℤ) * l i) := by
  simp [levelExponent, weylVector]
  ring

lemma levelExponent_eq (l : I → ℤ) (η : I →₀ ℤ) :
    D.levelExponent l η =
      D.weightPairing (l + (l - D.weightLattice.rootHom η) + (D.weylVector + D.weylVector)) η := by
  simp only [levelExponent, weightPairing_add_left, weightPairing_sub_left, weightPairing_rootHom]
  ring

/-- Below a dominant weight the exponent is positive at every dominant weight. -/
lemma levelExponent_pos {l : I → ℤ} {η : I →₀ ℤ} (hl : D.weightLattice.IsDominant l)
    (hμ : D.weightLattice.IsDominant (l - D.weightLattice.rootHom η)) (hη : 0 ≤ η) (h0 : η ≠ 0) :
    0 < D.levelExponent l η := by
  rw [levelExponent_eq]
  refine weightPairing_pos (fun i => ?_) hη h0
  have h1 : 0 ≤ l i := hl i
  have h2 : 0 ≤ (l - D.weightLattice.rootHom η) i := hμ i
  simp only [Pi.add_apply, weylVector]
  omega

/-- In finite type the exponent is non-negative at finitely many elements only. -/
lemma IsFiniteType.finite_setOf_levelExponent_nonneg (h : D.IsFiniteType) (l : I → ℤ) :
    {η : I →₀ ℤ | 0 ≤ D.levelExponent l η}.Finite := by
  obtain ⟨m, hm, hsurj⟩ := h.exists_smul_eq_rootHom
  obtain ⟨x, hx⟩ := hsurj (l + D.weylVector)
  have hinj : Function.Injective fun η : I →₀ ℤ => m • η - x :=
    fun a b e => smul_right_injective _ hm (sub_left_injective e)
  refine ((D.finite_setOf_form_self_le h (D.form x x)).preimage hinj.injOn).subset fun η hη => ?_
  have key : D.form η x = m * D.weightPairing (l + D.weylVector) η := by
    rw [← weightPairing_rootHom, hx, weightPairing_smul]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, D.form_comm x η, key]
  have : 0 ≤ m * m * D.levelExponent l η := mul_nonneg (mul_self_nonneg m) hη
  simp only [levelExponent] at this
  nlinarith

end CartanDatum

namespace QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V]

variable (D q V) in
/-- The eigenspace of `K i` for the eigenvalue `q_i ^ m`. -/
def kiSpace (i : I) (m : ℤ) : Submodule k V :=
  Module.End.eigenspace (Algebra.lsmul k k V (Ki i : QuantumGroup D.rootLattice q))
    (((q ^ D.d i) ^ m : kˣ) : k)

lemma mem_kiSpace {i : I} {m : ℤ} {v : V} : v ∈ kiSpace D q V i m ↔
    (Ki i : QuantumGroup D.rootLattice q) • v = (((q ^ D.d i) ^ m : kˣ) : k) • v := by
  simp [kiSpace]

lemma mem_kiSpace_of_mem_weightSpace {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D q V μ) (i : I) :
    v ∈ kiSpace D q V i (μ i) :=
  mem_kiSpace.2 (mem_weightSpace.1 hv i)

variable (D q V) in
/-- The operator of an element of the quantum group. -/
def actBy (u : QuantumGroup D.rootLattice q) : Module.End k V := Algebra.lsmul k k V u

@[simp] lemma actBy_apply (u : QuantumGroup D.rootLattice q) (v : V) :
    actBy D q V u v = u • v := rfl

lemma actBy_pow_apply (u : QuantumGroup D.rootLattice q) (n : ℕ) (v : V) :
    (actBy D q V u ^ n) v = u ^ n • v := by
  rw [actBy, ← map_pow]
  rfl

/-- `E i` and `F i` form a quantum `sl₂` action on every module. -/
lemma isQuantumSl2Action_EF (i : I) :
    IsQuantumSl2Action (q ^ D.d i) (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹
      (kiSpace D q V i) (actBy D q V (E i)) (actBy D q V (F i)) where
  e_mem {m v} hv := by
    rw [mem_kiSpace] at hv ⊢
    rw [actBy_apply, smul_smul, Ki_mul_E, smul_assoc, mul_smul, hv, smul_algebra_smul, smul_smul,
      ← Units.val_mul, ← zpow_add, D.a_self, add_comm]
  f_mem {m v} hv := by
    rw [mem_kiSpace] at hv ⊢
    rw [actBy_apply, smul_smul, Ki_mul_F, smul_assoc, mul_smul, hv, smul_algebra_smul, smul_smul,
      ← Units.val_mul, ← zpow_add, D.a_self, neg_add_eq_sub]
  commutator {m v} hv := by
    rw [mem_kiSpace] at hv
    have hK : (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice q) • v =
        (((q ^ D.d i) ^ (-m) : kˣ) : k) • v := by
      have e := congrArg (fun w => (((q ^ D.d i) ^ (-m) : kˣ) : k) •
        (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice q) • w) hv
      simp only [smul_smul, Ki_eq, K_neg_mul_K, one_smul, smul_algebra_smul] at e
      rwa [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul,
        eq_comm] at e
    simp only [actBy_apply, smul_smul]
    rw [sub_eq_iff_eq_add.1 (E_mul_F_self (R := D.rootLattice) (q := q) i), add_smul, smul_assoc,
      sub_smul, hv, hK, ← sub_smul, smul_smul, add_comm]

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq

/-- The components of a vector of a submodule lie in the submodule. -/
lemma mem_of_sum_mem (W : Submodule (QuantumGroup D.rootLattice q) V) {s : Finset (I → ℤ)}
    {v : (I → ℤ) → V} (hv : ∀ μ ∈ s, v μ ∈ weightSpace D q V μ) (h : ∑ μ ∈ s, v μ ∈ W) :
    ∀ μ ∈ s, v μ ∈ W := by
  intro μ hμ
  rw [← Submodule.Quotient.mk_eq_zero W]
  refine ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
    (iSupIndep_weightSpace (V := V ⧸ W) (D := D) hq)) s (fun ν => Submodule.Quotient.mk (v ν))
    (fun ν hν => ?_) ?_ μ hμ
  · rw [mem_weightSpace]
    intro i
    rw [← Submodule.Quotient.mk_smul, mem_weightSpace.1 (hv ν hν) i, Submodule.Quotient.mk_smul]
  · simp only [← Submodule.mkQ_apply, ← map_sum]
    exact (Submodule.Quotient.mk_eq_zero W).2 h

omit hq in
lemma weightSpace_submodule (W : Submodule (QuantumGroup D.rootLattice q) V) {μ : I → ℤ} {w : W} :
    w ∈ weightSpace D q W μ ↔ (w : V) ∈ weightSpace D q V μ := by
  simp [mem_weightSpace, Subtype.ext_iff]

/-- A submodule of a module of type 1 is of type 1. -/
lemma IsTypeOne.submodule (hV : IsTypeOne D q V)
    (W : Submodule (QuantumGroup D.rootLattice q) V) : IsTypeOne D q W := by
  classical
  refine eq_top_iff.2 fun w _ => ?_
  have hw : (w : V) ∈ ⨆ μ, weightSpace D q V μ := by
    rw [show ⨆ μ, weightSpace D q V μ = ⊤ from hV]; trivial
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hw
  obtain ⟨g, hg, hsum⟩ := hw
  have hmem : ∀ μ ∈ g.support, g μ ∈ W := mem_of_sum_mem hq W (fun μ _ => hg μ) (by
    have := w.2
    rwa [← hsum] at this)
  have hval : w = ∑ μ ∈ g.support.attach, (⟨g μ, hmem μ μ.2⟩ : W) := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum, ← hsum]
    exact (g.support.sum_attach (fun μ => g μ)).symm
  rw [hval]
  exact sum_mem fun μ _ => Submodule.mem_iSup_of_mem μ.1 ((weightSpace_submodule W).2 (hg _))

omit hq in
/-- The image of a module of type 1 is of type 1. -/
lemma IsTypeOne.of_surjective (hV : IsTypeOne D q V) {W : Type*} [AddCommGroup W] [Module k W]
    [Module (QuantumGroup D.rootLattice q) W] [IsScalarTower k (QuantumGroup D.rootLattice q) W]
    (φ : V →ₗ[QuantumGroup D.rootLattice q] W) (hφ : Function.Surjective φ) :
    IsTypeOne D q W := by
  refine eq_top_iff.2 fun w hw => ?_
  clear hw
  obtain ⟨v, rfl⟩ := hφ w
  have hv : v ∈ ⨆ μ, weightSpace D q V μ := by
    rw [show ⨆ μ, weightSpace D q V μ = ⊤ from hV]; trivial
  induction hv using Submodule.iSup_induction' with
  | mem μ v hv =>
    refine Submodule.mem_iSup_of_mem μ (mem_weightSpace.2 fun i => ?_)
    rw [← map_smul, mem_weightSpace.1 hv i, φ.map_smul_of_tower]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb

/-- Weight vectors of a quotient of a module of type 1 lift to weight vectors. -/
lemma IsTypeOne.exists_weight_preimage (hV : IsTypeOne D q V) {W : Type*} [AddCommGroup W]
    [Module k W] [Module (QuantumGroup D.rootLattice q) W]
    [IsScalarTower k (QuantumGroup D.rootLattice q) W]
    (φ : V →ₗ[QuantumGroup D.rootLattice q] W) (hφ : Function.Surjective φ) {μ : I → ℤ} {w : W}
    (hw : w ∈ weightSpace D q W μ) : ∃ v ∈ weightSpace D q V μ, φ v = w := by
  obtain ⟨x, rfl⟩ := hφ w
  have hx : x ∈ weightSpace D q V μ ⊔ ⨆ (ν) (_ : ν ≠ μ), weightSpace D q V ν := by
    rw [← iSup_split_single, show ⨆ μ, weightSpace D q V μ = ⊤ from hV]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  have hmap : ∀ ν, ∀ v ∈ weightSpace D q V ν, φ v ∈ weightSpace D q W ν := fun ν v hv =>
    mem_weightSpace.2 fun i => by rw [← map_smul, mem_weightSpace.1 hv i, φ.map_smul_of_tower]
  have hb' : φ b ∈ ⨆ (ν) (_ : ν ≠ μ), weightSpace D q W ν := by
    have : (φ.restrictScalars k) b ∈
        (⨆ (ν) (_ : ν ≠ μ), weightSpace D q V ν).map (φ.restrictScalars k) :=
      Submodule.mem_map_of_mem hb
    simp only [Submodule.map_iSup] at this
    refine SetLike.le_def.1 (iSup₂_mono fun ν _ => ?_) this
    rintro _ ⟨v, hv, rfl⟩
    exact hmap ν v hv
  refine ⟨a, ha, ?_⟩
  have h0 : φ b = 0 := by
    refine Submodule.disjoint_def.1 ((iSupIndep_weightSpace hq) μ) _ ?_ hb'
    have := sub_mem hw (hmap μ a ha)
    rwa [map_add, add_sub_cancel_left] at this
  rw [map_add, h0, add_zero]

section FiniteDimensional

variable [FiniteDimensional k V]

lemma finite_weights : {μ : I → ℤ | weightSpace D q V μ ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq)

/-- On a finite-dimensional module every `F i` kills every weight vector after finitely many
steps. -/
lemma exists_F_pow_smul_eq_zero {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D q V μ) (i : I) :
    ∃ n : ℕ, (F i : QuantumGroup D.rootLattice q) ^ n • v = 0 := by
  by_contra! h
  have hmem : ∀ n : ℕ, (F i : QuantumGroup D.rootLattice q) ^ n • v ∈
      weightSpace D q V (μ - (n : ℤ) • D.weightLattice.root i) := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', mul_smul, Nat.cast_succ, add_smul, one_smul, ← sub_sub]
      exact F_smul_mem_weightSpace ih i
  refine Set.infinite_range_of_injective (f := fun n : ℕ =>
    μ - (n : ℤ) • D.weightLattice.root i) (fun a b e => ?_)
        ((finite_weights (V := V) (D := D) hq).subset ?_)
  · have := congrFun (sub_right_injective e) i
    simp only [Pi.smul_apply, smul_eq_mul, CartanDatum.weightLattice, D.a_self] at this
    omega
  · rintro _ ⟨n, rfl⟩ hbot
    exact h n ((Submodule.eq_bot_iff _).1 hbot _ (hmem n))

/-- A non-zero finite-dimensional module of type 1 has a singular vector. -/
lemma exists_singular [Nontrivial V] (hD : D.IsFiniteType) (hV : IsTypeOne D q V) :
    ∃ μ, ∃ v, IsHighestWeightVector D q V μ v := by
  classical
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ, weightSpace D q V μ ≠ ⊥ := by
    by_contra! h
    have := hV
    simp [IsTypeOne, h] at this
  have := hD.1
  cases nonempty_fintype I
  obtain ⟨ν, ⟨hν0, hν⟩, hmax⟩ := Set.Finite.exists_maximalFor (fun ν : I →₀ ℤ => ∑ i, ν i)
    {ν | 0 ≤ ν ∧ weightSpace D q V (μ₀ + D.weightLattice.rootHom ν) ≠ ⊥}
    (((finite_weights (V := V) (D := D) hq).preimage (f := fun ν => μ₀ + D.weightLattice.rootHom ν)
      (((add_right_injective μ₀).comp hD.rootHom_injective).injOn)).subset fun ν h => h.2)
    ⟨0, le_rfl, by simpa using hμ₀⟩
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hν
  refine ⟨_, v, hv0, hv, fun i => by_contra fun hne => ?_⟩
  have hmem := E_smul_mem_weightSpace hv i
  rw [add_assoc, show D.weightLattice.root i = D.weightLattice.rootHom (single i 1) by simp,
    ← map_add] at hmem
  have hle := hmax (j := ν + single i 1) ⟨add_nonneg hν0 (single_nonneg.2 zero_le_one),
    (Submodule.ne_bot_iff _).2 ⟨_, hmem, hne⟩⟩ (by
      simp [Finset.sum_add_distrib, Finsupp.single_apply])
  simp [Finset.sum_add_distrib, Finsupp.single_apply] at hle

/-- The weight of a singular vector of a finite-dimensional module is dominant. -/
lemma isDominant_of_singular {μ : I → ℤ} {v : V} (hv : IsHighestWeightVector D q V μ v) :
    D.weightLattice.IsDominant μ := by
  intro i
  obtain ⟨n, hn⟩ := exists_F_pow_smul_eq_zero hq hv.2.1 i
  exact (isQuantumSl2Action_EF (V := V) i).nonneg_of_e_eq_zero (Pos.not_isOfFinOrder_qi D hq i)
    (inv_ne_zero (qi_sub_inv_ne_zero D hq i)) (mem_kiSpace_of_mem_weightSpace hv.2.1 i)
    (hv.2.2 i) hv.1 (n := n) (by rw [actBy_pow_apply, hn])

end FiniteDimensional

end QuantumGroup

end Canon

end
