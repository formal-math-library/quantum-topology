/-
Tests for the highest weight spaces of a module over `U_q(𝔤)`.
-/
import Canon.Published3.QuantumGroup.HighestWeightSpace
import Canon.QuantumGroup.WeightModule.Sanity
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.VermaLift

/-!
# Tests for the highest weight spaces

* The vectors of the highest weight space are zero and the highest weight vectors.
* They are the images of the generator under the module maps out of the Verma module.
* In the Weyl modules of a quantum group of rank one the highest weight space of the highest
  weight is the line of `e_0`, the others are zero.
* In the tensor square of the module of dimension two of quantum `𝔰𝔩₂` the weight `0` has
  multiplicity two and its highest weight space is a line.
-/

namespace Published3.QuantumGroup.HighestWeightSpaceSanity

open _root_.QuantumGroup

open scoped TensorProduct

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- Link. The highest weight space consists of zero and the highest weight vectors. -/
theorem mem_highestWeightSpace_iff (wt : Λ →+ ℤ) (v : V) :
    v ∈ highestWeightSpace q R V wt ↔ v = 0 ∨ IsHighestWeightVector q R V wt v := by
  have e : v ∈ highestWeightSpace q R V wt ↔
      v ∈ weightSpace q R V wt ∧ ∀ i, Uq.E k q R i • v = 0 := by
    simp [highestWeightSpace]
  rw [e]
  constructor
  · intro h
    by_cases hv : v = 0
    · exact Or.inl hv
    · exact Or.inr ⟨hv, h⟩
  · rintro (rfl | h)
    · exact ⟨Submodule.zero_mem _, fun i => smul_zero _⟩
    · exact h.2

/-- Property. The vectors of the highest weight space of weight `wt` are the images of the
generator under the module maps out of the Verma module of weight `wt`, each of one map. -/
theorem mem_highestWeightSpace_iff_existsUnique (wt : Λ →+ ℤ) (v : V) :
    v ∈ highestWeightSpace q R V wt ↔
      ∃! f : VermaModuleB q R wt →ₗ[Uq k q R] V, f (vermaVac q R wt) = v := by
  rw [mem_highestWeightSpace_iff]
  constructor
  · intro h
    have h' : v ∈ weightSpace q R V wt ∧ ∀ i, Uq.E k q R i • v = 0 := by
      rcases h with rfl | h
      · exact ⟨Submodule.zero_mem _, fun i => smul_zero _⟩
      · exact h.2
    exact ⟨VermaModuleB.lift q R wt v h'.2 h'.1, VermaModuleB.lift_vermaVac,
      fun f hf => VermaModuleB.eq_lift hf⟩
  · rintro ⟨f, rfl, -⟩
    by_cases h0 : f (vermaVac q R wt) = 0
    · exact Or.inl h0
    · refine Or.inr ⟨h0, fun μ => ?_, fun i => ?_⟩
      · rw [← map_smul, _root_.QuantumGroup.K_smul_vermaVac,
          ← IsScalarTower.algebraMap_smul (Uq k q R), map_smul, IsScalarTower.algebraMap_smul]
      · rw [← map_smul, _root_.QuantumGroup.E_smul_vermaVac, map_zero]

/-- Property. A homomorphism of modules maps highest weight spaces to highest weight spaces. -/
theorem map_highestWeightSpace_le {W : Type*} [AddCommGroup W] [Module k W] [Module (Uq k q R) W]
    [IsScalarTower k (Uq k q R) W] (f : V →ₗ[Uq k q R] W) (wt : Λ →+ ℤ) {v : V}
    (hv : v ∈ highestWeightSpace q R V wt) : f v ∈ highestWeightSpace q R W wt := by
  rw [mem_highestWeightSpace_iff_existsUnique] at hv ⊢
  obtain ⟨g, rfl, -⟩ := hv
  exact ⟨f ∘ₗ g, rfl, fun g' hg' => VermaModuleB.hom_ext hg'⟩

end General

section RankOne

open Sl2Weyl

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ} {wt : Λ →+ ℤ} {n : ℕ}
variable (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
  (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ))

/-- Example. In the Weyl module of dimension `n + 1` of a quantum group of rank one, with basis
`e_0, …, e_n`, the highest weight space of the highest weight is the line of `e_0`. -/
theorem highestWeightSpace_weylModule (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    highestWeightSpace q R (WeylModule q R wt n hv hwt) wt =
      Submodule.span k {basisVec q R wt n hv hwt 0} := by
  ext y
  rw [mem_highestWeightSpace_iff, Submodule.mem_span_singleton,
    WeightModuleSanity.isHighestWeightVector_weylModule_iff hv hwt hq]
  constructor
  · rintro (rfl | ⟨-, c, -, rfl⟩)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    by_cases hc : c = 0
    · exact Or.inl (by rw [hc, zero_smul])
    · exact Or.inr ⟨rfl, c, hc, rfl⟩

/-- Counterexample. The highest weight space of the Weyl module at any other weight is zero,
also at the weights that the module has. -/
theorem highestWeightSpace_weylModule_of_ne (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) {wt' : Λ →+ ℤ}
    (h : wt' ≠ wt) : highestWeightSpace q R (WeylModule q R wt n hv hwt) wt' = ⊥ := by
  ext y
  rw [mem_highestWeightSpace_iff, Submodule.mem_bot,
    WeightModuleSanity.isHighestWeightVector_weylModule_iff hv hwt hq]
  exact ⟨fun hy => hy.resolve_right fun hy => h hy.1, Or.inl⟩

end RankOne

section Plane

open Sl2Weyl

/-- Example. In the module of dimension two of quantum `𝔰𝔩₂` at `q = 2` the vector `e_0` lies in
the highest weight space of weight `ϖ`. -/
theorem ratBasisVec_zero_mem_highestWeightSpace :
    ratBasisVec 1 0 ∈ highestWeightSpace unitTwo ratDatum (RatWeylModule 1) (ratWeight 1) :=
  (mem_highestWeightSpace_iff _ _).2
    (Or.inr WeightModuleSanity.isHighestWeightVector_ratBasisVec_zero)

/-- Counterexample. In the module of dimension two of quantum `𝔰𝔩₂` at `q = 2`, which has the
weights `ϖ` and `-ϖ`, the highest weight space of weight `-ϖ` is zero. -/
theorem highestWeightSpace_ratWeylModule_neg :
    highestWeightSpace unitTwo ratDatum (RatWeylModule 1) (ratWeight (-1)) = ⊥ := by
  refine highestWeightSpace_weylModule_of_ne ratWeyl_hv (ratWeyl_hwt 1) unitTwo_pow_ne_one ?_
  intro h
  have h1 := DFunLike.congr_fun h (Finsupp.single () 1)
  simp [ratWeight_apply] at h1

end Plane

section TensorSquare

open Sl2Weyl

/-- The tensor square of the module of dimension two of quantum `𝔰𝔩₂` over `ℚ` at `q = 2`: the
quantum group acts through its coproduct. -/
noncomputable abbrev squareRep : Uq ℚ unitTwo ratDatum →ₐ[ℚ]
    Module.End ℚ (RatWeylModule 1 ⊗[ℚ] RatWeylModule 1) :=
  Hopf.tensorRep (Algebra.lsmul ℚ ℚ (RatWeylModule 1)) (Algebra.lsmul ℚ ℚ (RatWeylModule 1))

/-- The generator `E` acts on the tensor square by `E ⊗ K + 1 ⊗ E`. -/
theorem squareRep_E (v w : RatWeylModule 1) :
    squareRep (Uq.E ℚ unitTwo ratDatum ()) (v ⊗ₜ w) =
      (Uq.E ℚ unitTwo ratDatum () • v) ⊗ₜ[ℚ] (Uq.K ℚ unitTwo ratDatum (Finsupp.single () 1) • w) +
        v ⊗ₜ[ℚ] (Uq.E ℚ unitTwo ratDatum () • w) := by
  rw [squareRep, Hopf.tensorRep_eq_extTensorRep, Uq.comul_apply, Uq.comul_E, map_add,
    Hopf.extTensorRep_tmul, Hopf.extTensorRep_tmul, map_one]
  rfl

/-- The generators `K μ` act on the tensor square by `K μ ⊗ K μ`. -/
theorem squareRep_K (μ : Unit →₀ ℤ) (v w : RatWeylModule 1) :
    squareRep (Uq.K ℚ unitTwo ratDatum μ) (v ⊗ₜ w) =
      (Uq.K ℚ unitTwo ratDatum μ • v) ⊗ₜ[ℚ] (Uq.K ℚ unitTwo ratDatum μ • w) := by
  rw [squareRep, Hopf.tensorRep_eq_extTensorRep, Uq.comul_apply, Uq.comul_K,
    Hopf.extTensorRep_tmul]
  rfl

/-- In the module of dimension two `E e_0 = 0`. -/
theorem E_smul_zero : Uq.E ℚ unitTwo ratDatum () • ratBasisVec 1 0 = 0 :=
  E_smul_basisVec_zero _

/-- In the module of dimension two `E e_1 = e_0`. -/
theorem E_smul_one : Uq.E ℚ unitTwo ratDatum () • ratBasisVec 1 1 = ratBasisVec 1 0 := by
  have h := E_smul_basisVec_succ (q := unitTwo) (R := ratDatum) (wt := ratWeight 1) (n := 1)
    (hv := ratWeyl_hv) (hwt := ratWeyl_hwt 1) () 0 (by norm_num)
  rw [show ((1 - 0 : ℕ) : ℤ) = 1 by norm_num, qInt_one, one_smul] at h
  exact h

/-- In the module of dimension two `K e_0 = 2 e_0`. -/
theorem K_smul_zero : Uq.K ℚ unitTwo ratDatum (Finsupp.single () 1) • ratBasisVec 1 0 =
    (2 : ℚ) • ratBasisVec 1 0 := by
  rw [K_smul_ratBasisVec]
  congr 1
  simp [unitTwo]

/-- In the module of dimension two `K e_1 = 2⁻¹ e_1`. -/
theorem K_smul_one : Uq.K ℚ unitTwo ratDatum (Finsupp.single () 1) • ratBasisVec 1 1 =
    (2⁻¹ : ℚ) • ratBasisVec 1 1 := by
  rw [K_smul_ratBasisVec]
  congr 1
  simp [unitTwo]

/-- The basis `e_0`, `e_1` of the module of dimension two. -/
noncomputable def planeBasis : Module.Basis (Fin 2) ℚ (RatWeylModule 1) :=
  (Pi.basisFun ℚ (Fin 2)).map
    (RepModule.of (columnRep (rep unitTwo ratDatum (ratWeight 1) 1 ratWeyl_hv (ratWeyl_hwt 1))))

/-- The vectors of the basis. -/
theorem planeBasis_apply (j : Fin 2) : planeBasis j = ratBasisVec 1 j := by
  rw [planeBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

/-- The highest weight space of weight `0` of the tensor square: the vectors that every `K μ`
fixes and that `E` kills. -/
theorem mem_highestWeightSpace_square_iff (x : RatWeylModule 1 ⊗[ℚ] RatWeylModule 1) :
    RepModule.of squareRep x ∈ highestWeightSpace unitTwo ratDatum (RepModule squareRep) 0 ↔
      (∀ μ, squareRep (Uq.K ℚ unitTwo ratDatum μ) x = x) ∧
        squareRep (Uq.E ℚ unitTwo ratDatum ()) x = 0 := by
  simp [highestWeightSpace, weightSpace]

/-- Value. In the tensor square of the module of dimension two of quantum `𝔰𝔩₂` at `q = 2`, whose
weight `0` has multiplicity two, the highest weight space of weight `0` is the line of
`2 e_0 ⊗ e_1 - e_1 ⊗ e_0`: the tensor square contains the trivial module once. -/
theorem highestWeightSpace_square :
    highestWeightSpace unitTwo ratDatum (RepModule squareRep) 0 =
      Submodule.span ℚ {RepModule.of squareRep
        ((2 : ℚ) • ratBasisVec 1 0 ⊗ₜ ratBasisVec 1 1 - ratBasisVec 1 1 ⊗ₜ ratBasisVec 1 0)} := by
  have hb (i j : Fin 2) : ratBasisVec 1 i ⊗ₜ[ℚ] ratBasisVec 1 j =
      (planeBasis.tensorProduct planeBasis) (i, j) := by
    rw [Module.Basis.tensorProduct_apply, planeBasis_apply, planeBasis_apply]
  refine le_antisymm (fun y hy => ?_) ?_
  · obtain ⟨x, rfl⟩ := (RepModule.of squareRep).surjective y
    obtain ⟨hK, hE⟩ := (mem_highestWeightSpace_square_iff x).1 hy
    replace hK := hK (Finsupp.single () 1)
    have hx := (planeBasis.tensorProduct planeBasis).sum_repr x
    generalize (planeBasis.tensorProduct planeBasis).repr x = c at hx
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hx
    simp only [Module.Basis.tensorProduct_apply, planeBasis_apply] at hx
    rw [← hx] at hK hE ⊢
    simp only [map_add, map_smul, squareRep_K, squareRep_E, K_smul_zero, K_smul_one, E_smul_zero,
      E_smul_one, TensorProduct.tmul_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      ← TensorProduct.smul_tmul'] at hK hE
    simp only [hb] at hK hE
    have h1 := congrArg (fun z => (planeBasis.tensorProduct planeBasis).repr z (0, 0)) hK
    have h2 := congrArg (fun z => (planeBasis.tensorProduct planeBasis).repr z (0, 0)) hE
    have h3 := congrArg (fun z => (planeBasis.tensorProduct planeBasis).repr z (0, 1)) hE
    simp [-Module.Basis.tensorProduct_apply, -Module.Basis.tensorProduct_repr_tmul_apply]
      at h1 h2 h3
    rw [Submodule.mem_span_singleton]
    refine ⟨-c (1, 0), ?_⟩
    have h1' : c (0, 0) = 0 := by linarith
    have h2' : c (0, 1) = -(c (1, 0) * 2) := by linarith
    rw [← map_smul, h1', h2', h3]
    congr 1
    module
  · rw [Submodule.span_singleton_le_iff_mem, mem_highestWeightSpace_square_iff]
    constructor
    · intro μ
      have e (a b : Fin 2) (h : a ≠ b) : squareRep (Uq.K ℚ unitTwo ratDatum μ)
          (ratBasisVec 1 a ⊗ₜ ratBasisVec 1 b) = ratBasisVec 1 a ⊗ₜ ratBasisVec 1 b := by
        have h0 : (((1 : ℕ) : ℤ) - 2 * ((b : ℕ) : ℤ)) * μ () +
            (((1 : ℕ) : ℤ) - 2 * ((a : ℕ) : ℤ)) * μ () = 0 := by
          fin_cases a <;> fin_cases b <;> simp at h ⊢
        rw [squareRep_K, K_smul_ratBasisVec, K_smul_ratBasisVec, TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul', smul_smul, ← Units.val_mul, ← zpow_add, h0, zpow_zero,
          Units.val_one, one_smul]
      rw [map_sub, map_smul, e 0 1 (by decide), e 1 0 (by decide)]
    · rw [map_sub, map_smul, squareRep_E, squareRep_E, K_smul_zero, K_smul_one, E_smul_zero,
        E_smul_one, TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.tmul_smul,
        zero_add, add_zero, sub_self]

end TensorSquare

end Published3.QuantumGroup.HighestWeightSpaceSanity
