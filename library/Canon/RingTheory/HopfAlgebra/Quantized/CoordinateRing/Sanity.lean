import Canon.RingTheory.HopfAlgebra.Quantized.CoordinateRing
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Canon.Models.QuantumSl2.Basis
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Data.Matrix.Basis

open TensorProduct

universe v

namespace QuantizedCoordinateRingSanity

section RestrictedDual

variable {k : Type*} [Field k] {A : Type v} [Ring A] [Algebra k A]

/-- Test (EGNO Remark 1.12.3): if `A` has no nonzero finite-dimensional modules, `A° = 0`.
Catalogue: qt-def-hopf-dual-restricted-dual-of-a-hopf-algebra. -/
theorem restrictedDual_eq_bot_of_no_finiteDimensional_module
    (hA : ∀ (M : Type v) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
      [FiniteDimensional k M], Subsingleton M) :
    Algebra.restrictedDual k A = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  obtain ⟨I, _, hIf, hf⟩ := hf
  have : FiniteDimensional k (A ⧸ I) :=
    LinearEquiv.finiteDimensional (Submodule.Quotient.restrictScalarsEquiv k I)
  have := hA (A ⧸ I)
  have h1 : (1 : A) ∈ I := (Submodule.Quotient.mk_eq_zero I).1 (Subsingleton.elim _ _)
  refine (Submodule.mem_bot k).2 (LinearMap.ext fun a => ?_)
  simpa using hf a (by simpa using I.mul_mem_left a h1)

/-- Degenerate case: for a finite-dimensional algebra every functional is in `A°` (`I = 0`).
Catalogue: qt-def-hopf-dual-restricted-dual-of-a-hopf-algebra. -/
theorem restrictedDual_eq_top [FiniteDimensional k A] : Algebra.restrictedDual k A = ⊤ := by
  refine eq_top_iff.2 fun f _ => ⟨⊥, ⟨fun b h => by rw [Ideal.mem_bot] at h ⊢; rw [h, zero_mul]⟩,
    ?_, fun a ha => by rw [Ideal.mem_bot.1 ha, map_zero]⟩
  exact LinearEquiv.finiteDimensional (Submodule.quotEquivOfEqBot _ rfl).symm

/-- `A°` is stable under the regular bimodule action: `f ∈ A° → Y · f · X ∈ A°`.
Catalogue: qt-def-hopf-dual-restricted-dual-of-a-hopf-algebra. -/
theorem regularBimoduleAction_mem_restrictedDual (Y X : A) {f : Module.Dual k A}
    (hf : f ∈ Algebra.restrictedDual k A) :
    Algebra.regularBimoduleAction k Y X f ∈ Algebra.restrictedDual k A := by
  obtain ⟨I, hI, hIf, hf⟩ := hf
  exact ⟨I, hI, hIf, fun a ha => by
    rw [Algebra.regularBimoduleAction_apply]
    exact hf _ (I.mul_mem_left X (I.mul_mem_right Y ha))⟩

end RestrictedDual

/-- The counit of a bialgebra lies in `A°` (it vanishes on the codimension-one ideal `ker ε`).
Catalogue: qt-def-hopf-dual-restricted-dual-of-a-hopf-algebra. -/
theorem counit_mem_restrictedDual {k : Type*} [Field k] {A : Type*} [Ring A] [Bialgebra k A] :
    (Coalgebra.counit : A →ₗ[k] k) ∈ Algebra.restrictedDual k A := by
  refine ⟨RingHom.ker (Bialgebra.counitAlgHom k A), inferInstance, ?_,
    fun a ha => by simpa [RingHom.mem_ker] using ha⟩
  have hker : LinearMap.ker (Coalgebra.counit : A →ₗ[k] k) =
      (RingHom.ker (Bialgebra.counitAlgHom k A)).restrictScalars k := by
    ext a
    simp [RingHom.mem_ker]
  exact LinearEquiv.finiteDimensional
    ((Submodule.quotEquivOfEq _ _ hker).symm ≪≫ₗ
      (Coalgebra.counit : A →ₗ[k] k).quotKerEquivRange).symm

/-- Agreement with Pairing's finite dual: for a bialgebra `H`, `f ∈ H°` (`f` vanishes on a cofinite
two-sided ideal) iff `f` is a matrix coefficient `u ↦ φ(ρ(u) v)` of a finite-dimensional
representation, i.e. `f ∈ HopfAlgebra.finiteDual k H`. (→) `f` is the matrix coefficient of the
class of `1` in `H ⧸ I`, carried to `Fin n → k`; (←) a matrix coefficient vanishes on `ker ρ`.
Catalogue: qt-def-hopf-dual-restricted-dual-of-a-hopf-algebra. -/
theorem mem_restrictedDual_iff_mem_finiteDual {k : Type*} [Field k] {H : Type*} [Ring H]
    [Bialgebra k H] (f : Module.Dual k H) :
    f ∈ Algebra.restrictedDual k H ↔ WithConv.toConv f ∈ HopfAlgebra.finiteDual k H := by
  constructor
  · rintro ⟨I, hI, hIf, hf⟩
    have : FiniteDimensional k (H ⧸ I) :=
      LinearEquiv.finiteDimensional (Submodule.Quotient.restrictScalarsEquiv k I)
    let e := (Module.finBasis k (H ⧸ I)).equivFun
    let fbar : Module.Dual k (H ⧸ I) := (I.restrictScalars k).liftQ f (fun a ha => hf a ha) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv k I).symm.toLinearMap
    let X : HopfAlgebra.FDRep k H := ⟨Fin (Module.finrank k (H ⧸ I)) → k,
      (e.conjAlgEquiv k).toAlgHom.comp ((Algebra.lmul k (H ⧸ I)).comp (Ideal.Quotient.mkₐ k I))⟩
    refine ⟨X, e (Ideal.Quotient.mk I 1), fbar ∘ₗ e.symm.toLinearMap, ?_⟩
    congr 1
    ext u
    simp only [map_one, AlgHom.comp_toLinearMap, AlgEquiv.toAlgHom_toLinearMap, LinearMap.coe_comp,
      LinearEquiv.coe_coe, AlgEquiv.coe_toLinearEquiv, AlgHom.coe_toLinearMap,
      Algebra.coe_lmul_eq_mul, Ideal.Quotient.mkₐ_eq_mk, Function.comp_apply,
      LinearMap.applyₗ_apply_apply, LinearEquiv.conjAlgEquiv_apply_apply,
      LinearEquiv.symm_apply_apply, LinearMap.mul_apply_apply, mul_one, X, fbar]
    rfl
  · rintro ⟨X, v, φ, hf⟩
    obtain rfl : φ ∘ₗ LinearMap.applyₗ v ∘ₗ X.ρ.toLinearMap = f := congrArg WithConv.ofConv hf
    refine ⟨RingHom.ker X.ρ, inferInstance, ?_, fun a ha => ?_⟩
    · have hker : LinearMap.ker X.ρ.toLinearMap = (RingHom.ker X.ρ).restrictScalars k := by
        ext a
        simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Submodule.restrictScalars_mem,
          RingHom.mem_ker]
      exact LinearEquiv.finiteDimensional
        ((Submodule.quotEquivOfEq _ _ hker).symm ≪≫ₗ X.ρ.toLinearMap.quotKerEquivRange).symm
    · rw [RingHom.mem_ker] at ha
      simp only [LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply, ha,
        map_zero]

section Action

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- The left action is a left action: `Y · (Y' · f) = (Y Y') · f`, i.e. `(Y · f)(u) = f(u Y)`.
Catalogue: qt-def-regular-bimodule-action-on-the-dual-of-a-hopf-algebra. -/
theorem regularBimoduleAction_mul_left (Y Y' : A) (f : Module.Dual k A) :
    Algebra.regularBimoduleAction k (Y * Y') 1 f =
      Algebra.regularBimoduleAction k Y 1 (Algebra.regularBimoduleAction k Y' 1 f) := by
  ext u
  simp [mul_assoc]

/-- The right action is a right action: `(f · X) · X' = f · (X X')`, i.e. `(f · X)(u) = f(X u)`.
Catalogue: qt-def-regular-bimodule-action-on-the-dual-of-a-hopf-algebra. -/
theorem regularBimoduleAction_mul_right (X X' : A) (f : Module.Dual k A) :
    Algebra.regularBimoduleAction k 1 (X * X') f =
      Algebra.regularBimoduleAction k 1 X' (Algebra.regularBimoduleAction k 1 X f) := by
  ext u
  simp [mul_assoc]

/-- Degenerate case: the unit acts trivially on both sides, `1 · f · 1 = f`.
Catalogue: qt-def-regular-bimodule-action-on-the-dual-of-a-hopf-algebra. -/
theorem regularBimoduleAction_one_one :
    Algebra.regularBimoduleAction k (1 : A) 1 = LinearMap.id := by
  ext f u
  simp only [Algebra.regularBimoduleAction_apply, mul_one, one_mul, LinearMap.id_coe, id_eq]

end Action

section HighestWeight

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Bialgebra k A] {P : Type*}

/-- The defining formula (B–Z (9.8)): `Δ_ν(F K_μ E) = ε(F) q^{(ν|μ)} ε(E)` for `F ∈ U⁻`, `E ∈ U⁺`.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem highestWeightFunctional_apply (Um Up : Subalgebra k A) (K : P → A) (qPair : P → P → k)
    (h : Function.Bijective (Algebra.triangularMul k Um Up K)) (ν μ : P) (F : Um) (E : Up) :
    Bialgebra.highestWeightFunctional Um Up K qPair h ν ((F : A) * K μ * E) =
      Coalgebra.counit (F : A) * qPair ν μ * Coalgebra.counit (E : A) := by
  have hx : (F : A) * K μ * E =
      Algebra.triangularMul k Um Up K (F ⊗ₜ (Finsupp.single μ 1 ⊗ₜ E)) := by
    simp [Algebra.triangularMul, mul_assoc]
  rw [hx, Bialgebra.highestWeightFunctional, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← LinearEquiv.ofBijective_apply _ (hf := h), LinearEquiv.symm_apply_apply]
  simp [mul_assoc]

/-- Degenerate case: with `K_0 = 1`, `Δ_ν(1) = q^{(ν|0)}` (so `Δ_ν(1) = 1` for a bilinear form).
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem highestWeightFunctional_one [Zero P] (Um Up : Subalgebra k A) (K : P → A)
    (qPair : P → P → k) (h : Function.Bijective (Algebra.triangularMul k Um Up K)) (hK : K 0 = 1)
    (ν : P) : Bialgebra.highestWeightFunctional Um Up K qPair h ν 1 = qPair ν 0 := by
  have := highestWeightFunctional_apply Um Up K qPair h ν 0 1 1
  simpa [hK] using this

variable (Um Up : Subalgebra k A) (K : P → A) (qPair : P → P → k)
  (h : Function.Bijective (Algebra.triangularMul k Um Up K)) (ν : P)

/-- `Δ_ν ∈ E_ν`.
Catalogue: qt-def-bimodule-e-lambda-generated-by-delta-lambda. -/
theorem highestWeightFunctional_mem_highestWeightBimodule :
    Bialgebra.highestWeightFunctional Um Up K qPair h ν ∈
      Bialgebra.highestWeightBimodule Um Up K qPair h ν :=
  Submodule.subset_span ⟨(1, 1), by ext u; simp⟩

/-- `E_ν` is a sub-bimodule: `f ∈ E_ν → Y · f · X ∈ E_ν`, on both sides.
Catalogue: qt-def-bimodule-e-lambda-generated-by-delta-lambda. -/
theorem regularBimoduleAction_mem_highestWeightBimodule (Y X : A) {f : Module.Dual k A}
    (hf : f ∈ Bialgebra.highestWeightBimodule Um Up K qPair h ν) :
    Algebra.regularBimoduleAction k Y X f ∈ Bialgebra.highestWeightBimodule Um Up K qPair h ν := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨Y', X'⟩, rfl⟩ := hg
    exact Submodule.subset_span ⟨(Y * Y', X' * X), by ext u; simp [mul_assoc]⟩
  | zero => simp
  | add g g' _ _ hg hg' => rw [map_add]; exact add_mem hg hg'
  | smul c g _ hg => rw [map_smul]; exact Submodule.smul_mem _ c hg

/-- `E_ν` is the least sub-bimodule containing `Δ_ν`.
Catalogue: qt-def-bimodule-e-lambda-generated-by-delta-lambda. -/
theorem highestWeightBimodule_le (S : Submodule k (Module.Dual k A))
    (hΔ : Bialgebra.highestWeightFunctional Um Up K qPair h ν ∈ S)
    (hS : ∀ g ∈ S, ∀ Y X : A, Algebra.regularBimoduleAction k Y X g ∈ S) :
    Bialgebra.highestWeightBimodule Um Up K qPair h ν ≤ S :=
  Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact hS _ hΔ p.1 p.2)

/-- Degenerate case: with `qPair ≡ 0` the functional `Δ_ν` is `0`, so `E_ν = 0`.
Catalogue: qt-def-bimodule-e-lambda-generated-by-delta-lambda. -/
theorem highestWeightBimodule_zero_eq_bot :
    Bialgebra.highestWeightBimodule Um Up K (fun _ _ => (0 : k)) h ν = ⊥ := by
  have hΔ : Bialgebra.highestWeightFunctional Um Up K (fun _ _ => (0 : k)) h ν = 0 := by
    rw [Bialgebra.highestWeightFunctional, ← Pi.zero_def, Finsupp.linearCombination_zero,
      TensorProduct.map_zero_left, LinearMap.comp_zero, TensorProduct.map_zero_right,
      LinearMap.comp_zero, LinearMap.zero_comp]
  rw [Bialgebra.highestWeightBimodule, hΔ, Submodule.span_eq_bot]
  rintro _ ⟨p, rfl⟩
  exact map_zero _

end HighestWeight

section Datum

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Bialgebra k A] {ι P : Type*}
  [AddCommGroup P]

/-- The form of a datum vanishes at `0` on the right: `B(ν, 0) = 0`.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem triangularDatum_B_zero_right (D : Bialgebra.TriangularDatum k A ι P) (ν : P) :
    D.B ν 0 = 0 := by
  have h := D.B_add_right ν 0 0
  rw [add_zero] at h
  omega

/-- `q^{(ν|0)} = 1` for a datum.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem triangularDatum_qPair_zero_right (D : Bialgebra.TriangularDatum k A ι P) (ν : P) :
    D.qPair ν 0 = 1 := by
  rw [Bialgebra.TriangularDatum.qPair, triangularDatum_B_zero_right, zpow_zero, Units.val_one]

/-- `q^{(ν|μ+μ')} = q^{(ν|μ)} q^{(ν|μ')}` for a datum.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem triangularDatum_qPair_add_right (D : Bialgebra.TriangularDatum k A ι P) (ν μ μ' : P) :
    D.qPair ν (μ + μ') = D.qPair ν μ * D.qPair ν μ' := by
  rw [Bialgebra.TriangularDatum.qPair, Bialgebra.TriangularDatum.qPair,
    Bialgebra.TriangularDatum.qPair, D.B_add_right, zpow_add, Units.val_mul]

/-- `q^{(ν|μ)} = q^{(μ|ν)}` for a datum.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem triangularDatum_qPair_symm (D : Bialgebra.TriangularDatum k A ι P) (ν μ : P) :
    D.qPair ν μ = D.qPair μ ν := by
  rw [Bialgebra.TriangularDatum.qPair, Bialgebra.TriangularDatum.qPair, D.B_symm]

/-- The defining formula (B–Z (9.8)) for a datum: `Δ_ν(F K_μ E) = ε(F) s^{B(ν,μ)} ε(E)` for `F`
in the subalgebra generated by the `F_i` and `E` in the one generated by the `E_i`.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem highestWeightFunctionalOfDatum_apply (D : Bialgebra.TriangularDatum k A ι P) (ν μ : P)
    (F : Algebra.adjoin k (Set.range D.F)) (E : Algebra.adjoin k (Set.range D.E)) :
    Bialgebra.highestWeightFunctionalOfDatum D ν ((F : A) * D.K μ * E) =
      Coalgebra.counit (F : A) * ((D.s ^ D.B ν μ : kˣ) : k) * Coalgebra.counit (E : A) :=
  highestWeightFunctional_apply _ _ _ _ _ ν μ F E

/-- `Δ_ν ∈ E_ν` for a datum.
Catalogue: qt-def-bimodule-e-lambda-generated-by-delta-lambda. -/
theorem highestWeightFunctionalOfDatum_mem (D : Bialgebra.TriangularDatum k A ι P) (ν : P) :
    Bialgebra.highestWeightFunctionalOfDatum D ν ∈ Bialgebra.highestWeightBimoduleOfDatum D ν :=
  highestWeightFunctional_mem_highestWeightBimodule _ _ _ _ _ ν

/-- `E_ν` of a datum is a sub-bimodule: `f ∈ E_ν → Y · f · X ∈ E_ν`.
Catalogue: qt-def-bimodule-e-lambda-generated-by-delta-lambda. -/
theorem regularBimoduleAction_mem_highestWeightBimoduleOfDatum
    (D : Bialgebra.TriangularDatum k A ι P) (ν : P) (Y X : A) {f : Module.Dual k A}
    (hf : f ∈ Bialgebra.highestWeightBimoduleOfDatum D ν) :
    Algebra.regularBimoduleAction k Y X f ∈ Bialgebra.highestWeightBimoduleOfDatum D ν :=
  regularBimoduleAction_mem_highestWeightBimodule _ _ _ _ _ ν Y X hf

end Datum

/-- Probe: for every triangular datum over `ℚ`, `Δ_ν(1) = Δ_ν(1 · K_0 · 1) = q^{(ν|0)} = 1`, as
(9.8) prints it at `F = E = 1`, `μ = 0`; a pairing left free can take the value `0` there.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem highestWeightFunctionalOfDatum_one_rat :
    ∀ (A : Type) [Ring A] [Bialgebra ℚ A] (ι P : Type) [AddCommGroup P]
      (D : Bialgebra.TriangularDatum ℚ A ι P) (ν : P),
      Bialgebra.highestWeightFunctionalOfDatum D ν 1 = 1 := by
  intro A _ _ ι P _ D ν
  have h := highestWeightFunctional_apply (Algebra.adjoin ℚ (Set.range D.F))
    (Algebra.adjoin ℚ (Set.range D.E)) D.K D.qPair D.bijective ν 0 1 1
  simp only [OneMemClass.coe_one, mul_one, D.K_zero, Bialgebra.counit_one,
    Bialgebra.TriangularDatum.qPair, triangularDatum_B_zero_right, zpow_zero,
    Units.val_one] at h
  exact h

/-- Probe: for every triangular datum over `ℚ`, `Δ_ν ∈ E_ν` and `Δ_ν ≠ 0` (it takes the value
`1` at `1`), so `E_ν ≠ 0`; with a free pairing `qPair ≡ 0` gives `E_ν = 0`.
Catalogue: qt-def-bimodule-e-lambda-generated-by-delta-lambda. -/
theorem highestWeightBimoduleOfDatum_ne_bot_rat :
    ∀ (A : Type) [Ring A] [Bialgebra ℚ A] (ι P : Type) [AddCommGroup P]
      (D : Bialgebra.TriangularDatum ℚ A ι P) (ν : P),
      Bialgebra.highestWeightBimoduleOfDatum D ν ≠ ⊥ := by
  intro A _ _ ι P _ D ν hbot
  have hmem := highestWeightFunctionalOfDatum_mem D ν
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 := highestWeightFunctionalOfDatum_one_rat A ι P D ν
  rw [hmem, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

section UqSl2Plumbing

open UqSl2

variable {k : Type*} [Field k] {q : kˣ}

/-- For a unit `u` with `u x = c x u`, `u^m x = c^m x u^m` for `m : ℕ`. -/
theorem uqPlumbing_pow_mul {R : Type*} [Ring R] [Algebra k R] (u : Rˣ) (x : R) (c : kˣ)
    (h : (u : R) * x = (c : k) • (x * u)) (m : ℕ) :
    ((u ^ m : Rˣ) : R) * x = ((c ^ m : kˣ) : k) • (x * ((u ^ m : Rˣ) : R)) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Units.val_one, Units.val_one, one_mul, mul_one, one_smul]
  | succ m ih =>
    rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul, mul_assoc, h, mul_smul_comm,
      ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_assoc]
    rw [mul_comm (c : k)]

/-- The same for `u⁻¹` and `c⁻¹`. -/
theorem uqPlumbing_inv_mul {R : Type*} [Ring R] [Algebra k R] (u : Rˣ) (x : R) (c : kˣ)
    (h : (u : R) * x = (c : k) • (x * u)) :
    ((u⁻¹ : Rˣ) : R) * x = ((c⁻¹ : kˣ) : k) • (x * ((u⁻¹ : Rˣ) : R)) := by
  have h1 : x * ((u⁻¹ : Rˣ) : R) = (c : k) • (((u⁻¹ : Rˣ) : R) * x) := by
    calc x * ((u⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) * ((u : R) * x) * ((u⁻¹ : Rˣ) : R) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (c : k) • (((u⁻¹ : Rˣ) : R) * x) := by
          rw [h, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, Units.mul_inv,
            mul_one]
  rw [h1, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- For a unit `u` with `u x = c x u`, `u^m x = c^m x u^m` for `m : ℤ`. -/
theorem uqPlumbing_zpow_mul {R : Type*} [Ring R] [Algebra k R] (u : Rˣ) (x : R) (c : kˣ)
    (h : (u : R) * x = (c : k) • (x * u)) (m : ℤ) :
    ((u ^ m : Rˣ) : R) * x = ((c ^ m : kˣ) : k) • (x * ((u ^ m : Rˣ) : R)) := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    exact uqPlumbing_pow_mul u x c h n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact uqPlumbing_pow_mul u⁻¹ x c⁻¹ (uqPlumbing_inv_mul u x c h) (n + 1)

variable (q) in
/-- `K` as a group-like element of `U_q(sl₂)`. -/
def uqGroupLikeK : GroupLike k (U q) :=
  ⟨gen .K, ⟨by rw [counit_gen]; rfl, by rw [comul_gen]; rfl⟩⟩

theorem uqGroupLikeK_zpow_val (m : ℤ) :
    ((uqGroupLikeK q ^ m : GroupLike k (U q)) : U q) = ((Kunit ^ m : (U q)ˣ) : U q) := by
  have hu : GroupLike.toUnits k (uqGroupLikeK q) = Kunit := Units.ext rfl
  rw [← hu, ← map_zpow]
  rfl

variable (q) in
/-- `K_{nα} = K^{-n}` in `U_q(sl₂)`. -/
def uqK (n : ℤ) : U q := ((uqGroupLikeK q ^ (-n) : GroupLike k (U q)) : U q)

theorem uqK_eq (n : ℤ) : uqK q n = ((Kunit ^ (-n) : (U q)ˣ) : U q) := uqGroupLikeK_zpow_val _

theorem uqK_one : uqK q 1 = gen .Kinv := by
  rw [uqK_eq, zpow_neg_one]; rfl

theorem uqK_neg_one : uqK q (-1) = gen .K := by
  rw [uqK_eq, neg_neg, zpow_one]; rfl

theorem uqK_mul_E (n : ℤ) : uqK q n * (gen .E * gen .Kinv) =
    ((q⁻¹ ^ (2 * 1 * n) : kˣ) : k) • ((gen .E * gen .Kinv) * uqK q n) := by
  have h : ((Kunit : (U q)ˣ) : U q) * (gen .E * gen .Kinv) =
      ((q ^ 2 : kˣ) : k) • ((gen .E * gen .Kinv) * ((Kunit : (U q)ˣ) : U q)) := by
    change gen .K * (gen .E * gen .Kinv) = _ • (gen .E * gen .Kinv * gen .K)
    rw [← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_Kinv,
      Kinv_mul_K]
  have hc : (q ^ 2 : kˣ) ^ (-n) = q⁻¹ ^ (2 * 1 * n) := by
    rw [inv_zpow', ← zpow_natCast, ← zpow_mul]; ring_nf
  rw [uqK_eq, uqPlumbing_zpow_mul _ _ _ h, hc]

theorem uqK_mul_F (n : ℤ) : uqK q n * (gen .K * gen .F) =
    ((q⁻¹ ^ (-(2 * 1 * n)) : kˣ) : k) • ((gen .K * gen .F) * uqK q n) := by
  have h : ((Kunit : (U q)ˣ) : U q) * (gen .K * gen .F) =
      ((q ^ (-2 : ℤ) : kˣ) : k) • ((gen .K * gen .F) * ((Kunit : (U q)ˣ) : U q)) := by
    change gen .K * (gen .K * gen .F) = _ • (gen .K * gen .F * gen .K)
    conv_lhs => rw [K_mul_F]
    rw [mul_smul_comm, ← mul_assoc]
  have hc : (q ^ (-2 : ℤ) : kˣ) ^ (-n) = q⁻¹ ^ (-(2 * 1 * n)) := by
    rw [inv_zpow', ← zpow_mul]; ring_nf
  rw [uqK_eq, uqPlumbing_zpow_mul _ _ _ h, hc]

theorem uq_comul_E : Coalgebra.comul (R := k) (gen .E * gen .Kinv : U q) =
    (gen .E * gen .Kinv) ⊗ₜ[k] 1 + uqK q 1 ⊗ₜ[k] (gen .E * gen .Kinv) := by
  rw [Bialgebra.comul_mul, comul_gen, comul_gen, uqK_one]
  simp only [comulGen, add_mul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_Kinv, one_mul]

theorem uq_comul_F : Coalgebra.comul (R := k) (gen .K * gen .F : U q) =
    (gen .K * gen .F) ⊗ₜ[k] uqK q (-1) + 1 ⊗ₜ[k] (gen .K * gen .F) := by
  rw [Bialgebra.comul_mul, comul_gen, comul_gen, uqK_neg_one]
  simp only [comulGen, mul_add, Algebra.TensorProduct.tmul_mul_tmul, K_mul_Kinv, mul_one]

/-- A linear map that sends a spanning family to a linearly independent one is
injective. -/
theorem uqPlumbing_injective_of_span {M N ι : Type*} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N] (f : M →ₗ[k] N) (v : ι → M)
    (hs : Submodule.span k (Set.range v) = ⊤) (hli : LinearIndependent k (f ∘ v)) :
    Function.Injective f := by
  have hsurj : ∀ z : M, z ∈ LinearMap.range (Finsupp.linearCombination k v) := by
    intro z
    rw [Finsupp.range_linearCombination, hs]; exact Submodule.mem_top
  intro z z' h
  obtain ⟨l, rfl⟩ := hsurj z
  obtain ⟨l', rfl⟩ := hsurj z'
  rw [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination] at h
  rw [hli h]

/-- The powers of `x` span `k[x]`. -/
theorem uqPlumbing_span_pow {R : Type*} [Ring R] [Algebra k R] (x : R) :
    Submodule.span k (Set.range fun a : ℕ => (⟨x ^ a, Subalgebra.pow_mem _
      (Algebra.self_mem_adjoin_singleton k x) a⟩ : Algebra.adjoin k {x})) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p, rfl⟩ := hy
  have key : ∀ p : Polynomial k, ∀ h : Polynomial.aeval x p ∈ Algebra.adjoin k {x},
      (⟨Polynomial.aeval x p, h⟩ : Algebra.adjoin k {x}) ∈ Submodule.span k (Set.range
        fun a : ℕ => (⟨x ^ a, Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k x) a⟩ :
          Algebra.adjoin k {x})) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' =>
      intro h
      have e : (⟨Polynomial.aeval x (p + p'), h⟩ : Algebra.adjoin k {x}) =
          ⟨Polynomial.aeval x p, Polynomial.aeval_mem_adjoin_singleton k x⟩ +
            ⟨Polynomial.aeval x p', Polynomial.aeval_mem_adjoin_singleton k x⟩ :=
        Subtype.ext (map_add _ _ _)
      rw [e]
      exact add_mem (hp _) (hp' _)
    | monomial n r =>
      intro h
      have e : (⟨Polynomial.aeval x (Polynomial.monomial n r), h⟩ : Algebra.adjoin k {x}) =
          r • ⟨x ^ n, Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k x) n⟩ :=
        Subtype.ext (by
          show Polynomial.aeval x (Polynomial.monomial n r) = r • x ^ n
          rw [Polynomial.aeval_monomial, Algebra.smul_def])
      rw [e]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨n, rfl⟩)
  exact key p _

/-- Pure tensors of two spanning families span the tensor product. -/
theorem uqPlumbing_span_tmul {M N ι κ : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (s : ι → M) (t : κ → N) (hs : Submodule.span k (Set.range s) = ⊤)
    (ht : Submodule.span k (Set.range t) = ⊤) :
    Submodule.span k (Set.range fun p : ι × κ => s p.1 ⊗ₜ[k] t p.2) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add z z' hz hz' => exact add_mem hz hz'
  | tmul m n =>
    have hm : m ∈ Submodule.span k (Set.range s) := hs ▸ Submodule.mem_top
    have hn : n ∈ Submodule.span k (Set.range t) := ht ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      induction hn using Submodule.span_induction with
      | mem n hn =>
        obtain ⟨j, rfl⟩ := hn
        exact Submodule.subset_span ⟨(i, j), rfl⟩
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add n n' _ _ h h' => rw [TensorProduct.tmul_add]; exact add_mem h h'
      | smul r n _ h => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ r h
    | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | add m m' _ _ h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'
    | smul r m _ h => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ r h

/-- `(K F)^a = u F^a K^a` for a unit `u`. -/
theorem uq_KF_pow (a : ℕ) : ∃ u : kˣ, (gen .K * gen .F : U q) ^ a =
    (u : k) • (gen .F ^ a * ((Kunit ^ a : (U q)ˣ) : U q)) := by
  induction a with
  | zero =>
    exact ⟨1, by rw [pow_zero, pow_zero, pow_zero, Units.val_one, Units.val_one, one_mul,
      one_smul]⟩
  | succ a ih =>
    obtain ⟨u, hu⟩ := ih
    have hK : ((Kunit : (U q)ˣ) : U q) * gen .F =
        ((q ^ (-2 : ℤ) : kˣ) : k) • (gen .F * ((Kunit : (U q)ˣ) : U q)) := K_mul_F
    refine ⟨u * (q ^ (-2 : ℤ)) ^ (a + 1), ?_⟩
    rw [pow_succ, hu, smul_mul_assoc, mul_assoc, ← mul_assoc _ (gen .K)]
    rw [show ((Kunit ^ a : (U q)ˣ) : U q) * gen .K = ((Kunit ^ (a + 1) : (U q)ˣ) : U q) by
      rw [pow_succ, Units.val_mul]; rfl, uqPlumbing_pow_mul _ _ _ hK, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ, Units.val_mul]

/-- `E K^m = s K^m E` for a unit `s`. -/
theorem uq_E_mul_Kzpow (m : ℤ) : ∃ u : kˣ, gen .E * ((Kunit ^ m : (U q)ˣ) : U q) =
    (u : k) • (((Kunit ^ m : (U q)ˣ) : U q) * gen .E) := by
  have hK : ((Kunit : (U q)ˣ) : U q) * gen .E =
      ((q ^ 2 : kˣ) : k) • (gen .E * ((Kunit : (U q)ˣ) : U q)) := K_mul_E
  refine ⟨((q ^ 2) ^ m)⁻¹, ?_⟩
  rw [uqPlumbing_zpow_mul _ _ _ hK, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul]

/-- `(E K⁻¹)^c = u K^{-c} E^c` for a unit `u`. -/
theorem uq_EKinv_pow (c : ℕ) : ∃ u : kˣ, (gen .E * gen .Kinv : U q) ^ c =
    (u : k) • (((Kunit ^ (-(c : ℤ)) : (U q)ˣ) : U q) * gen .E ^ c) := by
  induction c with
  | zero => exact ⟨1, by rw [pow_zero, pow_zero, Nat.cast_zero, neg_zero, zpow_zero,
      Units.val_one, Units.val_one, one_mul, one_smul]⟩
  | succ c ih =>
    obtain ⟨u, hu⟩ := ih
    have hKc : gen .Kinv * ((Kunit ^ (-(c : ℤ)) : (U q)ˣ) : U q) =
        ((Kunit ^ (-((c + 1 : ℕ) : ℤ)) : (U q)ˣ) : U q) := by
      rw [show (gen .Kinv : U q) = ((Kunit⁻¹ : (U q)ˣ) : U q) from rfl, ← Units.val_mul,
        ← zpow_neg_one, ← zpow_add]
      congr 2
      push_cast
      ring
    obtain ⟨w, hw⟩ := uq_E_mul_Kzpow (q := q) (-((c + 1 : ℕ) : ℤ))
    refine ⟨u * w, ?_⟩
    rw [pow_succ', hu, mul_smul_comm, mul_assoc, ← mul_assoc (gen .Kinv), hKc, ← mul_assoc, hw,
      smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ', Units.val_mul]

/-- The triangular map of `U_q(sl₂)` at `U⁻ = k[K F]`, `U⁺ = k[E K⁻¹]`, `K_{nα} = K^{-n}`
is bijective (for `q² ≠ 1`): it sends `(KF)^a ⊗ e_n ⊗ (EK⁻¹)^c` to a unit times the PBW monomial
`F^a K^{a-n-c} E^c`. -/
theorem uq_triangularMul_bijective (hq : (q : k) ^ 2 ≠ 1) :
    Function.Bijective (Algebra.triangularMul k (Algebra.adjoin k {(gen .K * gen .F : U q)})
      (Algebra.adjoin k {(gen .E * gen .Kinv : U q)}) (uqK q)) := by
  choose ux hux using (uq_KF_pow (q := q))
  choose uy huy using (uq_EKinv_pow (q := q))
  let sX : ℕ → Algebra.adjoin k {(gen .K * gen .F : U q)} := fun a =>
    ⟨(gen .K * gen .F) ^ a, Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) a⟩
  let sY : ℕ → Algebra.adjoin k {(gen .E * gen .Kinv : U q)} := fun c =>
    ⟨(gen .E * gen .Kinv) ^ c, Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) c⟩
  let inner : ℤ × ℕ → (ℤ →₀ k) ⊗[k] Algebra.adjoin k {(gen .E * gen .Kinv : U q)} :=
    fun p => Finsupp.single p.1 (1 : k) ⊗ₜ[k] sY p.2
  let v : ℕ × (ℤ × ℕ) → _ := fun p => sX p.1 ⊗ₜ[k] inner p.2
  have hsingle : Submodule.span k (Set.range fun n : ℤ => Finsupp.single n (1 : k)) = ⊤ := by
    have h := (Finsupp.basisSingleOne (R := k) (ι := ℤ)).span_eq
    rwa [Finsupp.coe_basisSingleOne] at h
  have hinner : Submodule.span k (Set.range inner) = ⊤ :=
    uqPlumbing_span_tmul (fun n : ℤ => Finsupp.single n (1 : k)) sY hsingle
      (uqPlumbing_span_pow _)
  have hspan : Submodule.span k (Set.range v) = ⊤ :=
    uqPlumbing_span_tmul sX inner (uqPlumbing_span_pow _) hinner
  let τ : ℕ × (ℤ × ℕ) → ℕ × ℤ × ℕ := fun p => (p.1, (p.1 : ℤ) - p.2.1 - p.2.2, p.2.2)
  have hτ : Function.Injective τ := by
    rintro ⟨a, n, c⟩ ⟨a', n', c'⟩ h
    simp only [τ, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, rfl⟩ := h
    have : n = n' := by omega
    rw [this]
  have hval : ∀ p, Algebra.triangularMul k (Algebra.adjoin k {(gen .K * gen .F : U q)})
      (Algebra.adjoin k {(gen .E * gen .Kinv : U q)}) (uqK q) (v p) =
        ((ux p.1 * uy p.2.2 : kˣ) : k) • (pbw (τ p) : U q) := by
    rintro ⟨a, n, c⟩
    change (gen .K * gen .F) ^ a * (Finsupp.linearCombination k (uqK q) (Finsupp.single n 1) *
      (gen .E * gen .Kinv) ^ c) = _
    rw [Finsupp.linearCombination_single, one_smul, hux, huy, uqK_eq]
    rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, Units.val_mul]
    congr 1
    have hK : ((Kunit ^ a : (U q)ˣ) : U q) * ((Kunit ^ (-n) : (U q)ˣ) : U q) *
        ((Kunit ^ (-(c : ℤ)) : (U q)ˣ) : U q) = ((Kunit ^ ((a : ℤ) - n - c) : (U q)ˣ) : U q) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_add, ← zpow_add]
      congr 2
    simp only [pbw, τ]
    rw [← hK]
    simp only [mul_assoc]
  refine ⟨uqPlumbing_injective_of_span (k := k) _ v hspan ?_, ?_⟩
  · have hli : LinearIndependent k
        (fun p : ℕ × ℤ × ℕ => ((ux p.1 * uy p.2.2 : kˣ) : k) • (pbw (τ p) : U q)) := by
      have h := ((pbwBasis hq).linearIndependent.comp τ hτ).units_smul
        (fun p : ℕ × ℤ × ℕ => ux p.1 * uy p.2.2)
      have e : ((fun p : ℕ × ℤ × ℕ => ux p.1 * uy p.2.2) • ((pbwBasis hq) ∘ τ)) =
          fun p : ℕ × ℤ × ℕ => ((ux p.1 * uy p.2.2 : kˣ) : k) • (pbw (τ p) : U q) := by
        funext p
        rw [Pi.smul_apply', Function.comp_apply, pbwBasis_apply, Units.smul_def]
      rw [e] at h
      exact h
    have e : (Algebra.triangularMul k (Algebra.adjoin k {(gen .K * gen .F : U q)})
        (Algebra.adjoin k {(gen .E * gen .Kinv : U q)}) (uqK q)) ∘ v =
          fun p : ℕ × ℤ × ℕ => ((ux p.1 * uy p.2.2 : kˣ) : k) • (pbw (τ p) : U q) := funext hval
    rw [e]
    exact hli
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← (pbwBasis hq).span_eq, Submodule.span_le]
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    refine ⟨(((ux a * uy c)⁻¹ : kˣ) : k) • v (a, (a : ℤ) - b - c, c), ?_⟩
    rw [LinearMap.map_smul, hval]
    dsimp only [τ]
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, pbwBasis_apply]
    rw [show (a : ℤ) - ((a : ℤ) - b - c) - c = b by ring]

/-- The parameter `q = X` of `ℚ(q)`, as a unit. -/
noncomputable def ratFuncX : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

theorem ratFuncX_sq_ne_one : ((ratFuncX : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ 1 := by
  intro h
  have h' : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 2) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
    rw [map_pow, RatFunc.algebraMap_X, map_one]; exact h
  have h2 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h')
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
  exact absurd h2 (by norm_num)

end UqSl2Plumbing

section UqSl2Datum

open UqSl2

variable {k : Type*} [Field k] {q : kˣ}

variable (q) in
/-- The triangular datum of `U_q(sl₂)` (for `q² ≠ 1`), on the root lattice `P = ℤ α`: the
library's `U_q(sl₂)` has `Δ E = E ⊗ K + 1 ⊗ E`, so the `E_1`, `F_1` of (9.2) are `E K⁻¹` and
`K F`, `K_{nα} = K^{-n}`, `s = q⁻¹` and `B(n, m) = 2 n m`.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
noncomputable def uqSl2TriangularDatum (hq : (q : k) ^ 2 ≠ 1) :
    Bialgebra.TriangularDatum k (U q) Unit ℤ where
  K := uqK q
  E _ := gen .E * gen .Kinv
  F _ := gen .K * gen .F
  α _ := 1
  s := q⁻¹
  B ν μ := 2 * ν * μ
  B_symm ν μ := by ring
  B_add_right ν μ μ' := by ring
  K_zero := by rw [uqK, neg_zero, zpow_zero]; rfl
  K_add ν μ := by rw [uqK, uqK, uqK, neg_add, zpow_add]; rfl
  comul_K ν := (uqGroupLikeK q ^ (-ν)).2.comul_eq_tmul_self
  K_mul_E ν _ := uqK_mul_E ν
  K_mul_F ν _ := uqK_mul_F ν
  comul_E _ := uq_comul_E
  comul_F _ := uq_comul_F
  bijective := by
    rw [Set.range_const, Set.range_const]
    exact uq_triangularMul_bijective hq

theorem uqSl2TriangularDatum_K (hq : (q : k) ^ 2 ≠ 1) :
    (uqSl2TriangularDatum q hq).K = uqK q := rfl

theorem uqSl2TriangularDatum_s (hq : (q : k) ^ 2 ≠ 1) :
    (uqSl2TriangularDatum q hq).s = q⁻¹ := rfl

theorem uqSl2TriangularDatum_B (hq : (q : k) ^ 2 ≠ 1) :
    (uqSl2TriangularDatum q hq).B = fun ν μ => 2 * ν * μ := rfl

/-- The inhabitant: the triangular datum of `U_q(sl₂)` over `ℚ(q)`.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
noncomputable def uqSl2TriangularDatumRatFunc :
    Bialgebra.TriangularDatum (RatFunc ℚ) (U ratFuncX) Unit ℤ :=
  uqSl2TriangularDatum ratFuncX ratFuncX_sq_ne_one

/-- `Δ_ν(K_μ) = s^{B(ν,μ)}` for a datum.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem highestWeightFunctionalOfDatum_K {A ι P : Type*} [Ring A] [Bialgebra k A]
    [AddCommGroup P] (D : Bialgebra.TriangularDatum k A ι P) (ν μ : P) :
    Bialgebra.highestWeightFunctionalOfDatum D ν (D.K μ) = ((D.s ^ D.B ν μ : kˣ) : k) := by
  have h := highestWeightFunctionalOfDatum_apply D ν μ 1 1
  simp only [OneMemClass.coe_one, one_mul, mul_one, Bialgebra.counit_one] at h
  exact h

/-- `U_q(sl₂)` (B–Z (9.8) at `λ = α`): `(q - q⁻¹) Δ_α(E F) = q² - q⁻²`, from
`E F = F E + (K - K⁻¹)/(q - q⁻¹)`, `Δ_α(F E) = ε(F) ε(E) = 0` and `Δ_α(K^{±1}) = q^{±2}` for
the library's `K = K_{-α}` (B–Z's `q` is the library's `q⁻¹`); with
`U⁻` and `U⁺` exchanged the value would be `ε(E) ε(F) = 0`.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem highestWeightFunctionalOfDatum_uqSl2_E_mul_F (hq : (q : k) ^ 2 ≠ 1) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) * Bialgebra.highestWeightFunctionalOfDatum
      (uqSl2TriangularDatum q hq) 1 (gen .E * gen .F) =
        ((q ^ 2 : kˣ) : k) - ((q ^ (-2 : ℤ) : kˣ) : k) := by
  have h0 : uqK q 0 = 1 := by rw [uqK_eq, neg_zero, zpow_zero, Units.val_one]
  have h1 : gen .K * (gen .F * gen .E) = (gen .F * gen .E * gen .K : U q) := by
    rw [← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, K_mul_E, mul_smul_comm, smul_smul,
      qm2_mul_q2, one_smul, mul_assoc]
  have hFE : (gen .F * gen .E : U q) = (gen .K * gen .F) * uqK q 0 * (gen .E * gen .Kinv) := by
    rw [h0, mul_one, mul_assoc, ← mul_assoc (gen .F), ← mul_assoc, h1, mul_assoc, K_mul_Kinv,
      mul_one]
  have hΔFE := highestWeightFunctionalOfDatum_apply (uqSl2TriangularDatum q hq) 1 0
    ⟨gen .K * gen .F, Algebra.subset_adjoin ⟨(), rfl⟩⟩
    ⟨gen .E * gen .Kinv, Algebra.subset_adjoin ⟨(), rfl⟩⟩
  have hεF : Coalgebra.counit (R := k) (gen .K * gen .F : U q) = 0 := by
    rw [Bialgebra.counit_mul, counit_gen, counit_gen]
    exact mul_zero _
  change Bialgebra.highestWeightFunctionalOfDatum (uqSl2TriangularDatum q hq) 1
      (gen .K * gen .F * uqK q 0 * (gen .E * gen .Kinv)) =
    Coalgebra.counit (R := k) (gen .K * gen .F : U q) * _ *
      Coalgebra.counit (R := k) (gen .E * gen .Kinv : U q) at hΔFE
  rw [← hFE, hεF, zero_mul, zero_mul] at hΔFE
  have hK1 : Bialgebra.highestWeightFunctionalOfDatum (uqSl2TriangularDatum q hq) 1 (gen .K) =
      ((q ^ 2 : kˣ) : k) := by
    have h := highestWeightFunctionalOfDatum_K (uqSl2TriangularDatum q hq) 1 (-1)
    rw [uqSl2TriangularDatum_K, uqSl2TriangularDatum_s, uqSl2TriangularDatum_B, uqK_neg_one,
      inv_zpow'] at h
    rw [h]
    norm_num
  have hK2 : Bialgebra.highestWeightFunctionalOfDatum (uqSl2TriangularDatum q hq) 1 (gen .Kinv) =
      ((q ^ (-2 : ℤ) : kˣ) : k) := by
    have h := highestWeightFunctionalOfDatum_K (uqSl2TriangularDatum q hq) 1 1
    rw [uqSl2TriangularDatum_K, uqSl2TriangularDatum_s, uqSl2TriangularDatum_B, uqK_one,
      inv_zpow'] at h
    rw [h]
    norm_num
  have h := congrArg (Bialgebra.highestWeightFunctionalOfDatum (uqSl2TriangularDatum q hq) 1)
    (E_F_comm (q := q))
  rw [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_sub, hΔFE, sub_zero, hK1, hK2,
    smul_eq_mul] at h
  exact h

end UqSl2Datum

section Plumbing

/-- `[n+1]_w (w - w⁻¹) = w^{n+1} - w^{-(n+1)}`: the balanced integer is the quotient
`(w^m - w^{-m}) / (w - w⁻¹)`. -/
theorem balancedInt_natCast_add_one_mul_sub {K : Type*} [Field K] (w : Kˣ) (n : ℕ) :
    balancedInt w ((n : ℤ) + 1) * ((w : K) - (w : K)⁻¹) =
      (w : K) ^ ((n : ℤ) + 1) - (w : K) ^ (-((n : ℤ) + 1)) := by
  have hw : (w : K) ≠ 0 := w.ne_zero
  have hs : ((n : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have ha : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  simp only [balancedInt, hs, ha, Int.cast_one, one_mul, Units.val_zpow_eq_zpow_val,
    Finset.sum_mul]
  have key : ∀ k : ℕ, (w : K) ^ (((n + 1 : ℕ) : ℤ) - 1 - 2 * (k : ℤ)) * ((w : K) - (w : K)⁻¹) =
      -(w : K) ^ ((n : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)) -
        -(w : K) ^ ((n : ℤ) + 1 - 2 * (k : ℤ)) := by
    intro k
    rw [mul_sub, ← zpow_add_one₀ hw, ← zpow_sub_one₀ hw]
    have e1 : ((n + 1 : ℕ) : ℤ) - 1 - 2 * (k : ℤ) + 1 = (n : ℤ) + 1 - 2 * (k : ℤ) := by
      push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℤ) - 1 - 2 * (k : ℤ) - 1 = (n : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e1, e2]
    ring
  rw [Finset.sum_congr rfl (fun k _ => key k),
    Finset.sum_range_sub (fun k : ℕ => -(w : K) ^ ((n : ℤ) + 1 - 2 * (k : ℤ)))]
  have e3 : (n : ℤ) + 1 - 2 * ((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) := by push_cast; ring
  have e4 : (n : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ) = (n : ℤ) + 1 := by simp
  simp only [e3, e4]
  ring

end Plumbing

section MathlibAgreement

/-- Agreement of Mathlib's `HopfAlgebra.antipode` with B–Z's antipode of `U_q(g)` on generators:
in any Hopf algebra, if `K = K_{α_i}` is group-like with inverse `K' = K_{-α_i}`, and
`Δ(E) = E ⊗ 1 + K ⊗ E`, `Δ(F) = F ⊗ K' + 1 ⊗ F`, `ε(E) = ε(F) = 0` (the comultiplication of
`U_q(g)`), then the antipode axioms force `S(K) = K'`, `S(E) = -K' E` and `S(F) = -F K`, i.e.
`S(K_λ) = K_{-λ}`, `S(E_i) = -K_{-α_i} E_i`, `S(F_i) = -F_i K_{α_i}`.
Catalogue: qt-def-antipode-of-a-hopf-algebra. -/
theorem hopfAlgebra_antipode_generators_agreement {k H : Type*} [CommRing k] [Ring H]
    [HopfAlgebra k H] {K K' E F : H} (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hK : Coalgebra.comul (R := k) K = K ⊗ₜ[k] K) (hK' : Coalgebra.comul (R := k) K' = K' ⊗ₜ[k] K')
    (hεK : Coalgebra.counit (R := k) K = 1) (hεK' : Coalgebra.counit (R := k) K' = 1)
    (hE : Coalgebra.comul (R := k) E = E ⊗ₜ[k] 1 + K ⊗ₜ[k] E)
    (hεE : Coalgebra.counit (R := k) E = 0)
    (hF : Coalgebra.comul (R := k) F = F ⊗ₜ[k] K' + 1 ⊗ₜ[k] F)
    (hεF : Coalgebra.counit (R := k) F = 0) :
    HopfAlgebra.antipode k K = K' ∧ HopfAlgebra.antipode k E = -(K' * E) ∧
      HopfAlgebra.antipode k F = -(F * K) := by
  have hSK : HopfAlgebra.antipode k K * K = 1 := by
    have := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) K
    rwa [hK, LinearMap.rTensor_tmul, LinearMap.mul'_apply, hεK, map_one] at this
  have hSK' : HopfAlgebra.antipode k K' * K' = 1 := by
    have := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) K'
    rwa [hK', LinearMap.rTensor_tmul, LinearMap.mul'_apply, hεK', map_one] at this
  have SK : HopfAlgebra.antipode k K = K' := by
    calc HopfAlgebra.antipode k K = HopfAlgebra.antipode k K * (K * K') := by rw [hKK', mul_one]
      _ = K' := by rw [← mul_assoc, hSK, one_mul]
  have SK' : HopfAlgebra.antipode k K' = K := by
    calc HopfAlgebra.antipode k K' = HopfAlgebra.antipode k K' * (K' * K) := by
          rw [hK'K, mul_one]
      _ = K := by rw [← mul_assoc, hSK', one_mul]
  refine ⟨SK, ?_, ?_⟩
  · have := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) E
    rw [hE, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add,
      LinearMap.mul'_apply, LinearMap.mul'_apply, hεE, map_zero, mul_one, SK] at this
    exact eq_neg_iff_add_eq_zero.2 this
  · have := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) F
    rw [hF, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_add,
      LinearMap.mul'_apply, LinearMap.mul'_apply, hεF, map_zero, one_mul, SK'] at this
    exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact this)

/-- Agreement of Mathlib's convolution product `LinearMap.convMul` on `U* = WithConv (U →ₗ k)`
with B–Z (9.5): `(fg)(u) = (f ⊗ g)(Δ(u))`, and for any Sweedler presentation
`Δ(u) = Σ u₍₁₎ ⊗ u₍₂₎`, `(fg)(u) = Σ f(u₍₁₎) g(u₍₂₎)`.
Catalogue: qt-def-convolution-algebra-structure-on-the-linear-dual-of-a-hopf-a. -/
theorem convMul_sweedler_agreement {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    [Coalgebra k A] (f g : WithConv (Module.Dual k A)) (u : A) {ι : Type*}
    (𝓡 : Coalgebra.Repr k u ι) :
    (Mul.mul (self := LinearMap.convMul) f g) u =
        LinearMap.mul' k k (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul u)) ∧
      (Mul.mul (self := LinearMap.convMul) f g) u =
        ∑ i ∈ 𝓡.index, f (𝓡.left i) * g (𝓡.right i) :=
  ⟨LinearMap.convMul_apply f g u, 𝓡.convMul_apply f g⟩

/-- Agreement of `QuantumGroup.balancedDividedPower` with B–Z (9.1): for `q^{d} ≠ q^{-d}`,
`X^{[p;i]} = X^p / ([1]_i ⋯ [p]_i)` with `[j]_i = (q^{d j} - q^{-d j}) / (q^{d} - q^{-d})`.
Catalogue: qt-not-divided-power. -/
theorem balancedDividedPower_agreement {K B : Type*} [Field K] [Ring B] [Algebra K B] (q : Kˣ)
    (d : ℤ) (hq : (q : K) ^ d ≠ (q : K) ^ (-d)) (X : B) (p : ℕ) :
    QuantumGroup.balancedDividedPower q d X p =
      (∏ j ∈ Finset.range p, ((q : K) ^ (d * (j + 1)) - (q : K) ^ (-(d * (j + 1)))) /
        ((q : K) ^ d - (q : K) ^ (-d)))⁻¹ • X ^ p := by
  unfold QuantumGroup.balancedDividedPower balancedFactorial
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [eq_div_iff (sub_ne_zero.2 hq)]
  have := balancedInt_natCast_add_one_mul_sub (q ^ d) j
  simp only [Units.val_zpow_eq_zpow_val] at this
  rw [← zpow_neg, ← zpow_mul, ← zpow_mul] at this
  simpa only [mul_neg] using this

end MathlibAgreement

section ConcreteRows

/-- Test (EGNO Remark 1.12.3 on a concrete algebra): `ℝ` has infinite degree over `ℚ`, so its
only ideal of finite codimension is `⊤` and `ℝ° = 0`. Catches a restricted dual that forgets the
finite codimension (every functional vanishes on `⊥`, so it would be all of `ℝ*`).
Catalogue: qt-def-hopf-dual-restricted-dual-of-a-hopf-algebra. -/
theorem restrictedDual_rat_real_eq_bot : Algebra.restrictedDual ℚ ℝ = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  obtain ⟨I, _, hIf, hf⟩ := hf
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · have : FiniteDimensional ℚ ℝ :=
      Module.Finite.equiv (Submodule.quotEquivOfEqBot ((⊥ : Ideal ℝ).restrictScalars ℚ) rfl)
    have h := Module.rank_lt_aleph0 ℚ ℝ
    rw [Real.rank_rat_real] at h
    exact absurd h (not_lt.2 Cardinal.aleph0_le_continuum)
  · exact (Submodule.mem_bot ℚ).2 (LinearMap.ext fun a => hf a Submodule.mem_top)

/-- Degenerate case on a concrete algebra: `id ∈ ℚ°` (it vanishes on the cofinite ideal `0`).
Catches a restricted dual asking `f` to vanish on EVERY cofinite ideal (`id` does not vanish on
`⊤`). Catalogue: qt-def-hopf-dual-restricted-dual-of-a-hopf-algebra. -/
theorem id_mem_restrictedDual_rat : (LinearMap.id : Module.Dual ℚ ℚ) ∈ Algebra.restrictedDual ℚ ℚ :=
  ⟨⊥, ⟨fun b h => by rw [Ideal.mem_bot] at h ⊢; rw [h, zero_mul]⟩,
    LinearEquiv.finiteDimensional (Submodule.quotEquivOfEqBot _ rfl).symm,
    fun a ha => by rw [Ideal.mem_bot.1 ha, map_zero]⟩

/-- The sides on `2 × 2` matrices: with `f(u) = u₀₁`, `(E₀₁ · f · 1)(E₀₀) = f(E₀₀ E₀₁) = 1`,
while the exchanged convention gives `f(E₀₁ E₀₀) = 0`.
Catalogue: qt-def-regular-bimodule-action-on-the-dual-of-a-hopf-algebra. -/
theorem regularBimoduleAction_matrix_single :
    Algebra.regularBimoduleAction ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) 1
      (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2))
      (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) = 1 := by
  simp [Matrix.single_mul_single_same]

/-- On the group algebra `ℚ[S₃]` (`U^± = ℚ`, `K_g = g`, `q^{(ν|μ)} = [μ(0) = 2]`, which is
not symmetric): `Δ_1(K_{(0 2)}) = q^{(1|(0 2))} = 1`, where the transposed pairing gives
`q^{((0 2)|1)} = 0`. Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
theorem highestWeightFunctional_perm_three :
    ∀ h : Function.Bijective (Algebra.triangularMul ℚ
      (⊥ : Subalgebra ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) ⊥
      (fun g : Equiv.Perm (Fin 3) => MonoidAlgebra.single g (1 : ℚ))),
      Bialgebra.highestWeightFunctional ⊥ ⊥
        (fun g : Equiv.Perm (Fin 3) => MonoidAlgebra.single g (1 : ℚ))
        (fun _ μ : Equiv.Perm (Fin 3) => if μ 0 = 2 then (1 : ℚ) else 0) h 1
        (MonoidAlgebra.single (Equiv.swap 0 2) 1) = 1 := by
  intro h
  have hΔ := highestWeightFunctional_apply _ _ _
    (fun _ μ : Equiv.Perm (Fin 3) => if μ 0 = 2 then (1 : ℚ) else 0) h 1 (Equiv.swap 0 2) 1 1
  simp only [OneMemClass.coe_one, one_mul, mul_one, Bialgebra.counit_one] at hΔ
  rw [hΔ, if_pos (by decide)]

/-- On `ℚ[S₃]` as above, `Δ_1 · (0 2) ∈ E_1` (the right action). Catches `E_ν = U · Δ_ν`, a
one-sided span: `ℚ[S₃]` is not commutative and `Δ_1 · (0 2)` is not a left translate of `Δ_1`.
Catalogue: qt-def-bimodule-e-lambda-generated-by-delta-lambda. -/
theorem regularBimoduleAction_mem_highestWeightBimodule_perm_three :
    ∀ h : Function.Bijective (Algebra.triangularMul ℚ
      (⊥ : Subalgebra ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) ⊥
      (fun g : Equiv.Perm (Fin 3) => MonoidAlgebra.single g (1 : ℚ))),
      Algebra.regularBimoduleAction ℚ 1 (MonoidAlgebra.single (Equiv.swap 0 2) (1 : ℚ))
        (Bialgebra.highestWeightFunctional ⊥ ⊥
          (fun g : Equiv.Perm (Fin 3) => MonoidAlgebra.single g (1 : ℚ))
          (fun _ μ : Equiv.Perm (Fin 3) => if μ 0 = 2 then (1 : ℚ) else 0) h 1) ∈
        Bialgebra.highestWeightBimodule ⊥ ⊥
          (fun g : Equiv.Perm (Fin 3) => MonoidAlgebra.single g (1 : ℚ))
          (fun _ μ : Equiv.Perm (Fin 3) => if μ 0 = 2 then (1 : ℚ) else 0) h 1 :=
  fun _ => Submodule.subset_span ⟨(1, _), rfl⟩

end ConcreteRows

end QuantizedCoordinateRingSanity
