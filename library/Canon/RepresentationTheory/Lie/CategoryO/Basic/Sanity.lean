import Canon.RepresentationTheory.Lie.CategoryO.Basic
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Noetherian.Basic

universe u

open CategoryTheory UniversalEnvelopingAlgebra Polynomial

open scoped ModuleCat TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CategoryOSanity

variable {K : Type u} [Field K]

local notation "𝒰" => UniversalEnvelopingAlgebra K K

/-- The Lie homomorphism `x ↦ x • a` out of the abelian Lie algebra `K`. -/
def lineHom {A : Type*} [Ring A] [Algebra K A] (a : A) : K →ₗ⁅K⁆ A :=
  { LinearMap.smulRight (LinearMap.id : K →ₗ[K] K) a with
    map_lie' := fun {x y} => by
      change (x * y - y * x) • a = (x • a) * (y • a) - (y • a) * (x • a)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm y x, sub_self, sub_self, zero_smul] }

/-- The nilpotent endomorphism `v ↦ (v 1, 0)` of `K²`. -/
def jordanEnd : Module.End K (Fin 2 → K) :=
  (LinearMap.single K (fun _ : Fin 2 => K) 0).comp (LinearMap.proj 1)

noncomputable instance : Module 𝒰 (Fin 2 → K) :=
  Module.compHom _ (lift K (lineHom (jordanEnd (K := K)))).toRingHom

instance : IsScalarTower K 𝒰 (Fin 2 → K) :=
  ⟨fun c u v => by
    change (lift K (lineHom (jordanEnd (K := K))) (c • u)) v =
      c • (lift K (lineHom (jordanEnd (K := K))) u) v
    rw [map_smul]; rfl⟩

noncomputable instance : Module 𝒰 (Fin 1 → K) :=
  Module.compHom _ (lift K (lineHom (1 : Module.End K (Fin 1 → K)))).toRingHom

instance : IsScalarTower K 𝒰 (Fin 1 → K) :=
  ⟨fun c u v => by
    change (lift K (lineHom (1 : Module.End K (Fin 1 → K))) (c • u)) v =
      c • (lift K (lineHom (1 : Module.End K (Fin 1 → K))) u) v
    rw [map_smul]; rfl⟩

noncomputable instance : Module 𝒰 K[X] :=
  Module.compHom _ (lift K (lineHom (LinearMap.mulLeft K (X : K[X])))).toRingHom

instance : IsScalarTower K 𝒰 K[X] :=
  ⟨fun c u v => by
    change (lift K (lineHom (LinearMap.mulLeft K (X : K[X]))) (c • u)) v =
      c • (lift K (lineHom (LinearMap.mulLeft K (X : K[X]))) u) v
    rw [map_smul]; rfl⟩

theorem jordan_ι_smul (x : K) (v : Fin 2 → K) : ι K x • v = x • jordanEnd v := by
  change lift K (lineHom (jordanEnd (K := K))) (ι K x) v = _
  rw [lift_ι_apply]; rfl

theorem scalar_ι_smul (x : K) (v : Fin 1 → K) : ι K x • v = x • v := by
  change lift K (lineHom (1 : Module.End K (Fin 1 → K))) (ι K x) v = _
  rw [lift_ι_apply]; rfl

theorem poly_ι_smul (x : K) (p : K[X]) : ι K x • p = x • (X * p) := by
  change lift K (lineHom (LinearMap.mulLeft K (X : K[X]))) (ι K x) p = _
  rw [lift_ι_apply]; rfl

/-- On `ModuleCat.of U P`, the `K`-structure through `algebraMap` is the given one. -/
theorem moduleOfAlgebraModule_eq (P : Type u) [AddCommGroup P] [Module K P] [Module 𝒰 P]
    [IsScalarTower K 𝒰 P] :
    (ModuleCat.moduleOfAlgebraModule (ModuleCat.of 𝒰 P) : Module K P) = ‹Module K P› :=
  Module.ext' _ _ fun c m => algebraMap_smul 𝒰 c m

theorem categoryO_of_iff (𝔥 𝔟 : LieSubalgebra K K) (P : Type u) [AddCommGroup P] [Module K P]
    [Module 𝒰 P] [IsScalarTower K 𝒰 P] :
    categoryO 𝔥 𝔟 (ModuleCat.of 𝒰 P) ↔
      Module.Finite 𝒰 P ∧ IsWeightModule P 𝔥 ∧ IsLocallyFinite P 𝔟 := by
  simp only [categoryO]
  rw [moduleOfAlgebraModule_eq P]

theorem parabolicCategoryO_of_iff (𝔥 𝔟 𝔭 : LieSubalgebra K K) (P : Type u) [AddCommGroup P]
    [Module K P] [Module 𝒰 P] [IsScalarTower K 𝒰 P] :
    parabolicCategoryO 𝔥 𝔟 𝔭 (ModuleCat.of 𝒰 P) ↔
      (Module.Finite 𝒰 P ∧ IsWeightModule P 𝔥 ∧ IsLocallyFinite P 𝔟) ∧ IsLocallyFinite P 𝔭 := by
  simp only [parabolicCategoryO, categoryO]
  rw [moduleOfAlgebraModule_eq P]

theorem isLocallyFinite_of_finiteDimensional {L : Type*} [LieRing L] [LieAlgebra K L] (P : Type*)
    [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K L) P]
    [FiniteDimensional K P] (𝔭 : LieSubalgebra K L) : IsLocallyFinite P 𝔭 :=
  fun _ => ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ _ => Submodule.mem_top⟩

theorem scalar_isWeightModule : IsWeightModule (Fin 1 → K) (⊤ : LieSubalgebra K K) := by
  refine eq_top_iff.mpr fun m _ => Submodule.subset_span (Set.mem_iUnion.mpr
    ⟨(⊤ : LieSubalgebra K K).incl.toLinearMap, ?_⟩)
  rw [Set.mem_ofPred_eq]
  intro h
  rw [scalar_ι_smul]; rfl

theorem jordan_not_isWeightModule : ¬ IsWeightModule (Fin 2 → K) (⊤ : LieSubalgebra K K) := by
  intro h
  have hle : Submodule.span K (⋃ μ : Module.Dual K (⊤ : LieSubalgebra K K),
      {m : Fin 2 → K | ∀ h : (⊤ : LieSubalgebra K K), ι K (h : K) • m = μ h • m}) ≤
      LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 1) := by
    rw [Submodule.span_le]
    intro m hm
    obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp hm
    have hμ' : ∀ h : (⊤ : LieSubalgebra K K), ι K (h : K) • m = μ h • m := hμ
    have h1 := hμ' ⟨1, LieSubalgebra.mem_top _⟩
    rw [jordan_ι_smul] at h1
    have e1 : μ ⟨1, LieSubalgebra.mem_top _⟩ = 0 ∨ m 1 = 0 := by
      simpa [jordanEnd, Pi.single_apply] using (congrFun h1 1).symm
    have e0 : m 1 = μ ⟨1, LieSubalgebra.mem_top _⟩ * m 0 := by
      simpa [jordanEnd, Pi.single_apply] using congrFun h1 0
    show m 1 = 0
    rcases e1 with hc | hm1
    · rw [e0, hc, zero_mul]
    · exact hm1
  rw [h] at hle
  have := hle (Submodule.mem_top : (Pi.single 1 1 : Fin 2 → K) ∈ ⊤)
  simp at this

theorem polynomial_not_isFiniteVector {p : K[X]} (hp : p ≠ 0) :
    ¬ IsFiniteVector (⊤ : LieSubalgebra K K) p := by
  rintro ⟨V, hpV, hV, hst⟩
  have hpow : ∀ n : ℕ, X ^ n * p ∈ V := by
    intro n
    induction n with
    | zero => simpa using hpV
    | succ n ih =>
      have h := hst 1 (LieSubalgebra.mem_top _) _ ih
      rwa [poly_ι_smul, one_smul, ← mul_assoc, ← pow_succ'] at h
  have hli : LinearIndependent K (fun n : ℕ => (⟨X ^ n * p, hpow n⟩ : V)) := by
    apply LinearIndependent.of_comp V.subtype
    have h := (Polynomial.basisMonomials K).linearIndependent.map' (LinearMap.mulRight K p)
      (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ hp))
    have heq : (V.subtype ∘ fun n : ℕ => (⟨X ^ n * p, hpow n⟩ : V)) =
        LinearMap.mulRight K p ∘ Polynomial.basisMonomials K := by
      funext n
      simp [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
    rw [heq]
    exact h
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- A subalgebra of `U(K)` containing `ι(K)` is everything. -/
theorem mem_of_ι_mem (S : Subalgebra K 𝒰) (h : ∀ x, ι K x ∈ S) (u : 𝒰) : u ∈ S := by
  let f : K →ₗ⁅K⁆ S :=
    { toFun := fun x => ⟨ι K x, h x⟩
      map_add' := fun x y => Subtype.ext (map_add (ι K) x y)
      map_smul' := fun c x => Subtype.ext (map_smul (ι K) c x)
      map_lie' := fun {x y} => Subtype.ext (((ι K).map_lie x y).trans (Ring.lie_def _ _)) }
  have hf : S.val.comp (lift K f) = AlgHom.id K 𝒰 :=
    hom_ext K (LieHom.ext fun x => by simp [f])
  exact (congrArg (· u) hf : ((lift K f u : S) : 𝒰) = u) ▸ (lift K f u).2

/-- The module `K` with `x` acting by `x` (weight `μ = id ≠ 0`) lies in `O`. -/
theorem scalar_mem_categoryO :
    categoryO (⊤ : LieSubalgebra K K) ⊤ (ModuleCat.of 𝒰 (Fin 1 → K)) :=
  (categoryO_of_iff _ _ _).mpr ⟨Module.Finite.of_restrictScalars_finite K 𝒰 (Fin 1 → K),
    scalar_isWeightModule, isLocallyFinite_of_finiteDimensional _ _⟩

/-- The Jordan block `K²` (finitely generated, finite-dimensional, `𝔥` not diagonalisable) is
not in `O`. -/
theorem jordan_not_mem_categoryO :
    ¬ categoryO (⊤ : LieSubalgebra K K) ⊤ (ModuleCat.of 𝒰 (Fin 2 → K)) := fun h =>
  jordan_not_isWeightModule ((categoryO_of_iff _ _ _).mp h).2.1

/-- `K[X]` (cyclic, a weight module for `𝔥 = 0`) is not locally `U(𝔟)`-finite, so not in `O`. -/
theorem polynomial_not_mem_categoryO :
    ¬ categoryO (⊥ : LieSubalgebra K K) ⊤ (ModuleCat.of 𝒰 K[X]) := fun h =>
  polynomial_not_isFiniteVector one_ne_zero (((categoryO_of_iff _ _ _).mp h).2.2 1)

/-- For `𝔭 = 𝔟`, `O^𝔭 = O`. -/
theorem parabolicCategoryO_self {L : Type*} [LieRing L] [LieAlgebra K L]
    (𝔥 𝔟 : LieSubalgebra K L) :
    (parabolicCategoryO 𝔥 𝔟 𝔟 : ObjectProperty (ModuleCat.{u} (UniversalEnvelopingAlgebra K L))) =
      categoryO 𝔥 𝔟 := by
  funext M
  exact propext ⟨fun h => h.1, fun h => ⟨h, h.2.2⟩⟩

/-- `K[X]` lies in `O` for `𝔥 = 𝔟 = 0` but not in `O^𝔭` for `𝔭 = ⊤`. -/
theorem polynomial_not_mem_parabolicCategoryO :
    categoryO (⊥ : LieSubalgebra K K) ⊥ (ModuleCat.of 𝒰 K[X]) ∧
      ¬ parabolicCategoryO (⊥ : LieSubalgebra K K) ⊥ ⊤ (ModuleCat.of 𝒰 K[X]) := by
  refine ⟨(categoryO_of_iff _ _ _).mpr ⟨⟨⟨{1}, ?_⟩⟩, ?_, fun m => ?_⟩, fun h =>
    polynomial_not_isFiniteVector one_ne_zero (((parabolicCategoryO_of_iff _ _ _ _).mp h).2 1)⟩
  · rw [Finset.coe_singleton]
    refine eq_top_iff.mpr fun p _ => ?_
    have hX : ∀ n : ℕ, (X ^ n : K[X]) ∈ Submodule.span 𝒰 ({1} : Set K[X]) := by
      intro n
      induction n with
      | zero => exact Submodule.subset_span (by simp)
      | succ n ih =>
        have h := Submodule.smul_mem _ (ι K (1 : K)) ih
        rwa [poly_ι_smul, one_smul, ← pow_succ'] at h
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact Submodule.add_mem _ (hp trivial) (hq trivial)
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, ← algebraMap_smul 𝒰 c]
      exact Submodule.smul_mem _ _ (hX n)
  · refine eq_top_iff.mpr fun m _ => Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, ?_⟩)
    intro h
    rw [((LieSubalgebra.mem_bot _).mp h.2 : (h : K) = 0), map_zero, zero_smul,
      LinearMap.zero_apply, zero_smul]
  · refine ⟨K ∙ m, Submodule.mem_span_singleton_self m, inferInstance, fun x hx v _ => ?_⟩
    rw [(LieSubalgebra.mem_bot _).mp hx, map_zero, zero_smul]
    exact Submodule.zero_mem _

/-- The representation `h ↦ (m ↦ ι h • m)` of a Lie subalgebra `𝔥` on a `U(𝔤)`-module,
through which `𝔥` acts on `M` as a Lie module. -/
noncomputable def subalgebraRep {L : Type*} [LieRing L] [LieAlgebra K L] (M : Type*)
    [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    (𝔥 : LieSubalgebra K L) : 𝔥 →ₗ⁅K⁆ Module.End K M :=
  ((Algebra.lsmul K K M).toLieHom.comp (ι K)).comp 𝔥.incl

/-- Agreement with Mathlib: `M` is an `𝔥`-weight module iff the weight spaces
`LieModule.weightSpace M χ` (`χ : 𝔥 → K`) of the Lie module `h • m = ι h • m` span `M`. -/
theorem isWeightModule_iff_iSup_weightSpace {L : Type*} [LieRing L] [LieAlgebra K L]
    (M : Type*) [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    (𝔥 : LieSubalgebra K L) :
    letI := LieRingModule.compLieHom M (subalgebraRep M 𝔥)
    haveI := LieModule.compLieHom (R := K) M (subalgebraRep M 𝔥)
    IsWeightModule M 𝔥 ↔ ⨆ χ : 𝔥 → K, LieModule.weightSpace M χ = ⊤ := by
  let _ := LieRingModule.compLieHom M (subalgebraRep M 𝔥)
  have _ := LieModule.compLieHom (R := K) M (subalgebraRep M 𝔥)
  have hmem : ∀ (χ : 𝔥 → K) (m : M),
      m ∈ LieModule.weightSpace M χ ↔ ∀ h : 𝔥, ι K (h : L) • m = χ h • m :=
    fun χ m => LieModule.mem_weightSpace χ m
  have hsets : (⋃ μ : Module.Dual K 𝔥, {m : M | ∀ h : 𝔥, ι K (h : L) • m = μ h • m}) =
      ⋃ χ : 𝔥 → K, (LieModule.weightSpace M χ : Set M) := by
    ext m
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe, hmem]
    refine ⟨fun ⟨μ, hμ⟩ => ⟨μ, hμ⟩, fun ⟨χ, hχ⟩ => ?_⟩
    by_cases hm : m = 0
    · exact ⟨0, fun h => by rw [hm, smul_zero, smul_zero]⟩
    have inj := smul_left_injective K hm
    refine ⟨{ toFun := χ, map_add' := fun a b => inj ?_, map_smul' := fun c a => inj ?_ }, hχ⟩
    · change χ (a + b) • m = (χ a + χ b) • m
      rw [← hχ, add_smul, ← hχ, ← hχ]
      change ι K ((a : L) + b) • m = _
      rw [map_add, add_smul]
    · change χ (c • a) • m = (c * χ a) • m
      rw [← hχ, mul_smul, ← hχ]
      change ι K (c • (a : L)) • m = _
      rw [map_smul, smul_assoc]
  unfold IsWeightModule
  rw [hsets, ← LieSubmodule.toSubmodule_eq_top, LieSubmodule.iSup_toSubmodule,
    Submodule.iSup_eq_span]
  rfl

end CategoryOSanity

namespace CategoryOSanity

/-- `ℚ`, with `U(ℚ)` acting through the lift of the identity `ℚ → ℚ` (so `x` acts by `x`), is a
`⊤`-weight module: every vector has the nonzero weight `μ = id`. -/
theorem rat_isWeightModule_top :
    letI : Module (UniversalEnvelopingAlgebra ℚ ℚ) ℚ :=
      Module.compHom ℚ (lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)).toRingHom
    IsWeightModule ℚ (⊤ : LieSubalgebra ℚ ℚ) := by
  refine eq_top_iff.mpr fun m _ => Submodule.subset_span (Set.mem_iUnion.mpr
    ⟨(⊤ : LieSubalgebra ℚ ℚ).incl.toLinearMap, ?_⟩)
  rw [Set.mem_ofPred_eq]
  intro h
  change lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ) (ι ℚ (h : ℚ)) • m = _
  rw [lift_ι_apply]; rfl

/-- The regular module `U(ℚ) ≅ ℚ[x]` is not locally `U(⊤)`-finite: `u ↦ u • 1` onto the module
`ℚ[X]` would make `1 ∈ ℚ[X]` a locally finite vector. -/
theorem universalEnveloping_not_isLocallyFinite :
    ¬ IsLocallyFinite (UniversalEnvelopingAlgebra ℚ ℚ) (⊤ : LieSubalgebra ℚ ℚ) := by
  intro h
  obtain ⟨V, h1V, hV, hst⟩ := h 1
  let ψ : UniversalEnvelopingAlgebra ℚ ℚ →ₗ[UniversalEnvelopingAlgebra ℚ ℚ] ℚ[X] :=
    LinearMap.toSpanSingleton _ _ 1
  refine polynomial_not_isFiniteVector (K := ℚ) one_ne_zero
    ⟨V.map (ψ.restrictScalars ℚ), ⟨1, h1V, by simp [ψ]⟩, inferInstance, fun x hx v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
  exact ⟨ι ℚ x • w, hst x hx w hw, by simp [ψ, mul_smul]⟩

end CategoryOSanity
