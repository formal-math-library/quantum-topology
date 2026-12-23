import Canon.RingTheory.AdicCompletion.Derived
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

open CategoryTheory TensorProduct

universe w u

namespace DerivedCategory

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- Degenerate case `I = 0`: every object of `D(A)` is derived `0`-complete (`A_0 = 0`).
Catalogue: nt-not-i-complete-derived-category. -/
theorem isDerivedComplete_bot (K : DerivedCategory (ModuleCat.{u} A)) :
    IsDerivedComplete (⊥ : Ideal A) K := by
  intro f hf n φ
  rw [Ideal.mem_bot] at hf
  subst hf
  have : Subsingleton (Localization.Away (0 : A)) :=
    IsLocalization.subsingleton (M := Submonoid.powers (0 : A)) ⟨1, pow_one 0⟩
  exact ((singleFunctor (ModuleCat.{u} A) 0).map_isZero
    (ModuleCat.isZero_of_subsingleton _)).eq_of_src _ _

/-- Non-instance: if `1 ∈ I` and `A ≠ 0`, then `A[-m]` (`A` in degree `m`) is not derived
`I`-complete, for every `m : ℤ` (`Hom(A_1, A[-m][m]) = Hom(A, A) ≠ 0`).
Catalogue: nt-not-i-complete-derived-category. -/
theorem not_isDerivedComplete_of_one_mem [Nontrivial A] {I : Ideal A} (hI : (1 : A) ∈ I)
    (m : ℤ) :
    ¬ IsDerivedComplete I ((singleFunctor (ModuleCat.{u} A) m).obj (ModuleCat.of A A)) := by
  intro h
  let e := ((singleFunctors (ModuleCat.{u} A)).shiftIso m 0 m (add_zero m)).app
    (ModuleCat.of A A)
  let u := (IsLocalization.atUnits (R := A) (M := Submonoid.powers (1 : A))
    (S := Localization.Away (1 : A)) (by
      rintro _ ⟨k, rfl⟩
      show IsUnit ((1 : A) ^ k)
      simp)).symm
  let ψ : Localization.Away (1 : A) →ₗ[A] A := u.toLinearMap
  have h0 := h 1 hI m ((singleFunctor (ModuleCat.{u} A) 0).map (ModuleCat.ofHom ψ) ≫ e.inv)
  have h1 : (singleFunctor (ModuleCat.{u} A) 0).map (ModuleCat.ofHom ψ) = 0 := by
    rw [← Category.comp_id ((singleFunctor (ModuleCat.{u} A) 0).map (ModuleCat.ofHom ψ)),
      ← e.inv_hom_id, ← Category.assoc, h0, Limits.zero_comp]
  have h2 : ModuleCat.ofHom ψ = 0 :=
    (singleFunctor (ModuleCat.{u} A) 0).map_injective (by rw [h1, Functor.map_zero])
  have h3 := congrArg (fun g => g.hom (1 : Localization.Away (1 : A))) h2
  simp only [ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.zero_apply] at h3
  exact one_ne_zero ((map_one u).symm.trans h3)

/-- `A[-1]` (`A` in degree `1`, not a module) is an object of `D_{0-comp}(A)`.
Catalogue: nt-not-i-complete-derived-category. -/
theorem exists_derivedComplete_bot_single_one :
    ∃ X : DerivedComplete (⊥ : Ideal A),
      X.obj = (singleFunctor (ModuleCat.{u} A) 1).obj (ModuleCat.of A A) :=
  ⟨⟨_, isDerivedComplete_bot _⟩, rfl⟩

/-- Non-instance: for `A ≠ 0`, no object of `D_{A-comp}(A)` is isomorphic to `A[-m]`.
Catalogue: nt-not-i-complete-derived-category. -/
theorem derivedComplete_top_not_iso_single [Nontrivial A] (m : ℤ)
    (X : DerivedComplete (⊤ : Ideal A)) :
    IsEmpty (X.obj ≅ (singleFunctor (ModuleCat.{u} A) m).obj (ModuleCat.of A A)) := by
  refine ⟨fun e => not_isDerivedComplete_of_one_mem (I := (⊤ : Ideal A)) Submodule.mem_top m ?_⟩
  intro f hf n φ
  have := X.property f hf n (φ ≫ (shiftFunctor _ n).map e.inv)
  rw [← Category.comp_id φ, ← (shiftFunctor _ n).map_id, ← e.inv_hom_id, Functor.map_comp,
    ← Category.assoc, this, Limits.zero_comp]

end DerivedCategory

namespace Module.Dual

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- Agreement with the library's Koszul complex: `y ∈ ⋀^{i+1} M` is a Koszul cycle iff the Koszul
differential `koszulDifferential φ i` (of `Canon.RingTheory.Koszul`) kills it.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
theorem koszulCycles_succ_iff (φ : Module.Dual R M) (i : ℕ) (y : ⋀[R]^(i + 1) M) :
    (y : ExteriorAlgebra R M) ∈ φ.koszulCycles (i + 1) ↔ φ.koszulDifferential i y = 0 :=
  ⟨fun h => Subtype.ext (LinearMap.mem_ker.1 (Submodule.mem_inf.1 h).2),
    fun h => Submodule.mem_inf.2 ⟨y.2, LinearMap.mem_ker.2 (congrArg Subtype.val h)⟩⟩

/-- Degree `0`: every element of `⋀^0 M = R` is a Koszul cycle, `Z_0 = ⋀^0 M`.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
theorem koszulCycles_zero (φ : Module.Dual R M) : φ.koszulCycles 0 = ⋀[R]^0 M := by
  refine inf_eq_left.2 fun y hy => LinearMap.mem_ker.2 ?_
  change y ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ 0 at hy
  rw [pow_zero] at hy
  obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hy
  rw [CliffordAlgebra.contractLeft_algebraMap]

/-- Agreement with the library's Koszul complex: the re-derived Koszul homology `H_i = Z_i / B_i`
is `R`-linearly equivalent to Mathlib's homology in degree `i` of `koszulComplex φ`
(of `Canon.RingTheory.Koszul`), in every degree `i` including `0`.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
theorem nonempty_koszulHomology_equiv (φ : Module.Dual R M) (i : ℕ) :
    Nonempty (φ.koszulHomology i ≃ₗ[R] φ.koszulComplex.homology i) := by
  have hd : ∀ j, φ.koszulComplex.d (j + 1) j = ModuleCat.ofHom (φ.koszulDifferential j) :=
    fun j => ChainComplex.of_d (fun p => ModuleCat.of R (⋀[R]^p M))
      (fun p => ModuleCat.ofHom (φ.koszulDifferential p)) j
  have hd' : ∀ j (y : ⋀[R]^(j + 1) M), Subtype.val ((φ.koszulComplex.d (j + 1) j).hom y) =
      CliffordAlgebra.contractLeft (Q := 0) φ (y : ExteriorAlgebra R M) := fun j y => by
    rw [hd]
    rfl
  have hnext : ∀ y : ⋀[R]^i M, (φ.koszulComplex.d i (i - 1)).hom y = 0 ↔
      CliffordAlgebra.contractLeft (Q := 0) φ (y : ExteriorAlgebra R M) = 0 := by
    rcases i with _ | j
    · intro y
      have h0 : φ.koszulComplex.d 0 (0 - 1) = 0 := φ.koszulComplex.shape _ _ (by simp)
      exact iff_of_true ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0) y).trans rfl)
        (LinearMap.mem_ker.1 (Submodule.mem_inf.1 (φ.koszulCycles_zero.ge y.2)).2)
    · intro y
      exact ⟨fun h0 => (hd' j y).symm.trans (congrArg Subtype.val h0),
        fun h0 => Subtype.ext ((hd' j y).trans h0)⟩
  let K := φ.koszulComplex
  let S := K.sc' (i + 1) i (i - 1)
  let e₁ : K.homology i ≅ S.homology := K.homologyIsoSc' (i + 1) i (i - 1)
    (ChainComplex.prev ℕ i) (by rcases i with _ | i <;> simp [ChainComplex.next_nat_succ])
  let e₂ : S.homology ≅ S.moduleCatLeftHomologyData.H := S.moduleCatLeftHomologyData.homologyIso
  let e : φ.koszulCycles i ≃ₗ[R] LinearMap.ker S.g.hom :=
    { toFun := fun z => ⟨⟨z.1, (Submodule.mem_inf.1 z.2).1⟩,
        (hnext _).2 (LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).2)⟩
      invFun := fun w => ⟨w.1.1, Submodule.mem_inf.2 ⟨w.1.2,
        LinearMap.mem_ker.2 ((hnext _).1 w.2)⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hq : (((⋀[R]^(i + 1) M).map (CliffordAlgebra.contractLeft (Q := 0) φ)).comap
      (φ.koszulCycles i).subtype).map (e : φ.koszulCycles i →ₗ[R] _) =
      LinearMap.range S.moduleCatToCycles := by
    ext w
    constructor
    · rintro ⟨z, ⟨y, hy, hyz⟩, rfl⟩
      exact ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext ((hd' i _).trans hyz))⟩
    · rintro ⟨y, rfl⟩
      refine ⟨e.symm (S.moduleCatToCycles y), ⟨y.1, y.2, ?_⟩, e.apply_symm_apply _⟩
      exact (hd' i y).symm
  exact ⟨(Submodule.Quotient.equiv _ _ e hq).trans (e₁ ≪≫ e₂).symm.toLinearEquiv⟩

end Module.Dual

namespace RingTheory

/-- Non-instance (`I = 0`): `2 ∈ ℤ` is not completely regular relative to `ℤ`, since
`ℤ → ℤ/2` is not flat.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
theorem not_isCompletelyRegular_two [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    ¬ IsCompletelyRegular.{w} (A := ℤ) (B := ℤ) (Fin.elim0 : Fin 0 → ℤ) ![(2 : ℤ)] := by
  intro h
  have key : ∀ {R S : Type} [CommRing R] [CommRing S] [IsDomain R] (g : R →+* S) (t : R),
      t ≠ 0 → g t = 0 → g.Flat → Subsingleton S := by
    intro R S _ _ _ g t ht hgt hg
    let _ := g.toAlgebra
    have : Module.Flat R S := hg
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S)
      (mem_nonZeroDivisors_of_ne_zero ht)
    refine ⟨fun a b => hreg ?_⟩
    change t • a = t • b
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hgt, zero_mul, zero_mul]
  have hI : Ideal.span (Set.range (Fin.elim0 : Fin 0 → ℤ)) = ⊥ := by simp
  have : (Ideal.span (Set.range (Fin.elim0 : Fin 0 → ℤ))).IsPrime := hI ▸ Ideal.isPrime_bot
  have hJ : Ideal.span (Set.range (appendSeq (Fin.elim0 : Fin 0 → ℤ) ![(2 : ℤ)])) ≤
      Ideal.span {2} := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact j.elim0
    | right j => simp [appendSeq]
  have hsub := key _ (Ideal.Quotient.mk _ 2) (by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_bot]; norm_num) (by
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨Fin.natAdd 0 0, by simp [appendSeq]⟩) h.flat
  have h1 := hJ ((Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span
    (Set.range (appendSeq (Fin.elim0 : Fin 0 → ℤ) ![(2 : ℤ)])))).1
    (by rw [map_one]; exact @Subsingleton.elim _ hsub _ _))
  rw [Ideal.mem_span_singleton] at h1
  omega

/-- Non-instance: for `A ≠ 0` and `I = (1) = A`, no sequence in `B = A` is completely regular
relative to `A`, since `A` is not derived `A`-complete.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
theorem not_isCompletelyRegular_one {A : Type u} [CommRing A] [Nontrivial A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] {r : ℕ} (x : Fin r → A) :
    ¬ IsCompletelyRegular.{w} (B := A) ![(1 : A)] x := fun h =>
  DerivedCategory.not_isDerivedComplete_of_one_mem
    (I := Ideal.span (Set.range ![(1 : A)])) (Ideal.subset_span ⟨0, rfl⟩) 0
    h.isDerivedComplete

/-- Non-instance (`I = 0`): `0 ∈ ℤ` is not completely regular relative to `ℤ`, although
`ℤ → ℤ/(0)` is flat: `H_1(Kos(ℤ; 0)) = ℤ` is not `H_1(Kos(ℤ)) ⊗ ℤ = 0`.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
theorem not_isCompletelyRegular_zero [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    ¬ IsCompletelyRegular.{w} (A := ℤ) (B := ℤ) (Fin.elim0 : Fin 0 → ℤ) ![(0 : ℤ)] := by
  intro h
  have hψ : Fintype.linearCombination ℤ (appendSeq (Fin.elim0 : Fin 0 → ℤ) ![(0 : ℤ)]) = 0 := by
    ext v
    simp [Fintype.linearCombination_apply, appendSeq]
  let e : Fin (0 + 1) → ℤ := Pi.single 0 1
  have he : ExteriorAlgebra.ι ℤ e ∈ Module.Dual.koszulCycles
      (Fintype.linearCombination ℤ (appendSeq (Fin.elim0 : Fin 0 → ℤ) ![(0 : ℤ)])) 1 := by
    refine Submodule.mem_inf.2 ⟨?_, LinearMap.mem_ker.2 ?_⟩
    · change _ ∈ LinearMap.range (ExteriorAlgebra.ι ℤ : _ →ₗ[ℤ] _) ^ 1
      rw [pow_one]
      exact LinearMap.mem_range_self _ _
    · rw [CliffordAlgebra.contractLeft_ι, hψ, LinearMap.zero_apply, map_zero]
  have hzero : ∀ t, koszulComparison (Fin.elim0 : Fin 0 → ℤ) ![(0 : ℤ)] 1 t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b c =>
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have hz : z = 0 := by
        obtain ⟨v, hv⟩ : (z : ExteriorAlgebra ℤ (Fin 0 → ℤ)) ∈
            LinearMap.range (ExteriorAlgebra.ι ℤ : _ →ₗ[ℤ] _) := by
          have := (Submodule.mem_inf.1 z.2).1
          change _ ∈ LinearMap.range (ExteriorAlgebra.ι ℤ : _ →ₗ[ℤ] _) ^ 1 at this
          rwa [pow_one] at this
        refine Subtype.ext ?_
        rw [← hv, Subsingleton.elim v 0, map_zero]
        rfl
      rw [hz, Submodule.Quotient.mk_zero, koszulComparison, LinearMap.liftBaseChange_tmul,
        map_zero, smul_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  obtain ⟨t, ht⟩ := (h.koszulHomology_baseChange 1).1 (Submodule.Quotient.mk ⟨_, he⟩)
  rw [hzero, eq_comm, Submodule.Quotient.mk_eq_zero] at ht
  obtain ⟨y, -, hy'⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 ht)
  have hy : CliffordAlgebra.contractLeft (Q := 0) (Fintype.linearCombination ℤ
      (appendSeq (Fin.elim0 : Fin 0 → ℤ) ![(0 : ℤ)])) y = ExteriorAlgebra.ι ℤ e := hy'
  rw [hψ, map_zero, LinearMap.zero_apply] at hy
  have h0 := (ExteriorAlgebra.ι_inj ℤ e 0).1 (by rw [map_zero]; exact hy.symm)
  have := congrFun h0 0
  simp [e] at this

/-- Positive instance (`I = 0`, `x = (1)`): the unit `1 ∈ A` is completely regular relative to
`A`, for every commutative ring `A`. `A/(1) = 0` is flat, and `H_i(Kos(A; 1)) = 0` (every cycle
`z` is `φ⌋(e ∧ z)`), so the comparison is onto with kernel `(1) • ⊤`, which is not `⊥` in degree
`0` when `A ≠ 0` (`A ⊗_A H_0(Kos(A)) = A`).
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
theorem isCompletelyRegular_unit {A : Type u} [CommRing A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] :
    IsCompletelyRegular.{w} (A := A) (B := A) (Fin.elim0 : Fin 0 → A) ![(1 : A)] := by
  have hI : Ideal.span (Set.range (Fin.elim0 : Fin 0 → A)) = ⊥ := by simp
  have h1 : appendSeq (Fin.elim0 : Fin 0 → A) ![(1 : A)] (Fin.natAdd 0 0) = 1 := by
    simp [appendSeq]
  have hJ : Ideal.span (Set.range (appendSeq (Fin.elim0 : Fin 0 → A) ![(1 : A)])) = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨_, h1⟩)
  have hsub : ∀ i, Subsingleton (Module.Dual.koszulHomology
      (Fintype.linearCombination A (appendSeq (Fin.elim0 : Fin 0 → A) ![(1 : A)])) i) := by
    intro i
    refine ⟨fun a b => ?_⟩
    suffices h : ∀ c : Module.Dual.koszulHomology
        (Fintype.linearCombination A (appendSeq (Fin.elim0 : Fin 0 → A) ![(1 : A)])) i, c = 0 by
      rw [h a, h b]
    intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [Submodule.Quotient.mk_eq_zero]
    let v : Fin (0 + 1) → A := Pi.single (Fin.natAdd 0 0) 1
    refine Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨ExteriorAlgebra.ι A v * z.1, ?_, ?_⟩)
    · change _ ∈ LinearMap.range (ExteriorAlgebra.ι A : _ →ₗ[A] _) ^ (i + 1)
      rw [pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (Submodule.mem_inf.1 z.2).1
    · rw [CliffordAlgebra.contractLeft_ι_mul, LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).2,
        mul_zero, sub_zero, Fintype.linearCombination_apply_single, h1, one_smul, one_smul]
      rfl
  refine ⟨hI ▸ DerivedCategory.isDerivedComplete_bot _, ?_, fun i => ?_⟩
  · have : Subsingleton (A ⧸ Ideal.span (Set.range
        (appendSeq (Fin.elim0 : Fin 0 → A) ![(1 : A)]))) :=
      Ideal.Quotient.subsingleton_iff.2 hJ
    have key : ∀ {R S : Type u} [CommRing R] [CommRing S] [Subsingleton S] (g : R →+* S),
        g.Flat := fun g => by
      let := g.toAlgebra
      exact Module.Flat.of_free
    exact key _
  · refine ⟨fun y => ⟨0, Subsingleton.elim _ _⟩, ?_⟩
    rw [hJ, Submodule.top_smul]
    exact LinearMap.ker_eq_top.2 (LinearMap.ext fun _ => Subsingleton.elim _ _)

namespace Z4XWitness

open Polynomial

local notation "e₀" => (Pi.single 0 1 : Fin (1 + 1) → (ZMod 4)[X])
local notation "e₁" => (Pi.single 1 1 : Fin (1 + 1) → (ZMod 4)[X])
local notation "ιB" => ExteriorAlgebra.ι (ZMod 4)[X]
local notation "P" => ιB e₀ * ιB e₁
local notation "LB" => LinearMap.range (ExteriorAlgebra.ι (ZMod 4)[X] :
  (Fin (1 + 1) → (ZMod 4)[X]) →ₗ[(ZMod 4)[X]]
    ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X]))
local notation "φA" => Fintype.linearCombination (ZMod 4) ![(2 : ZMod 4)]
local notation "ιA" => ExteriorAlgebra.ι (ZMod 4)

section plumbing

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

theorem ι_mul_mem_succ {i : ℕ} (v : M) {z : ExteriorAlgebra R M} (hz : z ∈ ⋀[R]^i M) :
    ExteriorAlgebra.ι R v * z ∈ ⋀[R]^(i + 1) M := by
  change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ (i + 1)
  rw [pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hz

theorem mem_zero_iff {z : ExteriorAlgebra R M} (hz : z ∈ ⋀[R]^0 M) :
    ∃ b : R, z = algebraMap R _ b := by
  change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ 0 at hz
  rw [pow_zero] at hz
  obtain ⟨b, hb⟩ := Submodule.mem_one.1 hz
  exact ⟨b, hb.symm⟩

theorem mem_one_iff {z : ExteriorAlgebra R M} (hz : z ∈ ⋀[R]^1 M) :
    ∃ v : M, z = ExteriorAlgebra.ι R v := by
  change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ 1 at hz
  rw [pow_one] at hz
  obtain ⟨v, hv⟩ := hz
  exact ⟨v, hv.symm⟩

theorem algebraMap_injective :
    Function.Injective (algebraMap R (ExteriorAlgebra R M)) :=
  (ExteriorAlgebra.algebraMap_leftInverse M).injective

theorem linearCombination_mem_span {m : ℕ} (g : Fin m → R) (v : Fin m → R) :
    Fintype.linearCombination R g v ∈ Ideal.span (Set.range g) := by
  rw [Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem tensor_cyclic {A B H : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup H]
    [Module A H] {h₀ : H} (hgen : ∀ h : H, ∃ a : A, h = a • h₀) (t : B ⊗[A] H) :
    ∃ b : B, t = b ⊗ₜ h₀ := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [TensorProduct.zero_tmul]⟩
  | tmul b h =>
    obtain ⟨a, rfl⟩ := hgen h
    exact ⟨a • b, (TensorProduct.smul_tmul a b h₀).symm⟩
  | add t u ht hu =>
    obtain ⟨b, rfl⟩ := ht
    obtain ⟨c, rfl⟩ := hu
    exact ⟨b + c, (TensorProduct.add_tmul b c h₀).symm⟩

end plumbing

theorem poly_two {d : (ZMod 4)[X]} (h : d * 2 = 0) : ∃ d' : (ZMod 4)[X], d = d' * 2 := by
  have hm : d ∈ Ideal.map C (Ideal.span {(2 : ZMod 4)}) := by
    rw [Ideal.mem_map_C_iff]
    intro k
    have hk := congrArg (fun p => Polynomial.coeff p k) h
    simp only [coeff_zero] at hk
    rw [show (2 : (ZMod 4)[X]) = C 2 from rfl, coeff_mul_C] at hk
    rw [Ideal.mem_span_singleton']
    generalize d.coeff k = c at hk
    revert c; decide
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hm
  obtain ⟨d', hd'⟩ := hm
  exact ⟨d', by rw [← hd']; rfl⟩

theorem poly_cycle {v₀ v₁ : (ZMod 4)[X]} (h : v₀ * 2 + v₁ * X = 0) :
    v₁ = -divX v₀ * 2 ∧ v₀.coeff 0 * 2 = 0 := by
  constructor
  · ext k
    have := congrArg (fun p => Polynomial.coeff p (k + 1)) h
    simp only [coeff_add, coeff_mul_X, coeff_zero] at this
    rw [show (2 : (ZMod 4)[X]) = C 2 from rfl, coeff_mul_C] at this ⊢
    rw [coeff_neg, coeff_divX]
    linear_combination this
  · have := congrArg (fun p => Polynomial.coeff p 0) h
    simp only [coeff_add, coeff_mul_X_zero, coeff_zero, add_zero] at this
    rwa [show (2 : (ZMod 4)[X]) = C 2 from rfl, coeff_mul_C] at this

theorem wedge_two {y : ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X])}
    (hy : y ∈ ⋀[(ZMod 4)[X]]^2 (Fin (1 + 1) → (ZMod 4)[X])) : ∃ d : (ZMod 4)[X], y = d • P := by
  have hvec : ∀ v : Fin (1 + 1) → (ZMod 4)[X], v = v 0 • e₀ + v 1 • e₁ := fun v => by
    funext j; fin_cases j <;> simp
  have h10 : ιB e₁ * ιB e₀ = -P :=
    eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := (ZMod 4)[X]) e₀ e₁)
  have hle : LB ^ 2 ≤ Submodule.span (ZMod 4)[X] {P} := by
    rw [pow_two, Submodule.mul_le]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [hvec a, hvec b]
    simp only [map_add, map_smul, add_mul, mul_add, smul_mul_smul_comm]
    rw [ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, h10, smul_zero, smul_zero,
      zero_add, add_zero]
    exact add_mem (Submodule.smul_mem _ _ (neg_mem (Submodule.mem_span_singleton_self _)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hle hy)
  exact ⟨d, hd.symm⟩

theorem P_mem : P ∈ ⋀[(ZMod 4)[X]]^2 (Fin (1 + 1) → (ZMod 4)[X]) :=
  ι_mul_mem_succ _ (by
    change _ ∈ LB ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ _)

theorem wedge_three (k : ℕ) {y : ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X])}
    (hy : y ∈ ⋀[(ZMod 4)[X]]^(k + 3) (Fin (1 + 1) → (ZMod 4)[X])) : y = 0 := by
  have hvec : ∀ v : Fin (1 + 1) → (ZMod 4)[X], v = v 0 • e₀ + v 1 • e₁ := fun v => by
    funext j; fin_cases j <;> simp
  have h10 : ιB e₁ * ιB e₀ = -P :=
    eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := (ZMod 4)[X]) e₀ e₁)
  have hP : ∀ c : Fin (1 + 1) → (ZMod 4)[X], P * ιB c = 0 := fun c => by
    rw [hvec c, map_add, map_smul, map_smul, mul_add, mul_smul_comm, mul_smul_comm, mul_assoc,
      mul_assoc, h10, ExteriorAlgebra.ι_sq_zero, mul_neg, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero]
    simp
  have h3 : LB ^ 2 * LB ≤ ⊥ := by
    rw [Submodule.mul_le]
    rintro m hm _ ⟨c, rfl⟩
    obtain ⟨d, rfl⟩ := wedge_two hm
    rw [smul_mul_assoc, hP, smul_zero]
    exact zero_mem _
  have hle : LB ^ (k + 3) ≤ ⊥ := by
    rw [show k + 3 = 2 + 1 + k by omega, pow_add, pow_succ, Submodule.mul_le]
    intro m hm n _
    rw [(Submodule.mem_bot _).1 (h3 hm), zero_mul]
    exact zero_mem _
  exact (Submodule.mem_bot _).1 (hle hy)

theorem vecA_eq (v : Fin 1 → ZMod 4) : v = v 0 • (Pi.single 0 1 : Fin 1 → ZMod 4) := by
  funext j; fin_cases j; simp

theorem wedgeA_two (k : ℕ) {y : ExteriorAlgebra (ZMod 4) (Fin 1 → ZMod 4)}
    (hy : y ∈ ⋀[ZMod 4]^(k + 2) (Fin 1 → ZMod 4)) : y = 0 := by
  have h2 : LinearMap.range (ιA : (Fin 1 → ZMod 4) →ₗ[ZMod 4] _) ^ 2 ≤ ⊥ := by
    rw [pow_two, Submodule.mul_le]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [vecA_eq a, vecA_eq b, map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
      smul_zero]
    exact zero_mem _
  have hle : LinearMap.range (ιA : (Fin 1 → ZMod 4) →ₗ[ZMod 4] _) ^ (k + 2) ≤ ⊥ := by
    rw [show k + 2 = 2 + k by omega, pow_add, Submodule.mul_le]
    intro m hm n _
    rw [(Submodule.mem_bot _).1 (h2 hm), zero_mul]
    exact zero_mem _
  exact (Submodule.mem_bot _).1 (hle hy)

theorem φA_apply (v : Fin 1 → ZMod 4) : φA v = v 0 * 2 := by
  simp [Fintype.linearCombination_apply]

theorem isField_quotient_two : IsField (ZMod 4 ⧸ Ideal.span (Set.range ![(2 : ZMod 4)])) := by
  rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hI : Ideal.span (Set.range ![(2 : ZMod 4)]) = Ideal.span {2} := by simp
  have key : ∀ y : ZMod 4, (¬ ∃ a, a * 2 = y) → y * y = 1 := by decide
  rw [hI, Ideal.isMaximal_iff]
  refine ⟨?_, fun J y _ hy hyJ => ?_⟩
  · rw [Ideal.mem_span_singleton']
    decide
  · rw [Ideal.mem_span_singleton'] at hy
    rw [← key y hy]
    exact J.mul_mem_left y hyJ

theorem one_mem_koszulCycles {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : Module.Dual R M) : (1 : ExteriorAlgebra R M) ∈ φ.koszulCycles 0 :=
  Submodule.mem_inf.2 ⟨by
    change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ 0
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩,
    LinearMap.mem_ker.2 (by rw [CliffordAlgebra.contractLeft_one])⟩

/-- The Koszul null-homotopy: `φ(v)` kills `H_i(Kos(φ))`. -/
theorem smul_mk_eq_zero {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : Module.Dual R M) (i : ℕ) (v : M) (z : φ.koszulCycles i) :
    φ v • (Submodule.Quotient.mk z : φ.koszulHomology i) = 0 := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨ExteriorAlgebra.ι R v * z.1,
    ι_mul_mem_succ v (Submodule.mem_inf.1 z.2).1, ?_⟩)
  rw [CliffordAlgebra.contractLeft_ι_mul, LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).2,
    mul_zero, sub_zero]
  rfl

theorem span_smul_eq_zero {R : Type u} [CommRing R] {m : ℕ} (g : Fin m → R) (i : ℕ) {s : R}
    (hs : s ∈ Ideal.span (Set.range g))
    (y : Module.Dual.koszulHomology (Fintype.linearCombination R g) i) : s • y = 0 := by
  have hle : Ideal.span (Set.range g) ≤
      Module.annihilator R (Module.Dual.koszulHomology (Fintype.linearCombination R g) i) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Module.mem_annihilator]
    intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have := smul_mk_eq_zero (Fintype.linearCombination R g) i (Pi.single j 1) z
    rwa [Fintype.linearCombination_apply_single, one_smul] at this
  exact Module.mem_annihilator.1 (hle hs) y

theorem koszulComparison_tmul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {n r : ℕ}
    (f : Fin n → A) (x : Fin r → B) (i : ℕ) (b : B)
    (z : Module.Dual.koszulCycles (Fintype.linearCombination A f) i)
    (w : Module.Dual.koszulCycles
      (Fintype.linearCombination B (_root_.RingTheory.appendSeq f x)) i)
    (hw : w.1 = _root_.RingTheory.koszulBaseChange A B n r z.1) :
    _root_.RingTheory.koszulComparison f x i (b ⊗ₜ Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (b • w) := by
  obtain ⟨w, hw'⟩ := w
  simp only at hw
  subst hw
  rw [_root_.RingTheory.koszulComparison, LinearMap.liftBaseChange_tmul,
    Submodule.Quotient.mk_smul]
  rfl

theorem span_smul_top_le_ker {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {n r : ℕ}
    (f : Fin n → A) (x : Fin r → B) (i : ℕ) :
    Ideal.span (Set.range (_root_.RingTheory.appendSeq f x)) • ⊤ ≤
      LinearMap.ker (_root_.RingTheory.koszulComparison f x i) := by
  rw [Submodule.smul_le]
  intro s hs t _
  rw [LinearMap.mem_ker, map_smul]
  exact span_smul_eq_zero _ i hs _

local notation "φB" => Fintype.linearCombination (ZMod 4)[X]
  (_root_.RingTheory.appendSeq ![(2 : ZMod 4)] ![(X : (ZMod 4)[X])])

theorem φB_apply (v : Fin (1 + 1) → (ZMod 4)[X]) : φB v = v 0 * 2 + v 1 * X := by
  rw [Fintype.linearCombination_apply, Fin.sum_univ_two]
  simp only [_root_.RingTheory.appendSeq, smul_eq_mul]
  rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
    show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_left, Fin.append_right]
  simp only [Matrix.cons_val_fin_one, algebraMap_eq]
  rfl

theorem contract_P (d : (ZMod 4)[X]) : CliffordAlgebra.contractLeft (Q := 0) φB (d • P) =
    ιB (-(d * X) • e₀ + (d * 2) • e₁) := by
  rw [map_smul, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, φB_apply,
    φB_apply, ← Algebra.commutes, ← Algebra.smul_def]
  simp only [Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
    one_ne_zero, zero_mul, one_mul, add_zero, zero_add, map_add, map_smul]
  module

theorem ι_mem_cycles {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {φ : Module.Dual R M} {v : M} (hv : φ v = 0) :
    ExteriorAlgebra.ι R v ∈ Module.Dual.koszulCycles φ 1 :=
  Submodule.mem_inf.2 ⟨by
    change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ _,
    LinearMap.mem_ker.2 (by rw [CliffordAlgebra.contractLeft_ι, hv, map_zero])⟩

local notation "I₂" => Ideal.span (Set.range
  (_root_.RingTheory.appendSeq ![(2 : ZMod 4)] ![(X : (ZMod 4)[X])]))
local notation "cmp" => _root_.RingTheory.koszulComparison (A := ZMod 4) (B := (ZMod 4)[X])
  ![(2 : ZMod 4)] ![(X : (ZMod 4)[X])]

theorem two_mem : (2 : (ZMod 4)[X]) ∈ I₂ := by
  have := linearCombination_mem_span (_root_.RingTheory.appendSeq ![(2 : ZMod 4)]
    ![(X : (ZMod 4)[X])]) e₀
  rw [φB_apply] at this
  simpa using this

theorem X_mem : (X : (ZMod 4)[X]) ∈ I₂ := by
  have := linearCombination_mem_span (_root_.RingTheory.appendSeq ![(2 : ZMod 4)]
    ![(X : (ZMod 4)[X])]) e₁
  rw [φB_apply] at this
  simpa using this

theorem tmul_mem {H : Type} [AddCommGroup H] [Module (ZMod 4) H] {b : (ZMod 4)[X]} (hb : b ∈ I₂)
    (h : H) : b ⊗ₜ[ZMod 4] h ∈ I₂ • (⊤ : Submodule (ZMod 4)[X] ((ZMod 4)[X] ⊗[ZMod 4] H)) := by
  rw [show b ⊗ₜ[ZMod 4] h = b • ((1 : (ZMod 4)[X]) ⊗ₜ h) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  exact Submodule.smul_mem_smul hb Submodule.mem_top

theorem koszulInclusion_single (c : ZMod 4) :
    _root_.RingTheory.koszulInclusion (ZMod 4) (ZMod 4)[X] 1 1 (Pi.single 0 c) = C c • e₀ := by
  funext j
  fin_cases j
  · show Fin.append
      (fun j => algebraMap (ZMod 4) (ZMod 4)[X] ((Pi.single 0 c : Fin 1 → ZMod 4) j))
      (0 : Fin 1 → (ZMod 4)[X]) (Fin.castAdd 1 0) = _
    rw [Fin.append_left]
    simp
  · show Fin.append
      (fun j => algebraMap (ZMod 4) (ZMod 4)[X] ((Pi.single 0 c : Fin 1 → ZMod 4) j))
      (0 : Fin 1 → (ZMod 4)[X]) (Fin.natAdd 1 0) = _
    rw [Fin.append_right]
    simp

theorem baseChange_ι (c : ZMod 4) :
    _root_.RingTheory.koszulBaseChange (ZMod 4) (ZMod 4)[X] 1 1 (ιA (Pi.single 0 c)) =
      ιB (C c • e₀) := by
  rw [show _root_.RingTheory.koszulBaseChange (ZMod 4) (ZMod 4)[X] 1 1 (ιA (Pi.single 0 c)) =
    ιB (_root_.RingTheory.koszulInclusion (ZMod 4) (ZMod 4)[X] 1 1 (Pi.single 0 c)) from
    ExteriorAlgebra.lift_ι_apply (ZMod 4) _ _ _, koszulInclusion_single]

theorem baseChange_zero : Function.Surjective (cmp 0) ∧ LinearMap.ker (cmp 0) = I₂ • ⊤ := by
  let z₁ : Module.Dual.koszulCycles φA 0 := ⟨1, one_mem_koszulCycles _⟩
  let w₁ : Module.Dual.koszulCycles φB 0 := ⟨1, one_mem_koszulCycles _⟩
  have hcmp : ∀ b, cmp 0 (b ⊗ₜ Submodule.Quotient.mk z₁) = Submodule.Quotient.mk (b • w₁) :=
    fun b => koszulComparison_tmul _ _ 0 b z₁ w₁ (map_one _).symm
  refine ⟨fun y => ?_, le_antisymm (fun t ht => ?_) (span_smul_top_le_ker _ _ 0)⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨b, hb⟩ := mem_zero_iff (Submodule.mem_inf.1 z.2).1
    refine ⟨b ⊗ₜ Submodule.Quotient.mk z₁, ?_⟩
    rw [hcmp]
    congr 1
    refine Subtype.ext ?_
    show b • (1 : ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X])) = z.1
    rw [hb, Algebra.algebraMap_eq_smul_one]
  · have hgen : ∀ h : Module.Dual.koszulHomology φA 0,
        ∃ a : ZMod 4, h = a • Submodule.Quotient.mk z₁ := by
      intro h
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
      obtain ⟨a, ha⟩ := mem_zero_iff (Submodule.mem_inf.1 z.2).1
      refine ⟨a, ?_⟩
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      refine Subtype.ext ?_
      show z.1 = a • (1 : ExteriorAlgebra (ZMod 4) (Fin 1 → ZMod 4))
      rw [ha, Algebra.algebraMap_eq_smul_one]
    obtain ⟨b, rfl⟩ := tensor_cyclic hgen t
    have ht' := (hcmp b).symm.trans ht
    rw [Submodule.Quotient.mk_eq_zero] at ht'
    have ht3 : ((b • w₁ : Module.Dual.koszulCycles φB 0) :
        ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X])) ∈
        (⋀[(ZMod 4)[X]]^(0 + 1) (Fin (1 + 1) → (ZMod 4)[X])).map
          (CliffordAlgebra.contractLeft (Q := 0) φB) := ht'
    obtain ⟨y, hy, hyb⟩ := ht3
    rw [zero_add] at hy
    have hy1 : ∃ v, y = ιB v := mem_one_iff hy
    obtain ⟨v, hv⟩ := hy1
    rw [hv, CliffordAlgebra.contractLeft_ι] at hyb
    have hb : φB v = b :=
      algebraMap_injective (hyb.trans (Algebra.algebraMap_eq_smul_one b).symm)
    exact tmul_mem (hb ▸ linearCombination_mem_span _ v) _

theorem cycA_mem (c : ZMod 4) (hc : c * 2 = 0) :
    ιA (Pi.single 0 c) ∈ Module.Dual.koszulCycles φA 1 :=
  ι_mem_cycles (by rw [φA_apply, Pi.single_eq_same, hc])

theorem cycB_mem (c : ZMod 4) (hc : c * 2 = 0) :
    ιB (C c • e₀) ∈ Module.Dual.koszulCycles φB 1 :=
  ι_mem_cycles (by
    rw [φB_apply]
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [Pi.single_eq_of_ne (by decide), mul_zero, zero_mul, add_zero,
      show (2 : (ZMod 4)[X]) = C 2 from rfl, ← C_mul, hc, C_0])

theorem cmp_one_tmul (c : ZMod 4) (hc : c * 2 = 0) (b : (ZMod 4)[X]) :
    cmp 1 (b ⊗ₜ Submodule.Quotient.mk ⟨_, cycA_mem c hc⟩) =
      Submodule.Quotient.mk (b • ⟨_, cycB_mem c hc⟩) :=
  koszulComparison_tmul _ _ 1 b _ _ (baseChange_ι c).symm

theorem baseChange_one_surjective : Function.Surjective (cmp 1) := by
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨v, hv⟩ := mem_one_iff (Submodule.mem_inf.1 z.2).1
  have hφ : φB v = 0 := by
    have := LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).2
    rw [hv, CliffordAlgebra.contractLeft_ι] at this
    exact algebraMap_injective (this.trans (map_zero _).symm)
  rw [φB_apply] at hφ
  obtain ⟨h1, h0⟩ := poly_cycle hφ
  refine ⟨1 ⊗ₜ Submodule.Quotient.mk ⟨_, cycA_mem _ h0⟩, ?_⟩
  rw [cmp_one_tmul _ h0, one_smul, Submodule.Quotient.eq]
  refine Submodule.mem_comap.2 (Submodule.mem_map.2
    ⟨divX (v 0) • P, Submodule.smul_mem _ _ P_mem, ?_⟩)
  rw [contract_P]
  show _ = ιB (C ((v 0).coeff 0) • e₀) - z.1
  rw [hv, ← map_sub]
  congr 1
  funext j
  fin_cases j
  · simp
    linear_combination -1 * divX_mul_X_add (v 0)
  · simp
    linear_combination h1

theorem koszulHomology_one_gen (h : Module.Dual.koszulHomology φA 1) :
    ∃ a : ZMod 4, h = a • Submodule.Quotient.mk ⟨_, cycA_mem 2 (by decide)⟩ := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  obtain ⟨u, hu⟩ := mem_one_iff (Submodule.mem_inf.1 z.2).1
  have hφ : u 0 * 2 = 0 := by
    have := LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).2
    rw [hu, CliffordAlgebra.contractLeft_ι] at this
    rw [← φA_apply]
    exact algebraMap_injective (this.trans (map_zero _).symm)
  obtain ⟨a, ha⟩ : ∃ a : ZMod 4, u 0 = a * 2 := by
    generalize u 0 = c at hφ ⊢
    revert c
    decide
  refine ⟨a, ?_⟩
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  refine Subtype.ext ?_
  show z.1 = a • ιA (Pi.single 0 2)
  rw [hu, ← map_smul]
  congr 1
  rw [vecA_eq u, ha]
  funext j
  fin_cases j
  simp

theorem mem_of_contract_eq {b d : (ZMod 4)[X]}
    (hv : -(d * X) • e₀ + (d * 2) • e₁ = b • C (2 : ZMod 4) • e₀) : b ∈ I₂ := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp at h0 h1
  obtain ⟨d', rfl⟩ := poly_two h1
  rw [show C (2 : ZMod 4) = 2 from rfl] at h0
  obtain ⟨b', hb'⟩ := poly_two (d := b + d' * X) (by linear_combination -1 * h0)
  rw [show b = b' * 2 - d' * X by linear_combination hb']
  exact sub_mem (Ideal.mul_mem_left _ _ two_mem) (Ideal.mul_mem_left _ _ X_mem)

theorem mem_of_boundary {b : (ZMod 4)[X]}
    (h : (b • ιB (C (2 : ZMod 4) • e₀)) ∈
      (⋀[(ZMod 4)[X]]^(1 + 1) (Fin (1 + 1) → (ZMod 4)[X])).map
        (CliffordAlgebra.contractLeft (Q := 0) φB)) : b ∈ I₂ := by
  obtain ⟨y, hy, hyb⟩ := h
  have hy2 : y ∈ ⋀[(ZMod 4)[X]]^2 (Fin (1 + 1) → (ZMod 4)[X]) := hy
  obtain ⟨d, hd⟩ := wedge_two hy2
  rw [hd, contract_P, ← map_smul] at hyb
  exact mem_of_contract_eq ((ExteriorAlgebra.ι_inj (ZMod 4)[X] _ _).1 hyb)

theorem baseChange_one_ker_le : LinearMap.ker (cmp 1) ≤ I₂ • ⊤ := by
  intro t ht
  obtain ⟨b, rfl⟩ := tensor_cyclic (A := ZMod 4) (B := (ZMod 4)[X])
    (H := Module.Dual.koszulHomology φA 1) koszulHomology_one_gen t
  have ht' := (cmp_one_tmul 2 (by decide) b).symm.trans (LinearMap.mem_ker.1 ht)
  rw [Submodule.Quotient.mk_eq_zero] at ht'
  exact tmul_mem (mem_of_boundary ht') _

theorem baseChange_one : Function.Surjective (cmp 1) ∧ LinearMap.ker (cmp 1) = I₂ • ⊤ :=
  ⟨baseChange_one_surjective, le_antisymm baseChange_one_ker_le (span_smul_top_le_ker _ _ 1)⟩

theorem baseChange_ge_surjective (k : ℕ) : Function.Surjective (cmp (k + 2)) := by
  intro y
  refine ⟨0, ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz : z = 0 := by
    refine Subtype.ext ?_
    show z.1 = 0
    obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 z.2
    cases k with
    | zero =>
      obtain ⟨d, hd⟩ := wedge_two hz1
      have hc := LinearMap.mem_ker.1 hz2
      rw [hd, contract_P] at hc
      have hv : -(d * X) • e₀ + (d * 2) • e₁ = 0 := by
        rw [← ExteriorAlgebra.ι_inj (ZMod 4)[X], hc, map_zero]
      have h0 := congrFun hv 0
      simp at h0
      rw [hd, h0, zero_smul]
    | succ k => exact wedge_three k hz1
  rw [hz, Submodule.Quotient.mk_zero, map_zero]

theorem koszulHomology_ge_gen (k : ℕ) (h : Module.Dual.koszulHomology φA (k + 2)) :
    ∃ a : ZMod 4, h = a • 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  refine ⟨0, ?_⟩
  rw [smul_zero, show z = 0 from Subtype.ext (wedgeA_two k (Submodule.mem_inf.1 z.2).1),
    Submodule.Quotient.mk_zero]

theorem baseChange_ge_ker_le (k : ℕ) : LinearMap.ker (cmp (k + 2)) ≤ I₂ • ⊤ := by
  intro t _
  obtain ⟨b, hb⟩ := tensor_cyclic (A := ZMod 4) (B := (ZMod 4)[X])
    (H := Module.Dual.koszulHomology φA (k + 2)) (koszulHomology_ge_gen k) t
  rw [hb, TensorProduct.tmul_zero]
  exact zero_mem _

theorem baseChange_ge (k : ℕ) :
    Function.Surjective (cmp (k + 2)) ∧ LinearMap.ker (cmp (k + 2)) = I₂ • ⊤ :=
  ⟨baseChange_ge_surjective k, le_antisymm (baseChange_ge_ker_le k) (span_smul_top_le_ker _ _ _)⟩

theorem baseChange : ∀ i, Function.Surjective (cmp i) ∧ LinearMap.ker (cmp i) = I₂ • ⊤
  | 0 => baseChange_zero
  | 1 => baseChange_one
  | k + 2 => baseChange_ge k

/-- `B = (ℤ/4)[X]` (in degree `0`) is derived `(2)`-complete: `(ℤ/4)_g = 0` for `g ∈ (2)`. -/
theorem isDerivedComplete_two [HasDerivedCategory.{w} (ModuleCat.{0} (ZMod 4))] :
    DerivedCategory.IsDerivedComplete (Ideal.span (Set.range ![(2 : ZMod 4)]))
      ((DerivedCategory.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4)[X])) := by
  intro g hg n φ
  have hg2 : g ^ 2 = 0 := by
    have hg' : g ∈ Ideal.span {(2 : ZMod 4)} := by simpa using hg
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hg'
    have key : ∀ a : ZMod 4, (a * 2) ^ 2 = 0 := by decide
    exact key a
  have : Subsingleton (Localization.Away g) :=
    IsLocalization.subsingleton (M := Submonoid.powers g) ⟨2, hg2⟩
  exact ((DerivedCategory.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).map_isZero
    (ModuleCat.isZero_of_subsingleton _)).eq_of_src _ _

end Z4XWitness

open Polynomial in
/-- A genuine `I`-completely regular sequence, for every choice of derived category of `ℤ/4`:
over `A = ℤ/4` with `I = (2)`, the variable `X` of `B = A[X]` is `I`-completely regular relative
to `A`. Here the `I`-adically completed polynomial ring `A⟨X⟩` coincides with `A[X]`, since `I`
is nilpotent.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
theorem isCompletelyRegular_z4X [HasDerivedCategory.{w} (ModuleCat.{0} (ZMod 4))] :
    IsCompletelyRegular.{w} (A := ZMod 4) (B := (ZMod 4)[X]) ![(2 : ZMod 4)]
      ![(X : (ZMod 4)[X])] where
  isDerivedComplete := Z4XWitness.isDerivedComplete_two
  flat := RingHom.Flat.of_isField Z4XWitness.isField_quotient_two _
  koszulHomology_baseChange := Z4XWitness.baseChange

section z4X

attribute [local instance] HasDerivedCategory.standard

open Polynomial in
/-- A genuine `I`-completely regular sequence (Bhatt–Scholze, Prisms and prismatic cohomology,
Definition 2.42): over `A = ℤ/4` with `I = (2)`, the variable `X` of `B = A[X] = A⟨X⟩` is
`I`-completely regular relative to `A`. The proof checks three things: `B` is derived
`(2)`-complete, the required flatness holds because the relevant quotient by `2` is a field,
and the comparison map on Koszul homology `H_i` is onto with kernel `(2, X)` in every degree
(`H_0 = H_1 = 𝔽₂`, `H_{≥2} = 0` on both sides).
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
theorem z4X_prepWitness :
    IsCompletelyRegular (A := ZMod 4) (B := (ZMod 4)[X]) ![(2 : ZMod 4)] ![(X : (ZMod 4)[X])] :=
  isCompletelyRegular_z4X

end z4X

/-- Agreement of `RingTheory.koszulComplex` (the owner's `⋀^• Rⁿ` with `φ⌋`) with the source's
`Kos(A; f) = A ⊗^L_{ℤ[f]} ℤ[f]/(f)` in degree `0`: `H_0(Kos(A; f)) ≅ A/(f_1, …, f_n)`, which is
`π_0(A ⊗^L_{ℤ[f]} ℤ[f]/(f)) = A ⊗_{ℤ[f]} ℤ[f]/(f)`.
Catalogue: nt-not-koszul-complex. -/
theorem nonempty_koszulComplex_homology_zero_equiv {R : Type u} [CommRing R] {n : ℕ}
    (f : Fin n → R) :
    Nonempty ((koszulComplex f).homology 0 ≃ₗ[R] R ⧸ Ideal.span (Set.range f)) := by
  let φ : Module.Dual R (Fin n → R) := Fintype.linearCombination R f
  let z₁ : φ.koszulCycles 0 := ⟨1, Z4XWitness.one_mem_koszulCycles φ⟩
  let g : R →ₗ[R] φ.koszulHomology 0 :=
    (Submodule.mkQ _) ∘ₗ LinearMap.toSpanSingleton R (φ.koszulCycles 0) z₁
  have hg : ∀ r, g r = Submodule.Quotient.mk (r • z₁) := fun _ => rfl
  have hsurj : Function.Surjective g := by
    intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨b, hb⟩ := Z4XWitness.mem_zero_iff (Submodule.mem_inf.1 z.2).1
    refine ⟨b, ?_⟩
    rw [hg]
    congr 1
    refine Subtype.ext ?_
    show b • (1 : ExteriorAlgebra R (Fin n → R)) = z.1
    rw [hb, Algebra.algebraMap_eq_smul_one]
  have hker : LinearMap.ker g = Ideal.span (Set.range f) := by
    ext r
    rw [LinearMap.mem_ker, hg, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy, hyr⟩
      rw [zero_add] at hy
      obtain ⟨v, rfl⟩ := Z4XWitness.mem_one_iff hy
      rw [CliffordAlgebra.contractLeft_ι] at hyr
      have hv : φ v = r :=
        Z4XWitness.algebraMap_injective (hyr.trans (Algebra.algebraMap_eq_smul_one r).symm)
      rw [← hv]
      exact Z4XWitness.linearCombination_mem_span f v
    · intro hr
      have hr' : r ∈ LinearMap.range φ := by
        rw [Fintype.range_linearCombination]
        exact hr
      obtain ⟨v, rfl⟩ := hr'
      refine ⟨ExteriorAlgebra.ι R v, ?_, ?_⟩
      · change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : (Fin n → R) →ₗ[R] _) ^ (0 + 1)
        rw [zero_add, pow_one]
        exact LinearMap.mem_range_self _ _
      · rw [CliffordAlgebra.contractLeft_ι]
        exact (Algebra.algebraMap_eq_smul_one _).trans rfl
  obtain ⟨e⟩ := Module.Dual.nonempty_koszulHomology_equiv φ 0
  exact ⟨e.symm.trans ((LinearMap.quotKerEquivOfSurjective g hsurj).symm.trans
    (Submodule.quotEquivOfEq (h := hker)))⟩

end RingTheory
