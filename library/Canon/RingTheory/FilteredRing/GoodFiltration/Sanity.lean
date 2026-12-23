import Canon.RingTheory.FilteredRing.GoodFiltration
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Polynomial.Basic

open Polynomial

noncomputable section

namespace GoodFiltrationSanity

/-- The degree filtration `D_n = {deg ≤ n}` of the ring `ℚ[X]`. -/
def polyFil (n : ℕ) : AddSubgroup ℚ[X] := (degreeLE ℚ n).toAddSubgroup

theorem mem_polyFil {n : ℕ} {p : ℚ[X]} : p ∈ polyFil n ↔ p.natDegree ≤ n :=
  (Submodule.mem_toAddSubgroup _).trans (mem_degreeLE.trans natDegree_le_iff_degree_le.symm)

instance isRingFiltration_polyFil :
    IsRingFiltration polyFil (fun n => if n = 0 then ⊥ else polyFil (n - 1)) where
  mono _ _ h _ hp := mem_polyFil.2 ((mem_polyFil.1 hp).trans h)
  is_le {i j} h p hp := by rw [if_neg (by omega), mem_polyFil]; rw [mem_polyFil] at hp; omega
  is_sup B j hB := by split_ifs with hj; exacts [bot_le, hB (j - 1) (by omega)]
  one_mem := mem_polyFil.2 (by simp)
  mul_mem {i j a b} ha hb := mem_polyFil.2
    ((natDegree_mul_le).trans (add_le_add (mem_polyFil.1 ha) (mem_polyFil.1 hb)))

/-- `ℚ[X]` filtered by degree as a module over itself: `F_q = {deg ≤ q}` (`q ≥ 0`),
`0` (`q < 0`). -/
def selfFil (q : ℤ) : AddSubgroup ℚ[X] :=
  if q < 0 then ⊥ else (degreeLE ℚ (q.toNat : WithBot ℕ)).toAddSubgroup

theorem selfFil_neg {q : ℤ} (hq : q < 0) : selfFil q = ⊥ := if_pos hq

theorem mem_selfFil {q : ℤ} {p : ℚ[X]} (hq : 0 ≤ q) : p ∈ selfFil q ↔ p.natDegree ≤ q.toNat := by
  rw [selfFil, if_neg (not_lt.2 hq)]
  exact (Submodule.mem_toAddSubgroup _).trans (mem_degreeLE.trans natDegree_le_iff_degree_le.symm)

theorem selfFil_mono : Monotone selfFil := fun i j h p hp => by
  by_cases hi : i < 0
  · rw [selfFil_neg hi, AddSubgroup.mem_bot] at hp; rw [hp]; exact zero_mem _
  · rw [mem_selfFil (by omega)] at hp ⊢; omega

/-- The step filtration `F_q = 0` (`q < 0`), `F_q = M` (`q ≥ 0`). -/
def stepFil (M : Type*) [AddCommGroup M] (q : ℤ) : AddSubgroup M := if q < 0 then ⊥ else ⊤

/-- The trivial filtration `D_n = ℚ` of the field `ℚ`. -/
def trivFil (_ : ℕ) : AddSubgroup ℚ := ⊤

/-- The `I`-adic filtration re-indexed increasingly: `F_q = I^{-q} M` (`q < 0`), `M` (`q ≥ 0`). -/
def adicFil {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (q : ℤ) : AddSubgroup M :=
  if q < 0 then (I ^ (-q).toNat • (⊤ : Submodule R M)).toAddSubgroup else ⊤

/-- `F_q = ℚ` (constants) for `q ≥ 0`, `0` for `q < 0`: increasing, not `ℚ[X]`-compatible. -/
def constFil (q : ℤ) : AddSubgroup ℚ[X] := if q < 0 then ⊥ else polyFil 0

/-- The degree filtration of `ℚ[X]` is a `ℚ[X]`-module filtration (`deg (a m) ≤ deg a + deg m`).
Catalogue: rt-def-filtration-module-filtered-ring. -/
theorem isCompatible_selfFil : FilteredModule.IsCompatible polyFil selfFil := by
  refine ⟨selfFil_mono, fun p q a m ha hm => ?_⟩
  by_cases hq : q < 0
  · rw [selfFil_neg hq, AddSubgroup.mem_bot] at hm; rw [hm, smul_zero]; exact zero_mem _
  · rw [mem_selfFil (by omega)] at hm ⊢; rw [smul_eq_mul]
    have := (natDegree_mul_le (p := a) (q := m)).trans (add_le_add (mem_polyFil.1 ha) hm)
    omega

/-- The increasing filtration by constants is not a `ℚ[X]`-module filtration: `X · 1 ∉ F_1`.
Catalogue: rt-def-filtration-module-filtered-ring. -/
theorem not_isCompatible_constFil : ¬ FilteredModule.IsCompatible polyFil constFil := by
  intro h
  have h1 : (1 : ℚ[X]) ∈ constFil 0 := by
    rw [constFil, if_neg (lt_irrefl 0)]; exact mem_polyFil.2 (by simp)
  have := h.2 (show (X : ℚ[X]) ∈ polyFil 1 from mem_polyFil.2 natDegree_X_le) h1
  rw [constFil, if_neg (by omega), mem_polyFil, smul_eq_mul, mul_one, natDegree_X] at this
  omega

/-- The degree filtration of `ℚ[X]` is exhaustive although no piece is all of `ℚ[X]`.
Catalogue: rt-def-exhaustive-filtration. -/
theorem isExhaustive_selfFil : FilteredModule.IsExhaustive selfFil := fun m =>
  ⟨m.natDegree, (mem_selfFil (by omega)).2 (by simp)⟩

/-- The zero filtration of `ℚ` is not exhaustive.
Catalogue: rt-def-exhaustive-filtration. -/
theorem not_isExhaustive_bot : ¬ FilteredModule.IsExhaustive (fun _ : ℤ => (⊥ : AddSubgroup ℚ)) :=
  fun h => by obtain ⟨n, hn⟩ := h 1; exact one_ne_zero (AddSubgroup.mem_bot.1 hn)

/-- Agreement with Mathlib: the re-indexed `I`-adic filtration is Hausdorff iff `M` is `I`-adically
Hausdorff (`IsHausdorff I M`).
Catalogue: rt-def-hausdorff-filtration. -/
theorem isSeparated_adicFil_iff {R : Type*} [CommRing R] (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] :
    FilteredModule.IsSeparated (adicFil I M) ↔ IsHausdorff I M := by
  constructor
  · intro h
    refine ⟨fun x hx => h x fun q => ?_⟩
    unfold adicFil; split_ifs
    · exact (Submodule.mem_toAddSubgroup _).2 (SModEq.zero.1 (hx _))
    · exact AddSubgroup.mem_top x
  · intro h x hx
    refine h.haus' x fun n => SModEq.zero.2 ?_
    have hmem := hx (-(n : ℤ) - 1)
    rw [adicFil, if_pos (by omega), show (-(-(n : ℤ) - 1)).toNat = n + 1 by omega] at hmem
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n))
      ((Submodule.mem_toAddSubgroup _).1 hmem)

/-- The constant filtration `F_q = ℚ` of `ℚ` is not Hausdorff.
Catalogue: rt-def-hausdorff-filtration. -/
theorem not_isSeparated_top : ¬ FilteredModule.IsSeparated (fun _ : ℤ => (⊤ : AddSubgroup ℚ)) :=
  fun h => one_ne_zero (h 1 fun _ => AddSubgroup.mem_top 1)

/-- The degree filtration and its shift `q ↦ F_{q+1}` are equivalent (with `k = 1`, not `k = 0`).
Catalogue: rt-def-equivalent-filtrations. -/
theorem isEquivalent_selfFil_shift :
    FilteredModule.IsEquivalent selfFil (fun q => selfFil (q + 1)) :=
  ⟨⟨0, fun _ => selfFil_mono (by omega)⟩, ⟨1, fun _ => selfFil_mono (by omega)⟩⟩

/-- The step filtration of `ℚ[X]` is not finer than the degree filtration: `X^{k+1} ∉ F_k`.
Catalogue: rt-def-equivalent-filtrations. -/
theorem not_isFinerThan_stepFil_selfFil :
    ¬ FilteredModule.IsFinerThan (stepFil ℚ[X]) selfFil := by
  rintro ⟨k, hk⟩
  have hX : (X ^ (k + 1) : ℚ[X]) ∈ stepFil ℚ[X] 0 := by
    rw [stepFil, if_neg (lt_irrefl 0)]; exact AddSubgroup.mem_top _
  have := (mem_selfFil (by omega)).1 (hk 0 hX)
  rw [natDegree_X_pow] at this
  omega

/-- The degree filtration is finer than the step filtration but they are not equivalent.
Catalogue: rt-def-equivalent-filtrations. -/
theorem not_isEquivalent_selfFil_stepFil :
    ¬ FilteredModule.IsEquivalent selfFil (stepFil ℚ[X]) :=
  fun h => not_isFinerThan_stepFil_selfFil h.2

/-- The degree filtration of `ℚ[X]` is stable (`m₀ = 0`): `D_n · F_m = F_{n+m}` for `m ≥ 0`.
Catalogue: rt-def-stable-filtration. -/
theorem isStable_selfFil : FilteredModule.IsStable polyFil selfFil := by
  refine ⟨0, fun n m hm => le_antisymm ?_ ?_⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨a, ha, x, hx, rfl⟩
    exact isCompatible_selfFil.2 ha hx
  · intro p hp
    rw [mem_selfFil (by omega)] at hp
    rw [as_sum_range' p (p.natDegree + 1) (Nat.lt_succ_self _)]
    refine sum_mem fun i hi => ?_
    have hi' : i ≤ n + m.toNat := by rw [Finset.mem_range] at hi; omega
    have hpow : (X ^ i : ℚ[X]) = X ^ min i n * X ^ (i - min i n) := by
      rw [← pow_add]; congr 1; omega
    rw [← C_mul_X_pow_eq_monomial, hpow, ← mul_assoc]
    refine AddSubgroup.subset_closure ⟨C (p.coeff i) * X ^ min i n,
      mem_polyFil.2 ((natDegree_C_mul_X_pow_le _ _).trans (min_le_right _ _)),
      X ^ (i - min i n), (mem_selfFil hm).2 ?_, rfl⟩
    rw [natDegree_X_pow]; omega

/-- Over `ℚ` with the trivial filtration, the degree filtration of `ℚ[X]` is not stable:
`D_1 · F_m = F_m ≠ F_{m+1}`.
Catalogue: rt-def-stable-filtration. -/
theorem not_isStable_trivFil_selfFil : ¬ FilteredModule.IsStable trivFil selfFil := by
  rintro ⟨m₀, h⟩
  have hm : 0 ≤ max m₀ 0 := le_max_right _ _
  have hX : (X ^ ((max m₀ 0).toNat + 1) : ℚ[X]) ∈ selfFil ((1 : ℕ) + max m₀ 0) :=
    (mem_selfFil (by omega)).2 (by rw [natDegree_X_pow]; omega)
  rw [← h 1 _ (le_max_left _ _)] at hX
  have hle : AddSubgroup.closure (Set.image2 (· • ·) (trivFil 1 : Set ℚ)
      (selfFil (max m₀ 0) : Set ℚ[X])) ≤ selfFil (max m₀ 0) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨a, -, x, hx, rfl⟩
    rw [SetLike.mem_coe, selfFil, if_neg (not_lt.2 hm)] at hx ⊢
    exact Submodule.smul_mem _ a hx
  have := (mem_selfFil hm).1 (hle hX)
  rw [natDegree_X_pow] at this
  omega

/-- The filtration `(D_n)` of the filtered ring `D = ℚ[X]` (degree filtration) by left
multiplication is a good filtration of `D` as a `D`-module.
Catalogue: rt-def-good-filtration-5. -/
theorem isGood_selfFil : FilteredModule.IsGood polyFil selfFil := by
  refine ⟨isCompatible_selfFil, ⟨-1, fun n hn => selfFil_neg (by omega)⟩, isExhaustive_selfFil,
    fun n => ?_, isStable_selfFil⟩
  by_cases hn : n < 0
  · exact ⟨∅, by rw [selfFil_neg hn, Finset.coe_empty, Set.image2_empty_right,
      AddSubgroup.closure_empty]⟩
  refine ⟨(Finset.range (n.toNat + 1)).image (X ^ ·), le_antisymm ?_ ?_⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨a, ha, x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rw [Finset.mem_range] at hi
    rw [SetLike.mem_coe, mem_selfFil (by omega)]
    show (a * X ^ i).natDegree ≤ n.toNat
    have := (natDegree_mul_le (p := a) (q := X ^ i)).trans
      (add_le_add (mem_polyFil.1 ha) (natDegree_X_pow_le i))
    omega
  · intro p hp
    rw [mem_selfFil (by omega)] at hp
    rw [as_sum_range' p (p.natDegree + 1) (Nat.lt_succ_self _)]
    refine sum_mem fun i hi => ?_
    rw [← C_mul_X_pow_eq_monomial]
    refine AddSubgroup.subset_closure ⟨C (p.coeff i), mem_polyFil.2 (by rw [natDegree_C]),
      X ^ i, Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, ?_, rfl⟩), rfl⟩
    rw [Finset.mem_range] at hi ⊢; omega

/-- Non-instance: over `ℚ` with the trivial filtration, the degree filtration of `ℚ[X]` (bounded
below, exhaustive, pieces finite-dimensional) is not good, because it is not stable.
Catalogue: rt-def-good-filtration-5. -/
theorem not_isGood_trivFil_selfFil : ¬ FilteredModule.IsGood trivFil selfFil :=
  fun h => not_isStable_trivFil_selfFil h.2.2.2.2

/-- Non-instance: the constant filtration `F_q = ℚ` of `ℚ` over `(ℚ, trivFil)` (compatible,
exhaustive, finitely generated, stable) is not good, since it is not zero in low degrees.
Catalogue: rt-def-good-filtration-5. -/
theorem not_isGood_top : ¬ FilteredModule.IsGood trivFil (fun _ : ℤ => (⊤ : AddSubgroup ℚ)) := by
  rintro ⟨-, ⟨n₀, h⟩, -⟩
  have h1 : (1 : ℚ) ∈ (⊥ : AddSubgroup ℚ) := h n₀ le_rfl ▸ AddSubgroup.mem_top 1
  exact one_ne_zero (AddSubgroup.mem_bot.1 h1)

section Induced

variable {D : Type*} [Ring D] (F : ℕ → AddSubgroup D) {M M' M'' : Type*} [AddCommGroup M]
  [Module D M] [AddCommGroup M'] [Module D M'] [AddCommGroup M''] [Module D M'']

/-- The filtration induced along `f : M' → M` by a `D`-module filtration is a `D`-module
filtration.
Catalogue: rt-con-induced-filtration. -/
theorem isCompatible_comapFiltration (f : M' →ₗ[D] M) {FM : ℤ → AddSubgroup M}
    (hFM : FilteredModule.IsCompatible F FM) :
    FilteredModule.IsCompatible F (FilteredModule.comapFiltration f FM) := by
  refine ⟨fun i j h => AddSubgroup.comap_mono (hFM.1 h), fun p q a m ha hm => ?_⟩
  rw [FilteredModule.mem_comapFiltration] at hm ⊢
  rw [map_smul]; exact hFM.2 ha hm

/-- The filtration induced along `g : M → M''` by a `D`-module filtration is a `D`-module
filtration.
Catalogue: rt-con-induced-filtration. -/
theorem isCompatible_mapFiltration (g : M →ₗ[D] M'') {FM : ℤ → AddSubgroup M}
    (hFM : FilteredModule.IsCompatible F FM) :
    FilteredModule.IsCompatible F (FilteredModule.mapFiltration g FM) := by
  refine ⟨fun i j h => AddSubgroup.map_mono (hFM.1 h), fun p q a y ha hy => ?_⟩
  rw [FilteredModule.mem_mapFiltration] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨a • x, hFM.2 ha hx, map_smul g a x⟩

end Induced

/-- Restricting the degree filtration of `ℚ[X]` to the constants `ℚ ↪ ℚ[X]` gives the step
filtration of `ℚ` (`F_q = 0` for `q < 0`, `ℚ` for `q ≥ 0`).
Catalogue: rt-con-induced-filtration. -/
theorem comapFiltration_monomial_zero :
    FilteredModule.comapFiltration (monomial 0 : ℚ →ₗ[ℚ] ℚ[X]) selfFil = stepFil ℚ := by
  funext q; ext c
  rw [FilteredModule.mem_comapFiltration]
  by_cases hq : q < 0
  · rw [selfFil_neg hq, stepFil, if_pos hq, AddSubgroup.mem_bot, AddSubgroup.mem_bot,
      monomial_eq_zero_iff]
  · rw [mem_selfFil (by omega), stepFil, if_neg hq]
    simp only [AddSubgroup.mem_top, iff_true]
    exact (natDegree_monomial_le c).trans (Nat.zero_le _)

/-- Pushing the degree filtration of `ℚ[X]` forward along the constant coefficient `ℚ[X] → ℚ`
gives the step filtration of `ℚ`.
Catalogue: rt-con-induced-filtration. -/
theorem mapFiltration_lcoeff_zero :
    FilteredModule.mapFiltration (lcoeff ℚ 0) selfFil = stepFil ℚ := by
  funext q; ext c
  rw [FilteredModule.mem_mapFiltration]
  by_cases hq : q < 0
  · rw [selfFil_neg hq, stepFil, if_pos hq, AddSubgroup.mem_bot]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [AddSubgroup.mem_bot.1 hx, map_zero]
    · rintro rfl; exact ⟨0, zero_mem _, map_zero _⟩
  · rw [stepFil, if_neg hq]
    simp only [AddSubgroup.mem_top, iff_true]
    exact ⟨C c, (mem_selfFil (by omega)).2 (by rw [natDegree_C]; exact Nat.zero_le _),
      by rw [lcoeff_apply, coeff_C_zero]⟩

end GoodFiltrationSanity
