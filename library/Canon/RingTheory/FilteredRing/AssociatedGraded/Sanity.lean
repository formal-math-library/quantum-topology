import Canon.RingTheory.FilteredRing.AssociatedGraded
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

open Polynomial FilteredRing FilteredModule

noncomputable section

namespace FilteredRingSanity

/-- The constant filtration `F n = D`. -/
def topFiltration (D : Type*) [Ring D] (_ : ℕ) : AddSubgroup D := ⊤

instance isRingFiltration_topFiltration (D : Type*) [Ring D] :
    IsRingFiltration (topFiltration D) (fun n => if n = 0 then ⊥ else ⊤) where
  mono _ _ _ := le_rfl
  is_le {i j} _ := by rw [if_neg (by omega)]; exact le_rfl
  is_sup B j hB := by split_ifs with hj; exacts [bot_le, hB 0 (by omega)]
  one_mem := AddSubgroup.mem_top _
  mul_mem {_ _ _ _} _ _ := AddSubgroup.mem_top _

/-- The filtration `F 0 = ℚ`, `F n = ℚ[X]` for `n ≥ 1` of `ℚ[X]`; in its `Gr`, `σ₁(X)² = 0`. -/
def twoStep (n : ℕ) : AddSubgroup ℚ[X] :=
  if n = 0 then (C : ℚ →+* ℚ[X]).range.toAddSubgroup else ⊤

theorem twoStep_mono : Monotone twoStep := fun i j h => by
  unfold twoStep; split_ifs <;> first | exact le_rfl | exact le_top | omega

instance isRingFiltration_twoStep :
    IsRingFiltration twoStep (fun n => if n = 0 then ⊥ else twoStep (n - 1)) where
  mono := twoStep_mono
  is_le {i j} h := by rw [if_neg (by omega)]; exact twoStep_mono (by omega)
  is_sup B j hB := by split_ifs with hj; exacts [bot_le, hB (j - 1) (by omega)]
  one_mem := by rw [twoStep, if_pos rfl]; exact ⟨1, map_one C⟩
  mul_mem {i j a b} ha hb := by
    unfold twoStep at *
    split_ifs at ha hb ⊢ <;>
      first | exact AddSubgroup.mem_top _ | omega | exact Subring.mul_mem _ ha hb

theorem twoStep_hv {p q : ℕ} {a b : ℚ[X]} (_ : a ∈ twoStep p) (_ : b ∈ twoStep q) :
    a * b - b * a ∈ (if p + q = 0 then ⊥ else twoStep (p + q - 1)) := by
  rw [mul_comm, sub_self]; exact zero_mem _

/-- `ℚ[X]` filtered as a module over itself by `F q = twoStep q` (`q ≥ 0`), `0` (`q < 0`). -/
def twoStepFM (q : ℤ) : AddSubgroup ℚ[X] := if q < 0 then ⊥ else twoStep q.toNat

theorem twoStepFM_smul {p : ℕ} {q : ℤ} {a m : ℚ[X]} (ha : a ∈ twoStep p) (hm : m ∈ twoStepFM q) :
    a • m ∈ twoStepFM (p + q) := by
  unfold twoStepFM at *
  split_ifs at hm with hq
  · rw [AddSubgroup.mem_bot.1 hm, smul_zero]; exact zero_mem _
  · rw [if_neg (by omega), show ((p : ℤ) + q).toNat = p + q.toNat by omega]
    exact SetLike.mul_mem_graded ha hm

theorem rat_hv {p q : ℕ} {a b : ℚ} (_ : a ∈ topFiltration ℚ p) (_ : b ∈ topFiltration ℚ q) :
    a * b - b * a ∈ (if p + q = 0 then ⊥ else ⊤ : AddSubgroup ℚ) := by
  rw [mul_comm, sub_self]; exact zero_mem _

/-- `ℚ` filtered as a module over itself by `F q = ℚ` (`q ≥ 0`), `0` (`q < 0`). -/
def stepFM (q : ℤ) : AddSubgroup ℚ := if q < 0 then ⊥ else ⊤

theorem stepFM_smul {p : ℕ} {q : ℤ} {a m : ℚ} (_ : a ∈ topFiltration ℚ p) (hm : m ∈ stepFM q) :
    a • m ∈ stepFM (p + q) := by
  unfold stepFM at *
  split_ifs at hm with hq
  · rw [AddSubgroup.mem_bot.1 hm, smul_zero]; exact zero_mem _
  · rw [if_neg (by omega)]; exact AddSubgroup.mem_top _

/-- `λ = dim_ℚ`, an additive function on finite-dimensional `ℚ`-vector spaces (the example
`λ = dim_k` with `k = ℚ`). -/
noncomputable def finrankFn : Module.AdditiveFunction.{0, 0} ℚ where
  toFun N := Module.finrank ℚ N
  map_exact f g hf hg hfg := by
    rw [← LinearMap.finrank_range_add_finrank_ker g, LinearMap.range_eq_top.2 hg, finrank_top,
      LinearMap.exact_iff.1 hfg, LinearMap.finrank_range_of_inj hf, add_comm]

/-- The filtration `F n = {p | deg p < n²}` (`n ≥ 0`), `0` (`n < 0`), of `ℚ[X]`. -/
def squareFM (n : ℤ) : Submodule ℚ ℚ[X] := if n < 0 then ⊥ else degreeLT ℚ (n.toNat ^ 2)

/-- Characterisation: `a zⁿ ∈ R(D)` iff `a ∈ F n`.
Catalogue: rt-con-rees-construction-filtered-ring-sheaf. -/
theorem monomial_mem_rees_iff {D : Type*} [Ring D] (F : ℕ → AddSubgroup D)
    {F_lt : ℕ → AddSubgroup D} [IsRingFiltration F F_lt] (n : ℕ) (a : D) :
    monomial n a ∈ rees F ↔ a ∈ F n :=
  ⟨fun h => by simpa using h n, fun h m => by
    rw [coeff_monomial]; split_ifs with hm; exacts [hm ▸ h, zero_mem _]⟩

/-- Test (the fibre `z = 1` is `D`): for an exhaustive filtration, evaluation at `z = 1` maps
`R(D)` onto `D`. Catalogue: rt-con-rees-construction-filtered-ring-sheaf. -/
theorem rees_eval_one_surjective {D : Type*} [Ring D] (F : ℕ → AddSubgroup D)
    {F_lt : ℕ → AddSubgroup D} [IsRingFiltration F F_lt] (hex : ∀ a : D, ∃ n, a ∈ F n) :
    Function.Surjective fun f : rees F => (f : D[X]).eval 1 := fun a => by
  obtain ⟨n, hn⟩ := hex a
  exact ⟨⟨monomial n a, (monomial_mem_rees_iff F n a).2 hn⟩, by simp⟩

/-- The deformation parameter `z` vanishes on the fibre `z = 0` and is `1` on `z = 1`.
Catalogue: rt-con-rees-construction-filtered-ring-sheaf. -/
theorem reesX_eval {D : Type*} [Ring D] (F : ℕ → AddSubgroup D) {F_lt : ℕ → AddSubgroup D}
    [IsRingFiltration F F_lt] :
    ((reesX F : D[X])).eval 0 = 0 ∧ ((reesX F : D[X])).eval 1 = 1 := by
  change (X : D[X]).eval 0 = 0 ∧ (X : D[X]).eval 1 = 1
  simp

/-- Characterisation (`Gr⁰ D = F 0`): a Rees element with zero class in `Gr D` has zero constant
term. Catalogue: rt-con-associated-graded-ring-2. -/
theorem coeff_zero_eq_zero_of_mk_eq_zero {D : Type*} [Ring D] {F : ℕ → AddSubgroup D}
    {F_lt : ℕ → AddSubgroup D} [IsRingFiltration F F_lt] {f : rees F}
    (h : RingCon.mk' (TwoSidedIdeal.span {reesX F}).ringCon f = 0) : (f : D[X]).coeff 0 = 0 := by
  have h1 : f ∈ TwoSidedIdeal.span {reesX F} := by
    rw [TwoSidedIdeal.mem_iff, ← RingCon.eq, RingCon.coe_zero]; exact h
  have h2 : TwoSidedIdeal.span {reesX F} ≤
      TwoSidedIdeal.ker ((constantCoeff : D[X] →+* D).comp (rees F).subtype) :=
    TwoSidedIdeal.span_le.2 (by rintro _ rfl; exact (TwoSidedIdeal.mem_ker _).2 coeff_X_zero)
  exact (TwoSidedIdeal.mem_ker ((constantCoeff : D[X] →+* D).comp (rees F).subtype)).1 (h2 h1)

/-- Non-degeneracy: `σ₀(1) ≠ 0` in `Gr D` for a nonzero ring `D` (so `Gr D ≠ 0`).
Catalogue: rt-con-associated-graded-ring-2. -/
theorem symbol_zero_one_ne_zero {D : Type*} [Ring D] [Nontrivial D] (F : ℕ → AddSubgroup D)
    {F_lt : ℕ → AddSubgroup D} [IsRingFiltration F F_lt] :
    symbol F 0 ⟨1, SetLike.one_mem_graded F⟩ ≠ 0 := fun h => by
  have := coeff_zero_eq_zero_of_mk_eq_zero h
  simp at this

/-- Degenerate: `1 ∈ F 0 ⊆ F_lt 1`, so the degree-one symbol of `1` vanishes.
Catalogue: rt-con-associated-graded-ring-2. -/
theorem symbol_one_one_eq_zero {D : Type*} [Ring D] (F : ℕ → AddSubgroup D)
    {F_lt : ℕ → AddSubgroup D} [IsRingFiltration F F_lt] (h1 : (1 : D) ∈ F 1) :
    symbol F 1 ⟨1, h1⟩ = 0 := by
  refine ((RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)).trans (RingCon.coe_zero _)
  have hz : (⟨monomial 1 (1 : D), (monomial_mem_rees_iff F 1 1).2 h1⟩ : rees F) = reesX F :=
    Subtype.ext monomial_one_one_eq_X
  rw [sub_zero]
  exact (congrArg (· ∈ TwoSidedIdeal.span {reesX F}) hz).mpr (TwoSidedIdeal.subset_span rfl)

/-- `X₀ ∈ A₁`. Catalogue: rt-con-degree-filtration-polynomial-ring-instance-filtered-ring. -/
theorem X_mem_degreeFiltration_one :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈ MvPolynomial.degreeFiltration (Fin 2) ℚ 1 := by
  rw [MvPolynomial.mem_degreeFiltration, MvPolynomial.totalDegree_X]

/-- Non-instance: `X₀ ∉ A₀ = k`. Catalogue:
rt-con-degree-filtration-polynomial-ring-instance-filtered-ring. -/
theorem X_not_mem_degreeFiltration_zero :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∉ MvPolynomial.degreeFiltration (Fin 2) ℚ 0 := by
  rw [MvPolynomial.mem_degreeFiltration, MvPolynomial.totalDegree_X]; omega

/-- Non-instance: `X₀ X₁ ∉ A₁` (the filtration is by total degree, not by degree in each variable).
Catalogue: rt-con-degree-filtration-polynomial-ring-instance-filtered-ring. -/
theorem X_mul_X_not_mem_degreeFiltration_one :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∉
      MvPolynomial.degreeFiltration (Fin 2) ℚ 1 := by
  rw [MvPolynomial.mem_degreeFiltration, MvPolynomial.totalDegree_mul_of_isDomain
    (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _), MvPolynomial.totalDegree_X,
    MvPolynomial.totalDegree_X]
  omega

/-- Characterisation: the Hilbert polynomial is the polynomial that agrees with `λ(F n M)` for
`n ≫ 0`. Catalogue: rt-def-dimension-multiplicity-module-filtered-ring. -/
theorem hilbertPolynomial_eq {R₀ M : Type} [Ring R₀] [AddCommGroup M] [Module R₀ M]
    {ℓ : Module.AdditiveFunction.{0, 0} R₀} {FM : ℤ → Submodule R₀ M} (P : ℚ[X])
    (hP : ∀ᶠ n in Filter.atTop, (ℓ.toFun (FM n) : ℚ) = P.eval (n : ℚ)) :
    hilbertPolynomial ℓ FM = P := by
  have hex : ∃ Q : ℚ[X], ∀ᶠ n in Filter.atTop, (ℓ.toFun (FM n) : ℚ) = Q.eval (n : ℚ) := ⟨P, hP⟩
  unfold hilbertPolynomial
  rw [dif_pos hex]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hex.choose_spec.and hP)
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => ?_)
  obtain ⟨k, hk⟩ := exists_int_gt b
  have hn := hN (max N k) (le_max_left _ _)
  have hle := hb (show ((max N k : ℤ) : ℚ) ∈ _ from hn.1.symm.trans hn.2)
  have h1 : ((k : ℤ) : ℚ) ≤ ((max N k : ℤ) : ℚ) := by exact_mod_cast le_max_right _ _
  linarith

/-- Degenerate: for the zero filtration, `d = ⊥` (the Hilbert polynomial is `0`) and `e = 0`.
Catalogue: rt-def-dimension-multiplicity-module-filtered-ring. -/
theorem dimension_bot :
    FilteredModule.dimension finrankFn (fun _ => (⊥ : Submodule ℚ ℚ[X])) = ⊥ ∧
      FilteredModule.multiplicity finrankFn (fun _ => (⊥ : Submodule ℚ ℚ[X])) = 0 := by
  have h := hilbertPolynomial_eq (ℓ := finrankFn) (FM := fun _ => (⊥ : Submodule ℚ ℚ[X])) 0
    (Filter.Eventually.of_forall fun n => by simp [finrankFn])
  simp [FilteredModule.dimension, FilteredModule.multiplicity, h]

/-- `λ(F n M) = n²` for `n ≥ 0` gives `d = 2` and `e = 2! · 1 = 2`.
Catalogue: rt-def-dimension-multiplicity-module-filtered-ring. -/
theorem dimension_squareFM :
    FilteredModule.dimension finrankFn squareFM = 2 ∧
      FilteredModule.multiplicity finrankFn squareFM = 2 := by
  have h := hilbertPolynomial_eq (ℓ := finrankFn) (FM := squareFM) (X ^ 2) <|
    Filter.eventually_atTop.2 ⟨0, fun n hn => by
      have hn' : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
      have hfr : Module.finrank ℚ (degreeLT ℚ (n.toNat ^ 2)) = n.toNat ^ 2 := by
        rw [(degreeLTEquiv ℚ _).finrank_eq, Module.finrank_fin_fun]
      have e : ((n.toNat : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hn'
      show ((Module.finrank ℚ (squareFM n) : ℕ) : ℚ) = _
      rw [squareFM, if_neg (not_lt.2 hn), hfr, eval_pow, eval_X, Nat.cast_pow, e]⟩
  simp only [FilteredModule.dimension, FilteredModule.multiplicity, h, degree_X_pow,
    natDegree_X_pow, leadingCoeff_X_pow, Nat.factorial_two]
  norm_num

/-- Degenerate: every additive function vanishes on the zero module, `λ(0) = 0`.
Catalogue: rt-def-dimension-multiplicity-module-filtered-ring. -/
theorem additiveFunction_toFun_bot {R₀ M : Type} [Ring R₀] [AddCommGroup M] [Module R₀ M]
    (ℓ : Module.AdditiveFunction.{0, 0} R₀) : ℓ.toFun (⊥ : Submodule R₀ M) = 0 := by
  have := ℓ.map_exact (LinearMap.id : (⊥ : Submodule R₀ M) →ₗ[R₀] _)
    (0 : (⊥ : Submodule R₀ M) →ₗ[R₀] (⊥ : Submodule R₀ M)) Function.injective_id
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩)
  omega

/-- Characterisation (iso-invariance): `λ(N) = λ(N')` for `N ≃ N'` with `N'` finitely generated.
Catalogue: rt-def-dimension-multiplicity-module-filtered-ring. -/
theorem additiveFunction_toFun_congr {R₀ N N' : Type} [Ring R₀] [AddCommGroup N] [Module R₀ N]
    [AddCommGroup N'] [Module R₀ N'] [Module.Finite R₀ N'] (ℓ : Module.AdditiveFunction.{0, 0} R₀)
    (e : N ≃ₗ[R₀] N') : ℓ.toFun N = ℓ.toFun N' := by
  have h := ℓ.map_exact (e : N →ₗ[R₀] N') (0 : N' →ₗ[R₀] (⊥ : Submodule R₀ N')) e.injective
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (fun y => ⟨fun _ => ⟨e.symm y, e.apply_symm_apply y⟩, fun _ => Subsingleton.elim _ _⟩)
  rw [h, additiveFunction_toFun_bot, add_zero]

/-- Non-instance: for `D = M = ℚ` (constant filtration on `D`, `F q M = ℚ` for `q ≥ 0`), `Gr M ≠ 0`
is faithful, so `J(M) ≠ Gr D`: `1 ∉ J(M)`. Catalogue: rt-def-characteristic-ideal. -/
theorem one_not_mem_characteristicIdeal :
    letI := commRing (topFiltration ℚ) rat_hv
    (1 : AssociatedGraded (topFiltration ℚ)) ∉
      characteristicIdeal (topFiltration ℚ) stepFM rat_hv stepFM_smul := by
  intro h
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 h
  rw [one_pow] at hn
  obtain ⟨f, hf, hf1⟩ := (Ideal.mem_map_iff_of_surjective _ (RingCon.mk'_surjective _)).1 hn
  have h0 := coeff_zero_eq_zero_of_mk_eq_zero (f := f - 1)
    ((map_sub _ f 1).trans (sub_eq_zero.2 (hf1.trans (map_one _).symm)))
  have hf0 := hf 0 0 1 (by simp [stepFM])
  simp [stepFM] at h0 hf0
  rw [hf0] at h0
  norm_num at h0

/-- The radical: in `Gr ℚ[X]` for `twoStep`, `σ₁(X)² = σ₂(X²) = 0` (as `X² ∈ F 1`), so
`σ₁(X) ∈ J(ℚ[X])` although `Gr M = Gr D` is faithful. Catalogue: rt-def-characteristic-ideal. -/
theorem symbol_X_mem_characteristicIdeal :
    letI := commRing twoStep twoStep_hv
    symbol twoStep 1 ⟨X, by simp [twoStep]⟩ ∈
      characteristicIdeal twoStep twoStepFM twoStep_hv twoStepFM_smul := by
  refine Ideal.mem_radical_iff.2 ⟨2, ?_⟩
  have hX2 : (monomial 1 (X ^ 2 : ℚ[X])) ∈ rees twoStep := by
    rw [monomial_mem_rees_iff]; simp [twoStep]
  have hsq :
      (⟨monomial 1 X, (monomial_mem_rees_iff _ _ _).2 (by simp [twoStep])⟩ : rees twoStep) ^ 2
      =reesX twoStep * ⟨_, hX2⟩ := Subtype.ext <| by
    change (monomial 1 (X : ℚ[X])) ^ 2 = X * monomial 1 (X ^ 2)
    rw [monomial_pow, X_mul_monomial]
  convert Ideal.zero_mem _
  refine ((map_pow (RingCon.mk' _) _ 2).symm.trans ?_).trans
    (map_zero (RingCon.mk' (TwoSidedIdeal.span {reesX twoStep}).ringCon))
  refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)
  convert (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl) :
    reesX twoStep * ⟨_, hX2⟩ ∈ TwoSidedIdeal.span {reesX twoStep}) using 1
  rw [sub_zero]; exact hsq

/-- Degenerate: for `F q M = M` for all `q`, `Gr M = 0`, so `J(M) = Gr D`.
Catalogue: rt-def-characteristic-ideal. -/
theorem characteristicIdeal_top {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (F : ℕ → AddSubgroup D) {F_lt : ℕ → AddSubgroup D} [IsRingFiltration F F_lt]
    (hv : ∀ {p q : ℕ} {a b : D}, a ∈ F p → b ∈ F q → a * b - b * a ∈ F_lt (p + q)) :
    letI := commRing F hv
    characteristicIdeal F (fun _ : ℤ => (⊤ : AddSubgroup M)) hv
      (fun _ _ => AddSubgroup.mem_top _) = ⊤ := by
  let := commRing F hv
  have h : reesAnnihilator F (fun _ : ℤ => (⊤ : AddSubgroup M))
      (fun _ _ => AddSubgroup.mem_top _) = ⊤ :=
    eq_top_iff.2 fun _ _ _ _ _ _ => AddSubgroup.mem_top _
  unfold characteristicIdeal
  rw [h, Ideal.map_top, Ideal.radical_top]

end FilteredRingSanity

end
