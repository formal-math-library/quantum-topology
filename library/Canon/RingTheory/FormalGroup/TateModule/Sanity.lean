import Canon.RingTheory.FormalGroup.TateModule
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.Extension

noncomputable section

open scoped NNReal

namespace FormalGroup.TateModuleSanity

open FormalGroup

section Eval

variable {B : Type*} [CommRing B] [UniformSpace B]

/-- `x +_{Ĝ_m} y = x + y + xy`. -/
theorem evalAdd_Gm (x y : B) : (𝔾ₘ (R := ℤ)).evalAdd x y = x + y + x * y := by
  have h : ((𝔾ₘ (R := ℤ)).map (algebraMap ℤ B)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) B) : MvPowerSeries (Fin 2) B) := by
    simp
  rw [FormalGroup.evalAdd, h, MvPowerSeries.eval₂_coe]
  simp

/-- The example of (35.1.1): for `F = Ĝ_a`, `x +_F y = x + y`, the original addition.
Catalogue: ht-def-points-of-a-formal-group-law-torsion-points. -/
theorem evalAdd_Ga (x y : B) : (𝔾ₐ (R := ℤ)).evalAdd x y = x + y := by
  have h : ((𝔾ₐ (R := ℤ)).map (algebraMap ℤ B)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) B) :
        MvPowerSeries (Fin 2) B) := by
    simp
  rw [FormalGroup.evalAdd, h, MvPowerSeries.eval₂_coe]
  simp

/-- `[n]_{Ĝ_a}(x) = n x`.
Catalogue: ht-def-points-of-a-formal-group-law-torsion-points. -/
theorem nsmulEval_Ga (x : B) (n : ℕ) : (𝔾ₐ (R := ℤ)).nsmulEval x n = n * x := by
  induction n with
  | zero => simp [FormalGroup.nsmulEval]
  | succ n ih => simp only [FormalGroup.nsmulEval, ih, evalAdd_Ga]; push_cast; ring

/-- `[n]_{Ĝ_m}(x) = (1 + x)^n - 1`.
Catalogue: ht-def-points-of-a-formal-group-law-torsion-points. -/
theorem nsmulEval_Gm (x : B) (n : ℕ) : (𝔾ₘ (R := ℤ)).nsmulEval x n = (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [FormalGroup.nsmulEval]
  | succ n ih => simp only [FormalGroup.nsmulEval, ih, evalAdd_Gm]; ring

end Eval

section Valued

variable {L : Type*} [Field L] [Valued L ℝ≥0]

/-- `x ∈ 𝓂[L]` iff `v(x) < 1`. -/
theorem mem_maximalIdeal_iff (x : Valued.integer L) :
    x ∈ Valued.maximalIdeal L ↔ Valued.v (x : L) < 1 :=
  (IsLocalRing.mem_maximalIdeal x).trans
    (mem_nonunits_iff.trans Valuation.Integer.not_isUnit_iff_valuation_lt_one)

/-- The point of `F(L)` given by `x ∈ L` with `v(x) < 1`. -/
def mkPt {A : Type*} [CommRing A] [Algebra A (Valued.integer L)] (F : FormalGroup A) (x : L)
    (hx : Valued.v x < 1) : F.Points L :=
  ⟨⟨x, hx.le⟩, (mem_maximalIdeal_iff _).2 hx⟩

/-- Every point `x ∈ F(L)` has `v(x) < 1` (it is topologically nilpotent; `1 ∉ F(L)`).
Catalogue: ht-def-points-of-a-formal-group-law-torsion-points. -/
theorem points_v_lt_one {A : Type*} [CommRing A] [Algebra A (Valued.integer L)]
    (F : FormalGroup A) (x : F.Points L) : Valued.v (x.val : L) < 1 :=
  (mem_maximalIdeal_iff _).1 x.mem

/-- In characteristic `0`, `Λ(Ĝ_a) = 0`.
Catalogue: ht-def-points-of-a-formal-group-law-torsion-points. -/
theorem torsionPoints_Ga [CharZero L] (x : (𝔾ₐ (R := ℤ)).Points L)
    (hx : x ∈ (𝔾ₐ (R := ℤ)).torsionPoints L) : (x.val : L) = 0 := by
  obtain ⟨n, hn, h⟩ := hx
  rw [nsmulEval_Ga] at h
  have h' : (n : L) * (x.val : L) = 0 := by exact_mod_cast congrArg Subtype.val h
  exact (mul_eq_zero.1 h').resolve_left (Nat.cast_ne_zero.2 hn.ne')

/-- `0 ∈ F^ρ` and `0 ∈ F^{ρ+}` for `q > 0` (the valuation of `0` is `∞`).
Catalogue: ht-def-filtration-of-f-k-sc-by-valuation. -/
theorem zero_mem_valuationFiltration {A : Type*} [CommRing A] [Algebra A (Valued.integer L)]
    (F : FormalGroup A) (q : ℝ≥0) (hq : 0 < q) (ρ : ℝ) :
    (0 : F.Points L) ∈ F.valuationFiltration L q ρ ∧
      (0 : F.Points L) ∈ F.valuationFiltrationStrict L q ρ := by
  have h0 : Valued.v (((0 : F.Points L).val : Valued.integer L) : L) = 0 := map_zero _
  simp only [FormalGroup.valuationFiltration, FormalGroup.valuationFiltrationStrict,
    Set.mem_ofPred_eq, h0]
  exact ⟨zero_le, NNReal.rpow_pos hq⟩

/-- Every element of `ℚ_p/ℤ_p` is killed by some `pᵏ`. -/
theorem exists_pow_nsmul_eq_zero (p : ℕ) [Fact p.Prime]
    (t : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) : ∃ k, (p ^ k) • t = 0 := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  have hp := (Fact.out : p.Prime)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖q‖ (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
  refine ⟨k, ?_⟩
  have hq : ‖(p ^ k) • q‖ ≤ 1 := by
    rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow,
      inv_mul_le_iff₀ (pow_pos (by exact_mod_cast hp.pos) k)]
    simpa using hk.le
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  exact ⟨⟨_, hq⟩, rfl⟩

/-- In characteristic `0`, `T(Ĝ_a) = 0`: every `ℚ_p/ℤ_p`-point is killed by some `pⁿ`.
Catalogue: ht-def-tate-module-of-a-formal-group-law. -/
theorem tateModule_Ga [CharZero L] (p : ℕ) [Fact p.Prime]
    (f : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]) → (𝔾ₐ (R := ℤ)).Points L)
    (hf : f ∈ (𝔾ₐ (R := ℤ)).tateModule L p) (t : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) :
    ((f t).val : L) = 0 := by
  have hadd (s t) : ((f (s + t)).val : L) = (f s).val + (f t).val := by
    have h := hf s t
    rw [evalAdd_Ga] at h
    exact_mod_cast congrArg Subtype.val h
  have h0 : ((f 0).val : L) = 0 := by
    have h := hadd 0 0
    rw [_root_.add_zero] at h
    linear_combination -h
  have hn (n : ℕ) (t) : ((f (n • t)).val : L) = n * (f t).val := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [succ_nsmul, hadd, ih]; push_cast; ring
  have hp := (Fact.out : p.Prime)
  obtain ⟨k, hz⟩ := exists_pow_nsmul_eq_zero p t
  have h := hn (p ^ k) t
  rw [hz, h0] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast pow_ne_zero k hp.ne_zero)

/-- The zero map `ℚ_p/ℤ_p → F(L)` lies in `T(Ĝ_m)`.
Catalogue: ht-def-tate-module-of-a-formal-group-law. -/
theorem zero_mem_tateModule_Gm (p : ℕ) [Fact p.Prime] :
    (fun _ ↦ 0) ∈ (𝔾ₘ (R := ℤ)).tateModule L p := by
  intro s t
  show (0 : Valued.integer L) = (𝔾ₘ (R := ℤ)).evalAdd (0 : Valued.integer L) 0
  rw [evalAdd_Gm]
  ring

/-- In characteristic `0`, the limit description of `T(Ĝ_a)` is `0`.
Catalogue: ht-con-t-f-as-an-inverse-limit-of-p-power-torsion-points. -/
theorem tateModuleLimit_Ga [CharZero L] (p : ℕ) [Fact p.Prime] (x : ℕ → (𝔾ₐ (R := ℤ)).Points L)
    (hx : x ∈ (𝔾ₐ (R := ℤ)).tateModuleLimit L p) (n : ℕ) : ((x n).val : L) = 0 := by
  induction n with
  | zero => exact congrArg Subtype.val hx.1
  | succ n ih =>
    have h := hx.2 n
    rw [nsmulEval_Ga] at h
    have h' : (p : L) * ((x (n + 1)).val : L) = 0 := by
      rw [← ih]; exact_mod_cast congrArg Subtype.val h
    exact (mul_eq_zero.1 h').resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- In characteristic `0`, `V(Ĝ_a) = 0`: every term `x_n` lies in `Λ(Ĝ_a) = 0`.
Catalogue: ht-def-rationalized-tate-module-of-a-formal-group-law. -/
theorem rationalTateModule_Ga [CharZero L] (p : ℕ) (x : ℕ → (𝔾ₐ (R := ℤ)).Points L)
    (hx : x ∈ (𝔾ₐ (R := ℤ)).rationalTateModule L p) (n : ℕ) : ((x n).val : L) = 0 :=
  torsionPoints_Ga _ (hx.1 n)

end Valued

/-- The valuation of `K_sc` extends that of `K`: `v(k) = ‖k‖` for `k ∈ K`.
Catalogue: ht-not-standing-notation-for-valued-fields-in-section-35. -/
theorem spectralValued_v_algebraMap (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (k : K) :
    (AlgebraicClosure.spectralValued K).v (algebraMap K (AlgebraicClosure K) k) = ‖k‖₊ :=
  NNReal.eq (spectralNorm_extends (L := AlgebraicClosure K) k)

/-- For `K = ℚ_p`, the valuation of `K_sc` is that of Mathlib's valued field `PadicAlgCl p`.
Catalogue: ht-not-standing-notation-for-valued-fields-in-section-35. -/
theorem padicAlgCl_v_eq (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    (AlgebraicClosure.spectralValued ℚ_[p]).v x = Valued.v x :=
  NNReal.eq ((PadicAlgCl.spectralNorm_eq p x).trans (PadicAlgCl.valuation_coe p x).symm)

/-- For `K = ℚ_p`, the valued structure of `K_sc` is Mathlib's valued field `PadicAlgCl p`, as a
`Valued` structure (uniformity and valuation), so results transfer.
Catalogue: ht-not-standing-notation-for-valued-fields-in-section-35. -/
theorem spectralValued_eq_padicAlgCl_valued (p : ℕ) [Fact p.Prime] :
    AlgebraicClosure.spectralValued ℚ_[p] = PadicAlgCl.valued p := by
  unfold AlgebraicClosure.spectralValued PadicAlgCl.valued
  rfl

section HasExtension

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  (L : Type*) [Field L] [Algebra K L] [Valued L ℝ≥0]
  (hL : ∀ k : K, Valued.v (algebraMap K L k) = ‖k‖₊)

attribute [local instance] NormedField.toValued

include hL in
/-- A valued extension `L` of `K` whose valuation restricts to `‖·‖` on `K` is an
extension of valued fields in Mathlib's sense (`Valuation.HasExtension`). -/
theorem hasExtension_of_v_algebraMap :
    (Valued.v : Valuation K ℝ≥0).HasExtension (Valued.v : Valuation L ℝ≥0) := by
  refine ⟨?_⟩
  have h : (Valued.v : Valuation L ℝ≥0).comap (algebraMap K L) = Valued.v :=
    Valuation.ext fun k ↦ (hL k).trans rfl
  rw [h]
  exact Valuation.IsEquiv.refl

include hL in
/-- In the source's case `A = A(K)`, `Valued.integerAlgebra` is Mathlib's inclusion
`Valuation.HasExtension.instAlgebraInteger : Algebra A(K) A(L)` of rings of integers.
Catalogue: ht-not-standing-notation-for-valued-fields-in-section-35. -/
theorem integerAlgebra_eq_instAlgebraInteger :
    let _ := hasExtension_of_v_algebraMap K L hL
    Valued.integerAlgebra K (Valued.integer K) (fun a ↦ a.2) L hL =
      Valuation.HasExtension.instAlgebraInteger := by
  intro _
  exact Algebra.algebra_ext _ _ fun a ↦ Subtype.ext rfl

end HasExtension

/-- The `ℤ_[p]`-algebra `𝒪[PadicAlgCl p]` through `Valued.integerAlgebra`. -/
abbrev padicIntAlgebra (p : ℕ) [Fact p.Prime] : Algebra ℤ_[p] (Valued.integer (PadicAlgCl p)) :=
  Valued.integerAlgebra ℚ_[p] ℤ_[p] (fun a ↦ a.norm_le_one) (PadicAlgCl p)
    (fun k ↦ NNReal.eq (PadicAlgCl.norm_extends p k))

attribute [local instance] padicIntAlgebra

/-- Through `Valued.integerAlgebra`, `ℤ_[p] → 𝒪[PadicAlgCl p]` is the inclusion `A(K) ⊆ A(K_sc)`.
Catalogue: ht-not-standing-notation-for-valued-fields-in-section-35. -/
theorem integerAlgebra_coe (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    ((algebraMap ℤ_[p] (Valued.integer (PadicAlgCl p)) a : PadicAlgCl p)) =
      algebraMap ℚ_[p] (PadicAlgCl p) a :=
  rfl

/-- `x +_{Ĝ_m} y = x + y + xy` for `Ĝ_m` over `ℤ_[p]` in `𝒪[PadicAlgCl p]`. -/
theorem evalAdd_Gm_padicInt (p : ℕ) [Fact p.Prime] (x y : Valued.integer (PadicAlgCl p)) :
    (𝔾ₘ (R := ℤ_[p])).evalAdd x y = x + y + x * y := by
  have h : ((𝔾ₘ (R := ℤ_[p])).map
      (algebraMap ℤ_[p] (Valued.integer (PadicAlgCl p)))).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) (Valued.integer (PadicAlgCl p))) : MvPowerSeries (Fin 2) _) := by
    simp
  rw [FormalGroup.evalAdd, h, MvPowerSeries.eval₂_coe]
  simp

local notation "L₂" => PadicAlgCl 2

/-- `v(2) = 1/2` in `ℚ_2^alg`. -/
theorem v_two : Valued.v (2 : L₂) = 1 / 2 := by
  simpa using PadicAlgCl.valuation_p 2

/-- `v(-2) < 1`. -/
theorem v_negTwo_lt : Valued.v ((-1 : L₂) - 1) < 1 := by
  rw [show (-1 : L₂) - 1 = -2 by norm_num, Valuation.map_neg, v_two]
  norm_num

/-- `v(3 - 1) < 1`. -/
theorem v_two_lt : Valued.v ((3 : L₂) - 1) < 1 := by
  rw [show (3 : L₂) - 1 = 2 by norm_num, v_two]
  norm_num

/-- `-2 ∈ Λ(Ĝ_m)` over `ℚ_2^alg`: `[2]_{Ĝ_m}(-2) = (1 - 2)^2 - 1 = 0`.
Catalogue: ht-def-points-of-a-formal-group-law-torsion-points. -/
theorem negTwo_mem_torsionPoints :
    mkPt (𝔾ₘ (R := ℤ)) ((-1 : L₂) - 1) v_negTwo_lt ∈ (𝔾ₘ (R := ℤ)).torsionPoints L₂ := by
  refine ⟨2, two_pos, Subtype.ext ?_⟩
  rw [nsmulEval_Gm]
  push_cast [mkPt]
  norm_num

/-- A law over `ℤ_[2]` evaluated at a point of `PadicAlgCl 2` through `Valued.integerAlgebra`:
`-2 ∈ Λ(Ĝ_m)` for `Ĝ_m` over `ℤ_[2]`, `[2]_{Ĝ_m}(-2) = 0`.
Catalogue: ht-not-standing-notation-for-valued-fields-in-section-35. -/
theorem negTwo_mem_torsionPoints_padicInt :
    mkPt (𝔾ₘ (R := ℤ_[2])) ((-1 : L₂) - 1) v_negTwo_lt ∈ (𝔾ₘ (R := ℤ_[2])).torsionPoints L₂ := by
  refine ⟨2, two_pos, Subtype.ext ?_⟩
  simp only [FormalGroup.nsmulEval, evalAdd_Gm_padicInt]
  push_cast [mkPt]
  ring

/-- `-2` (with `v(-2) = 1/2 = q`) lies in `F^1` but not in `F^{1+}`, for `q = ‖2‖ = 1/2`.
Catalogue: ht-def-filtration-of-f-k-sc-by-valuation. -/
theorem negTwo_mem_valuationFiltration :
    mkPt (𝔾ₘ (R := ℤ)) ((-1 : L₂) - 1) v_negTwo_lt ∈
        (𝔾ₘ (R := ℤ)).valuationFiltration L₂ (1 / 2) 1 ∧
      mkPt (𝔾ₘ (R := ℤ)) ((-1 : L₂) - 1) v_negTwo_lt ∉
        (𝔾ₘ (R := ℤ)).valuationFiltrationStrict L₂ (1 / 2) 1 := by
  have hv : Valued.v (((mkPt (𝔾ₘ (R := ℤ)) ((-1 : L₂) - 1) v_negTwo_lt).val :
      Valued.integer L₂) : L₂) = 1 / 2 := by
    show Valued.v ((-1 : L₂) - 1) = 1 / 2
    rw [show (-1 : L₂) - 1 = -2 by norm_num, Valuation.map_neg, v_two]
  simp only [FormalGroup.valuationFiltration, FormalGroup.valuationFiltrationStrict,
    Set.mem_ofPred_eq, hv, NNReal.rpow_one]
  exact ⟨le_rfl, lt_irrefl _⟩

/-- Iterated square roots `ζ₀ = c`, `ζ_{n+1}^2 = ζ_n` in `ℚ_2^alg`. -/
def tower (c : L₂) : ℕ → L₂
  | 0 => c
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (tower c n) two_pos)

/-- `ζ_{n+1}^2 = ζ_n`. -/
theorem tower_sq (c : L₂) (n : ℕ) : tower c (n + 1) ^ 2 = tower c n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (tower c n) two_pos)

/-- If `v(c - 1) < 1` then `v(ζ_n - 1) < 1` for all `n`. -/
theorem tower_v_lt (c : L₂) (hc : Valued.v (c - 1) < 1) (n : ℕ) :
    Valued.v (tower c n - 1) < 1 := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    by_contra h
    rw [not_lt] at h
    have h2 : Valued.v (2 : L₂) < Valued.v (tower c (n + 1) - 1) := by
      rw [v_two]; exact lt_of_lt_of_le (by norm_num) h
    have hy2 : Valued.v (tower c (n + 1) - 1 + 2) = Valued.v (tower c (n + 1) - 1) :=
      Valued.v.map_add_eq_of_lt_left h2
    have hprod : (tower c (n + 1) - 1) * (tower c (n + 1) - 1 + 2) = tower c n - 1 := by
      linear_combination tower_sq c n
    have hv := congrArg Valued.v hprod
    rw [Valuation.map_mul, hy2] at hv
    have h1 : (1 : ℝ≥0) ≤ Valued.v (tower c n - 1) := by
      rw [← hv]; simpa using mul_le_mul h h zero_le_one zero_le
    exact absurd ih (not_lt.2 h1)

/-- The points `ζ_n - 1` of `Ĝ_m`. -/
def towerPt (c : L₂) (hc : Valued.v (c - 1) < 1) (n : ℕ) : (𝔾ₘ (R := ℤ)).Points L₂ :=
  mkPt _ (tower c n - 1) (tower_v_lt c hc n)

/-- The value of `towerPt`. -/
theorem towerPt_val (c : L₂) (hc : Valued.v (c - 1) < 1) (n : ℕ) :
    ((towerPt c hc n).val : L₂) = tower c n - 1 :=
  rfl

/-- `[2]_{Ĝ_m}(ζ_{n+1} - 1) = ζ_n - 1`. -/
theorem towerPt_compat (c : L₂) (hc : Valued.v (c - 1) < 1) (n : ℕ) :
    (𝔾ₘ (R := ℤ)).nsmulEval (towerPt c hc (n + 1)).val 2 = (towerPt c hc n).val := by
  apply Subtype.ext
  rw [nsmulEval_Gm]
  push_cast [towerPt_val]
  linear_combination tower_sq c n

/-- `ζ_n^{2^{n+1}} = 1` for the tower of `-1`. -/
theorem tower_negOne_pow (n : ℕ) : tower (-1) n ^ (2 ^ (n + 1)) = 1 := by
  induction n with
  | zero => norm_num [tower]
  | succ n ih => rw [pow_succ' 2 (n + 1), pow_mul, tower_sq, ih]

/-- `(0, ζ₀ - 1, ζ₁ - 1, …)` for the tower of `-1`. -/
def shiftPt : ℕ → (𝔾ₘ (R := ℤ)).Points L₂
  | 0 => 0
  | n + 1 => towerPt (-1 : L₂) v_negTwo_lt n

/-- `T(Ĝ_m) ≠ 0` over `ℚ_2^alg`: `(0, -2, ζ₂ - 1, …)` (`ζ_{n+1}^2 = ζ_n`) lies in the limit
description of `T(Ĝ_m)`, with the nonzero term `-2`.
Catalogue: ht-con-t-f-as-an-inverse-limit-of-p-power-torsion-points. -/
theorem shiftPt_mem_tateModuleLimit :
    shiftPt ∈ (𝔾ₘ (R := ℤ)).tateModuleLimit L₂ 2 ∧ ((shiftPt 1).val : L₂) ≠ 0 := by
  refine ⟨⟨rfl, fun n ↦ ?_⟩, ?_⟩
  · cases n with
    | zero =>
      show (𝔾ₘ (R := ℤ)).nsmulEval (towerPt (-1 : L₂) v_negTwo_lt 0).val 2 = 0
      apply Subtype.ext
      rw [nsmulEval_Gm]
      push_cast [towerPt_val]
      norm_num [tower]
    | succ n => exact towerPt_compat (-1 : L₂) v_negTwo_lt n
  · show ((towerPt (-1 : L₂) v_negTwo_lt 0).val : L₂) ≠ 0
    rw [towerPt_val]
    norm_num [tower]

/-- A `[2]`-compatible sequence with `x_0 = -2 ≠ 0` is not in the limit description of `T(Ĝ_m)`.
Catalogue: ht-con-t-f-as-an-inverse-limit-of-p-power-torsion-points. -/
theorem towerPt_negOne_not_mem_tateModuleLimit :
    towerPt (-1 : L₂) v_negTwo_lt ∉ (𝔾ₘ (R := ℤ)).tateModuleLimit L₂ 2 := by
  intro h
  have h0 := congrArg Subtype.val h.1
  rw [towerPt_val] at h0
  norm_num [tower] at h0

/-- `V(Ĝ_m)` over `ℚ_2^alg` contains `(-2, ζ₁ - 1, ζ₂ - 1, …)`, with `x_0 = -2 ≠ 0` (so `V ≠ T`).
Catalogue: ht-def-rationalized-tate-module-of-a-formal-group-law. -/
theorem towerPt_negOne_mem_rationalTateModule :
    towerPt (-1 : L₂) v_negTwo_lt ∈ (𝔾ₘ (R := ℤ)).rationalTateModule L₂ 2 ∧
      ((towerPt (-1 : L₂) v_negTwo_lt 0).val : L₂) ≠ 0 := by
  refine ⟨⟨fun n ↦ ⟨2 ^ (n + 1), by positivity, Subtype.ext ?_⟩, towerPt_compat _ _⟩, ?_⟩
  · rw [nsmulEval_Gm]
    push_cast [towerPt_val]
    linear_combination tower_negOne_pow n
  · rw [towerPt_val]
    norm_num [tower]

/-- The square roots `ζ_n` of `3` give a `[2]`-compatible sequence `(2, ζ₁ - 1, …)` not in
`V(Ĝ_m)`: `2` is not torsion (`3^m ≠ 1`).
Catalogue: ht-def-rationalized-tate-module-of-a-formal-group-law. -/
theorem towerPt_three_not_mem_rationalTateModule :
    (∀ n, (𝔾ₘ (R := ℤ)).nsmulEval (towerPt 3 v_two_lt (n + 1)).val 2 =
        (towerPt 3 v_two_lt n).val) ∧
      towerPt 3 v_two_lt ∉ (𝔾ₘ (R := ℤ)).rationalTateModule L₂ 2 := by
  refine ⟨towerPt_compat _ _, fun h ↦ ?_⟩
  obtain ⟨m, hm, hm0⟩ := h.1 0
  have h1 := congrArg Subtype.val hm0
  rw [nsmulEval_Gm] at h1
  push_cast [towerPt_val] at h1
  have ht : tower 3 0 = 3 := rfl
  rw [ht] at h1
  have h3 : ((3 ^ m : ℕ) : L₂) = ((1 : ℕ) : L₂) := by
    push_cast
    change (3 : L₂) ^ m = 1
    linear_combination h1
  have h4 := Nat.cast_injective h3
  have h5 := Nat.one_lt_pow hm.ne' (by norm_num : 1 < 3)
  omega

/-- `ℚ_2^alg` has `n`-th roots of units, so `L₂ˣ` is divisible. -/
instance : DivisibleBy (Additive L₂ˣ) ℕ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn x ↦ by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : L₂) (Nat.pos_of_ne_zero hn)
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp [zero_pow hn] at hy
      exact x.toMul.ne_zero hy.symm
    exact ⟨Additive.ofMul (Units.mk0 y hy0), by ext; simpa using hy⟩

/-- `L₂ˣ` is divisible by `ℤ`. -/
instance : DivisibleBy (Additive L₂ˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _

/-- `1/2 ≠ 0` in `ℚ_2/ℤ_2`. -/
theorem half_ne_zero :
    (Submodule.Quotient.mk (2⁻¹ : ℚ_[2]) : ℚ_[2] ⧸ (1 : Submodule ℤ_[2] ℚ_[2])) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  rintro ⟨y, hy⟩
  have h1 := y.norm_le_one
  have h2 : ‖(y : ℚ_[2])‖ = 2 := by
    have h := Padic.norm_p (p := 2)
    push_cast at h
    rw [show (y : ℚ_[2]) = 2⁻¹ from hy, norm_inv, h, inv_inv]
  rw [PadicInt.norm_def, h2] at h1
  norm_num at h1

/-- A character `χ : ℚ_2/ℤ_2 → L₂ˣ` with `χ(1/2) = -1` (Baer's criterion, `L₂ˣ` being
divisible, extends it from the subgroup generated by `1/2`). -/
theorem exists_tateChar : ∃ χ : ℚ_[2] ⧸ (1 : Submodule ℤ_[2] ℚ_[2]) →+ Additive L₂ˣ,
    χ (Submodule.Quotient.mk 2⁻¹) = Additive.ofMul (-1) := by
  let i : ZMod 2 →+ ℚ_[2] ⧸ (1 : Submodule ℤ_[2] ℚ_[2]) :=
    ZMod.lift 2 ⟨zmultiplesHom _ (Submodule.Quotient.mk 2⁻¹), by
      rw [zmultiplesHom_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_one]
      exact ⟨1, by simp [zsmul_eq_mul]⟩⟩
  let g : ZMod 2 →+ Additive L₂ˣ := ZMod.lift 2 ⟨zmultiplesHom _ (Additive.ofMul (-1)), by
    rw [zmultiplesHom_apply]; ext; simp⟩
  have hl (M : Type) [AddCommGroup M] (f : {f : ℤ →+ M // f 2 = 0}) :
      ZMod.lift 2 f 1 = f.1 1 := by
    simpa using ZMod.lift_coe 2 f 1
  have hi : Function.Injective i := by
    refine (injective_iff_map_eq_zero i).2 fun x hx ↦ ?_
    fin_cases x
    · rfl
    · have h : i 1 = 0 := hx
      simp only [i, hl, zmultiplesHom_apply, one_zsmul] at h
      exact absurd h half_ne_zero
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible _).extension_property_addMonoidHom i hi g
  refine ⟨χ, ?_⟩
  have := DFunLike.congr_fun hχ 1
  simpa [i, g, hl] using this

/-- The character `χ` of `exists_tateChar`. -/
def tateChar : ℚ_[2] ⧸ (1 : Submodule ℤ_[2] ℚ_[2]) →+ Additive L₂ˣ :=
  Classical.choose exists_tateChar

/-- `χ(1/2) = -1`. -/
theorem tateChar_half : tateChar (Submodule.Quotient.mk 2⁻¹) = Additive.ofMul (-1) :=
  Classical.choose_spec exists_tateChar

/-- A `2ᵏ`-th root of unity `ζ` has `v(ζ - 1) < 1`. -/
theorem v_sub_one_lt_of_pow (k : ℕ) (ζ : L₂) (h : ζ ^ (2 ^ k) = 1) : Valued.v (ζ - 1) < 1 := by
  induction k generalizing ζ with
  | zero => simp only [pow_zero, pow_one] at h; simp [h]
  | succ k ih =>
    have ih' := ih (ζ ^ 2) (by rw [← pow_mul, ← pow_succ']; exact h)
    by_contra hc
    rw [not_lt] at hc
    have h2 : Valued.v (2 : L₂) < Valued.v (ζ - 1) := by
      rw [v_two]; exact lt_of_lt_of_le (by norm_num) hc
    have hy2 : Valued.v (ζ - 1 + 2) = Valued.v (ζ - 1) := Valued.v.map_add_eq_of_lt_left h2
    have hprod : (ζ - 1) * (ζ - 1 + 2) = ζ ^ 2 - 1 := by ring
    have hv := congrArg Valued.v hprod
    rw [Valuation.map_mul, hy2] at hv
    have h1 : (1 : ℝ≥0) ≤ Valued.v (ζ ^ 2 - 1) := by
      rw [← hv]; simpa using mul_le_mul hc hc zero_le_one zero_le
    exact absurd ih' (not_lt.2 h1)

/-- `v(χ(s) - 1) < 1` (`χ(s)` is a `2`-power root of unity). -/
theorem tateChar_v_lt (s : ℚ_[2] ⧸ (1 : Submodule ℤ_[2] ℚ_[2])) :
    Valued.v (((tateChar s).toMul : L₂) - 1) < 1 := by
  obtain ⟨k, hk⟩ := exists_pow_nsmul_eq_zero 2 s
  refine v_sub_one_lt_of_pow k _ ?_
  have h := congrArg (fun a ↦ ((Additive.toMul a : L₂ˣ) : L₂)) (map_nsmul tateChar (2 ^ k) s)
  simpa [hk] using h.symm

/-- The map `s ↦ χ(s) - 1 : ℚ_2/ℤ_2 → Ĝ_m(ℚ_2^alg)`. -/
def tatePt (s : ℚ_[2] ⧸ (1 : Submodule ℤ_[2] ℚ_[2])) : (𝔾ₘ (R := ℤ)).Points L₂ :=
  mkPt _ (((tateChar s).toMul : L₂) - 1) (tateChar_v_lt s)

/-- `T(Ĝ_m) ≠ 0` over `ℚ_2^alg`: `s ↦ χ(s) - 1` lies in `T(Ĝ_m)` (`χ(s + t) - 1` is
`(χ(s) - 1) +_{Ĝ_m} (χ(t) - 1)`), and its value at `1/2` is `-2 ≠ 0`.
Catalogue: ht-def-tate-module-of-a-formal-group-law. -/
theorem tatePt_mem_tateModule :
    tatePt ∈ (𝔾ₘ (R := ℤ)).tateModule L₂ 2 ∧
      ((tatePt (Submodule.Quotient.mk 2⁻¹)).val : L₂) = -2 := by
  refine ⟨fun s t ↦ Subtype.ext ?_, ?_⟩
  · rw [evalAdd_Gm]
    change ((tateChar (s + t)).toMul : L₂) - 1 =
      (((tateChar s).toMul : L₂) - 1) + (((tateChar t).toMul : L₂) - 1) +
        (((tateChar s).toMul : L₂) - 1) * (((tateChar t).toMul : L₂) - 1)
    rw [map_add, toMul_add, Units.val_mul]
    ring
  · change ((tateChar _).toMul : L₂) - 1 = -2
    rw [tateChar_half]
    norm_num

/-- The `ℤ_2`-action on `T(Ĝ_m)` is precomposition: `(2 · f)(1/2) = f(1) = f(0) = 0` for the
element `s ↦ χ(s) - 1`, whose value at `1/2` is `-2`.
Catalogue: ht-def-tate-module-of-a-formal-group-law. -/
theorem two_smul_tatePt :
    ((((2 : ℤ_[2]) • ⟨tatePt, tatePt_mem_tateModule.1⟩ : (𝔾ₘ (R := ℤ)).tateModule L₂ 2).1
      (Submodule.Quotient.mk 2⁻¹)).val : L₂) = 0 := by
  have h : (2 : ℤ_[2]) • (Submodule.Quotient.mk (2⁻¹ : ℚ_[2]) :
      ℚ_[2] ⧸ (1 : Submodule ℤ_[2] ℚ_[2])) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
    exact ⟨1, by rw [map_one, Algebra.smul_def, map_ofNat]; norm_num⟩
  change ((tateChar ((2 : ℤ_[2]) • _)).toMul : L₂) - 1 = 0
  rw [h, map_zero]
  simp

end FormalGroup.TateModuleSanity
