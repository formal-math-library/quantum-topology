import Canon.RingTheory.LaurentSeries.FormalDistribution
import Mathlib.LinearAlgebra.Matrix.Notation

namespace MvFormalDistribution.Sanity

/-- Multiplying a two-sided series by the Laurent monomial `z^k` shifts its coefficients:
`(z^k f)_m = f_{m - k}`.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
theorem single_smul_apply {R σ : Type*} [Semiring R] (k m : σ →₀ ℤ)
    (f : MvFormalDistribution R σ) : (AddMonoidAlgebra.single k (1 : R) • f) m = f (m - k) := by
  show Finsupp.sum _ (fun k a => a * f (m - k)) = f (m - k)
  simp [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]

/-- For series in disjoint variables with noncommuting (matrix) coefficients, `f(z) g(w)` has
coefficients `f_a g_b` in this order: `E₁₂ · E₂₁ = E₁₁`, not `E₂₁ · E₁₂ = E₂₂`.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
theorem extMul_matrix :
    extMul (fun _ => !![(0 : ℚ), 1; 0, 0] : MvFormalDistribution (Matrix (Fin 2) (Fin 2) ℚ) Unit)
      (fun _ => !![(0 : ℚ), 0; 1, 0] : MvFormalDistribution (Matrix (Fin 2) (Fin 2) ℚ) Unit) 0 =
      !![1, 0; 0, 0] := by
  show !![(0 : ℚ), 1; 0, 0] * !![(0 : ℚ), 0; 1, 0] = !![1, 0; 0, 0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Degenerate case: a series in no variables (`σ = Empty`) is its one coefficient at the exponent
`0`, and every coefficient occurs, so `R[[z_i^{±1}]]_{i ∈ ∅} = R`.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
theorem bijective_apply_zero_of_isEmpty {R : Type*} :
    Function.Bijective fun f : MvFormalDistribution R Empty => f 0 := by
  refine ⟨fun f g h => funext fun m => ?_, fun r => ⟨fun _ => r, rfl⟩⟩
  rw [Subsingleton.elim m 0]
  exact h

/-- The coefficient embeddings of `R((z))` and `R[[z]]`: `ofLaurentSeries R f` has coefficient
`f_n` at `z^n` (negative `n` included), it is injective, and `ofPowerSeries` factors through
Mathlib's `R[[z]] ⊂ R((z))`.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
theorem ofLaurentSeries_single_injective_ofPowerSeries (R : Type*) [Semiring R] :
    (∀ (f : LaurentSeries R) (n : ℤ), ofLaurentSeries R f (Finsupp.single () n) = f.coeff n) ∧
      Function.Injective (ofLaurentSeries R) ∧
      ∀ f : PowerSeries R,
        ofPowerSeries R f = ofLaurentSeries R (HahnSeries.ofPowerSeries ℤ R f) := by
  have key : ∀ (f : LaurentSeries R) (n : ℤ),
      ofLaurentSeries R f (Finsupp.single () n) = f.coeff n := fun f n => by
    show f.coeff (Finsupp.single () n ()) = f.coeff n
    rw [Finsupp.single_eq_same]
  exact ⟨key, fun f g h => HahnSeries.ext (funext fun n => by
    rw [← key f n, ← key g n, h]), fun _ => rfl⟩

/-- No ring structure extends the Laurent-polynomial action: `(1 - z) · ∑_{n ∈ ℤ} z^n = 0` in
`ℤ[[z^{±1}]]` although `∑_{n ∈ ℤ} z^n ≠ 0` (and `1 - z` is a nonzerodivisor of `ℤ[z^{±1}]`).
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
theorem one_sub_X_smul_sum_zpow (s : MvFormalDistribution ℤ Unit) (hs : ∀ m, s m = 1) :
    (1 - AddMonoidAlgebra.single (Finsupp.single () 1) 1 : AddMonoidAlgebra ℤ (Unit →₀ ℤ)) • s =
        0 ∧ s ≠ 0 := by
  refine ⟨funext fun m => ?_, fun h => one_ne_zero ((hs 0).symm.trans (congrFun h 0))⟩
  show Finsupp.sum _ (fun k a => a * s (m - k)) = 0
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)]
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, zero_mul,
    Finsupp.sum_single_index, hs, sub_self]

/-- `Res_{t=0} t^{-1} dt = 1`.
Catalogue: rt-not-formal-residue. -/
theorem laurentSeries_residue_single_neg_one :
    LaurentSeries.residue ℚ (HahnSeries.single (-1 : ℤ) (1 : ℚ)) = 1 := by
  simp [LaurentSeries.residue]

/-- The residue of a derivative vanishes: `Res_{t=0} f'(t) dt = 0` for every `f ∈ ℚ((t))`.
Catalogue: rt-not-formal-residue. -/
theorem laurentSeries_residue_derivative (f : LaurentSeries ℚ) :
    LaurentSeries.residue ℚ (LaurentSeries.derivative ℚ f) = 0 := by
  simp [LaurentSeries.residue]

/-- `Res_z δ(z - w) = 1`: the coefficient of `w^b` in `Res_z δ(z - w)` is `1` for `b = 0` and `0`
otherwise.
Catalogue: rt-not-formal-residue. -/
theorem residue_formalDelta (b : ℤ) :
    residue ℤ (0 : Fin 2) (formalDelta ℤ) (Finsupp.single ⟨1, by decide⟩ b) =
      if b = 0 then 1 else 0 := by
  show formalDelta ℤ (_ + Finsupp.single 0 (-1)) = _
  simp [formalDelta]

/-- The coefficients of `δ(z - w)`: `1` at `z^n w^{-n-1}` and `0` at `z^n w^{-n}`, for every
`n ∈ ℤ` (negative `n` included).
Catalogue: rt-def-formal-delta-function. -/
theorem formalDelta_coeff (n : ℤ) :
    formalDelta ℤ (Finsupp.single 0 n + Finsupp.single 1 (-n - 1)) = 1 ∧
      formalDelta ℤ (Finsupp.single 0 n + Finsupp.single 1 (-n)) = 0 := by
  constructor <;> simp [formalDelta]
  all_goals omega

/-- `(z - w) δ(z - w) = 0` (which fails for the one-sided expansion of `1/(z - w)`).
Catalogue: rt-def-formal-delta-function. -/
theorem sub_smul_formalDelta (m : Fin 2 →₀ ℤ) :
    ((AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℤ) -
      AddMonoidAlgebra.single (Finsupp.single (1 : Fin 2) (1 : ℤ)) 1) • formalDelta ℤ) m = 0 := by
  show Finsupp.sum _ (fun k a => a * formalDelta ℤ (m - k)) = 0
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index, formalDelta]
  all_goals try split_ifs
  all_goals omega

/-- `δ(z - w)` is not in `ℚ((z))((w))`: its powers of `w` are unbounded below.
Catalogue: rt-def-formal-delta-function. -/
theorem formalDelta_not_mem_range_expand :
    ¬ ∃ f : IteratedLaurentSeries ℚ, IteratedLaurentSeries.expand 1 f = formalDelta ℚ := by
  rintro ⟨f, hf⟩
  have h := congrFun hf (Finsupp.single 0 (-f.order) + Finsupp.single 1 (f.order - 1))
  have h0 : f.coeff (f.order - 1) = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  simp [IteratedLaurentSeries.expand, formalDelta, h0] at h
  all_goals omega

/-- In `ℚ((z))((w))` the outer uniformiser is `w`: its expansion has coefficient `1` at `w` and
`0` at `z`.
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
theorem expand_one_single_one :
    IteratedLaurentSeries.expand 1 (HahnSeries.single (1 : ℤ) (1 : LaurentSeries ℚ))
        (Finsupp.single 1 1) = 1 ∧
      IteratedLaurentSeries.expand 1 (HahnSeries.single (1 : ℤ) (1 : LaurentSeries ℚ))
        (Finsupp.single 0 1) = 0 := by
  simp [IteratedLaurentSeries.expand, HahnSeries.coeff_one]

/-- The series `∑_{n ≥ 0} z^{-n} w^n` lies in `ℚ((z))((w))` but not in `ℚ((w))((z))`: the two
iterated Laurent series fields are different subspaces of `ℚ[[z^{±1}, w^{±1}]]`.
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
theorem exists_expand_one_not_mem_range_expand_zero :
    ∃ f : IteratedLaurentSeries ℚ, ∀ g : IteratedLaurentSeries ℚ,
      IteratedLaurentSeries.expand 0 g ≠ IteratedLaurentSeries.expand 1 f := by
  refine ⟨HahnSeries.ofPowerSeries ℤ _
    (PowerSeries.mk fun n => HahnSeries.single (-(n : ℤ)) (1 : ℚ)), fun g hg => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, -(n : ℤ) < g.order := ⟨(1 - g.order).toNat, by omega⟩
  have h := congrFun hg (Finsupp.single 0 (-(n : ℤ)) + Finsupp.single 1 (n : ℤ))
  have h0 : g.coeff (-(n : ℤ)) = 0 := HahnSeries.coeff_eq_zero_of_lt_order hn
  simp [IteratedLaurentSeries.expand, h0, HahnSeries.ofPowerSeries_apply_coeff] at h

/-- The expansion of `ℚ[[z,w]]` into the iterated field with outer variable `outer` sends that
variable to the outer uniformiser (`w ↦ w` in `ℚ((z))((w))`, `z ↦ z` in `ℚ((w))((z))`).
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
theorem ofMvPowerSeries_X_self (outer : Fin 2) :
    IteratedLaurentSeries.ofMvPowerSeries outer (MvPowerSeries.X outer : MvPowerSeries (Fin 2) ℚ) =
      HahnSeries.single 1 1 := by
  simp [IteratedLaurentSeries.ofMvPowerSeries]

/-- The expansion of `ℚ[[z,w]]` into `ℚ((z))((w))` sends the inner variable `z` to the constant
(in `w`) series `z ∈ ℚ((z))`.
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
theorem ofMvPowerSeries_one_X_zero :
    IteratedLaurentSeries.ofMvPowerSeries 1 (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) =
      HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : ℚ)) := by
  have h : finSuccEquiv 1 1 = some 0 := rfl
  have hX : (MvPowerSeries.X () : MvPowerSeries Unit ℚ) = PowerSeries.X := rfl
  simp [IteratedLaurentSeries.ofMvPowerSeries, h, MvPowerSeries.optionEquivLeft_X_some,
    HahnSeries.ofPowerSeries_C, hX, HahnSeries.ofPowerSeries_X]

/-- The embedding of `ℚ((z,w))` into the iterated field with outer variable `outer` sends that
variable to the outer uniformiser.
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
theorem toIterated_algebraMap_X_self (outer : Fin 2) :
    BivariateLaurentField.toIterated outer
        (algebraMap (MvPowerSeries (Fin 2) ℚ) (BivariateLaurentField ℚ) (MvPowerSeries.X outer)) =
      HahnSeries.single 1 1 := by
  rw [BivariateLaurentField.toIterated, IsFractionRing.lift_algebraMap]
  simp [IteratedLaurentSeries.ofMvPowerSeries]

/-- `z` is invertible in `ℚ((z,w))` (so `ℚ((z,w))` is not `ℚ[[z,w]]`).
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
theorem isUnit_algebraMap_X :
    IsUnit (algebraMap (MvPowerSeries (Fin 2) ℚ) (BivariateLaurentField ℚ)
      (MvPowerSeries.X 0)) := by
  refine isUnit_iff_ne_zero.mpr fun h => ?_
  rw [IsFractionRing.to_map_eq_zero_iff] at h
  simpa [MvPowerSeries.coeff_X] using
    congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h

end MvFormalDistribution.Sanity
