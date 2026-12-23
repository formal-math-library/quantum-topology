import Canon.Other.Proofs.Lemmas.FiniteType.WKnot.ReservoirAlgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.QExponential
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The universal R-matrix of quantum `sl₂` over formal power series

The series `exp (ℏ H ⊗ H / 4) ∑ c n Fⁿ ⊗ Eⁿ` is a universal R-matrix of `U_ℏ(sl₂)` over `ℚ`. The
axioms are checked in the quotients by the relations and a power of `ℏ`, where the series are
finite sums.
-/

open scoped TensorProduct
open Finset PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.RankOne

open Canon.RankOneQExponential (geom qexp)

/-- The Cartan matrix of `sl₂`. -/
abbrev cartan : Unit → Unit → ℤ := fun _ _ ↦ 2

/-- The scaling `1`. -/
abbrev scaling : Unit → ℚˣ := fun _ ↦ 1

/-- The free algebra on the three symbols. -/
abbrev Sym : Type := Free Unit ℚ

/-- A tensor power of the free algebra. -/
abbrev Pow (n : ℕ) : Type := ⨂[ℚ] _ : Fin n, Sym

/-- The ideal of relations and `ℏ ^ N`. -/
abbrev level (n N : ℕ) : TwoSidedIdeal (PowerSeries (Pow n)) :=
  TwoSidedIdeal.span
    ({x | ∃ (i : Fin n) (r : _), Rel scaling cartan r ∧ legSeries i r = x} ∪ {PowerSeries.X ^ N})

/-- The tensor power of the quantum group modulo `ℏ ^ N`. -/
abbrev Quo (n N : ℕ) : Type := (level n N).ringCon.Quotient

variable {m n N : ℕ}

/-- The quotient map. -/
def toQuo : PowerSeries (Pow n) →ₐ[ℚ] Quo n N := (level n N).ringCon.mkₐ ℚ

theorem mem_relationIdeal {u v : PowerSeries (Pow n)}
    (h : ∀ N, toQuo (N := N) u = toQuo v) : u - v ∈ relationIdeal scaling cartan n :=
  (TwoSidedIdeal.mem_iInf _).2 fun N ↦ (TwoSidedIdeal.rel_iff _ _ _).1 (Quotient.eq''.1 (h N))

theorem toQuo_eq_zero {x : PowerSeries (Pow n)} (h : x ∈ level n N) : toQuo (N := N) x = 0 := by
  rw [← map_zero (toQuo (n := n) (N := N))]
  exact Quotient.eq''.2 ((TwoSidedIdeal.rel_iff _ _ _).2 (by simpa using h))

theorem toQuo_rel {r : PowerSeries Sym} (h : Rel scaling cartan r) (i : Fin n) :
    toQuo (N := N) (legSeries i r) = 0 :=
  toQuo_eq_zero (TwoSidedIdeal.subset_span (Or.inl ⟨i, r, h, rfl⟩))

theorem toQuo_X_pow : toQuo (N := N) (PowerSeries.X ^ N : PowerSeries (Pow n)) = 0 :=
  toQuo_eq_zero (TwoSidedIdeal.subset_span (Or.inr rfl))

/-- A constant in the quotient. -/
def cst : Pow n →ₐ[ℚ] Quo n N := toQuo.comp (constSeries ℚ (Pow n))

theorem toQuo_C (x : Pow n) : toQuo (N := N) (PowerSeries.C x) = cst x := rfl

theorem eq_trunc_add {A : Type*} [Ring A] (u : PowerSeries A) (N : ℕ) :
    u = (∑ i ∈ range N, PowerSeries.C (coeff i u) * X ^ i) +
      X ^ N * PowerSeries.mk fun j ↦ coeff (j + N) u := by
  ext j
  simp only [map_add, map_sum, coeff_C_mul_X_pow, sum_ite_eq, mem_range, coeff_X_pow_mul']
  split_ifs with h₁ h₂ <;> first | omega | simp_all

theorem toQuo_congr {u v : PowerSeries (Pow n)}
    (h : ∀ i < N, cst (N := N) (coeff i u) = cst (coeff i v)) :
    toQuo (N := N) u = toQuo v := by
  rw [eq_trunc_add u N, eq_trunc_add v N]
  simp only [map_add, map_sum, map_mul, toQuo_X_pow, zero_mul, add_zero, toQuo_C]
  exact sum_congr rfl fun i hi ↦ by rw [h i (mem_range.1 hi)]

/-- The scalars of the quotient. -/
def scalar : PowerSeries ℚ →+* Quo n N := toQuo.toRingHom.comp scalarSeries

theorem commute_scalarSeries {A : Type*} [Ring A] [Algebra ℚ A] (s : PowerSeries ℚ)
    (x : PowerSeries A) : Commute (scalarSeries (A := A) s) x :=
  HAdic.commute_of_coeff fun a _ ↦ by
    simpa [scalarSeries] using Algebra.commute_algebraMap_left (coeff a s) _

theorem commute_scalar (s : PowerSeries ℚ) (x : Quo n N) : scalar s * x = x * scalar s := by
  obtain ⟨y, rfl⟩ : ∃ y, toQuo (N := N) y = x := Quotient.exists_rep x
  simpa only [scalar, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_mul]
    using congrArg toQuo (commute_scalarSeries s y).eq

instance scalarAlgebra : Algebra (PowerSeries ℚ) (Quo n N) :=
  scalar.toAlgebra' commute_scalar

theorem smul_toQuo (s : PowerSeries ℚ) (u : PowerSeries (Pow n)) :
    s • toQuo (N := N) u = toQuo (scalarSeries s * u) :=
  (map_mul toQuo _ _).symm

/-- The exponential of `ℏ x` in the quotient. -/
def expQ (x : Pow n) : Quo n N := toQuo (expSeries (k := ℚ) x)

theorem coeff_exp {A : Type*} [Ring A] [Algebra ℚ A] (x : A) (i : ℕ) :
    coeff i (expSeries (k := ℚ) x) = (i.factorial : ℚ)⁻¹ • x ^ i := by
  simp [expSeries]

open Canon.FiniteType.WKnot (coeff_expSeries expSeries_add) in
theorem expQ_add {x y : Pow n} (h : Commute (cst (N := N) x) (cst y)) :
    expQ (N := N) (x + y) = expQ x * expQ y := by
  rw [expQ, expQ, expQ, ← map_mul]
  refine toQuo_congr fun i _ ↦ ?_
  have e := congrArg (coeff i) (expSeries_add h)
  simp only [coeff_mul, coeff_expSeries] at e
  simp only [coeff_mul, coeff_exp, map_sum, map_mul, map_smul, map_pow, map_add, e]

theorem expQ_zero : expQ (N := N) (0 : Pow n) = 1 := by
  rw [expQ, ← map_one (toQuo (n := n) (N := N))]
  congr 1
  ext i
  rw [coeff_exp, coeff_one]
  split_ifs with h <;> simp [h, zero_pow]

theorem expQ_mul_cst {x y z : Pow n}
    (h : cst (N := N) y * cst x = cst x * cst (y + z)) (hz : Commute (cst (N := N) z) (cst y)) :
    expQ (N := N) y * cst x = cst x * expQ z * expQ y := by
  rw [mul_assoc, ← expQ_add hz, add_comm z y, expQ, expQ, ← toQuo_C, ← map_mul, ← map_mul]
  refine toQuo_congr fun i _ ↦ ?_
  have : cst (N := N) y ^ i * cst x = cst x * cst (y + z) ^ i :=
    (SemiconjBy.pow_right (a := cst (N := N) x) h.symm i).symm
  simp only [coeff_mul_C, coeff_C_mul, coeff_exp, map_mul, map_smul, map_pow, smul_mul_assoc,
    mul_smul_comm, this]

theorem commute_expQ {x : Pow n} {z : Quo n N} (h : Commute (cst x) z) : Commute (expQ x) z := by
  have : expQ (N := N) x = ∑ i ∈ range N, (i.factorial : ℚ)⁻¹ • cst x ^ i *
      toQuo (PowerSeries.X ^ i) := by
    conv_lhs => rw [expQ, eq_trunc_add (expSeries (k := ℚ) x) N]
    simp [toQuo_X_pow, toQuo_C, coeff_exp]
  rw [this]
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.mul_left ((h.pow_left i).smul_left _) ?_
  obtain ⟨y, rfl⟩ : ∃ y, toQuo (N := N) y = z := Quotient.exists_rep z
  exact ((PowerSeries.commute_X y).symm.pow_left i).map toQuo

theorem expQ_smul_one (c : ℚ) :
    expQ (N := N) (c • (1 : Pow n)) = scalar (QuantumGroup.formalExp c : PowerSeries ℚ) := by
  rw [expQ]
  show _ = toQuo _
  congr 1
  ext i
  rw [coeff_exp, ← Algebra.algebraMap_eq_smul_one, ← map_pow, Algebra.smul_def, ← map_mul]
  simp [QuantumGroup.formalExp, scalarSeries, coeff_rescale, mul_comm]

/-! ### The generators -/

/-- A symbol in a leg. -/
def leg (i : Fin n) : Sym →ₐ[ℚ] Pow n :=
  PiTensorProduct.singleAlgHom (R := ℚ) (A := fun _ : Fin n ↦ Sym) i

/-- `H` in a leg. -/
abbrev h (i : Fin n) : Pow n := leg i (freeH ())

/-- `E` in a leg. -/
abbrev gE (i : Fin n) : Quo n N := cst (leg i (freeE ()))

/-- `F` in a leg. -/
abbrev gF (i : Fin n) : Quo n N := cst (leg i (freeF ()))

/-- `K` in a leg. -/
abbrev gK (i : Fin n) : Quo n N := expQ ((1 / 2 : ℚ) • h i)

/-- `K⁻¹` in a leg. -/
abbrev gK' (i : Fin n) : Quo n N := expQ ((-1 / 2 : ℚ) • h i)

/-- The Cartan factor of two legs. -/
abbrev gD (i j : Fin n) : Quo n N := expQ ((1 / 4 : ℚ) • (h i * h j))

theorem commute_cst {i j : Fin n} (hij : i ≠ j) (x y : Sym) :
    Commute (cst (N := N) (leg i x)) (cst (leg j y)) :=
  (commute_singleAlgHom hij x y).map cst

theorem commute_h (i j : Fin n) : Commute (cst (N := N) (h i)) (cst (h j)) := by
  rcases eq_or_ne i j with rfl | hij
  · exact Commute.refl _
  · exact commute_cst hij _ _

theorem rel_leg {x y : Sym} {c : ℤ} (i : Fin n)
    (h : Rel scaling cartan (PowerSeries.C (x * y - y * x - (c : ℚ) • y))) :
    cst (N := N) (leg i x) * cst (leg i y) = cst (leg i y) * cst (leg i x) + (c : ℚ) • cst (leg i y)
        := by
  have := toQuo_rel (N := N) h i
  rw [legSeries, PowerSeries.mapAlgHom_apply, map_C, toQuo_C] at this
  simp only [RingHom.coe_coe, map_sub, map_mul, map_smul] at this
  rw [sub_sub, sub_eq_zero] at this
  exact this

theorem cst_h_mul_gE (i : Fin n) :
    cst (N := N) (h i) * gE i = gE i * cst (h i) + (2 : ℚ) • gE i := by
  have := rel_leg (N := N) (c := 2) i (x := freeH ()) (y := freeE ()) (Rel.H_E () ())
  simpa using this

theorem cst_h_mul_gF (i : Fin n) :
    cst (N := N) (h i) * gF i = gF i * cst (h i) + (-2 : ℚ) • gF i := by
  have := rel_leg (N := N) (c := -2) i (x := freeH ()) (y := freeF ())
    (by simpa [sub_eq_add_neg, ← neg_smul] using (Rel.H_F (a := cartan) (d := scaling) () ()))
  simpa using this

/-- Moving a symbol of weight `c` past `K` multiplies it by `exp (ℏ s c)`. -/
theorem exp_h_mul {i : Fin n} {x : Sym} {c : ℚ}
    (hx : cst (N := N) (h i) * cst (leg i x) = cst (leg i x) * cst (h i) + c • cst (leg i x))
    (s : ℚ) : expQ ((s) • h i) * cst (leg i x) =
      (QuantumGroup.formalExp (s * c) : PowerSeries ℚ) • (cst (leg i x) * expQ (N := N) (s • h i))
          := by
  rw [expQ_mul_cst (z := (s * c) • (1 : Pow n))
    (by simp only [map_add, map_smul, map_one, smul_mul_assoc, hx, smul_add, smul_smul, mul_add,
      mul_smul_comm, mul_one])
    (by simp only [map_smul, map_one]; exact ((Commute.one_left _).smul_left _).smul_right _),
    expQ_smul_one, mul_assoc, Algebra.smul_def]
  exact ((mul_assoc _ _ _).symm.trans (congrArg (· * _) (commute_scalar _ _).symm)).trans
    (mul_assoc _ _ _)

/-- Moving a symbol of weight `c` in the leg `i` past the Cartan factor of `i` and `j`. -/
theorem gD_mul {i j : Fin n} (hij : i ≠ j) {x : Sym} {c : ℚ}
    (hx : cst (N := N) (h i) * cst (leg i x) = cst (leg i x) * cst (h i) + c • cst (leg i x)) :
    gD i j * cst (leg i x) = cst (leg i x) * expQ ((c / 4) • h j) * gD (N := N) i j ∧
      gD j i * cst (leg i x) = cst (leg i x) * expQ ((c / 4) • h j) * gD (N := N) j i := by
  have hj : Commute (cst (N := N) (h j)) (cst (leg i x)) := commute_cst hij.symm _ _
  have e : cst (N := N) (h i * h j) * cst (leg i x) =
      cst (leg i x) * cst (h i * h j + c • h j) := by
    rw [map_add, map_mul, map_smul, mul_assoc, hj.eq, ← mul_assoc, hx, add_mul, mul_add,
      mul_assoc, smul_mul_assoc, mul_smul_comm]
  have hs : cst (N := N) (h j * h i) = cst (h i * h j) := by
    rw [map_mul, map_mul, (commute_h j i).eq]
  constructor
  · apply expQ_mul_cst
    · rw [map_smul, smul_mul_assoc, e, ← mul_smul_comm, ← map_smul, smul_add, smul_smul]
      ring_nf
    · simp only [map_smul, map_mul]
      exact (((commute_h j i).mul_right (commute_h j j)).smul_left _).smul_right _
  · apply expQ_mul_cst
    · rw [map_smul, hs, smul_mul_assoc, e, ← mul_smul_comm, ← map_smul, smul_add, smul_smul,
        map_add, map_add, map_smul, map_smul, map_smul, map_smul, hs]
      ring_nf
    · simp only [map_smul, map_mul]
      exact (((commute_h j j).mul_right (commute_h j i)).smul_left _).smul_right _

theorem gK_mul_gK' (i : Fin n) : gK (N := N) i * gK' i = 1 := by
  rw [← expQ_add (((commute_h i i).smul_left (1 / 2 : ℚ)).smul_right (-1 / 2 : ℚ) |> fun e ↦ by
    simpa only [map_smul] using e), ← add_smul]
  norm_num [expQ_zero]

theorem gK'_mul_gK (i : Fin n) : gK' (N := N) i * gK i = 1 := by
  rw [← expQ_add (((commute_h i i).smul_left (-1 / 2 : ℚ)).smul_right (1 / 2 : ℚ) |> fun e ↦ by
    simpa only [map_smul] using e), ← add_smul]
  norm_num [expQ_zero]

theorem commute_exp_h (s : ℚ) {i j : Fin n} (hij : i ≠ j) (y : Sym) :
    Commute (expQ (N := N) (s • h i)) (cst (leg j y)) :=
  commute_expQ (by simpa only [map_smul] using (commute_cst hij _ y).smul_left s)

theorem commute_gD {z : Quo n N} {i j : Fin n} (hi : Commute (cst (h i)) z)
    (hj : Commute (cst (h j)) z) : Commute (gD i j) z :=
  commute_expQ (by simpa only [map_smul, map_mul] using (hi.mul_left hj).smul_left (1 / 4 : ℚ))

theorem commute_h_exp (s : ℚ) (i l : Fin n) : Commute (cst (N := N) (h l)) (expQ (s • h i)) :=
  (commute_expQ (by simpa only [map_smul] using (commute_h i l).smul_left s)).symm

theorem commute_gD_exp (s : ℚ) (i j l : Fin n) :
    Commute (gD (N := N) i j) (expQ (s • h l)) :=
  commute_gD (commute_h_exp s l i) (commute_h_exp s l j)

theorem gD_mul_gE {i j : Fin n} (hij : i ≠ j) :
    gD (N := N) i j * gE i = gE i * gK j * gD i j ∧ gD (N := N) j i * gE i = gE i * gK j * gD j i :=
        by
  have := gD_mul hij (cst_h_mul_gE (N := N) i)
  rw [show (2 : ℚ) / 4 = 1 / 2 by norm_num] at this
  exact this

theorem gD_mul_gF {i j : Fin n} (hij : i ≠ j) :
    gD (N := N) i j * gF i = gF i * gK' j * gD i j ∧
      gD (N := N) j i * gF i = gF i * gK' j * gD j i := by
  have := gD_mul hij (cst_h_mul_gF (N := N) i)
  rw [show (-2 : ℚ) / 4 = -1 / 2 by norm_num] at this
  exact this

/-! ### The coefficients -/

/-- `q⁻²`. -/
abbrev p : PowerSeries ℚ := ↑(QuantumGroup.formalExp (-1 : ℚ))

/-- `q²`. -/
abbrev p' : PowerSeries ℚ := ↑(QuantumGroup.formalExp (1 : ℚ))

/-- `q - q⁻¹`. -/
def δ : PowerSeries ℚ := ↑(q scaling ()) - ↑(q scaling ())⁻¹

/-- The coefficient of `Fⁿ ⊗ Eⁿ`. -/
def coef : ℕ → PowerSeries ℚ
  | 0 => 1
  | n + 1 => δ * coef n * (geom p (n + 1))⁻¹

theorem p_mul_p' : p * p' = 1 := by
  show PowerSeries.rescale (-1 : ℚ) (exp ℚ) * PowerSeries.rescale (1 : ℚ) (exp ℚ) = 1
  rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel]
  simp

theorem p'_mul_p : p' * p = 1 := by rw [mul_comm, p_mul_p']

theorem constantCoeff_geom (m : ℕ) : constantCoeff (geom p m) = (m : ℚ) := by
  simp [geom, p, QuantumGroup.formalExp, ← coeff_zero_eq_constantCoeff_apply (φ := rescale _ _),
      coeff_rescale]

theorem isUnit_geom (m : ℕ) : IsUnit (geom p (m + 1)) :=
  isUnit_iff_constantCoeff.2 (by rw [constantCoeff_geom]; exact isUnit_iff_ne_zero.2 (by
      positivity))

theorem coef_succ (m : ℕ) : coef (m + 1) * geom p (m + 1) = δ * coef m := by
  rw [coef, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_geom]; positivity),
    mul_one]

theorem X_dvd_delta : X ∣ δ := by
  rw [X_dvd_iff]
  simp [δ, q, QuantumGroup.formalExp, ← coeff_zero_eq_constantCoeff_apply (φ := rescale _ _),
      coeff_rescale]

theorem X_pow_dvd_coef : ∀ m, X ^ m ∣ coef m
  | 0 => one_dvd _
  | m + 1 => by
    rw [pow_succ', coef]
    exact Dvd.dvd.mul_right (mul_dvd_mul X_dvd_delta (X_pow_dvd_coef m)) _

theorem smul_coef {m : ℕ} (h : N ≤ m) (x : Quo n N) : coef m • x = 0 := by
  obtain ⟨r, hr⟩ := (pow_dvd_pow X h).trans (X_pow_dvd_coef m)
  rw [hr, Algebra.smul_def, map_mul, map_pow]
  have : (algebraMap (PowerSeries ℚ) (Quo n N) X) ^ N = 0 := by
    show scalar X ^ N = 0
    simp [scalar, scalarSeries, ← map_pow, toQuo_X_pow]
  simp [this]

/-- The q-exponential modulo `ℏ ^ N`. -/
abbrev theta (w : Quo n N) : Quo n N := qexp coef (N + 1) w

/-- The series `∑ c m xᵐ`. -/
def thetaSeries (x : Pow n) : PowerSeries (Pow n) :=
  PowerSeries.mk fun i ↦ ∑ m ∈ range (i + 1), coeff i (coef m) • x ^ m

theorem coeff_thetaSeries {i M : ℕ} (hi : i < M) (x : Pow n) :
    coeff i (thetaSeries x) =
      coeff i (∑ m ∈ range M, scalarSeries (coef m) * PowerSeries.C (x ^ m)) := by
  simp only [thetaSeries, coeff_mk, map_sum, coeff_mul_C, scalarSeries, coeff_map,
    ← Algebra.smul_def]
  refine sum_subset (range_subset_range.2 hi) fun m _ hm ↦ ?_
  rw [X_pow_dvd_iff.1 (X_pow_dvd_coef m) i (by simpa using hm), zero_smul]

theorem extend_scalarSeries {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] PowerSeries B) (s : PowerSeries ℚ) :
    HAdic.extend φ (scalarSeries s) = scalarSeries s := by
  ext i
  rw [HAdic.coeff_extend, Finset.sum_eq_single (i, 0)]
  · simp only [scalarSeries, coeff_map, AlgHom.commutes, PowerSeries.algebraMap_apply, coeff_zero_C]
  · intro a ha hne
    have : a.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using mem_antidiagonal.1 ha) h)
    simp only [scalarSeries, coeff_map, AlgHom.commutes, PowerSeries.algebraMap_apply, coeff_C,
      if_neg this]
  · simp

theorem extend_C {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] PowerSeries B) (x : A) : HAdic.extend φ (PowerSeries.C x) = φ x := by
  ext i
  rw [HAdic.coeff_extend, Finset.sum_eq_single (0, i)]
  · simp
  · intro a ha hne
    have : a.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simpa [h] using mem_antidiagonal.1 ha))
    simp [coeff_C, this]
  · simp

theorem extend_X_pow {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] PowerSeries B) (j : ℕ) : HAdic.extend φ (X ^ j) = X ^ j := by
  have h := extend_scalarSeries φ (X ^ j)
  simp only [scalarSeries, map_pow, PowerSeries.map_X] at h ⊢
  exact h

theorem toQuo_extend_congr (φ : Pow m →ₐ[ℚ] PowerSeries (Pow n)) {u v : PowerSeries (Pow m)}
    (h : ∀ i < N, coeff i u = coeff i v) :
    toQuo (N := N) (HAdic.extend φ u) = toQuo (HAdic.extend φ v) := by
  have key : ∀ w : PowerSeries (Pow m), toQuo (N := N) (HAdic.extend φ w) =
      toQuo (HAdic.extend φ (∑ i ∈ range N, PowerSeries.C (coeff i w) * X ^ i)) := fun w ↦ by
    conv_lhs => rw [eq_trunc_add w N]
    rw [map_add, map_add, map_mul, map_mul, extend_X_pow, toQuo_X_pow, zero_mul, add_zero]
  rw [key u, key v, sum_congr rfl fun i hi ↦ by rw [h i (mem_range.1 hi)]]

theorem toQuo_extend_thetaSeries (φ : Pow m →ₐ[ℚ] PowerSeries (Pow n)) (x : Pow m) :
    toQuo (N := N) (HAdic.extend φ (thetaSeries x)) = theta (toQuo (φ x)) := by
  rw [toQuo_extend_congr φ fun i hi ↦ coeff_thetaSeries (M := N + 1) (by omega) x]
  simp [theta, qexp, extend_scalarSeries, extend_C, Algebra.smul_def]
  rfl

theorem toQuo_thetaSeries (x : Pow n) : toQuo (N := N) (thetaSeries x) = theta (cst x) := by
  rw [toQuo_congr fun i hi ↦ congrArg cst (coeff_thetaSeries (M := N + 1) (by omega) x)]
  simp [theta, qexp, Algebra.smul_def, toQuo_C]
  rfl

theorem semiconj_theta {a b D : Quo n N} (h : a * D = D * b) : theta a * D = D * theta b := by
  have : ∀ j, a ^ j * D = D * b ^ j := fun j ↦ (SemiconjBy.pow_right (a := D) h.symm j).symm
  simp only [theta, qexp, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, this]

theorem theta_add {x y : Quo n N} (h : y * x = p • (x * y)) :
    theta (x + y) = theta x * theta y :=
  RankOneQExponential.qexp_add coef_succ rfl isUnit_geom
    (fun _ hm z ↦ smul_coef (by omega) z) h

/-! ### The relations and the comultiplication -/

theorem X_mul_divX {A : Type*} [Ring A] {u : PowerSeries A} (h : coeff 0 u = 0) :
    X * divX u = u := by
  ext i
  rcases i with _ | i
  · rw [coeff_zero_X_mul, h]
  · simp [coeff_succ_X_mul, divX]

theorem delta_mul_kRatio (x : Sym) :
    scalarSeries δ * kRatio scaling () x = kSeries scaling () x - kSeries scaling () (-x) := by
  have hδ : δ = X * divX δ := (X_mul_divX (by
    rw [coeff_zero_eq_constantCoeff_apply]; exact X_dvd_iff.1 X_dvd_delta)).symm
  have h1 : constantCoeff (divX δ) = ((1 : ℚˣ) : ℚ) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [-coeff_zero_eq_constantCoeff, divX, δ, q, QuantumGroup.formalExp, coeff_rescale, half]
    norm_num
  conv_lhs => rw [hδ]
  rw [kRatio, map_mul, mul_assoc, ← mul_assoc (scalarSeries (divX δ)), ← map_mul]
  erw [PowerSeries.mul_invOfUnit _ _ h1]
  rw [map_one, one_mul]
  rw [scalarSeries, PowerSeries.map_X, X_mul_divX]
  simp [-coeff_zero_eq_constantCoeff, kSeries, coeff_exp]

theorem mapAlgHom_expSeries {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x : A) : mapAlgHom φ (expSeries (k := ℚ) x) = expSeries (k := ℚ) (φ x) := by
  ext i
  simp [mapAlgHom_apply, coeff_exp]

theorem mapAlgHom_thetaSeries (φ : Pow m →ₐ[ℚ] Pow n) (x : Pow m) :
    mapAlgHom φ (thetaSeries x) = thetaSeries (φ x) := by
  ext i
  simp [mapAlgHom_apply, thetaSeries]

theorem legSeries_kSeries (i : Fin n) :
    toQuo (N := N) (legSeries i (kSeries scaling () (freeH ()))) = gK i ∧
      toQuo (N := N) (legSeries i (kSeries scaling () (-freeH ()))) = gK' i := by
  simp only [legSeries, kSeries, mapAlgHom_expSeries, expQ, h, leg, map_smul, map_neg, half,
    Units.val_one, mul_one, Algebra.algebraMap_self, RingHom.id_apply, true_and]
  congr 2
  module

theorem legSeries_C (i : Fin n) (x : Sym) :
    legSeries i (PowerSeries.C x) = PowerSeries.C (leg i x) := by
  simp [legSeries, mapAlgHom_apply, leg]

theorem commutator_EF (i : Fin n) :
    δ • (gE (N := N) i * gF i - gF i * gE i) = gK i - gK' i := by
  have := toQuo_rel (N := N) (Rel.E_F (a := cartan) (d := scaling) () ()) i
  rw [if_pos rfl, map_sub, map_sub, sub_eq_zero, legSeries_C, toQuo_C] at this
  simp only [map_sub, map_mul] at this
  have e : legSeries i (scalarSeries δ) = (scalarSeries δ : PowerSeries (Pow n)) := by
    ext j
    simp [legSeries, scalarSeries, mapAlgHom_apply]
  rw [this, smul_toQuo, ← (legSeries_kSeries i).1, ← (legSeries_kSeries i).2, ← map_sub, ← map_sub,
    ← delta_mul_kRatio, map_mul (legSeries i), e]

theorem commutator_FE (i : Fin n) :
    δ • (gF (N := N) i * gE i - gE i * gF i) = gK' i - gK i := by
  rw [← neg_sub (gE i * gF i), smul_neg, commutator_EF, neg_sub]

theorem smul_p_p' (x : Quo n N) : p • p' • x = x ∧ p' • p • x = x := by
  simp [smul_smul, p_mul_p', p'_mul_p]

theorem gK_mul_gF (i : Fin n) :
    gK i * gF i = p • (gF i * gK (N := N) i) ∧ gK' i * gF i = p' • (gF i * gK' (N := N) i) := by
  have e := exp_h_mul (cst_h_mul_gF (N := N) i)
  refine ⟨(e (1 / 2)).trans ?_, (e (-1 / 2)).trans ?_⟩ <;> norm_num [p, p', gK, gK', gE, gF]

theorem gK_mul_gE (i : Fin n) :
    gK i * gE i = p' • (gE i * gK (N := N) i) ∧ gK' i * gE i = p • (gE i * gK' (N := N) i) := by
  have e := exp_h_mul (cst_h_mul_gE (N := N) i)
  refine ⟨(e (1 / 2)).trans ?_, (e (-1 / 2)).trans ?_⟩ <;> norm_num [p, p', gK, gK', gE, gF]

theorem placeLegs_leg (σ : Fin m ↪ Fin n) (i : Fin m) (x : Sym) :
    placeLegs σ (leg i x) = leg (σ i) x := by
  simp [-PiTensorProduct.singleAlgHom_apply, placeLegs, leg]

theorem mapAlgHom_legSeries (σ : Fin m ↪ Fin n) (i : Fin m) (u : PowerSeries Sym) :
    mapAlgHom (placeLegs (k := ℚ) σ) (legSeries i u) = legSeries (σ i) u := by
  ext j
  simp only [legSeries, mapAlgHom_apply, coeff_map]
  exact placeLegs_leg σ i _

theorem comul_freeH : comul scaling (freeH ()) = PowerSeries.C (h (0 : Fin 2) + h 1) := by
  simp [comul, freeH, legSeries_C, h]

theorem comul_freeF : comul scaling (freeF ()) =
    legSeries 0 (PowerSeries.C (freeF ())) * legSeries 1 (kSeries scaling () (-freeH ())) +
      legSeries 1 (PowerSeries.C (freeF ())) :=
  FreeAlgebra.lift_ι_apply _ _

theorem comul_freeE : comul scaling (freeE ()) =
    legSeries 0 (PowerSeries.C (freeE ())) +
      legSeries 0 (kSeries scaling () (freeH ())) * legSeries 1 (PowerSeries.C (freeE ())) :=
  FreeAlgebra.lift_ι_apply _ _

theorem toQuo_comul_F (σ : Fin 2 ↪ Fin n) :
    toQuo (N := N) (mapAlgHom (placeLegs σ) (comul scaling (freeF ()))) =
      gF (σ 0) * gK' (σ 1) + gF (σ 1) := by
  rw [comul_freeF, map_add, map_mul, mapAlgHom_legSeries, mapAlgHom_legSeries, mapAlgHom_legSeries,
    map_add, map_mul, legSeries_C, legSeries_C, (legSeries_kSeries _).2]
  rfl

theorem toQuo_comul_E (σ : Fin 2 ↪ Fin n) :
    toQuo (N := N) (mapAlgHom (placeLegs σ) (comul scaling (freeE ()))) =
      gE (σ 0) + gK (σ 0) * gE (σ 1) := by
  rw [comul_freeE, map_add, map_mul, mapAlgHom_legSeries, mapAlgHom_legSeries, mapAlgHom_legSeries,
    map_add, map_mul, legSeries_C, legSeries_C, (legSeries_kSeries _).1]
  rfl

/-! ### The R-matrix -/

/-- The universal R-matrix. -/
def rMatrix : PowerSeries (Pow 2) :=
  expSeries (k := ℚ) ((1 / 4 : ℚ) • (h 0 * h 1)) * thetaSeries (leg 0 (freeF ()) * leg 1 (freeE ()))

theorem toQuo_rMatrix :
    toQuo (N := N) rMatrix = gD 0 1 * theta (gF 0 * gE 1) := by
  rw [rMatrix, map_mul, toQuo_thetaSeries, map_mul]
  rfl

theorem toQuo_placeLegs_rMatrix (σ : Fin 2 ↪ Fin n) :
    toQuo (N := N) (mapAlgHom (placeLegs σ) rMatrix) =
      gD (σ 0) (σ 1) * theta (gF (σ 0) * gE (σ 1)) := by
  rw [rMatrix, map_mul, mapAlgHom_expSeries, mapAlgHom_thetaSeries, map_smul, map_mul (placeLegs σ),
    map_mul (placeLegs σ), placeLegs_leg, placeLegs_leg, placeLegs_leg, placeLegs_leg, map_mul,
    toQuo_thetaSeries, map_mul]
  rfl

theorem intertwine_F :
    (gF 1 * gK' 0 + gF 0) * (gD 0 1 * theta (gF (0 : Fin 2) * gE 1)) =
      gD 0 1 * theta (gF 0 * gE 1) * (gF 0 * gK' 1 + gF (N := N) 1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have key := RankOneQExponential.qexp_intertwine (c := coef) (N := N + 1) (δ := δ) coef_succ
    isUnit_geom (hN := smul_coef (N := N) (by omega) _) p_mul_p'
    (X := gF (0 : Fin 2)) (Y := gE 1) (Z := gF (N := N) 1) (L := gK' 1) (L' := gK 1)
    (commute_cst h01 _ _) (commute_cst h01 _ _) (commute_exp_h _ h01.symm _).symm
    (gK_mul_gE 1).2 (gK_mul_gE 1).1 (commutator_FE 1)
  have h1 : gD (0 : Fin 2) 1 * gF (N := N) 1 = gF 1 * gK' 0 * gD 0 1 := (gD_mul_gF h01.symm).2
  have h0 : gD (0 : Fin 2) 1 * (gF 0 * gK 1) = gF (N := N) 0 * gD 0 1 := by
    rw [← mul_assoc, (gD_mul_gF h01).1, mul_assoc (gF 0 * gK' 1), (commute_gD_exp _ 0 1 1).eq,
      ← mul_assoc, mul_assoc (gF 0), gK'_mul_gK, mul_one]
  rw [← mul_assoc, add_mul, ← h1, ← h0, ← mul_add, mul_assoc, key, ← mul_assoc, mul_assoc]

open MulOpposite in
theorem intertwine_E :
    (gE 1 + gK 1 * gE 0) * (gD 0 1 * theta (gF (0 : Fin 2) * gE 1)) =
      gD 0 1 * theta (gF 0 * gE 1) * (gE 0 + gK 0 * gE (N := N) 1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hw : op (theta (gF (N := N) (0 : Fin 2) * gE 1)) =
      qexp coef (N + 1) (op (gE (N := N) (1 : Fin 2)) * op (gF 0)) := by
    simp [theta, qexp, ← op_mul]
  have key := RankOneQExponential.qexp_intertwine (c := coef) (N := N + 1) (δ := δ)
    (R := (Quo 2 N)ᵐᵒᵖ) coef_succ
    isUnit_geom (hN := MulOpposite.unop_injective (smul_coef (N := N) (by omega) _))
    p_mul_p' (X := op (gE 1)) (Y := op (gF 0)) (Z := op (gE 0)) (L := op (gK' 0)) (L' := op (gK 0))
    (commute_cst h01 _ _).symm.op (commute_cst h01.symm _ _).op
    (commute_exp_h _ h01 _).symm.op
    (by rw [← op_mul, ← op_mul, ← op_smul, (gK_mul_gF 0).2, (smul_p_p' _).1])
    (by rw [← op_mul, ← op_mul, ← op_smul, (gK_mul_gF 0).1, (smul_p_p' _).2])
    (by rw [← op_mul, ← op_mul, ← op_sub, ← op_smul, commutator_FE, op_sub])
  rw [← hw, ← op_mul, ← op_mul, ← op_add, ← op_add, ← op_mul, ← op_mul, op_inj] at key
  have h0 : gD (0 : Fin 2) 1 * gE (N := N) 0 = gK 1 * gE 0 * gD 0 1 := by
    rw [(gD_mul_gE h01).1, (commute_exp_h _ h01.symm _).eq]
  have h1 : gD (0 : Fin 2) 1 * (gK' 0 * gE 1) = gE (N := N) 1 * gD 0 1 := by
    rw [(commute_exp_h _ h01 _).eq, ← mul_assoc, (gD_mul_gE h01.symm).2, mul_assoc (gE 1 * gK 0),
      (commute_gD_exp _ 0 1 0).eq, ← mul_assoc, mul_assoc (gE 1), gK_mul_gK', mul_one]
  rw [← mul_assoc, add_comm (gE 1), add_mul, ← h0, ← h1, ← mul_add, mul_assoc, mul_assoc, key,
    add_comm (gK' 0 * gE 1)]

theorem flip_comul_mul (x : Sym) :
    toQuo (N := N) (HAdic.flip (comul scaling x)) * toQuo rMatrix =
      toQuo rMatrix * toQuo (comul scaling x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    simp only [AlgHom.commutes, toQuo_rMatrix]
    exact Algebra.commutes r _
  | mul a b ha hb => simp only [map_mul]; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | grade1 u =>
    rw [toQuo_rMatrix]
    obtain ⟨⟩ | ⟨⟩ | ⟨⟩ := u
    · show toQuo (HAdic.flip (comul scaling (freeH ()))) * _ = _ * toQuo (comul scaling (freeH ()))
      rw [comul_freeH]
      simp only [HAdic.flip, mapAlgHom_apply, map_C, RingHom.coe_coe,
        placeLegs_leg, Function.Embedding.coeFn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, toQuo_C, map_add]
      rw [add_comm (cst (h 1))]
      have hw : Commute (gF (0 : Fin 2) * gE 1) (cst (h 0) + cst (N := N) (h 1)) := by
        have a : cst (N := N) (h (1 : Fin 2)) * gF 0 = gF 0 * cst (h 1) := (commute_cst (by decide)
            _ _).eq
        have b : cst (N := N) (h (0 : Fin 2)) * gE 1 = gE 1 * cst (h 0) := (commute_cst (by decide)
            _ _).eq
        show _ = _
        rw [add_mul, ← mul_assoc, ← mul_assoc, cst_h_mul_gF, a, add_mul, mul_assoc (gF 0) (cst (h
            0)),
          b, mul_assoc (gF 0) (cst (h 1)), cst_h_mul_gE, mul_add, mul_add, mul_smul_comm,
          smul_mul_assoc, ← mul_assoc, ← mul_assoc, neg_smul]
        abel
      refine ((Commute.mul_left (commute_gD ?_ ?_) ?_).symm).eq
      · exact (Commute.refl _).add_right (commute_h 0 1)
      · exact (commute_h 1 0).add_right (Commute.refl _)
      · exact Commute.sum_left _ _ _ fun j _ ↦ (hw.pow_left j).smul_left _
    · show toQuo (HAdic.flip (comul scaling (freeE ()))) * _ = _ * toQuo (comul scaling (freeE ()))
      rw [HAdic.flip, toQuo_comul_E, comul_freeE]
      simp only [map_add, map_mul, (legSeries_kSeries _).1, legSeries_C, toQuo_C,
        Function.Embedding.coeFn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact intertwine_E
    · show toQuo (HAdic.flip (comul scaling (freeF ()))) * _ = _ * toQuo (comul scaling (freeF ()))
      rw [HAdic.flip, toQuo_comul_F, comul_freeF]
      simp only [map_add, map_mul, (legSeries_kSeries _).2, legSeries_C, toQuo_C,
        Function.Embedding.coeFn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact intertwine_F

theorem extend_expSeries (φ : Pow m →ₐ[ℚ] PowerSeries (Pow n)) {x : Pow m} {y : Pow n}
    (hx : φ x = PowerSeries.C y) :
    HAdic.extend φ (expSeries (k := ℚ) x) = expSeries (k := ℚ) y := by
  ext i
  rw [HAdic.coeff_extend, Finset.sum_eq_single (i, 0)]
  · simp only [coeff_exp, map_smul, map_pow, hx]
    rw [← map_pow, coeff_smul, coeff_zero_C]
  · intro a ha hne
    have : a.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using mem_antidiagonal.1 ha) h)
    simp only [coeff_exp, map_smul, map_pow, hx]
    rw [← map_pow, coeff_smul, coeff_C, if_neg this, smul_zero]
  · simp

/-- The embedding of two legs in three. -/
abbrev legs (i j : Fin 3) (hij : i ≠ j := by decide) : Fin 2 ↪ Fin 3 :=
  ⟨![i, j], fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hij, hij.symm]⟩

theorem comulFirst_leg (x : Sym) :
    comulFirst (comul scaling) (leg 0 x) = mapAlgHom (placeLegs (legs 0 1)) (comul scaling x) ∧
      comulFirst (comul scaling) (leg 1 x) = legSeries 2 (PowerSeries.C x) :=
  ⟨tensorPowerLift_single _ _ 0 x, tensorPowerLift_single _ _ 1 x⟩

theorem comulSecond_leg (x : Sym) :
    comulSecond (comul scaling) (leg 0 x) = legSeries 0 (PowerSeries.C x) ∧
      comulSecond (comul scaling) (leg 1 x) = mapAlgHom (placeLegs (legs 1 2)) (comul scaling x) :=
  ⟨tensorPowerLift_single _ _ 0 x, tensorPowerLift_single _ _ 1 x⟩

theorem mapAlgHom_C (φ : Pow m →ₐ[ℚ] Pow n) (x : Pow m) :
    mapAlgHom φ (PowerSeries.C x) = PowerSeries.C (φ x) := by
  simp [mapAlgHom_apply]

theorem smul_C (c : ℚ) (x : Pow n) : c • PowerSeries.C x = PowerSeries.C (c • x) :=
  (map_smul (constSeries ℚ (Pow n)) c x).symm

theorem comul_first :
    HAdic.extend (comulFirst (comul scaling)) rMatrix -
      HAdic.leg13 rMatrix * HAdic.leg23 rMatrix ∈ relationIdeal scaling cartan 3 := by
  refine mem_relationIdeal fun N ↦ ?_
  have hp : comulFirst (comul scaling) ((1 / 4 : ℚ) • (h (0 : Fin 2) * h 1)) =
      PowerSeries.C ((1 / 4 : ℚ) • (h (0 : Fin 3) * h 2) + (1 / 4 : ℚ) • (h 1 * h 2)) := by
    rw [map_smul, map_mul, (comulFirst_leg _).1, (comulFirst_leg _).2, comul_freeH, mapAlgHom_C,
      legSeries_C, map_add, placeLegs_leg, placeLegs_leg, ← map_mul, smul_C, add_mul, smul_add]
    rfl
  have hw : toQuo (N := N) (comulFirst (comul scaling) (leg (0 : Fin 2) (freeF ()) * leg 1 (freeE
      ()))) =
      gF 0 * gK' 1 * gE 2 + gF (1 : Fin 3) * gE 2 := by
    rw [map_mul, map_mul, (comulFirst_leg _).1, (comulFirst_leg _).2, toQuo_comul_F, legSeries_C,
      toQuo_C, add_mul]
    rfl
  have hyx : gF (1 : Fin 3) * gE 2 * (gF 0 * gK' 1 * gE (N := N) 2) =
      p • (gF 0 * gK' 1 * gE 2 * (gF 1 * gE 2)) := by
    rw [mul_assoc (gF 1), ← mul_assoc (gE 2), ((commute_cst (by decide) _ _).mul_right
      (commute_exp_h _ (by decide) _).symm).eq, mul_assoc (gF 0 * gK' 1), ← mul_assoc (gF 1),
      ← mul_assoc (gF 1), (commute_cst (i := (1 : Fin 3)) (j := 0) (by decide) _ _).eq,
      mul_assoc (gF 0) (gF 1) (gK' 1), mul_assoc (gF 0 * gK' 1) (gE 2) (gF 1 * gE 2),
      ← mul_assoc (gE 2) (gF 1), (commute_cst (i := (2 : Fin 3)) (j := 1) (by decide) _ _).eq,
      mul_assoc (gF 1) (gE 2), ← mul_assoc (gF 0 * gK' 1), mul_assoc (gF 0) (gK' 1) (gF 1),
      (gK_mul_gF 1).2, mul_smul_comm, smul_mul_assoc, (smul_p_p' _).1]
  have hswap : gF (0 : Fin 3) * gE 2 * gD 1 2 = gD 1 2 * (gF 0 * gK' 1 * gE (N := N) 2) := by
    have hE : Commute (gD (N := N) (1 : Fin 3) 2) (gF 0) :=
      commute_gD (commute_cst (by decide) _ _) (commute_cst (by decide) _ _)
    have hF : gD (1 : Fin 3) 2 * (gK' 1 * gE (N := N) 2) = gE 2 * gD 1 2 := by
      rw [(commute_exp_h _ (by decide) _).eq, ← mul_assoc,
        (gD_mul_gE (i := (2 : Fin 3)) (j := 1) (by decide)).2, mul_assoc (gE 2 * gK 1),
        (commute_gD_exp _ 1 2 1).eq, ← mul_assoc, mul_assoc (gE 2), gK_mul_gK', mul_one]
    rw [mul_assoc (gF 0) (gK' 1), ← mul_assoc, hE.eq, mul_assoc (gF 0) (gD 1 2), hF, mul_assoc]
  rw [rMatrix, map_mul, map_mul, extend_expSeries _ hp, ← rMatrix, toQuo_extend_thetaSeries, hw,
    theta_add hyx, map_mul]
  show expQ _ * _ = toQuo (mapAlgHom (placeLegs (legs 0 2)) rMatrix) *
    toQuo (mapAlgHom (placeLegs (legs 1 2)) rMatrix)
  rw [toQuo_placeLegs_rMatrix, toQuo_placeLegs_rMatrix, expQ_add (by
    simp only [map_smul, map_mul]
    exact ((((commute_h 0 1).mul_right (commute_h 0 2)).mul_left
      ((commute_h 2 1).mul_right (commute_h 2 2))).smul_left _).smul_right _)]
  show gD 0 2 * gD 1 2 * _ = gD (0 : Fin 3) 2 * theta (gF 0 * gE 2) * (gD 1 2 * theta (gF 1 * gE 2))
  rw [mul_assoc (gD 0 2), mul_assoc (gD 0 2), ← mul_assoc (theta (gF 0 * gE 2)), semiconj_theta
      hswap]
  simp only [mul_assoc]

theorem comul_second :
    HAdic.extend (comulSecond (comul scaling)) rMatrix -
      HAdic.leg13 rMatrix * HAdic.leg12 rMatrix ∈ relationIdeal scaling cartan 3 := by
  refine mem_relationIdeal fun N ↦ ?_
  have hp : comulSecond (comul scaling) ((1 / 4 : ℚ) • (h (0 : Fin 2) * h 1)) =
      PowerSeries.C ((1 / 4 : ℚ) • (h (0 : Fin 3) * h 2) + (1 / 4 : ℚ) • (h 0 * h 1)) := by
    rw [map_smul, map_mul, (comulSecond_leg _).1, (comulSecond_leg _).2, comul_freeH, mapAlgHom_C,
      legSeries_C, map_add, placeLegs_leg, placeLegs_leg, ← map_mul, smul_C, mul_add, smul_add,
      add_comm]
    rfl
  have hw : toQuo (N := N) (comulSecond (comul scaling) (leg (0 : Fin 2) (freeF ()) * leg 1 (freeE
      ()))) =
      gF 0 * (gK 1 * gE 2) + gF (0 : Fin 3) * gE 1 := by
    rw [map_mul, map_mul, (comulSecond_leg _).1, (comulSecond_leg _).2, toQuo_comul_E, legSeries_C,
      toQuo_C, mul_add, add_comm]
    rfl
  have hyx : gF (0 : Fin 3) * gE 1 * (gF 0 * (gK 1 * gE (N := N) 2)) =
      p • (gF 0 * (gK 1 * gE 2) * (gF 0 * gE 1)) := by
    rw [mul_assoc (gF 0), mul_assoc (gF 0) (gK 1 * gE 2), ← mul_assoc (gE 1),
      (commute_cst (i := (1 : Fin 3)) (j := 0) (by decide) _ _).eq, ← mul_assoc (gK 1 * gE 2),
      ((commute_exp_h _ (by decide) _).mul_left
        (commute_cst (i := (2 : Fin 3)) (j := 0) (by decide) _ _)).eq,
      mul_assoc (gF 0) (gE 1), mul_assoc (gF 0) (gK 1 * gE 2), mul_assoc (gK 1) (gE 2),
      (commute_cst (i := (2 : Fin 3)) (j := 1) (by decide) _ _).eq, ← mul_assoc (gK 1) (gE 1),
      (gK_mul_gE 1).1, smul_mul_assoc, mul_smul_comm, mul_smul_comm, (smul_p_p' _).1,
      mul_assoc (gE 1)]
  have hswap : gF (0 : Fin 3) * gE 2 * gD 0 1 = gD 0 1 * (gF 0 * (gK 1 * gE (N := N) 2)) := by
    have hF : Commute (gD (N := N) (0 : Fin 3) 1) (gE 2) :=
      commute_gD (commute_cst (by decide) _ _) (commute_cst (by decide) _ _)
    have hE : gD (0 : Fin 3) 1 * (gF 0 * gK 1) = gF (N := N) 0 * gD 0 1 := by
      rw [← mul_assoc, (gD_mul_gF (i := (0 : Fin 3)) (j := 1) (by decide)).1,
        mul_assoc (gF 0 * gK' 1), (commute_gD_exp _ 0 1 1).eq, ← mul_assoc, mul_assoc (gF 0),
        gK'_mul_gK, mul_one]
    rw [← mul_assoc (gF 0) (gK 1), ← mul_assoc, hE, mul_assoc, mul_assoc, hF.eq]
  rw [rMatrix, map_mul, map_mul, extend_expSeries _ hp, ← rMatrix, toQuo_extend_thetaSeries, hw,
    theta_add hyx, map_mul]
  show expQ _ * _ = toQuo (mapAlgHom (placeLegs (legs 0 2)) rMatrix) *
    toQuo (mapAlgHom (placeLegs (legs 0 1)) rMatrix)
  rw [toQuo_placeLegs_rMatrix, toQuo_placeLegs_rMatrix, expQ_add (by
    simp only [map_smul, map_mul]
    exact ((((commute_h 0 0).mul_right (commute_h 0 1)).mul_left
      ((commute_h 2 0).mul_right (commute_h 2 1))).smul_left _).smul_right _)]
  show gD 0 2 * gD 0 1 * _ = gD (0 : Fin 3) 2 * theta (gF 0 * gE 2) * (gD 0 1 * theta (gF 0 * gE 1))
  rw [mul_assoc (gD 0 2), mul_assoc (gD 0 2), ← mul_assoc (theta (gF 0 * gE 2)), semiconj_theta
      hswap]
  simp only [mul_assoc]

theorem constantCoeff_thetaSeries (x : Pow n) : constantCoeff (thetaSeries x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [-coeff_zero_eq_constantCoeff, thetaSeries, coef]

/-- The R-matrix satisfies the axioms of a universal R-matrix. -/
theorem isUniversalRMatrix_rMatrix :
    HAdic.IsUniversalRMatrix (relationIdeal scaling cartan) (comul scaling) rMatrix := by
    refine ⟨?_, fun x ↦ mem_relationIdeal fun N ↦ ?_, comul_first, comul_second⟩
    · let T := thetaSeries (leg 0 (freeF ()) * leg (1 : Fin 2) (freeE ()))
      let e := (1 / 4 : ℚ) • (h (0 : Fin 2) * h 1)
      have hexp : ∀ z : Pow 2, expSeries (k := ℚ) z = Canon.FiniteType.WKnot.expSeries z := fun z ↦
          by
        ext i; simp [coeff_exp, Canon.FiniteType.WKnot.coeff_expSeries]
      have h₁ : expSeries (k := ℚ) e * expSeries (k := ℚ) (-e) = 1 := by
        rw [hexp, hexp, ← Canon.FiniteType.WKnot.expSeries_add (Commute.refl e).neg_right,
          add_neg_cancel, Canon.FiniteType.WKnot.expSeries_zero]
      have h₂ : expSeries (k := ℚ) (-e) * expSeries (k := ℚ) e = 1 := by
        rw [hexp, hexp, ← Canon.FiniteType.WKnot.expSeries_add (Commute.refl e).neg_left,
          neg_add_cancel, Canon.FiniteType.WKnot.expSeries_zero]
      refine ⟨PowerSeries.invOfUnit T 1 * expSeries (k := ℚ) (-e), ?_, ?_⟩
      · rw [rMatrix, mul_assoc, ← mul_assoc T, PowerSeries.mul_invOfUnit T 1
          (constantCoeff_thetaSeries _), one_mul, h₁, sub_self]
        exact zero_mem _
      · rw [rMatrix, mul_assoc, ← mul_assoc (expSeries (k := ℚ) (-e)), h₂, one_mul,
          PowerSeries.invOfUnit_mul T 1 (constantCoeff_thetaSeries _), sub_self]
        exact zero_mem _
    · rw [map_mul, map_mul, flip_comul_mul]
/-! ### The quasi-R-matrix -/

/-- The coefficient `(-1)ⁿ q^(-n (n-1)/2) (q - q⁻¹)ⁿ / [n]!` of `Fⁿ ⊗ Eⁿ` in the
quasi-R-matrix. -/
def coef' (m : ℕ) : PowerSeries ℚ :=
  (-1) ^ m * ((q scaling () ^ (-(m.choose 2 : ℤ)) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
    invFactorial scaling () m *
    ((q scaling () : PowerSeries ℚ) - (((q scaling ())⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) ^ m

theorem coef'_zero : coef' 0 = 1 := by
  simp [coef', invFactorial, qFactorial]

theorem q_mul_q : (q scaling () : PowerSeries ℚ) * q scaling () = p' := by
  simp only [q, half, p', QuantumGroup.formalExp, Units.val_one, mul_one, Algebra.algebraMap_self,
    RingHom.id_apply, exp_mul_exp_eq_exp_add]
  norm_num

theorem q_pow_mul_qInt (m : ℕ) :
    (q scaling () : PowerSeries ℚ) ^ m * qInt (q scaling ()) (m + 1 : ℕ) = geom p' (m + 1) := by
  rw [qInt, if_pos (Int.natCast_nonneg _), Int.natAbs_natCast, qNat, mul_sum, geom,
    ← Finset.sum_range_reflect]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [← q_mul_q, ← pow_two, ← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← Units.val_pow_eq_pow_val]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast (q scaling ()) (2 * j), ← zpow_add]
  congr 1
  push_cast [Nat.sub_sub, show 1 + j ≤ m + 1 by omega]
  omega

theorem constantCoeff_q : constantCoeff (q scaling () : PowerSeries ℚ) = 1 := by
  simp [q, QuantumGroup.formalExp, ← coeff_zero_eq_constantCoeff_apply (φ := rescale _ _),
    coeff_rescale]

theorem isUnit_qInt (m : ℕ) : IsUnit (qInt (q scaling ()) (m + 1 : ℕ)) := by
  refine isUnit_of_mul_isUnit_right (x := (q scaling () : PowerSeries ℚ) ^ m) ?_
  rw [q_pow_mul_qInt]
  refine isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_)
  simp [geom, ← q_mul_q, constantCoeff_q]
  positivity

theorem coef'_succ (m : ℕ) : coef' (m + 1) * geom p' (m + 1) = -δ * coef' m := by
  have hf : IsUnit (qFactorial (q scaling ()) m) :=
    IsUnit.prod_iff.2 fun j _ ↦ isUnit_qInt j
  have hi : invFactorial scaling () (m + 1) * qInt (q scaling ()) (m + 1 : ℕ) =
      invFactorial scaling () m := by
    have hs : qFactorial (q scaling ()) (m + 1) =
        qFactorial (q scaling ()) m * qInt (q scaling ()) (m + 1 : ℕ) := prod_range_succ _ m
    rw [invFactorial, invFactorial, hs, Ring.mul_inverse_rev, mul_comm _ (Ring.inverse _),
      mul_assoc, Ring.inverse_mul_cancel _ (isUnit_qInt m), mul_one]
  have hc : ((q scaling () ^ (-((m + 1).choose 2 : ℤ)) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
      (q scaling () : PowerSeries ℚ) ^ m =
        ((q scaling () ^ (-(m.choose 2 : ℤ)) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      Nat.choose_succ_succ, Nat.choose_one_right]
    congr 2
    push_cast
    ring
  simp only [coef', ← q_pow_mul_qInt]
  rw [← hi, ← hc, δ, pow_succ, pow_succ]
  ring

theorem X_pow_dvd_coef' (m : ℕ) : X ^ m ∣ coef' m :=
  (pow_dvd_pow_of_dvd X_dvd_delta m).mul_left _

/-- The coefficients of the q-exponential and of its inverse. -/
theorem sum_coef_mul_coef' (j : ℕ) :
    ∑ a ∈ antidiagonal (j + 1), coef a.1 * coef' a.2 = 0 := by
  have key : ∀ j, (∑ a ∈ antidiagonal (j + 1), coef a.1 * coef' a.2) * geom p (j + 1) =
      δ * (1 - p ^ j) * ∑ a ∈ antidiagonal j, coef a.1 * coef' a.2 := fun j ↦ by
    have hgeom : ∀ a ∈ antidiagonal (j + 1), coef a.1 * coef' a.2 * geom p (j + 1) =
        coef a.1 * geom p a.1 * coef' a.2 + coef a.1 * (p ^ a.1 * geom p a.2 * coef' a.2) := by
      intro a ha
      rw [← mem_antidiagonal.1 ha, RankOneQExponential.geom_add]
      ring
    rw [sum_mul, sum_congr rfl hgeom, sum_add_distrib]
    have h₁ : ∑ a ∈ antidiagonal (j + 1), coef a.1 * geom p a.1 * coef' a.2 =
        δ * ∑ a ∈ antidiagonal j, coef a.1 * coef' a.2 := by
      rw [Nat.antidiagonal_succ, sum_cons, sum_map, mul_sum]
      simp only [show geom p 0 = 0 from sum_range_zero _, mul_zero, zero_mul, zero_add]
      refine sum_congr rfl fun a _ ↦ ?_
      have := coef_succ a.1
      simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
        Function.Embedding.refl_apply, Prod.map_fst, Prod.map_snd, Nat.succ_eq_add_one]
      linear_combination coef' a.2 * this
    have h₂ : ∑ a ∈ antidiagonal (j + 1), coef a.1 * (p ^ a.1 * geom p a.2 * coef' a.2) =
        -(δ * p ^ j) * ∑ a ∈ antidiagonal j, coef a.1 * coef' a.2 := by
      rw [Nat.antidiagonal_succ', sum_cons, sum_map, mul_sum]
      simp only [show geom p 0 = 0 from sum_range_zero _, mul_zero, zero_mul, zero_add]
      refine sum_congr rfl fun a ha ↦ ?_
      have := coef'_succ a.2
      have hg : geom p (a.2 + 1) = p ^ a.2 * geom p' (a.2 + 1) :=
        RankOneQExponential.geom_inv p'_mul_p a.2
      simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
        Function.Embedding.refl_apply, Prod.map_fst, Prod.map_snd, Nat.succ_eq_add_one]
      rw [← mem_antidiagonal.1 ha, pow_add]
      linear_combination coef a.1 * p ^ a.1 * p ^ a.2 * this +
        coef a.1 * p ^ a.1 * coef' (a.2 + 1) * hg
    rw [h₁, h₂]
    ring
  induction j with
  | zero => exact (isUnit_geom 0).mul_left_eq_zero.1 (by rw [key 0]; simp)
  | succ i ih => exact (isUnit_geom (i + 1)).mul_left_eq_zero.1 (by rw [key (i + 1), ih, mul_zero])

theorem theta_mul_qexp_coef' (w : Quo n N) : theta w * qexp coef' (N + 1) w = 1 := by
  have hl : theta w * qexp coef' (N + 1) w =
      ∑ j ∈ range (N + 1), (∑ a ∈ antidiagonal j, coef a.1 * coef' a.2) • w ^ j := by
    have hvanish : ∀ a : ℕ × ℕ, N + 1 ≤ a.1 + a.2 →
        (coef a.1 * coef' a.2) • w ^ (a.1 + a.2) = 0 := by
      intro a ha
      have hd := mul_dvd_mul (X_pow_dvd_coef a.1) (X_pow_dvd_coef' a.2)
      rw [← pow_add] at hd
      obtain ⟨u, hu⟩ := (pow_dvd_pow X (show N ≤ a.1 + a.2 by omega)).trans hd
      rw [hu, Algebra.smul_def, map_mul, map_pow]
      have : (algebraMap (PowerSeries ℚ) (Quo n N) X) ^ N = 0 := by
        show scalar X ^ N = 0
        simp [scalar, scalarSeries, ← map_pow, toQuo_X_pow]
      simp [this]
    simp only [theta, qexp, sum_mul_sum, smul_mul_smul_comm, ← pow_add, sum_smul]
    rw [← sum_product' (f := fun a b ↦ (coef a * coef' b) • w ^ (a + b))]
    rw [← sum_filter_add_sum_filter_not _ (fun a : ℕ × ℕ ↦ a.1 + a.2 < N + 1),
      sum_eq_zero (s := filter _ _) (fun a ha ↦ hvanish a (not_lt.1 (mem_filter.1 ha).2)), add_zero,
      sum_sigma']
    refine sum_nbij' (fun a ↦ ⟨a.1 + a.2, a⟩) (fun a ↦ a.2) ?_ ?_ ?_ ?_ ?_
    all_goals intro a ha
    all_goals simp_all [mem_filter, mem_sigma]
    all_goals omega
  rw [hl, sum_range_succ', Nat.antidiagonal_zero, sum_singleton, coef'_zero]
  simp [sum_coef_mul_coef', coef]

theorem quasiRTerm_singleton (f : Fin [()].length → ℕ) :
    quasiRTerm cartan scaling [()] f = scalarSeries (coef' (f 0)) *
      PowerSeries.C ((leg (0 : Fin 2) (freeF ()) * leg 1 (freeE ())) ^ f 0) := by
  have hC : ∀ (i : Fin 2) (x : Sym), legSeries (k := ℚ) i (PowerSeries.C x) =
      PowerSeries.C (leg i x) :=
    fun i x ↦ by simp [legSeries, mapAlgHom_apply, leg]
  simp only [quasiRTerm, coef', List.length_singleton, Fin.prod_univ_one, List.ofFn_succ,
    List.ofFn_zero, List.reverse_singleton, List.prod_singleton, List.get_eq_getElem,
    Fin.val_zero, List.getElem_cons_zero, List.take_zero, braidWord, List.foldr_nil,
    map_pow,
    show ∀ z : Sym, constSeries ℚ Sym z = PowerSeries.C z from fun _ ↦ rfl, hC]
  have hc : Commute (leg (0 : Fin 2) (freeF ())) (leg 1 (freeE ())) :=
    commute_singleAlgHom (by decide) _ _
  simp only [map_pow, map_mul, ← (hc.map PowerSeries.C).mul_pow]

theorem toQuo_quasiRMatrix :
    toQuo (N := N) (quasiRMatrix cartan scaling [()]) = qexp coef' (N + 1) (gF 0 * gE 1) := by
  set x := leg (0 : Fin 2) (freeF ()) * leg 1 (freeE ())
  rw [toQuo_congr (v := ∑ m ∈ range (N + 1), scalarSeries (coef' m) * PowerSeries.C (x ^ m))]
  · simp [qexp, Algebra.smul_def, toQuo_C, map_sum, map_mul, map_pow, x]
    rfl
  intro i hi
  congr 1
  simp only [quasiRMatrix, coeff_mk, map_sum, quasiRTerm_singleton]
  calc ∑ f : Fin [()].length → Fin (i + 1),
        coeff i (scalarSeries (coef' (f 0)) * PowerSeries.C (x ^ (f 0 : ℕ)))
      = ∑ j : Fin (i + 1), coeff i (scalarSeries (coef' j) * PowerSeries.C (x ^ (j : ℕ))) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun _ ↦ rfl
    _ = ∑ j ∈ range (i + 1), coeff i (scalarSeries (coef' j) * PowerSeries.C (x ^ j)) :=
        Fin.sum_univ_eq_sum_range (fun j ↦ coeff i (scalarSeries (coef' j) *
          PowerSeries.C (x ^ j))) _
    _ = _ := sum_subset (range_subset_range.2 (by omega)) fun m _ hm ↦ by
        rw [coeff_mul_C, scalarSeries, coeff_map,
          X_pow_dvd_iff.1 (X_pow_dvd_coef' m) i (by simpa using hm), map_zero, zero_mul]

theorem coeff_quasiRMatrix (i : ℕ) :
    coeff i (quasiRMatrix cartan scaling [()]) = ∑ j ∈ range (i + 1),
      coeff i (coef' j) • (leg (0 : Fin 2) (freeF ()) * leg 1 (freeE ())) ^ j := by
  simp only [quasiRMatrix, coeff_mk, quasiRTerm_singleton]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦
    coeff i (coef' j) • (leg (0 : Fin 2) (freeF ()) * leg 1 (freeE ())) ^ j)]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun f ↦ by
    rw [coeff_mul_C, scalarSeries, coeff_map, ← Algebra.smul_def]
    rfl

theorem constantCoeff_quasiRMatrix : constantCoeff (quasiRMatrix cartan scaling [()]) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_quasiRMatrix]
  simp [coef'_zero]

/-- The Cartan datum of `sl₂` on the index type `Unit`. -/
def datum : CartanDatum Unit where
  a := cartan
  d _ := 1
  d_pos _ := one_pos
  a_self _ := rfl
  a_nonpos _ _ h := absurd (Subsingleton.elim _ _) h
  symmetrizable _ _ := rfl

theorem isLongestWord_singleton : datum.IsLongestWord [()] := by
  have h1 : datum.wordProd [()] (Finsupp.single () 1) = Finsupp.single () (-1) := by
    ext
    simp [CartanDatum.simpleReflection, datum, cartan,
      CartanDatum.rootLattice, RootDatum.reflection_apply, Finsupp.linearCombination_apply]
  refine ⟨fun v hv ↦ ?_, fun i ↦ ?_⟩
  · rcases v with _ | ⟨u, v⟩
    · exfalso
      have := LinearEquiv.congr_fun hv (Finsupp.single () 1)
      rw [h1] at this
      simpa using DFunLike.congr_fun this ()
    · simp
  · obtain ⟨⟩ := i
    rw [h1]
    intro u
    simp

theorem eq_singleton_of_isLongestWord {D : CartanDatum Unit} (ha : D.a = cartan) :
    ∀ {w : List Unit}, D.IsLongestWord w → w = [()] := by
  rintro (_ | ⟨⟨⟩, _ | ⟨⟨⟩, v⟩⟩) ⟨hred, hneg⟩
  · have := hneg () ()
    simp at this
  · rfl
  · have hsq : D.wordProd (() :: () :: v) = D.wordProd v := by
      have : D.simpleReflection () * D.simpleReflection () = 1 := by
        refine LinearEquiv.ext fun x ↦ ?_
        ext
        simp [CartanDatum.simpleReflection, CartanDatum.rootLattice, ha,
          cartan, RootDatum.reflection_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
        ring
      rw [D.wordProd_cons, D.wordProd_cons, ← mul_assoc, this, one_mul]
    have := hred v hsq.symm
    simp at this

/-- `rMatrix` is `D Θ⁻¹`. -/
theorem isUniversalR_rMatrix : IsStandardRMatrix cartan scaling rMatrix where
  exists_word := ⟨datum, [()], rfl, isLongestWord_singleton⟩
  mul_quasiRMatrix := ⟨Matrix.of fun _ _ ↦ 1 / 2, by
      ext i j; simp [gramMatrix, Matrix.mul_apply],
    fun D w ha hw ↦ by
      rw [eq_singleton_of_isLongestWord ha hw,
        show cartanFactor (I := Unit) (k := ℚ) (Matrix.of fun _ _ ↦ 1 / 2) =
          expSeries ((1 / 4 : ℚ) • (h 0 * h 1)) by
            simp [cartanFactor, cartanPair, h, leg, smul_smul]; norm_num; rfl]
      refine mem_relationIdeal fun N ↦ ?_
      rw [map_mul, toQuo_rMatrix, toQuo_quasiRMatrix, mul_assoc, theta_mul_qexp_coef', mul_one]
      rfl⟩
  symmetrizes _ _ := rfl

/-- The R-matrix is unique modulo the relations. -/
theorem sub_rMatrix_mem {R : PowerSeries (Pow 2)} (hR : IsStandardRMatrix cartan scaling R) :
    R - rMatrix ∈ relationIdeal scaling cartan 2 := by
  obtain ⟨C, hC, hRΘ⟩ := hR.mul_quasiRMatrix
  obtain ⟨C', hC', hΘ⟩ := isUniversalR_rMatrix.mul_quasiRMatrix
  obtain ⟨D, w, ha, hw⟩ := hR.exists_word
  have hCC : C = C' := by
    calc C = (C' * gramMatrix cartan scaling) * C := by
          rw [mul_eq_one_comm.1 hC', Matrix.one_mul]
      _ = C' := by rw [Matrix.mul_assoc, hC, Matrix.mul_one]
  have h₁ := hRΘ D w ha hw
  have h₂ := hΘ D w ha hw
  rw [eq_singleton_of_isLongestWord ha hw] at h₁ h₂
  have h₃ := TwoSidedIdeal.sub_mem _ h₁ h₂
  rw [← hCC, sub_sub_sub_cancel_right, ← sub_mul] at h₃
  have h₄ := TwoSidedIdeal.mul_mem_right _ _
    (PowerSeries.invOfUnit (quasiRMatrix cartan scaling [()]) 1) h₃
  rwa [mul_assoc, PowerSeries.mul_invOfUnit _ 1 constantCoeff_quasiRMatrix, mul_one] at h₄

theorem coeff_three_coef' :
    coeff 3 (coef' 0) = 0 ∧ coeff 3 (coef' 1) = -1 / 24 ∧ coeff 3 (coef' 2) = -1 / 4 ∧
      coeff 3 (coef' 3) = -1 / 6 := by
  have hq : ∀ i, coeff i (q scaling () : PowerSeries ℚ) = (1 / 2) ^ i * (i.factorial : ℚ)⁻¹ :=
    fun i ↦ by simp [q, QuantumGroup.formalExp, half, coeff_rescale]
  have hd : coeff 0 δ = 0 ∧ coeff 1 δ = 1 ∧ coeff 2 δ = 0 ∧ coeff 3 δ = 1 / 24 := by
    refine ⟨by simpa using X_dvd_iff.1 X_dvd_delta, ?_, ?_, ?_⟩ <;>
      simp [δ, q, QuantumGroup.formalExp, half, coeff_rescale] <;> norm_num [Nat.factorial]
  have hg : ∀ m i, coeff i (geom p' m) = ∑ j ∈ range m, (j : ℚ) ^ i * (i.factorial : ℚ)⁻¹ := by
    intro m i
    simp [geom, p', QuantumGroup.formalExp, PowerSeries.exp_pow_eq_rescale_exp, coeff_rescale]
  have e1 := coef'_succ 0
  have e2 := coef'_succ 1
  have e3 := coef'_succ 2
  have z : ∀ m i, i < m → coeff i (coef' m) = 0 := fun m i h ↦
    X_pow_dvd_iff.1 (X_pow_dvd_coef' m) i h
  have a1 : coef' 1 = -δ := by simpa [geom, coef'_zero] using e1
  have a2 := congrArg (coeff 2) e2
  have a3 := congrArg (coeff 3) e2
  have b3 := congrArg (coeff 3) e3
  simp only [a1, mul_neg, neg_mul, neg_neg, map_neg, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, sum_singleton, hg, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2,
    z 2 0 (by norm_num), z 2 1 (by norm_num), z 3 0 (by norm_num), z 3 1 (by norm_num),
    z 3 2 (by norm_num), Nat.zero_add, Nat.reduceAdd, zero_mul, mul_zero, zero_add,
    add_zero] at a2 a3 b3
  norm_num [sum_range_succ, Nat.factorial] at a2 a3 b3
  refine ⟨by simp [coef'_zero, coeff_one], by rw [a1, map_neg, hd.2.2.2]; norm_num, ?_, ?_⟩ <;>
    linarith

end Canon.FormalQuantumGroup.RankOne

end
