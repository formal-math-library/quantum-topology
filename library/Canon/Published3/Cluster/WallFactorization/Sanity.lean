/-
Tests for the factorisation of a group element at a point.
-/
import Canon.Published3.Cluster.WallFactorization
import Canon.Published3.QuantumCluster.ScatteringSeries
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests for the factorisation of a group element at a point

The three factors form the factorisation, and it is the only one.  At a point with positive
coordinates the first factor is everything, at a point with negative coordinates the last one.

Two elementary series `1 + a X` and `1 + b Y` give the first scattering: on one side of the new wall
their product is already factorised, and on the other side a middle factor appears, whose first
coefficient is the commutator of `a` and `b`.

For the series in quasi-commuting variables the factorisation is that of
`Published3.QuantumCluster.IsFactorizationAt`, where the positive exponents stand last.

In the classical case the group consists of automorphisms of an algebra, given by their homogeneous
parts.  The factors of an automorphism are automorphisms again, so that the factorisation stays in
that group.
-/

noncomputable section

namespace Published3.Cluster.WallFactorizationTest

open MvPowerSeries Finset

variable {σ A : Type*} [Ring A] {x : σ → ℝ} {g : MvPowerSeries σ A}

/-- The three factors form the factorisation. -/
theorem isWallFactorization (hg : constantCoeff g = 1) :
    IsWallFactorization x g (positiveFactor x g hg) (wallFactor x g hg) (negativeFactor x g hg) :=
  (exists_isWallFactorization x hg).choose_spec

/-- A product of three series with the right exponents has these series as its factors. -/
theorem factors_eq {a b c : MvPowerSeries σ A} (h : IsWallFactorization x g a b c)
    (hg : constantCoeff g = 1) :
    positiveFactor x g hg = a ∧ wallFactor x g hg = b ∧ negativeFactor x g hg = c :=
  (isWallFactorization hg).unique h

/-- The factors multiply to the series. -/
theorem factors_mul (hg : constantCoeff g = 1) :
    positiveFactor x g hg * wallFactor x g hg * negativeFactor x g hg = g :=
  (isWallFactorization hg).eq_mul.symm

/-- The series `1` has all exponents that one may ask for. -/
theorem one_mem (T : Set (σ →₀ ℕ)) : (1 : MvPowerSeries σ A) ∈ unipotentOn T := by
  classical
  exact ⟨by simp [coeff_one], fun n hn _ => by rw [coeff_one, if_neg hn]⟩

/-- **The positive chamber.**  At a point with positive coordinates the first factor is the whole
series. -/
theorem positiveFactor_of_pos (hx : ∀ i, 0 < x i) (hg : constantCoeff g = 1) :
    positiveFactor x g hg = g ∧ wallFactor x g hg = 1 ∧ negativeFactor x g hg = 1 := by
  refine factors_eq ⟨⟨hg, fun n hn h => absurd ?_ h⟩, one_mem _, one_mem _, by simp⟩ hg
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hn
  rw [Set.mem_ofPred_eq, Finsupp.linearCombination_apply]
  exact Finset.sum_pos (fun j hj => nsmul_pos (hx j) (Finsupp.mem_support_iff.1 hj))
    ⟨i, Finsupp.mem_support_iff.2 hi⟩

/-- **The other order.**  A factorisation with the negative exponents first and the positive ones
last is the factorisation at the opposite point. -/
theorem isWallFactorization_neg_iff {a b c : MvPowerSeries σ A} :
    IsWallFactorization (-x) g a b c ↔
      a ∈ unipotentOn {n | Finsupp.linearCombination ℕ x n < 0} ∧
        b ∈ unipotentOn {n | Finsupp.linearCombination ℕ x n = 0} ∧
          c ∈ unipotentOn {n | 0 < Finsupp.linearCombination ℕ x n} ∧ g = a * b * c := by
  have h : ∀ n : σ →₀ ℕ, Finsupp.linearCombination ℕ (-x) n = -Finsupp.linearCombination ℕ x n :=
    fun n => by simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have h1 : {n | 0 < Finsupp.linearCombination ℕ (-x) n} =
      {n : σ →₀ ℕ | Finsupp.linearCombination ℕ x n < 0} := by ext n; simp [h]
  have h2 : {n | Finsupp.linearCombination ℕ (-x) n = 0} =
      {n : σ →₀ ℕ | Finsupp.linearCombination ℕ x n = 0} := by ext n; simp [h]
  have h3 : {n | Finsupp.linearCombination ℕ (-x) n < 0} =
      {n : σ →₀ ℕ | 0 < Finsupp.linearCombination ℕ x n} := by ext n; simp [h]
  rw [← h1, ← h2, ← h3]
  exact ⟨fun h => ⟨h.pos, h.zero, h.neg, h.eq_mul⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

section Scattering

/-- The series `1 + a X ^ n`. -/
def binomial (n : σ →₀ ℕ) (a : A) : MvPowerSeries σ A := 1 + monomial n a

/-- The only exponents of a binomial are `0` and its own. -/
theorem binomial_mem {n : σ →₀ ℕ} (hn : n ≠ 0) (a : A) {T : Set (σ →₀ ℕ)} (h : n ∈ T) :
    binomial n a ∈ unipotentOn T := by
  classical
  refine ⟨?_, fun m hm hmT => ?_⟩
  · rw [binomial, map_add, coeff_one, if_pos rfl, coeff_monomial, if_neg hn.symm, add_zero]
  have hmn : m ≠ n := fun e => hmT (e ▸ h)
  simp [binomial, coeff_one, coeff_monomial, hm, hmn]

/-- The exponents of the two variables `X` and `Y`. -/
abbrev e (i : Fin 2) : Fin 2 →₀ ℕ := Finsupp.single i 1

/-- The product of `1 + a X` and `1 + b Y` has constant coefficient `1`. -/
theorem constantCoeff_mul (a b : A) : constantCoeff (binomial (e 0) a * binomial (e 1) b) = 1 := by
  have h := fun i (c : A) => (binomial_mem (T := Set.univ) (n := e i) (by simp) c trivial).1
  rw [map_mul]
  exact (congrArg₂ (· * ·) (h 0 a) (h 1 b)).trans (one_mul 1)

/-- **Before the scattering.**  At `(1, -1)` the product of `1 + a X` and `1 + b Y` is factorised:
there is no wall. -/
theorem factors_before (a b : A) :
    positiveFactor ![1, -1] _ (constantCoeff_mul a b) = binomial (e 0) a ∧
      wallFactor ![1, -1] _ (constantCoeff_mul a b) = 1 ∧
        negativeFactor ![1, -1] _ (constantCoeff_mul a b) = binomial (e 1) b :=
  factors_eq ⟨binomial_mem (by simp) a (by simp), one_mem _, binomial_mem (by simp) b (by simp),
    by rw [mul_one]⟩ _

/-- **No factorisation.**  At `(1, -1)` the factors cannot stand in the other order. -/
theorem not_isWallFactorization (g : MvPowerSeries (Fin 2) A) (a : A) {b : A} (hb : b ≠ 0) :
    ¬ IsWallFactorization ![1, -1] g (binomial (e 1) b) 1 (binomial (e 0) a) := fun h => by
  classical
  refine hb ?_
  have h1 := h.pos.2 (e 1) (by simp) (by simp)
  rwa [binomial, map_add, coeff_one, if_neg (by simp), zero_add, coeff_monomial, if_pos rfl] at h1

/-- **After the scattering.**  At `(-1, 1)` the factors change places, and a new wall appears: if
the commutator `[a, b]` is killed by `b` and `a`, its function is `1 + [a, b] X Y`. -/
theorem factors_after (a b : A) (hb : b * (a * b - b * a) = 0) (ha : (a * b - b * a) * a = 0) :
    positiveFactor ![-1, 1] _ (constantCoeff_mul a b) = binomial (e 1) b ∧
      wallFactor ![-1, 1] _ (constantCoeff_mul a b) = binomial (e 0 + e 1) (a * b - b * a) ∧
        negativeFactor ![-1, 1] _ (constantCoeff_mul a b) = binomial (e 0) a := by
  refine factors_eq ⟨binomial_mem (by simp) b (by simp), binomial_mem (by simp) _ (by simp),
    binomial_mem (by simp) a (by simp), ?_⟩ _
  simp only [binomial, mul_add, add_mul, one_mul, mul_one, monomial_mul_monomial, hb, ha, map_zero,
    add_zero]
  rw [add_comm (e 1) (e 0), map_sub]
  abel

end Scattering

section QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ}

/-- The homogeneous parts of a formal power series in quasi-commuting variables. -/
def parts (f : QuantumPowerSeries R q ω) : MvPowerSeries σ (QuantumPowerSeries R q ω) :=
  fun n => f.coeff n • QuantumPowerSeries.X n

/-- The coefficients of the homogeneous parts. -/
theorem coeff_parts [DecidableEq σ] (f : QuantumPowerSeries R q ω) (n m : σ →₀ ℕ) :
    (coeff n (parts f)).coeff m = if m = n then f.coeff n else 0 := by
  change (f.coeff n • (QuantumPowerSeries.X n : QuantumPowerSeries R q ω)).coeff m = _
  rw [map_smul, QuantumPowerSeries.coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The homogeneous parts determine the series. -/
theorem parts_injective : Function.Injective (parts (q := q) (ω := ω)) := fun f h e => by
  classical
  ext n
  have h1 := congrArg (fun s => (coeff n s).coeff n) e
  simpa only [coeff_parts, if_pos] using h1

/-- The homogeneous parts of a product. -/
theorem parts_mul (f h : QuantumPowerSeries R q ω) : parts (f * h) = parts f * parts h := by
  classical
  ext1 n
  ext m
  rw [coeff_parts, coeff_mul, map_sum, QuantumPowerSeries.coeff_mul]
  have h1 : ∀ p ∈ antidiagonal n, (coeff p.1 (parts f) * coeff p.2 (parts h)).coeff m =
      if m = n then (QuantumPowerSeries.factor q ω p.1 p.2 : R) * (f.coeff p.1 * h.coeff p.2)
      else 0 := fun p hp => by
    have h2 : ∀ r ∈ antidiagonal m, r ≠ p → (QuantumPowerSeries.factor q ω r.1 r.2 : R) *
        ((coeff p.1 (parts f)).coeff r.1 * (coeff p.2 (parts h)).coeff r.2) = 0 :=
      fun r _ hrp => by
        rw [coeff_parts, coeff_parts]
        by_cases h3 : r.1 = p.1
        · rw [if_neg fun h4 => hrp (Prod.ext h3 h4), mul_zero, mul_zero]
        · rw [if_neg h3, zero_mul, mul_zero]
    rw [QuantumPowerSeries.coeff_mul]
    split_ifs with hmn
    · rw [sum_eq_single_of_mem p (hmn ▸ hp) h2, coeff_parts, coeff_parts, if_pos rfl, if_pos rfl]
    · exact sum_eq_zero fun r hr => h2 r hr fun h3 =>
        hmn ((mem_antidiagonal.1 hr).symm.trans (h3 ▸ mem_antidiagonal.1 hp))
  rw [sum_congr rfl h1]
  split_ifs
  · rfl
  · exact sum_const_zero.symm

/-- The exponents of the homogeneous parts are those of the series. -/
theorem parts_mem_iff {T : Set (σ →₀ ℕ)} (f : QuantumPowerSeries R q ω) :
    parts f ∈ unipotentOn T ↔ f.coeff 0 = 1 ∧ ∀ n ≠ 0, f.coeff n ≠ 0 → n ∈ T := by
  classical
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ (forall₂_congr fun n _ => ?_)
  · have h1 := congrArg (QuantumPowerSeries.coeff 0) h
    rw [coeff_parts, if_pos rfl] at h1
    exact h1.trans (QuantumPowerSeries.coeff_X 0 0)
  · change f.coeff 0 • (1 : QuantumPowerSeries R q ω) = 1
    rw [h, one_smul]
  · rw [not_imp_comm]
    refine imp_congr_left (not_congr ⟨fun h => ?_, fun h => ?_⟩)
    · have h1 := congrArg (QuantumPowerSeries.coeff n) h
      rwa [coeff_parts, if_pos rfl] at h1
    · change f.coeff n • (QuantumPowerSeries.X n : QuantumPowerSeries R q ω) = 0
      rw [h, zero_smul]

/-- **Quantum tori.**  The factorisation of a series in quasi-commuting variables with the positive
exponents last is the factorisation of its homogeneous parts at the opposite point. -/
theorem isFactorizationAt_iff (x : (σ →₀ ℕ) →+ ℝ) (g a b c : QuantumPowerSeries R q ω) :
    QuantumCluster.IsFactorizationAt x g a b c ↔
      IsWallFactorization (-fun i => x (Finsupp.single i 1)) (parts g) (parts a) (parts b)
        (parts c) := by
  have h0 : ∀ n, Finsupp.linearCombination ℕ (fun i => x (Finsupp.single i 1)) n = x n :=
    DFunLike.congr_fun (Finsupp.addHom_ext (f := (Finsupp.linearCombination ℕ
      (fun i => x (Finsupp.single i 1))).toAddMonoidHom) (g := x) fun i m =>
        (Finsupp.linearCombination_single ℕ m i).trans (by
          rw [← map_nsmul, Finsupp.smul_single_one]))
  rw [isWallFactorization_neg_iff, parts_mem_iff, parts_mem_iff, parts_mem_iff, ← parts_mul,
    ← parts_mul, parts_injective.eq_iff]
  simp only [h0, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨h.coeff_zero.1, h.neg⟩, ⟨h.coeff_zero.2.1, h.zero⟩, ⟨h.coeff_zero.2.2, h.pos⟩,
    h.eq_mul⟩, fun h => ⟨h.2.2.2, ⟨h.1.1, h.2.1.1, h.2.2.1.1⟩, h.1.2, h.2.1.2, h.2.2.1.2⟩⟩

end QuantumTorus

section Automorphisms

open scoped TensorProduct

variable [DecidableEq σ] {k B : Type*} [CommRing k] [Ring B] [Algebra k B]

/-- The sum of the homogeneous parts of the series `f` of endomorphisms of an algebra respects
products, as an automorphism does: the part of degree `n` of `f (u * v)` is the part of degree `n`
of `f u * f v`. -/
def IsMultiplicative (f : MvPowerSeries σ (Module.End k B)) : Prop :=
  ∀ (n : σ →₀ ℕ) (u v : B), coeff n f (u * v) = ∑ p ∈ antidiagonal n, coeff p.1 f u * coeff p.2 f v

/-- The endomorphisms `f ⊗ 1` of the tensor square. -/
def left : Module.End k B →+* Module.End k (B ⊗[k] B) := Module.End.rTensorAlgHom k B B

/-- The endomorphisms `1 ⊗ f` of the tensor square. -/
def right : Module.End k B →+* Module.End k (B ⊗[k] B) := Module.End.lTensorAlgHom k B B

/-- The first action on a pure tensor. -/
theorem left_tmul (f : Module.End k B) (u v : B) : left f (u ⊗ₜ[k] v) = f u ⊗ₜ v := rfl

/-- The second action on a pure tensor. -/
theorem right_tmul (f : Module.End k B) (u v : B) : right f (u ⊗ₜ[k] v) = u ⊗ₜ f v := rfl

/-- The tensor square of a series of endomorphisms. -/
def square (f : MvPowerSeries σ (Module.End k B)) : MvPowerSeries σ (Module.End k (B ⊗[k] B)) :=
  map left f * map right f

/-- The homogeneous parts of a tensor square. -/
theorem coeff_square (f : MvPowerSeries σ (Module.End k B)) (n : σ →₀ ℕ) (u v : B) :
    coeff n (square f) (u ⊗ₜ v) = ∑ p ∈ antidiagonal n, coeff p.1 f u ⊗ₜ[k] coeff p.2 f v := by
  rw [square, coeff_mul, LinearMap.sum_apply]
  exact sum_congr rfl fun p _ => by
    rw [coeff_map, coeff_map, Module.End.mul_apply, right_tmul, left_tmul]

/-- The tensor square of a product is the product of the tensor squares. -/
theorem square_mul (f h : MvPowerSeries σ (Module.End k B)) :
    square (f * h) = square f * square h := by
  have hc : map left h * map right f = map right f * map left h := by
    ext1 n
    rw [coeff_mul, coeff_mul]
    refine sum_equiv (Equiv.prodComm _ _) (fun p => by simp [add_comm]) fun p _ => ?_
    refine TensorProduct.ext' fun u v => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, coeff_map, coeff_map, right_tmul, left_tmul]
    exact (congrArg (right (coeff p.2 f)) (left_tmul (coeff p.1 h) u v)).symm
  rw [square, map_mul, map_mul, square, square, mul_assoc, ← mul_assoc (map left h), hc]
  simp only [mul_assoc]

/-- Endomorphisms of the tensor square act on the right on the linear maps from it. -/
local instance : Module (Module.End k (B ⊗[k] B))ᵐᵒᵖ (B ⊗[k] B →ₗ[k] B) :=
  inferInstanceAs (Module (Module.End k (B ⊗[k] B))ᵈᵐᵃ (B ⊗[k] B →ₗ[k] B))

/-- The two actions on these maps commute. -/
local instance : SMulCommClass (Module.End k B) (Module.End k (B ⊗[k] B))ᵐᵒᵖ (B ⊗[k] B →ₗ[k] B) :=
  ⟨fun _ _ _ => rfl⟩

/-- A series is multiplicative exactly when the multiplication of the algebra intertwines it with
its tensor square. -/
theorem isMultiplicative_iff (f : MvPowerSeries σ (Module.End k B)) :
    IsMultiplicative f ↔ ∀ n, coeff n f • LinearMap.mul' k B =
      MulOpposite.op (coeff n (square f)) • LinearMap.mul' k B := by
  refine forall_congr' fun n => ⟨fun h => TensorProduct.ext' fun u v => ?_, fun h u v => ?_⟩
  · change coeff n f (u * v) = LinearMap.mul' k B (coeff n (square f) (u ⊗ₜ v))
    rw [coeff_square, map_sum]
    exact h u v
  · have h1 := LinearMap.congr_fun h (u ⊗ₜ v)
    change coeff n f (u * v) = LinearMap.mul' k B (coeff n (square f) (u ⊗ₜ v)) at h1
    rw [coeff_square, map_sum] at h1
    exact h1

omit [DecidableEq σ] in
/-- The exponents of a tensor square are sums of exponents of the series. -/
theorem square_mem {T : Set (σ →₀ ℕ)} (hT : ∀ m ∈ T, ∀ n ∈ T, m + n ∈ T)
    {f : MvPowerSeries σ (Module.End k B)} (hf : f ∈ unipotentOn T) : square f ∈ unipotentOn T :=
  mul_mem_unipotentOn hT
    ⟨by rw [coeff_map, hf.1, map_one], fun n hn h => by rw [coeff_map, hf.2 n hn h, map_zero]⟩
    ⟨by rw [coeff_map, hf.1, map_one], fun n hn h => by rw [coeff_map, hf.2 n hn h, map_zero]⟩

/-- **Groups of automorphisms.**  The factors at any point of an automorphism of an algebra are
automorphisms. -/
theorem factors_isMultiplicative {g a b c : MvPowerSeries σ (Module.End k B)}
    (h : IsWallFactorization x g a b c) (hg : IsMultiplicative g) :
    IsMultiplicative a ∧ IsMultiplicative b ∧ IsMultiplicative c := by
  let l := (Finsupp.linearCombination ℕ x).toAddMonoidHom
  have h1 := square_mem (T := {n | 0 < l n})
    (fun m hm n hn => (add_pos hm hn).trans_eq (map_add l m n).symm) h.pos
  have h2 := square_mem (T := {n | l n = 0})
    (fun m hm n hn => (map_add l m n).trans (by rw [hm, hn, add_zero])) h.zero
  have h3 := square_mem (T := {n | l n < 0})
    (fun m hm n hn => (map_add l m n).trans_lt (add_neg hm hn)) h.neg
  have key := smul_eq_op_smul_of_mul_mul l h.pos h.zero h.neg h1 h2 h3
    (μ := LinearMap.mul' k B) fun n => by
      rw [← square_mul, ← square_mul, ← h.eq_mul]
      exact (isMultiplicative_iff g).1 hg n
  exact ⟨(isMultiplicative_iff a).2 fun n => (key n).1,
    (isMultiplicative_iff b).2 fun n => (key n).2.1,
    (isMultiplicative_iff c).2 fun n => (key n).2.2⟩

end Automorphisms

end Published3.Cluster.WallFactorizationTest

end
