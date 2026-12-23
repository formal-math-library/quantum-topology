/-
Tests for the moment maps of a quiver.
-/
import Canon.QuantumGroup.QuantumQuiver.MomentMap
import Canon.Lemmas.ChainFactorization.QuiverMomentReflection
import Canon.QuantumGroup.QuantumQuiver.Framed.Sanity
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Contraction
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentEquation
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentIdealSides
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.RankOne
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the moment maps

For every finite quiver the quantum moment map satisfies the moment map equation with the matrices
of all arrows (`quantum_equation`), satisfies the reflection equation and is invertible, so it is a
homomorphism out of `O_q(GL)` at each vertex and the moment ideal is the left ideal of the images of
the kernels of the characters with values `ξ`; `ξ = 1` is the counit.  For an arrow between lines
the moment map at the source is inverse to `1 + (q - q⁻¹) x ∂` and the product of the two values is
`q²`, so the ideal is everything unless `ξ₀ ξ₁ = q²`.  It is not closed under multiplication on
the right (`arrow_ideal_not_right`).  The formula printed in the source has the
generators in the other order, and the values here are its values times a power of `q`
(`arrow_printed_line`, `arrow_printed` in any dimensions), the ideal that of the scalars divided by
it (`arrow_printed_ideal`).  For a loop on a line the algebra is not zero
and the value is `q²`: the ideal is zero at `ξ = q²` and everything when `ξ - q²` is a unit.  For a
loop in any dimension the value is given by the formula of an arrow (`loop_formula`).  The classical
fibre of a loop on a line is the whole locus over `1` and empty over `g` when `1 - g` is a unit;
in dimension two the commutator is not one (`classical_loop_two`).
Without arrows the value is one.  Two parallel arrows are multiplied in descending order, quantum
and classical.  At a root of unity the Frobenius of an arrow between lines carries the classical
moment map to the `ℓ`-th power of the quantum one and a fibre into the quantum moment ideal: this
fixes which factor of the classical map is inverted.  On the dual spaces the classical map is that
of (5.1) (`classical_contragredient`), equivalently it is (5.1) for the opposite orientation
(`classical_opposite`), and its fibre over `g` is that of its inverse over `g⁻¹`
(`classical_fibre_inverse`).
-/

noncomputable section

namespace QuantumGroup.MomentMapSanity

open SourceTargetQuiver Matrix

variable {k : Type*} [CommRing k]

section Arrow

variable (q : kˣ)

/-- The generator `x` of an arrow between lines. -/
def arrowX : DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1) :=
  DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0

/-- The generator `∂` of an arrow between lines. -/
def arrowD : DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1) :=
  DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0

/-- In `D_q(1 → 1)°` one has `∂ x = q² x ∂ + q`. -/
theorem arrow_exchange :
    arrowD q * arrowX q = (q : k) ^ 2 • (arrowX q * arrowD q) + (q : k) • 1 := by
  have h := congrArg ((q : k) • ·) (congrFun (congrFun
    ((DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := oneArrow)
      (d := fun _ => 1)).edge 0 (by simp)).dx ((0 : Fin 1), (0 : Fin 1)))
        ((0 : Fin 1), (0 : Fin 1)))
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Algebra.algebraMap_eq_smul_one,
    smul_smul, smul_add, QuiverFrobenius.flipMat] at h
  rw [pow_two]
  exact h

/-- The value at the source is inverse to `1 + (q - q⁻¹) x ∂`. -/
theorem arrow_source :
    let μ := DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 0 0 0
    let g := 1 + ((q : k) - ↑q⁻¹) • (arrowX q * arrowD q)
    μ * g = 1 ∧ g * μ = 1 := by
  have hL := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := oneArrow)
    (d := fun _ => 1)
  have hμ : DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 0 0 0 =
      Ring.inverse (sourceFactor ((q : k) - ↑q⁻¹)
        (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1)) 0) (0 : Fin 1) (0 : Fin 1) :=
    by
    simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment, atVertexMatrix]
  have hg : sourceFactor ((q : k) - ↑q⁻¹)
      (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1)) 0 (0 : Fin 1) (0 : Fin 1) =
      1 + ((q : k) - ↑q⁻¹) • (arrowX q * arrowD q) := by
    simp [sourceFactor, Matrix.mul_apply, arrowX, arrowD]
  have h1 := congrFun (congrFun (hL.mul_source 0) (0 : Fin 1)) (0 : Fin 1)
  have h2 := congrFun (congrFun (hL.source_mul 0) (0 : Fin 1)) (0 : Fin 1)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, ← hμ, hg] at h1 h2
  exact ⟨h1, h2⟩

/-- The product of the values at the two ends is `q²`, the value on the vacuum. -/
theorem arrow_product :
    DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 1 0 0 *
        DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 0 0 0 =
      (q : k) ^ 2 • 1 := by
  have hμ : DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 1 0 0 =
      1 + ((q : k) - ↑q⁻¹) • (arrowD q * arrowX q) := by
    simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment, atVertexMatrix,
      targetFactor, Matrix.mul_apply, arrowX, arrowD]
  have hg : 1 + ((q : k) - ↑q⁻¹) • (arrowD q * arrowX q) =
      (q : k) ^ 2 • (1 + ((q : k) - ↑q⁻¹) • (arrowX q * arrowD q)) := by
    rw [arrow_exchange]
    have : ((q : k) - ↑q⁻¹) * (q : k) = (q : k) ^ 2 - 1 := by
      rw [sub_mul, Units.inv_mul, pow_two]
    match_scalars
    all_goals first | linear_combination this | ring
  rw [hμ, hg, smul_mul_assoc, (arrow_source q).2]

/-- The moment map equation on lines: the value at the target passes `x` with the weight `q²`. -/
theorem arrow_weight :
    DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 1 0 0 * arrowX q =
      (q : k) ^ 2 • (arrowX q *
        DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 1 0 0) := by
  have hμ : DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 1 0 0 =
      1 + ((q : k) - ↑q⁻¹) • (arrowD q * arrowX q) := by
    simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment, atVertexMatrix,
      targetFactor, Matrix.mul_apply, arrowX, arrowD]
  have hc : ((q : k) - ↑q⁻¹) * (q : k) = (q : k) ^ 2 - 1 := by
    rw [sub_mul, Units.inv_mul, pow_two]
  have hx : arrowD q * arrowX q * arrowX q =
      (q : k) ^ 2 • (arrowX q * (arrowD q * arrowX q)) + (q : k) • arrowX q := by
    rw [arrow_exchange, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_assoc,
      ← arrow_exchange]
  rw [hμ, add_mul, one_mul, smul_mul_assoc, hx, mul_add, mul_one, mul_smul_comm]
  match_scalars
  all_goals first | linear_combination hc | ring

/-- The moment ideal of an arrow between lines is everything unless `ξ₀ ξ₁ = q²`: it is so when
`q² - ξ₀ ξ₁` is a unit. -/
theorem arrow_ideal_top (ξ : Fin 2 → k) (h : IsUnit ((q : k) ^ 2 - ξ 0 * ξ 1)) :
    DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow (fun _ => 1) ξ = ⊤ := by
  let μ := fun v => DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) v 0 0
  have hJ : ∀ v, μ v - ξ v • 1 ∈
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow (fun _ => 1) ξ := fun v => by
    refine Ideal.subset_span ⟨v, (0 : Fin 1), (0 : Fin 1), ?_⟩
    simp [μ]
  have h2 := Ideal.add_mem _ (Ideal.mul_mem_left _ (μ 1) (hJ 0))
    (Ideal.mul_mem_left _ (ξ 0 • 1) (hJ 1))
  refine Ideal.eq_top_of_isUnit_mem _ h2 ?_
  have hu := h.map (algebraMap k (DetLocalizedQuantumQuiverAlgebra q oneArrow fun _ => 1))
  rw [Algebra.algebraMap_eq_smul_one] at hu
  convert hu using 1
  simp only [mul_sub, smul_one_mul, mul_smul_comm, mul_one, smul_smul]
  rw [show μ 1 * μ 0 = (q : k) ^ 2 • 1 from arrow_product q, sub_add_sub_cancel, mul_comm (ξ 1)]
  simp only [Algebra.smul_def, mul_one, ← map_sub]

/-- **The printed formula** (Definition 5.15) on lines is `(1 + (q - q⁻¹) ∂ x)⁻¹` at the source and
`1 + (q - q⁻¹) x ∂` at the target; the values of the moment map are `q²` times these. -/
theorem arrow_printed_line :
    DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 0 0 0 *
        (1 + ((q : k) - ↑q⁻¹) • (arrowD q * arrowX q)) = (q : k) ^ 2 • 1 ∧
      DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 1 0 0 =
        (q : k) ^ 2 • (1 + ((q : k) - ↑q⁻¹) • (arrowX q * arrowD q)) := by
  have hc : ((q : k) - ↑q⁻¹) * (q : k) = (q : k) ^ 2 - 1 := by
    rw [sub_mul, Units.inv_mul, pow_two]
  have hg : 1 + ((q : k) - ↑q⁻¹) • (arrowD q * arrowX q) =
      (q : k) ^ 2 • (1 + ((q : k) - ↑q⁻¹) • (arrowX q * arrowD q)) := by
    rw [arrow_exchange]
    match_scalars
    all_goals first | linear_combination hc | ring
  have h := congrArg (· * (1 + ((q : k) - ↑q⁻¹) • (arrowX q * arrowD q))) (arrow_product q)
  rw [mul_assoc, (arrow_source q).1, mul_one, smul_one_mul] at h
  exact ⟨by rw [hg, mul_smul_comm, (arrow_source q).1], h⟩

/-- So the moment ideal of `ξ` on lines is that of the printed values `u`, `w` for the scalars
`q⁻² ξ`. -/
theorem arrow_printed_ideal (ξ : Fin 2 → k)
    (u w : DetLocalizedQuantumQuiverAlgebra q oneArrow fun _ => 1)
    (hu : (1 + ((q : k) - ↑q⁻¹) • (arrowD q * arrowX q)) * u = 1)
    (hw : w = 1 + ((q : k) - ↑q⁻¹) • (arrowX q * arrowD q)) :
    DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow (fun _ => 1) ξ =
      Ideal.span {u - ((↑q⁻¹ : k) ^ 2 * ξ 0) • 1, w - ((↑q⁻¹ : k) ^ 2 * ξ 1) • 1} := by
  obtain ⟨h0, h1⟩ := arrow_printed_line q
  have h0' : DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 0 0 0 =
      (q : k) ^ 2 • u := by
    have h := congrArg (· * u) h0
    rwa [mul_assoc, hu, mul_one, smul_one_mul] at h
  rw [← hw] at h1
  have key : ∀ (a : k) (z : DetLocalizedQuantumQuiverAlgebra q oneArrow fun _ => 1),
      (q : k) ^ 2 • z - a • 1 = (q : k) ^ 2 • (z - ((↑q⁻¹ : k) ^ 2 * a) • 1) := fun a z => by
    rw [smul_sub, smul_smul, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hu' : ∀ (I : Ideal (DetLocalizedQuantumQuiverAlgebra q oneArrow fun _ => 1)) (z),
      (q : k) ^ 2 • z ∈ I ↔ z ∈ I := fun I z =>
    ⟨fun h => by
      have h' := Submodule.smul_of_tower_mem I ((↑q⁻¹ : k) ^ 2) h
      rwa [smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul] at h',
    fun h => Submodule.smul_of_tower_mem I _ h⟩
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro z ⟨v, i, j, rfl⟩
    obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
    obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq]
    fin_cases v
    · refine (congrArg (· ∈ _) (congrArg (· - ξ 0 • 1) h0')).mpr ?_
      rw [key, SetLike.mem_coe, hu']
      exact Ideal.subset_span (Or.inl rfl)
    · refine (congrArg (· ∈ _) (congrArg (· - ξ 1 • 1) h1)).mpr ?_
      rw [key, SetLike.mem_coe, hu']
      exact Ideal.subset_span (Or.inr rfl)
  · rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, ← hu', ← key, ← h0']
      exact Ideal.subset_span ⟨(0 : Fin 2), (0 : Fin 1), (0 : Fin 1), by simp⟩
    · rw [SetLike.mem_coe, ← hu', ← key, ← h1]
      exact Ideal.subset_span ⟨(1 : Fin 2), (0 : Fin 1), (0 : Fin 1), by simp⟩

/-- **The moment ideal is a left ideal and not a two-sided one**: on lines it is not closed under
multiplication on the right, for some `q` and `ξ`. -/
theorem arrow_ideal_not_right : ∃ (q : ℂˣ) (ξ : Fin 2 → ℂ)
    (z w : DetLocalizedQuantumQuiverAlgebra q oneArrow fun _ => 1),
    z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow (fun _ => 1) ξ ∧
      z * w ∉ DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow (fun _ => 1) ξ :=
  exists_mul_notMem_momentIdeal

open QuiverFrobenius in
/-- The same in any dimensions, with the matrices `∂ x` at the source and `x ∂` at the target: the
values are `q^(2 d₁)` and `q^(2 d₀)` times the printed ones. -/
theorem arrow_printed (d : Fin 2 → ℕ) :
    let X : Matrix (Fin (d 0)) (Fin (d 1)) (DetLocalizedQuantumQuiverAlgebra q oneArrow d) :=
      DetLocalizedQuantumQuiverAlgebra.gen q oneArrow d (.inl 0)
    let D : Matrix (Fin (d 1)) (Fin (d 0)) (DetLocalizedQuantumQuiverAlgebra q oneArrow d) :=
      DetLocalizedQuantumQuiverAlgebra.gen q oneArrow d (.inr 0)
    DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow d 0 *
        (1 + ((q : k) - ↑q⁻¹) • sourceProduct q X D) = (q : k) ^ (2 * d 1) • 1 ∧
      DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow d 1 =
        (q : k) ^ (2 * d 0) • (1 + ((q : k) - ↑q⁻¹) • targetProduct q X D) := by
  intro X D
  have hL := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := oneArrow)
    (d := d)
  have h : IsEdgePair q X D := hL.edge 0 (by simp)
  have h0 : DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow d 0 *
      (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1 := by
    refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (hL.mul_source 0)
    · ext i j
      simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment,
        atVertexMatrix]
    · simp [sourceFactor, X, D]
  have h1 : DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow d 1 =
      1 + ((q : k) - ↑q⁻¹) • (D * X) := by
    ext i j
    simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment, atVertexMatrix,
      targetFactor, X, D]
  constructor
  · rw [one_add_smul_sourceProduct h, Matrix.mul_smul, h0]
    norm_cast
  · rw [one_add_smul_targetProduct h, h1, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← zpow_natCast, ← _root_.zpow_add]
    simp

end Arrow

section Loop

variable (q : kˣ)

/-- For a loop on a line the moment map is the scalar `q²`. -/
theorem loop_value :
    DetLocalizedQuantumQuiverAlgebra.momentMap q oneLoop (fun _ => 1) 0 =
      (q : k) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) _) := by
  have hL := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := oneLoop)
    (d := fun _ => 1)
  let G := DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 1)
  let A := G (.inl 0) 0 0
  let D := G (.inr 0) 0 0
  let A' := Ring.inverse (sourceFactor ((q : k) - ↑q⁻¹) G 0) (0 : Fin 1) (0 : Fin 1)
  let D' := Ring.inverse (targetFactor ((q : k) - ↑q⁻¹) G 0) (0 : Fin 1) (0 : Fin 1)
  have eA : sourceFactor ((q : k) - ↑q⁻¹) G 0 (0 : Fin 1) (0 : Fin 1) = A := by
    simp [sourceFactor, A]
  have eD : targetFactor ((q : k) - ↑q⁻¹) G 0 (0 : Fin 1) (0 : Fin 1) = D := by
    simp [targetFactor, D]
  have hA := congrFun (congrFun (hL.mul_source 0) (0 : Fin 1)) (0 : Fin 1)
  have hD' := congrFun (congrFun (hL.mul_target 0) (0 : Fin 1)) (0 : Fin 1)
  have hD := congrFun (congrFun (hL.target_mul 0) (0 : Fin 1)) (0 : Fin 1)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hA hD' hD
  change A' * sourceFactor _ G 0 (0 : Fin 1) (0 : Fin 1) = 1 at hA
  change D' * targetFactor _ G 0 (0 : Fin 1) (0 : Fin 1) = 1 at hD'
  change targetFactor _ G 0 (0 : Fin 1) (0 : Fin 1) * D' = 1 at hD
  rw [eA] at hA
  rw [eD] at hD hD'
  have hAD : A * D = (q : k) ^ 2 • (D * A) := by
    have h := congrFun (congrFun (hL.loop 0 rfl).da ((0 : Fin 1), (0 : Fin 1)))
      ((0 : Fin 1), (0 : Fin 1))
    simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Algebra.algebraMap_eq_smul_one,
      smul_smul] at h
    rw [pow_two]
    exact h.symm
  have hDA : D' * A = (q : k) ^ 2 • (A * D') := by
    calc D' * A = D' * (A * D) * D' := by rw [mul_assoc, mul_assoc, hD, mul_one]
      _ = (q : k) ^ 2 • (A * D') := by
        rw [hAD, mul_smul_comm, smul_mul_assoc, ← mul_assoc D', hD', one_mul]
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hμ : DetLocalizedQuantumQuiverAlgebra.momentMap q oneLoop (fun _ => 1) 0 0 0 =
      D * A' * D' * A := by
    simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment, atVertexMatrix,
      targetFactor, sourceFactor, Matrix.mul_apply, A, D, A', D', G]
  rw [hμ, mul_assoc (D * A'), hDA, mul_smul_comm, mul_assoc D, ← mul_assoc A', hA, one_mul, hD]
  simp

/-- The endomorphism of `ℤ → k` multiplying the `n`-th value by `q ^ (2 n)`, and its inverse. -/
def scaleOp : (Module.End k (ℤ → k))ˣ where
  val := LinearMap.pi fun n => ((q ^ (2 * n) : kˣ) : k) • LinearMap.proj n
  inv := LinearMap.pi fun n => ((q ^ (-(2 * n)) : kˣ) : k) • LinearMap.proj n
  val_inv := by
    ext f n
    simp [← mul_assoc, ← Units.val_mul]
  inv_val := by
    ext f n
    simp [← mul_assoc, ← Units.val_mul]

/-- The shift of `ℤ → k` and its inverse. -/
def shiftOp : (Module.End k (ℤ → k))ˣ where
  val := LinearMap.pi fun n => LinearMap.proj (n - 1)
  inv := LinearMap.pi fun n => LinearMap.proj (n + 1)
  val_inv := by
    ext f n
    simp
  inv_val := by
    ext f n
    simp

/-- The localised algebra of a loop on a line is not zero, at any `q`: it acts on `ℤ → k` by
`A = q ^ (2 n)` and the shift `D`. -/
theorem loop_nontrivial [Nontrivial k] :
    Nontrivial (DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 1)) := by
  let G : oneLoop.MatrixFamily (fun _ => 1) (Module.End k (ℤ → k)) := fun x =>
    Matrix.of fun _ _ => Sum.elim (fun _ => (scaleOp q).val) (fun _ => (shiftOp (k := k)).val) x
  have hu : ∀ u : (Module.End k (ℤ → k))ˣ,
      IsUnit (Matrix.of fun _ _ : Fin 1 => u.val : Matrix (Fin 1) (Fin 1) _) := fun u =>
    isUnit_iff_exists.2 ⟨Matrix.of fun _ _ => u.inv,
      by ext i j; obtain rfl := Subsingleton.elim j i; simp [Matrix.mul_apply],
      by ext i j; obtain rfl := Subsingleton.elim j i; simp [Matrix.mul_apply]⟩
  have hG : QuiverFrobenius.IsQuiverFamily q G := by
    refine ⟨fun e he => ⟨?_, ?_, ?_⟩, fun e he => absurd rfl he,
      fun x y hxy => absurd hxy (by simp [Fin.fin_one_eq_zero])⟩ <;>
      ext ⟨i, i'⟩ ⟨j, j'⟩ f n <;>
      simp [G, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, scaleOp, shiftOp,
        Fin.fin_one_eq_zero, mul_comm, mul_left_comm]
    have e : ((q ^ (n * 2) : kˣ) : k) = (q : k) * (q * ((q ^ ((n - 1) * 2) : kˣ) : k)) := by
      rw [← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← pow_two, ← zpow_natCast,
        ← _root_.zpow_add]
      congr 2
      push_cast
      ring
    rw [e]
    ring
  have h : ∀ x, IsUnit (factorQDet q G x) := by
    have h' : ∀ e, IsUnit (sourceFactor ((q : k) - ↑q⁻¹) G e) ∧
        IsUnit (targetFactor ((q : k) - ↑q⁻¹) G e) := fun e =>
      ⟨by simp only [sourceFactor, dif_pos]; exact hu (scaleOp q),
        by simp only [targetFactor, dif_pos]; exact hu shiftOp⟩
    rintro (e | e)
    exacts [((isUnit_factors_iff hG e).1 (h' e)).1, ((isUnit_factors_iff hG e).1 (h' e)).2]
  exact (DetLocalizedQuantumQuiverAlgebra.lift G hG h).toRingHom.domain_nontrivial

/-- The moment ideal of a loop on a line is zero at `ξ = q²`. -/
theorem loop_ideal_bot :
    DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneLoop (fun _ => 1) (fun _ => (q : k) ^ 2) =
      ⊥ := by
  refine Ideal.span_eq_bot.2 ?_
  rintro z ⟨v, i, j, rfl⟩
  obtain rfl : v = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ v 0
  rw [loop_value]
  simp

/-- The moment ideal of a loop on a line at `ξ = q²` is proper. -/
theorem loop_ideal_ne_top [Nontrivial k] :
    DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneLoop (fun _ => 1) (fun _ => (q : k) ^ 2) ≠
      ⊤ := by
  have := loop_nontrivial q
  rw [loop_ideal_bot]
  exact bot_ne_top

/-- The moment ideal of a loop on a line is everything when `q² - ξ` is a unit. -/
theorem loop_ideal_top (ξ : k) (h : IsUnit ((q : k) ^ 2 - ξ)) :
    DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneLoop (fun _ => 1) (fun _ => ξ) = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨(0 : Fin 1), (0 : Fin 1), (0 : Fin 1),
    rfl⟩) ?_
  rw [loop_value]
  have h'' := h.map (algebraMap k (DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => 1))
  rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h''
  simpa [Matrix.sub_apply] using h''

/-- The commutator of two units `b`, `a⁻¹` as `(1 + p x) (1 + x p)⁻¹`. -/
theorem commutator_formula {R : Type*} [Ring R] {x p : R} (a b : Rˣ) (hx : ↑b * x = 1)
    (hp : (p + b) * a = b) : ↑b * ↑a⁻¹ * ↑b⁻¹ * ↑a * (1 + x * p) = 1 + p * x := by
  obtain rfl : x = ↑b⁻¹ := (Units.inv_eq_of_mul_eq_one_right hx).symm
  obtain rfl : p = ↑b * ↑a⁻¹ - ↑b := eq_sub_of_add_eq ((Units.eq_mul_inv_iff_mul_eq a).2 hp)
  have h1 : 1 + ↑b⁻¹ * (↑b * ↑a⁻¹ - ↑b) = (↑a⁻¹ : R) := by
    rw [mul_sub, Units.inv_mul_cancel_left, Units.inv_mul]; abel
  have h2 : 1 + (↑b * ↑a⁻¹ - ↑b) * ↑b⁻¹ = (↑b * ↑a⁻¹ * ↑b⁻¹ : R) := by
    rw [sub_mul, Units.mul_inv]; abel
  rw [h1, h2, mul_assoc, Units.mul_inv, mul_one]

/-- **The formula at a loop** with matrices `A`, `D`, in any dimension: for `x = D⁻¹` and
`p = D (A⁻¹ - 1)` the value is `(1 + p x) (1 + x p)⁻¹`, the product of the values at the two ends of
an arrow `x` whose reverse times `q - q⁻¹` is `p`. -/
theorem loop_formula (N : ℕ)
    (x p : Matrix (Fin N) (Fin N) (DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N)) :
    let A : Matrix (Fin N) (Fin N) (DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N) :=
      DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inl 0)
    let D : Matrix (Fin N) (Fin N) (DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N) :=
      DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inr 0)
    D * x = 1 → (p + D) * A = D →
      DetLocalizedQuantumQuiverAlgebra.momentMap q oneLoop (fun _ => N) 0 * (1 + x * p) =
        1 + p * x := by
  intro A D hx hp
  have hu := DetLocalizedQuantumQuiverAlgebra.isUnit_factors (q := q) (Q := oneLoop)
    (d := fun _ => N) 0
  have hA : IsUnit A := by
    convert hu.1
    simp [sourceFactor, A]
  have hD : IsUnit D := by
    convert hu.2
    simp [targetFactor, D]
  have hM : DetLocalizedQuantumQuiverAlgebra.momentMap q oneLoop (fun _ => N) 0 =
      D * Ring.inverse A * Ring.inverse D * A := by
    ext i j
    simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment, atVertexMatrix,
      sourceFactor, targetFactor, A, D]
  have key := commutator_formula hA.unit hD.unit hx hp
  rwa [← Ring.inverse_unit, ← Ring.inverse_unit, IsUnit.unit_spec, IsUnit.unit_spec, ← hM] at key

/-- Classically the commutator of a loop on a line is one. -/
theorem classical_loop_value :
    FramedCoordinateRing.momentMap k oneLoop (fun _ => 1) 0 = 1 := by
  let φ := algebraMap (MvPolynomial (oneLoop.Entry fun _ => 1) k)
    (Localization.Away (framedDeterminant k oneLoop (fun _ => 1)))
  let a := φ (MvPolynomial.X ⟨.inl 0, ((0 : Fin 1), (0 : Fin 1))⟩)
  let b := φ (MvPolynomial.X ⟨.inr 0, ((0 : Fin 1), (0 : Fin 1))⟩)
  have hF : framedDeterminant k oneLoop (fun _ => 1) =
      MvPolynomial.X ⟨.inl 0, ((0 : Fin 1), (0 : Fin 1))⟩ *
        MvPolynomial.X ⟨.inr 0, ((0 : Fin 1), (0 : Fin 1))⟩ := by
    simp [framedDeterminant, sourceFactor, targetFactor]
  have hu : IsUnit (a * b) := by
    have h : φ (framedDeterminant k oneLoop (fun _ => 1)) = a * b :=
      (congrArg φ hF).trans (map_mul φ _ _)
    exact h ▸ IsLocalization.Away.algebraMap_isUnit _
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix,
    targetFactor, sourceFactor, Matrix.mul_apply, FramedCoordinateRing.gen]
  change b * Ring.inverse a * Ring.inverse b * a = 1
  calc b * Ring.inverse a * Ring.inverse b * a
      = (b * Ring.inverse b) * (Ring.inverse a * a) := by ring
    _ = 1 := by
      rw [Ring.mul_inverse_cancel _ (isUnit_of_mul_isUnit_right hu),
        Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left hu), one_mul]

/-- The fibre over one for a loop on a line is the whole locus: its ideal is zero. -/
theorem classical_loop_ideal_bot :
    FramedCoordinateRing.fibreIdeal k oneLoop (fun _ => 1) (fun _ => 1) = ⊥ := by
  refine Ideal.span_eq_bot.2 ?_
  rintro z ⟨v, i, j, rfl⟩
  obtain rfl : v = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ v 0
  rw [classical_loop_value]
  simp

/-- The fibre over one for a loop on a line is not empty. -/
theorem classical_loop_ideal_ne_top :
    FramedCoordinateRing.fibreIdeal ℂ oneLoop (fun _ => 1) (fun _ => 1) ≠ ⊤ := by
  obtain ⟨φ, -⟩ := (FramedSanity.loop_points 1 1).2 ⟨one_ne_zero, one_ne_zero⟩
  have := φ.toRingHom.domain_nontrivial
  rw [classical_loop_ideal_bot]
  exact bot_ne_top

/-- The fibre of a loop on a line over `g` is empty when `1 - g` is a unit. -/
theorem classical_loop_ideal_top (g : k) (h : IsUnit (1 - g)) :
    FramedCoordinateRing.fibreIdeal k oneLoop (fun _ => 1) (fun _ => g) = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨(0 : Fin 1), (0 : Fin 1), (0 : Fin 1),
    rfl⟩) ?_
  rw [classical_loop_value]
  have h'' := h.map (algebraMap k (FramedCoordinateRing k oneLoop fun _ => 1))
  rw [map_sub, map_one, Algebra.algebraMap_eq_smul_one] at h''
  simpa [Matrix.sub_apply] using h''

/-- In dimension two the commutator of a loop is not one: at the point `A = (1 1; 0 1)`,
`D = (1 0; 1 1)` the classical moment map is `D A⁻¹ D⁻¹ A = (2 1; 1 1)`. -/
theorem classical_loop_two :
    ∃ φ : FramedCoordinateRing ℂ oneLoop (fun _ => 2) →ₐ[ℂ] ℂ,
      (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 2) (.inl 0)).map φ = !![1, 1; 0, 1] ∧
      (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 2) (.inr 0)).map φ = !![1, 0; 1, 1] ∧
      (FramedCoordinateRing.momentMap ℂ oneLoop (fun _ => 2) 0).map φ = !![2, 1; 1, 1] := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
  let G : oneLoop.MatrixFamily (fun _ => 2) ℂ := Sum.elim (fun _ => A) fun _ => D
  obtain ⟨φ, hφ⟩ := (FramedSanity.loop_points_general 2 G).1.2 ⟨by simp [G, A], by simp [G, D]⟩
  let S : Matrix (Fin 2) (Fin 2) (FramedCoordinateRing ℂ oneLoop fun _ => 2) :=
    FramedCoordinateRing.gen ℂ oneLoop (fun _ => 2) (.inl 0)
  let T : Matrix (Fin 2) (Fin 2) (FramedCoordinateRing ℂ oneLoop fun _ => 2) :=
    FramedCoordinateRing.gen ℂ oneLoop (fun _ => 2) (.inr 0)
  have hA : φ.mapMatrix S = A := Matrix.ext (hφ (.inl 0))
  have hD : φ.mapMatrix T = D := Matrix.ext (hφ (.inr 0))
  have hu := FramedSanity.factors_isUnit (k := ℂ) (Q := oneLoop) (d := fun _ => 2) 0
  have hinv : ∀ M : Matrix (Fin 2) (Fin 2) (FramedCoordinateRing ℂ oneLoop fun _ => 2),
      IsUnit M.det → φ.mapMatrix M⁻¹ = (φ.mapMatrix M)⁻¹ := fun M hM =>
    (Matrix.inv_eq_right_inv (by rw [← map_mul, Matrix.mul_nonsing_inv _ hM, map_one])).symm
  have hμ : FramedCoordinateRing.momentMap ℂ oneLoop (fun _ => 2) 0 = T * S⁻¹ * T⁻¹ * S := by
    ext i j
    simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix, sourceFactor,
      targetFactor, S, T]
  refine ⟨φ, hA, hD, ?_⟩
  have h : φ.mapMatrix (T * S⁻¹ * T⁻¹ * S) = !![2, 1; 1, 1] := by
    rw [map_mul, map_mul, map_mul, hinv S (by simpa [sourceFactor] using hu.1),
      hinv T (by simpa [targetFactor] using hu.2), hA, hD]
    simp [A, D, Matrix.inv_def]
    norm_num
  exact (congrArg φ.mapMatrix hμ).trans h

end Loop

/-- Without arrows at it a vertex has moment map one. -/
theorem no_arrows (q : kˣ) :
    DetLocalizedQuantumQuiverAlgebra.momentMap q ⟨Fin 3, Fin 1, fun _ => 0, fun _ => 1⟩
        (fun _ => 2) 2 = 1 ∧
      FramedCoordinateRing.momentMap k ⟨Fin 3, Fin 1, fun _ => 0, fun _ => 1⟩
        (fun _ => 2) 2 = 1 := by
  simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, FramedCoordinateRing.momentMap,
    momentProduct, arrowMoment]

/-- Two parallel arrows contribute to the quantum moment map in descending order at the target. -/
theorem quantum_order (q : kˣ) :
    let Q : SourceTargetQuiver := ⟨Fin 2, Fin 2, fun _ => 0, fun _ => 1⟩
    let G := DetLocalizedQuantumQuiverAlgebra.gen q Q (fun _ => 2)
    let X : Fin 2 → Matrix (Fin 2) (Fin 2) _ := fun e => G (.inl e)
    let D : Fin 2 → Matrix (Fin 2) (Fin 2) _ := fun e => G (.inr e)
    let c : k := (q : k) - ↑q⁻¹
    DetLocalizedQuantumQuiverAlgebra.momentMap q Q (fun _ => 2) 1 =
      (1 + c • (D 1 * X 1)) * (1 + c • (D 0 * X 0)) := by
  intro Q G X D c
  have hsort : ((Finset.univ : Finset (Fin 2)).sort) = [0, 1] := Fin.sort_univ 2
  simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment, atVertexMatrix,
    targetFactor, X, D, G, Q, c, hsort]

/-- Two parallel arrows contribute in descending order at the target. -/
theorem classical_order :
    let Q : SourceTargetQuiver := ⟨Fin 2, Fin 2, fun _ => 0, fun _ => 1⟩
    let G := FramedCoordinateRing.gen k Q (fun _ => 2)
    let X : Fin 2 → Matrix (Fin 2) (Fin 2) _ := fun e => G (.inl e)
    let D : Fin 2 → Matrix (Fin 2) (Fin 2) _ := fun e => G (.inr e)
    FramedCoordinateRing.momentMap k Q (fun _ => 2) 1 = (1 + D 1 * X 1) * (1 + D 0 * X 0) := by
  intro Q G X D
  have hsort : ((Finset.univ : Finset (Fin 2)).sort) = [0, 1] := Fin.sort_univ 2
  simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix, targetFactor,
    X, D, G, Q, hsort]

/-- In the linear maps `φ`, `ψ` of an arrow `0 → 1` and of its reverse, the transposes of the
coordinate matrices, the contragredient of the value is that of (5.1): `1 + ψ φ` at the source and
`(1 + φ ψ)⁻¹` at the target, in any dimensions. -/
theorem classical_contragredient (d : Fin 2 → ℕ) :
    let X : Matrix (Fin (d 0)) (Fin (d 1)) (FramedCoordinateRing k oneArrow d) :=
      FramedCoordinateRing.gen k oneArrow d (.inl 0)
    let D : Matrix (Fin (d 1)) (Fin (d 0)) (FramedCoordinateRing k oneArrow d) :=
      FramedCoordinateRing.gen k oneArrow d (.inr 0)
    let φ := Xᵀ
    let ψ := Dᵀ
    ((FramedCoordinateRing.momentMap k oneArrow d 0)ᵀ)⁻¹ = 1 + ψ * φ ∧
      ((FramedCoordinateRing.momentMap k oneArrow d 1)ᵀ)⁻¹ = (1 + φ * ψ)⁻¹ := by
  intro X D φ ψ
  have hS : IsUnit (1 + X * D).det := by
    let a := algebraMap (MvPolynomial (oneArrow.Entry d) k)
      (Localization.Away (framedDeterminant k oneArrow d))
    let G : oneArrow.MatrixFamily d (MvPolynomial (oneArrow.Entry d) k) :=
      fun x => Matrix.of fun i j => MvPolynomial.X ⟨x, (i, j)⟩
    have hu : IsUnit (a ((sourceFactor (1 : k) G 0).det * (targetFactor (1 : k) G 0).det)) := by
      have hd : framedDeterminant k oneArrow d =
          (sourceFactor (1 : k) G 0).det * (targetFactor (1 : k) G 0).det := by
        simp [framedDeterminant, G]
      exact hd ▸ IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul, RingHom.map_det] at hu
    have e : a.mapMatrix (sourceFactor (1 : k) G 0) = 1 + X * D := by
      simp [sourceFactor, Matrix.map_add]
      exact congrArg _ (Matrix.map_mul (L := G (.inl 0)) (M := G (.inr 0)) (f := a))
    exact e ▸ isUnit_of_mul_isUnit_left hu
  have h0 : FramedCoordinateRing.momentMap k oneArrow d 0 = (1 + X * D)⁻¹ := by
    ext i j
    simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix,
      sourceFactor]
    rfl
  have h1 : FramedCoordinateRing.momentMap k oneArrow d 1 = 1 + D * X := by
    ext i j
    simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix, targetFactor]
    rfl
  constructor
  · rw [h0, ← Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ hS]
    simp [φ, ψ, Matrix.transpose_mul]
  · rw [h1]
    simp [φ, ψ, Matrix.transpose_mul]

/-- As linear maps the values are those of (5.1) for the opposite orientation: with `ψ : 1 → 0`
as the arrow and `φ` as its reverse, `1 + φ ψ` at the vertex where `ψ` starts and `(1 + ψ φ)⁻¹` at
the one where it ends, in any dimensions. -/
theorem classical_opposite (d : Fin 2 → ℕ) :
    let X : Matrix (Fin (d 0)) (Fin (d 1)) (FramedCoordinateRing k oneArrow d) :=
      FramedCoordinateRing.gen k oneArrow d (.inl 0)
    let D : Matrix (Fin (d 1)) (Fin (d 0)) (FramedCoordinateRing k oneArrow d) :=
      FramedCoordinateRing.gen k oneArrow d (.inr 0)
    let φ := Xᵀ
    let ψ := Dᵀ
    (FramedCoordinateRing.momentMap k oneArrow d 1)ᵀ = 1 + φ * ψ ∧
      (FramedCoordinateRing.momentMap k oneArrow d 0)ᵀ = (1 + ψ * φ)⁻¹ := by
  intro X D φ ψ
  constructor
  · have h : FramedCoordinateRing.momentMap k oneArrow d 1 = 1 + D * X := by
      ext i j
      simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix,
        targetFactor]
      rfl
    rw [h]
    simp [φ, ψ, Matrix.transpose_mul]
  · have h : FramedCoordinateRing.momentMap k oneArrow d 0 = (1 + X * D)⁻¹ := by
      ext i j
      simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix,
        sourceFactor]
      rfl
    rw [h, Matrix.transpose_nonsing_inv]
    simp [φ, ψ, Matrix.transpose_mul]

/-- The classical moment map is invertible at every vertex of every finite quiver. -/
theorem classical_isUnit {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
    [Fintype Q.I₁] (d : Q.I₀ → ℕ) (v : Q.I₀) :
    IsUnit (FramedCoordinateRing.momentMap k Q d v) := by
  have hat : ∀ {x : Q.I₀} (h : x = v) {M : Matrix (Fin (d x)) (Fin (d x)) _}, IsUnit M →
      IsUnit (atVertexMatrix (B := FramedCoordinateRing k Q d) h M) := fun h _ hM => by
    subst h
    exact hM
  have h := fun e => FramedSanity.factors_isUnit (k := k) (Q := Q) (d := d) e
  simp only [← Matrix.isUnit_iff_isUnit_det] at h
  refine List.prod_isUnit ?_
  intro M hM
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hM
  obtain ⟨hS, hT⟩ := h e
  unfold arrowMoment
  split_ifs with hs ht ht
  · exact (((hat ht hT).mul (hat hs (Matrix.isUnit_nonsing_inv_iff.2 hS))).mul
      (hat ht (Matrix.isUnit_nonsing_inv_iff.2 hT))).mul (hat hs hS)
  · exact hat hs (Matrix.isUnit_nonsing_inv_iff.2 hS)
  · exact hat ht hT
  · exact isUnit_one

/-- The fibre over units `g` is that of the inverse of the moment map over `g⁻¹`, so by
`classical_contragredient` that of (5.1) read literally over `g⁻¹`. -/
theorem classical_fibre_inverse {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
    [Fintype Q.I₁] (d : Q.I₀ → ℕ) (g : Q.I₀ → kˣ) :
    FramedCoordinateRing.fibreIdeal k Q d (fun v => (g v : k)) =
      Ideal.span {z | ∃ v i j, z = ((FramedCoordinateRing.momentMap k Q d v)ᵀ⁻¹ -
        (↑(g v)⁻¹ : k) • (1 : Matrix (Fin (d v)) (Fin (d v)) (FramedCoordinateRing k Q d)))
          i j} := by
  have key : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) (FramedCoordinateRing k Q d))
      (I : Ideal (FramedCoordinateRing k Q d)) (u : kˣ), IsUnit M →
      (∀ i j, (M - (u : k) • 1) i j ∈ I) →
      ∀ i j, ((M⁻¹)ᵀ - (↑u⁻¹ : k) • 1) i j ∈ I := by
    intro n M I u hM hI i j
    have e : M⁻¹ - (↑u⁻¹ : k) • 1 = (-(↑u⁻¹ : k)) • (M⁻¹ * (M - (u : k) • 1)) := by
      erw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ (M.isUnit_iff_isUnit_det.1 hM),
        Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, neg_mul, Units.inv_mul]
      module
    have e' := congrFun (congrFun e j) i
    rw [show ((M⁻¹)ᵀ - (↑u⁻¹ : k) • 1) i j = (M⁻¹ - (↑u⁻¹ : k) • 1) j i from by
      simp [Matrix.one_apply, eq_comm], e', Matrix.smul_apply, Algebra.smul_def, Matrix.mul_apply]
    exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hI l i))
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) <;> rintro z ⟨v, i, j, rfl⟩
  · have hu : IsUnit ((FramedCoordinateRing.momentMap k Q d v)ᵀ⁻¹) :=
      Matrix.isUnit_nonsing_inv_iff.2 ((Matrix.isUnit_transpose _).2 (classical_isUnit d v))
    have h := key _ (Ideal.span {z | ∃ v i j, z = ((FramedCoordinateRing.momentMap k Q d v)ᵀ⁻¹ -
      (↑(g v)⁻¹ : k) • (1 : Matrix (Fin (d v)) (Fin (d v)) (FramedCoordinateRing k Q d))) i j})
      (g v)⁻¹ hu (fun i j => Ideal.subset_span ⟨v, i, j, rfl⟩) i j
    rwa [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      ((Matrix.isUnit_transpose _).2 (classical_isUnit d v))), Matrix.transpose_transpose,
      inv_inv] at h
  · rw [← Matrix.transpose_nonsing_inv]
    exact key _ (FramedCoordinateRing.fibreIdeal k Q d fun v => (g v : k)) (g v)
      (classical_isUnit d v) (fun i j => Ideal.subset_span ⟨v, i, j, rfl⟩) i j

/-- At the target of an arrow between lines the classical moment map is `1 + ∂ x`. -/
theorem classical_target :
    FramedCoordinateRing.momentMap k oneArrow (fun _ => 1) 1 0 0 =
      1 + FramedCoordinateRing.gen k oneArrow (fun _ => 1) (.inr 0) 0 0 *
        FramedCoordinateRing.gen k oneArrow (fun _ => 1) (.inl 0) 0 0 := by
  simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix, targetFactor,
    Matrix.mul_apply]

/-- At the source of an arrow between lines the classical moment map is inverse to `1 + x ∂`. -/
theorem classical_source :
    FramedCoordinateRing.momentMap k oneArrow (fun _ => 1) 0 0 0 *
        (1 + FramedCoordinateRing.gen k oneArrow (fun _ => 1) (.inl 0) 0 0 *
          FramedCoordinateRing.gen k oneArrow (fun _ => 1) (.inr 0) 0 0) = 1 := by
  let a := algebraMap (MvPolynomial (oneArrow.Entry fun _ => 1) k)
    (Localization.Away (framedDeterminant k oneArrow fun _ => 1))
  have hd : framedDeterminant k oneArrow (fun _ => 1) =
      (1 + MvPolynomial.X ⟨.inl 0, ((0 : Fin 1), (0 : Fin 1))⟩ *
          MvPolynomial.X ⟨.inr 0, ((0 : Fin 1), (0 : Fin 1))⟩) *
        (1 + MvPolynomial.X ⟨.inr 0, ((0 : Fin 1), (0 : Fin 1))⟩ *
          MvPolynomial.X ⟨.inl 0, ((0 : Fin 1), (0 : Fin 1))⟩) := by
    simp [framedDeterminant, sourceFactor, targetFactor, Matrix.mul_apply]
  have h := (congrArg IsUnit ((congrArg a hd).trans (map_mul a _ _))).mp
    (IsLocalization.Away.algebraMap_isUnit _)
  have h' := isUnit_of_mul_isUnit_left h
  rw [map_add, map_one, map_mul] at h'
  have hμ : FramedCoordinateRing.momentMap k oneArrow (fun _ => 1) 0 0 0 =
      Ring.inverse (1 + FramedCoordinateRing.gen k oneArrow (fun _ => 1) (.inl 0) 0 0 *
        FramedCoordinateRing.gen k oneArrow (fun _ => 1) (.inr 0) 0 0) := by
    simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix, sourceFactor,
      Matrix.mul_apply]
  rw [hμ]
  exact Ring.inverse_mul_cancel _ h'

/-- The fibre over the identity of an arrow between lines contains the equation `∂ x = 0`. -/
theorem arrow_fibre :
    FramedCoordinateRing.gen k oneArrow (fun _ => 1) (.inr 0) 0 0 *
        FramedCoordinateRing.gen k oneArrow (fun _ => 1) (.inl 0) 0 0 ∈
      FramedCoordinateRing.fibreIdeal k oneArrow (fun _ => 1) (fun _ => 1) := by
  refine Ideal.subset_span ⟨(1 : Fin 2), (0 : Fin 1), (0 : Fin 1), ?_⟩
  simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix, targetFactor,
    Matrix.mul_apply]

section Frobenius

/-- In `D_q(1 → 1)°` at a root of unity of odd order, `1 + c^ℓ x^ℓ ∂^ℓ` is the `ℓ`-th power of
`1 + c x ∂`, with `c = q - q⁻¹`. -/
theorem arrow_factor_pow {ℓ : ℕ} (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (hℓ : Odd ℓ) :
    (1 + ((q : ℂ) - ↑q⁻¹) • (arrowX q * arrowD q)) ^ ℓ =
      1 + ((q : ℂ) - ↑q⁻¹) ^ ℓ • (arrowX q ^ ℓ * arrowD q ^ ℓ) := by
  set c : ℂ := (q : ℂ) - ↑q⁻¹
  set g := 1 + c • (arrowX q * arrowD q) with hgdef
  let ω : ℂ := ((q : ℂ) ^ 2)⁻¹
  have hq0 : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
  have hcq : c * q + 1 = (q : ℂ) ^ 2 := by rw [sub_mul, Units.inv_mul, pow_two]; ring
  have hdg : arrowD q * g = (q : ℂ) ^ 2 • (g * arrowD q) := by
    rw [hgdef, mul_add, mul_one, mul_smul_comm, ← mul_assoc (arrowD q), arrow_exchange]
    simp only [add_mul, one_mul, smul_mul_assoc, smul_add, smul_smul]
    match_scalars
    all_goals first | linear_combination hcq | ring
  have hgd : ∀ n : ℕ, g * arrowD q ^ n = ω ^ n • (arrowD q ^ n * g) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : g * arrowD q = ω • (arrowD q * g) := by
        rw [hdg, smul_smul, inv_mul_cancel₀ hq0, one_smul]
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul,
        ← mul_assoc, ← pow_succ]
  have key : ∀ n : ℕ, c ^ n • (arrowX q ^ n * arrowD q ^ n) =
      Polynomial.aeval g (∏ i ∈ Finset.range n,
        (Polynomial.C (ω ^ i) * Polynomial.X - 1)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, map_mul, ← ih]
      have hxd : c • (arrowX q * arrowD q) = g - 1 := by rw [hgdef, add_sub_cancel_left]
      have hP : Polynomial.aeval g (Polynomial.C (ω ^ n) * Polynomial.X - 1) = ω ^ n • g - 1 := by
        simp [Algebra.smul_def]
      rw [hP]
      calc c ^ (n + 1) • (arrowX q ^ (n + 1) * arrowD q ^ (n + 1))
          = c ^ n • (arrowX q ^ n * (c • (arrowX q * arrowD q) * arrowD q ^ n)) := by
            rw [pow_succ (arrowX q), pow_succ' (arrowD q), smul_mul_assoc, mul_smul_comm,
              smul_smul, ← pow_succ c]
            simp only [mul_assoc]
        _ = c ^ n • (arrowX q ^ n * (arrowD q ^ n * (ω ^ n • g - 1))) := by
            rw [hxd, sub_mul, one_mul, hgd, mul_sub (arrowD q ^ n), mul_one, mul_smul_comm]
        _ = c ^ n • (arrowX q ^ n * arrowD q ^ n) * (ω ^ n • g - 1) := by
            rw [smul_mul_assoc, ← mul_assoc]
  have hω : IsPrimitiveRoot ω ℓ := (hq.pow_of_coprime 2 hℓ.coprime_two_left).inv
  have hprod : ∏ i ∈ Finset.range ℓ, (Polynomial.C (ω ^ i) * Polynomial.X - 1) =
      Polynomial.X ^ ℓ - 1 := Polynomial.funext fun u => by
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
    rw [← QuiverFrobenius.prod_mul_pow_sub_one hω hℓ u]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [key ℓ, hprod]
  simp

variable {ℓ : ℕ} (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (hℓ : Odd ℓ)
  (φ : FramedCoordinateRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ]
    DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1))
  (hx : φ (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0) =
    ((q : ℂ) - ↑q⁻¹) ^ ℓ • arrowX q ^ ℓ)
  (hd : φ (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0) = arrowD q ^ ℓ)
include hq hℓ hx hd

/-- The Frobenius of an arrow between lines carries the classical moment map to the `ℓ`-th power
of the quantum one at both ends, so the inverted factor sits at the source for both. -/
theorem frobenius_momentMap :
    ∀ v : Fin 2, φ (FramedCoordinateRing.momentMap ℂ oneArrow (fun _ => 1) v 0 0) =
      DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) v 0 0 ^ ℓ := by
  set μ₀ := DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 0 0 0
  set g := 1 + ((q : ℂ) - ↑q⁻¹) • (arrowX q * arrowD q)
  obtain ⟨hμg, hgμ⟩ : μ₀ * g = 1 ∧ g * μ₀ = 1 := arrow_source q
  have hμ₁ : DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 1 0 0 =
      (q : ℂ) ^ 2 • g := by
    have h := congrArg (· * g) (arrow_product q)
    rw [mul_assoc, hμg, mul_one, smul_one_mul] at h
    exact h
  have hxd : φ (1 + FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0 *
      FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0) = g ^ ℓ := by
    rw [map_add, map_one, map_mul, hx, hd, smul_mul_assoc, arrow_factor_pow q hq hℓ]
  intro v
  fin_cases v
  · have h := congrArg φ (classical_source (k := ℂ))
    rw [map_mul, map_one, hxd] at h
    exact left_inv_eq_right_inv h
      ((Commute.mul_pow (show Commute g μ₀ from hgμ.trans hμg.symm) ℓ).symm.trans
        (by rw [hgμ, one_pow]))
  · change φ (FramedCoordinateRing.momentMap ℂ oneArrow (fun _ => 1) 1 0 0) =
      DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) 1 0 0 ^ ℓ
    rw [classical_target, mul_comm (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0),
      hxd, hμ₁, smul_pow, ← pow_mul, mul_comm 2, pow_mul, hq.pow_eq_one, one_pow, one_smul]

/-- That Frobenius carries the fibre over the `ℓ`-th powers into the quantum moment ideal of the
scalars themselves. -/
theorem frobenius_fibreIdeal (ξ : Fin 2 → ℂ)
    {z : FramedCoordinateRing ℂ oneArrow (fun _ => 1)}
    (hz : z ∈ FramedCoordinateRing.fibreIdeal ℂ oneArrow (fun _ => 1) fun v => ξ v ^ ℓ) :
    φ z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow (fun _ => 1) ξ := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul r a _ ha => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
  | mem a ha =>
    obtain ⟨v, i, j, rfl⟩ := ha
    obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
    obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    let μ := DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) v 0 0
    have hm : μ - ξ v • 1 ∈
        DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow (fun _ => 1) ξ :=
      Ideal.subset_span ⟨v, (0 : Fin 1), (0 : Fin 1), by simp [μ]⟩
    obtain ⟨w, hw⟩ : ∃ w, w * (μ - ξ v • 1) = μ ^ ℓ - (ξ v • 1) ^ ℓ :=
      ⟨_, ((Commute.one_right μ).smul_right (ξ v)).geom_sum₂_mul ℓ⟩
    have hmem := Ideal.mul_mem_left _ w hm
    rw [hw, smul_pow, one_pow] at hmem
    have he := frobenius_momentMap q hq hℓ φ hx hd v
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, map_sub, map_smul, map_one]
    exact he ▸ hmem

end Frobenius

section Homomorphism

open QuiverFrobenius

variable (q : kˣ) {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  (d : Q.I₀ → ℕ)

/-- For every finite quiver the quantum moment map satisfies the reflection equation and is
invertible at every vertex; so the descending order is consistent with the relations. -/
theorem quantum_reflection (v : Q.I₀) :
    IsReflection q (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v) ∧
      IsUnit (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v) := by
  rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq]
  exact isReflection_momentProduct DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen v

/-- For every finite quiver the quantum moment map satisfies the moment map equation with the
generators of every arrow, loops included: `μ₁ R P₂ R⁻¹ = R₂₁⁻¹ P₂ R₂₁ μ₁`, the `R`-matrices
those of the vertices.  So the commutator at a loop and the inverse at the rows of `X` are those
of a quantum moment map in the sense of Definition 3.7. -/
theorem quantum_equation (v : Q.I₀) (x : Q.I₁ ⊕ Q.I₁) :
    Crosses q (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v)
      (DetLocalizedQuantumQuiverAlgebra.gen q Q d x) := by
  rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq]
  exact crosses_momentProduct DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen v x

omit [Fintype Q.I₁] in
/-- The matrices that are inverted in it are units. -/
theorem factors_isUnit (e : Q.I₁) :
    IsUnit (sourceFactor ((q : k) - ↑q⁻¹) (DetLocalizedQuantumQuiverAlgebra.gen q Q d) e) ∧
      IsUnit (targetFactor ((q : k) - ↑q⁻¹) (DetLocalizedQuantumQuiverAlgebra.gen q Q d) e) :=
  let h := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
  ⟨⟨⟨_, _, h.source_mul e, h.mul_source e⟩, rfl⟩, ⟨⟨_, _, h.target_mul e, h.mul_target e⟩, rfl⟩⟩

/-- So it is a homomorphism out of `O_q(GL_d)`, and the moment ideal of `ξ` is the left ideal
`D_q μ_q(ker ξ_q)` of the characters `ξ_q` with values `ξ` on the generators. -/
theorem momentIdeal_eq_iSup_ker (ξ : Q.I₀ → kˣ) :
    ∃ (φ : ∀ v, ReflectionAlgebra q (d v) →ₐ[k] DetLocalizedQuantumQuiverAlgebra q Q d)
      (χ : ∀ v, ReflectionAlgebra q (d v) →ₐ[k] k),
      (∀ v i j, φ v (reflGen q (d v) i j) =
        DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v i j) ∧
      (∀ v i j, χ v (reflGen q (d v) i j) = if i = j then (ξ v : k) else 0) ∧
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d (fun v => (ξ v : k)) =
        ⨆ v, Ideal.span (φ v '' {x | χ v x = 0}) := by
  have hμ : ∀ v, ∃ φ : ReflectionAlgebra q (d v) →ₐ[k] DetLocalizedQuantumQuiverAlgebra q Q d,
      ∀ i j, φ (reflGen q (d v) i j) =
        DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v i j := fun v => by
    obtain ⟨hr, hu⟩ := quantum_reflection q d v
    obtain ⟨M', h1, h2⟩ := isUnit_iff_exists.1 hu
    exact ⟨reflectionLift _ M' hr h1 h2, fun i j => reflectionLift_gen ..⟩
  choose φ hφ using hμ
  choose χ hχ _ using fun v => exists_scalarCharacter (q := q) (N := d v) (ξ v)
  refine ⟨φ, χ, hφ, hχ, ?_⟩
  have h : ∀ v, Ideal.span (φ v '' {x | χ v x = 0}) = Ideal.span {z | ∃ i j, z =
      (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v - (ξ v : k) • 1) i j} := fun v => by
    rw [span_image_ker_eq (φ v) (ξ v) (χ v) (hχ v),
      show (reflGen q (d v)).map (φ v) = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v from
        Matrix.ext (hφ v)]
  simp only [h, ← Ideal.span_iUnion]
  rw [DetLocalizedQuantumQuiverAlgebra.momentIdeal]
  congr 1
  ext z
  simp

end Homomorphism

end QuantumGroup.MomentMapSanity

end
