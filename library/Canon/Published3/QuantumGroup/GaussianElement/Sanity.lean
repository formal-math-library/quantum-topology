/-
Tests for the Gaussian elements in the Cartan part of the h-adic quantum group.
-/
import Canon.Published3.QuantumGroup.GaussianElement
import Canon.QuantumGroup.UhCartan.Sanity
import Canon.Hadic.Antipode
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.UhKillingRibbon
import Canon.Lemmas.QuantumGroup.UhWeightVector
import Canon.Lemmas.RootSystem.RankOne

/-!
# Tests for `Published3.QuantumGroup.gaussianElement`

* `gaussianElement_neg_twoRho_eq`: the source's element, `K_{-2ρ} μ(D⁻¹)` for the Cartan part `D`
  of the universal R-matrix and the multiplication `μ`.
* `gaussianElement_mul`, `gaussianElement_zero`: products, and the value `K_γ` at `s = 0`.
* `comul_gaussianElement`: the coproduct of `K_γ exp (s h Q)`.
* `gaussianElement_mul_E`: the commutation with the generators `E_l`.
* `map_gaussianElement_apply`: the action on a vector of weight `λ`.
-/

namespace Published3.QuantumGroup

open PowerSeries _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The multiplication sends the powers of the exponent `∑ d_i c_ij d_j H_i ⊗̂ H_j` of the Cartan
part of the R-matrix to the powers of `∑ d_i c_ij d_j H_i H_j`. -/
theorem mulMap_cartanExponent_pow (m : ℕ) :
    Hadic.mulMap k LinearMap.id LinearMap.id (UhB.rMatrix.cartanExponent k C t ^ m) =
      (∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (UhB.H k C t i * UhB.H k C t j)) ^ m := by
  have key : ∀ z ∈ Submodule.span k⟦X⟧
      {z | ∃ a b : UhB k C t, (∀ i, Commute (UhB.H k C t i) a) ∧ z = Hadic.tmul k a b},
      UhB.rMatrix.cartanExponent k C t * z ∈ Submodule.span k⟦X⟧
        {z | ∃ a b : UhB k C t, (∀ i, Commute (UhB.H k C t i) a) ∧ z = Hadic.tmul k a b} ∧
      Hadic.mulMap k LinearMap.id LinearMap.id (UhB.rMatrix.cartanExponent k C t * z) =
        (∑ i, ∑ j,
          (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
            (UhB.H k C t i * UhB.H k C t j)) *
          Hadic.mulMap k LinearMap.id LinearMap.id z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, ha, rfl⟩ := hz
      rw [UhB.rMatrix.cartanExponent, Finset.sum_mul]
      simp only [Finset.sum_mul, smul_mul_assoc, Hadic.tmul_mul_tmul]
      refine ⟨Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, fun l =>
          (show Commute _ _ from UhB.H_mul_H k C t l i).mul_right (ha l), rfl⟩), ?_⟩
      simp only [map_sum, map_smul, Hadic.mulMap_tmul, LinearMap.id_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc (UhB.H k C t i) a, ← mul_assoc a, ← (ha j).eq]
      simp only [mul_assoc]
    | zero => exact ⟨by rw [mul_zero]; exact zero_mem _, by rw [mul_zero, map_zero, mul_zero]⟩
    | add x y _ _ hx hy =>
      exact ⟨by rw [mul_add]; exact add_mem hx.1 hy.1,
        by rw [mul_add, map_add, hx.2, hy.2, map_add, mul_add]⟩
    | smul c x _ hx =>
      exact ⟨by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx.1,
        by rw [mul_smul_comm, map_smul, hx.2, map_smul, mul_smul_comm]⟩
  have h : UhB.rMatrix.cartanExponent k C t ^ m ∈ Submodule.span k⟦X⟧
        {z | ∃ a b : UhB k C t, (∀ i, Commute (UhB.H k C t i) a) ∧ z = Hadic.tmul k a b} ∧
      Hadic.mulMap k LinearMap.id LinearMap.id (UhB.rMatrix.cartanExponent k C t ^ m) =
        (∑ i, ∑ j,
          (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
            (UhB.H k C t i * UhB.H k C t j)) ^ m := by
    induction m with
    | zero =>
      refine ⟨Submodule.subset_span ⟨1, 1, fun _ => Commute.one_right _, ?_⟩, ?_⟩
      · rw [pow_zero, Hadic.tmul_one_one]
      · rw [pow_zero, pow_zero, ← Hadic.tmul_one_one, Hadic.mulMap_tmul, LinearMap.id_apply,
          mul_one]
    | succ m ih => rw [pow_succ', (key _ ih.1).2, ih.2, pow_succ']; exact ⟨(key _ ih.1).1, rfl⟩
  exact h.2

/-- The element `Q = ∑ d_i c_ij d_j H_i H_j`, of which the Gaussian elements contain the
exponentials. -/
theorem quadratic_eq_mulMap :
    (∑ i, ∑ j,
      (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
        (UhB.H k C t i * UhB.H k C t j)) =
      Hadic.mulMap k LinearMap.id LinearMap.id (UhB.rMatrix.cartanExponent k C t) := by
  simpa only [pow_one] using (mulMap_cartanExponent_pow k C t 1).symm

/-- The multiplication sends `exp (s h ∑ d_i c_ij d_j H_i ⊗̂ H_j)` to
`exp (s h ∑ d_i c_ij d_j H_i H_j)`. -/
theorem mulMap_cartan (s : k⟦X⟧) :
    Hadic.mulMap k LinearMap.id LinearMap.id (UhB.rMatrix.cartan k C t s) =
      Hadic.exp k ((X * s : k⟦X⟧) • ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (UhB.H k C t i * UhB.H k C t j)) := by
  have h1 := (Hadic.hasSum_tsum_smul_pow k
    (fun m : ℕ => (PowerSeries.C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧))
    (x := (X * s : k⟦X⟧) • UhB.rMatrix.cartanExponent k C t)
    ⟨s • UhB.rMatrix.cartanExponent k C t, mul_smul _ _ _⟩).map k
      (Hadic.mulMap k (A := UhB k C t) LinearMap.id LinearMap.id)
  refine (Hadic.tsum_eq_of_hasSum k ?_).symm
  have h2 : UhB.rMatrix.cartan k C t s = Hadic.tsum k fun m : ℕ =>
      (PowerSeries.C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧) •
        ((X * s : k⟦X⟧) • UhB.rMatrix.cartanExponent k C t) ^ m := rfl
  rw [← h2] at h1
  convert h1 using 2 with m
  rw [map_smul, smul_pow (X * s) (UhB.rMatrix.cartanExponent k C t), map_smul,
    mulMap_cartanExponent_pow, ← smul_pow]

variable (hC : C.IsFiniteType)

/-- **The source's element**: for `γ = -2ρ` and `s = -t` the Gaussian element is
`r₀ = K_{-2ρ} μ(D⁻¹)`, where `D` is the Cartan part of the universal R-matrix and `μ` the
multiplication. -/
theorem gaussianElement_neg_twoRho_eq :
    gaussianElement k C t hC (-C.twoRho) (-t) =
      (UhB.rootK k C t (-C.twoRho) : UhB k C t) *
        Hadic.mulMap k LinearMap.id LinearMap.id
          (((UhB.diagonalPart k C t hC)⁻¹ :
            (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
            Hadic.completedTensor k (UhB k C t) (UhB k C t)) :=
  congrArg (_ * ·) (mulMap_cartan k C t (-t)).symm

/-- At `s = 0` the Gaussian element is `K_γ`. -/
theorem gaussianElement_zero (γ : I →₀ ℤ) :
    gaussianElement k C t hC γ 0 = UhB.rootK k C t γ := by
  rw [gaussianElement, mul_zero, zero_smul, Hadic.exp_zero, mul_one]

/-- The element `∑ d_i c_ij d_j H_i H_j` commutes with what commutes with the `H_i`. -/
theorem commute_quadratic {x : UhB k C t} (hx : ∀ i, Commute (UhB.H k C t i) x) :
    Commute (∑ i, ∑ j,
      (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
        (UhB.H k C t i * UhB.H k C t j)) x :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
    ((hx i).mul_left (hx j)).smul_left _

/-- The Gaussian element is the exponential of `h (t H_γ + s Q)`. -/
theorem gaussianElement_eq_exp (γ : I →₀ ℤ) (s : k⟦X⟧) :
    gaussianElement k C t hC γ s = Hadic.exp k ((X : k⟦X⟧) • (t • UhB.rootH k C t γ +
      s • ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (UhB.H k C t i * UhB.H k C t j))) := by
  rw [Hadic.exp_smul_add k (((commute_quadratic k C t fun i =>
    (UhB.KillingRibbon.rootH_commute_H k C t γ i).symm).symm.smul_left t).smul_right s),
    smul_smul, smul_smul, gaussianElement, UhB.rootK_eq_cartanEval, UhB.cartanEval_exp_eq_exp]

/-- The exponents of the Gaussian elements commute. -/
theorem commute_exponent (γ δ : I →₀ ℤ) (s r : k⟦X⟧) :
    Commute (t • UhB.rootH k C t γ + s • ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (UhB.H k C t i * UhB.H k C t j))
      (t • UhB.rootH k C t δ + r • ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (UhB.H k C t i * UhB.H k C t j)) := by
  have h1 : ∀ l, Commute (UhB.H k C t l) (t • UhB.rootH k C t δ + r • ∑ i, ∑ j,
      (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
        (UhB.H k C t i * UhB.H k C t j)) := fun l =>
    ((UhB.KillingRibbon.rootH_commute_H k C t δ l).symm.smul_right t).add_right
      ((commute_quadratic k C t fun i => UhB.H_mul_H k C t i l).symm.smul_right r)
  refine Commute.add_left (Commute.smul_left ?_ t) ((commute_quadratic k C t h1).smul_left s)
  rw [UhB.rootH_eq_sum_zsmul_H k C t γ]
  unfold Finsupp.sum
  exact Commute.sum_left _ _ _ fun i _ => (h1 i).smul_left _

/-- The Gaussian elements multiply by adding `γ` and `s`; in particular they are invertible. -/
theorem gaussianElement_mul (γ δ : I →₀ ℤ) (s r : k⟦X⟧) :
    gaussianElement k C t hC γ s * gaussianElement k C t hC δ r =
      gaussianElement k C t hC (γ + δ) (s + r) := by
  have hH : UhB.rootH k C t (γ + δ) = UhB.rootH k C t γ + UhB.rootH k C t δ := by
    rw [UhB.rootH_eq_sum_zsmul_H, UhB.rootH_eq_sum_zsmul_H, UhB.rootH_eq_sum_zsmul_H]
    exact Finsupp.sum_add_index' (fun i => by rw [zero_mul, zero_smul])
      fun i m n => by rw [add_mul, add_smul]
  rw [gaussianElement_eq_exp, gaussianElement_eq_exp, gaussianElement_eq_exp,
    ← Hadic.exp_smul_add k (commute_exponent k C t γ δ s r), hH]
  congr 2
  rw [smul_add, add_smul]
  abel

/-- `Δ Q = Q ⊗̂ 1 + 1 ⊗̂ Q + 2 ∑ d_i c_ij d_j H_i ⊗̂ H_j`. -/
theorem comul_quadratic :
    UhB.comul k C t (∑ i, ∑ j,
      (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
        (UhB.H k C t i * UhB.H k C t j)) =
      Hadic.inl k (UhB k C t) (UhB k C t) (∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (UhB.H k C t i * UhB.H k C t j)) +
      Hadic.inr k (UhB k C t) (UhB k C t) (∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (UhB.H k C t i * UhB.H k C t j)) +
      (2 : k⟦X⟧) • UhB.rMatrix.cartanExponent k C t := by
  have hsymm : (∑ i, ∑ j,
      (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
        Hadic.tmul k (UhB.H k C t j) (UhB.H k C t i)) = UhB.rMatrix.cartanExponent k C t := by
    rw [Finset.sum_comm, UhB.rMatrix.cartanExponent]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [UhB.rMatrix.invPairing_symm C i j]
    congr 3
    ring
  have h : ∀ i j, UhB.comul k C t (UhB.H k C t i * UhB.H k C t j) =
      Hadic.inl k (UhB k C t) (UhB k C t) (UhB.H k C t i * UhB.H k C t j) +
        Hadic.inr k (UhB k C t) (UhB k C t) (UhB.H k C t i * UhB.H k C t j) +
        (Hadic.tmul k (UhB.H k C t i) (UhB.H k C t j) +
          Hadic.tmul k (UhB.H k C t j) (UhB.H k C t i)) := fun i j => by
    rw [map_mul, UhB.comul_H, UhB.comul_H, Hadic.inl_apply, Hadic.inr_apply, mul_add, add_mul,
      add_mul]
    simp only [Hadic.tmul_mul_tmul, mul_one, one_mul]
    abel
  simp only [map_sum, map_smul, h, smul_add, Finset.sum_add_distrib]
  rw [hsymm, two_smul, UhB.rMatrix.cartanExponent]

/-- The coproduct of the Gaussian elements: `Δ(g) = (g ⊗̂ g) exp (2 s h ∑ d_i c_ij d_j H_i ⊗̂ H_j)`
for `g = K_γ exp (s h Q)`.  For `s = -t` the last factor is `D⁻²`. -/
theorem comul_gaussianElement (γ : I →₀ ℤ) (s : k⟦X⟧) :
    UhB.comul k C t (gaussianElement k C t hC γ s) =
      Hadic.tmul k (gaussianElement k C t hC γ s) (gaussianElement k C t hC γ s) *
        UhB.rMatrix.cartan k C t (2 * s) := by
  have hH : ∀ l, Commute (UhB.H k C t l) (t • UhB.rootH k C t γ + s • ∑ i, ∑ j,
      (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
        (UhB.H k C t i * UhB.H k C t j)) := fun l =>
    ((UhB.KillingRibbon.rootH_commute_H k C t γ l).symm.smul_right t).add_right
      ((commute_quadratic k C t fun i => UhB.H_mul_H k C t i l).symm.smul_right s)
  have hlr : Commute
      (Hadic.inl k (UhB k C t) (UhB k C t) (t • UhB.rootH k C t γ + s • ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (UhB.H k C t i * UhB.H k C t j)))
      (Hadic.inr k (UhB k C t) (UhB k C t) (t • UhB.rootH k C t γ + s • ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (UhB.H k C t i * UhB.H k C t j))) := by
    rw [commute_iff_eq, Hadic.inl_mul_inr, Hadic.inr_mul_inl]
  have hκ := (((UhB.rMatrix.cartanExponent_commute_tmul k C t hH fun i =>
      Commute.one_right _).add_right (UhB.rMatrix.cartanExponent_commute_tmul k C t
        (fun i => Commute.one_right _) hH)).symm).smul_right (2 * s)
  rw [← Hadic.inl_apply, ← Hadic.inr_apply] at hκ
  rw [← Hadic.inl_mul_inr, gaussianElement_eq_exp, Hadic.map_exp_smul, Hadic.map_exp_smul,
    Hadic.map_exp_smul, ← Hadic.exp_smul_add k hlr, UhB.rMatrix.cartan_eq, mul_smul,
    ← Hadic.exp_smul_add k hκ]
  congr 2
  rw [map_add, map_smul, map_smul, UhB.comul_rootH, comul_quadratic]
  simp only [map_add, map_smul, smul_add, smul_smul, mul_comm s 2]
  abel

/-- On a vector of weight `λ`, `H_i v = n i • v`, the Gaussian element acts as the scalar
`exp (t h (γ, λ) + s h (λ, λ))`, where `(γ, λ) = ∑ γ_i d_i n_i` and
`(λ, λ) = ∑ d_i c_ij d_j n_i n_j`. -/
theorem map_gaussianElement_apply {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V)
    (γ : I →₀ ℤ) (s : k⟦X⟧) {n : I → ℤ} {v : V}
    (hv : ∀ i, ρ (UhB.H k C t i) v = (n i : k⟦X⟧) • v) :
    ρ (gaussianElement k C t hC γ s) v =
      (exp k).subst (X * (t * ((∑ i, γ i * (C.d i : ℤ) * n i : ℤ) : k⟦X⟧) +
        s * ∑ i, ∑ j, (PowerSeries.C (algebraMap ℚ k
          (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) * ((n i * n j : ℤ) : k⟦X⟧))) •
        v := by
  rw [gaussianElement_eq_exp]
  refine Hadic.exp_apply_eq_smul ρ ⟨_, rfl⟩ (by simp) ?_
  have h1 : ρ (UhB.rootH k C t γ) v = ((∑ i, γ i * (C.d i : ℤ) * n i : ℤ) : k⟦X⟧) • v := by
    rw [UhB.rootH_eq_sum_zsmul_H, Finsupp.sum_fintype _ _ fun i => by rw [zero_mul, zero_smul],
      map_sum, LinearMap.sum_apply, Int.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, LinearMap.smul_apply, hv, ← Int.cast_smul_eq_zsmul k⟦X⟧, smul_smul,
      Int.cast_mul (γ i * C.d i)]
  have h2 : ∀ i j, ρ (UhB.H k C t i * UhB.H k C t j) v = ((n i * n j : ℤ) : k⟦X⟧) • v :=
    fun i j => by
      rw [map_mul, Module.End.mul_apply, hv, map_smul, hv, smul_smul, Int.cast_mul, mul_comm]
  simp only [map_smul, map_add, map_sum, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, h1, h2, smul_smul, ← Finset.sum_smul, ← add_smul, Finset.mul_sum]

/-- In rank one, with the symmetrizer `d`, the Gaussian elements are
`K ^ e exp (s h (d / 2) H²)`. -/
theorem gaussianElement_rank_one (C : CartanDatum (Fin 1)) (e : ℤ) (s : k⟦X⟧) :
    gaussianElement k C t (CartanDatum.isFiniteType_fin_one C) (Finsupp.single 0 e) s =
      ((UhB.K k C t 0 ^ e : (UhB k C t)ˣ) : UhB k C t) *
        Hadic.exp k ((X * s * PowerSeries.C (algebraMap ℚ k (C.d 0 / 2)) : k⟦X⟧) •
          UhB.H k C t 0 ^ 2) := by
  have hd : (C.d 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos 0).ne'
  have hc : (C.d 0 : ℚ) * UhB.rMatrix.invPairing C 0 0 * C.d 0 = C.d 0 / 2 := by
    rw [UhB.rMatrix.invPairing, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      Ring.inverse_eq_inv', Matrix.of_apply, CartanDatum.pairing, CartanDatum.cartan_diag]
    push_cast
    field_simp
  rw [gaussianElement, UhCartanSanity.rootK_single_zsmul, Fintype.sum_subsingleton _ 0,
    Fintype.sum_subsingleton _ 0, hc, smul_smul, ← pow_two]

end Published3.QuantumGroup
