import Canon.Other.Proofs.Lemmas.QuantumGroup.MinusOneBraided
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.RCoefficient
import Canon.Other.Proofs.Lemmas.QuantumGroup.SpecialisationWeights

/-!
# The R-matrix of quantum `sl₂` as a swap of modules

At every parameter `ζ = s ^ 2` the map `∑ c_m E^(m) ⊗ F^(m)` followed by the Cartan part and the
swap is an isomorphism of tensor products of modules of type one.

## Main definitions and results

* `Canon.LusztigSpecialisation.rMatrixSwap`, `rMatrixSwap_tmul`
* `Canon.LusztigSpecialisation.rMatrixSwap_comp_action`, `bijective_rMatrixSwap`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct

namespace Canon

namespace lusztigForm

variable {I : Type*} {D : CartanDatum I}

lemma dividedE_mul_dividedE (i : I) (a b : ℕ) :
    dividedE D i a * dividedE D i b =
      qBinom (laurentQ ^ D.d i) (a + b) a • dividedE D i (a + b) := by
  refine Subtype.ext ?_
  simp only [MulMemClass.coe_mul, SetLike.val_smul, QuantumGroup.laurent_smul_def, map_qBinom,
    map_pow, map_laurentQ]
  have h := congrArg QuantumGroup.exchange
    (QuantumGroup.dividedF_mul_dividedF (D := D) i a b)
  simpa [dividedE] using h

end lusztigForm

namespace LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  {X Y : FinDimModule k (LusztigSpecialisation (typeA 1) ζ)}

/-- The action of `E^(m)`. -/
abbrev eAct (X : FinDimModule k (LusztigSpecialisation (typeA 1) ζ)) (m : ℕ) : X →ₗ[k] X :=
  X.action (ofForm (typeA 1) ζ (lusztigForm.dividedE (typeA 1) 0 m))

/-- The action of `F^(m)`. -/
abbrev fAct (X : FinDimModule k (LusztigSpecialisation (typeA 1) ζ)) (m : ℕ) : X →ₗ[k] X :=
  X.action (ofForm (typeA 1) ζ (lusztigForm.dividedF (typeA 1) 0 m))

lemma eAct_mem {μ : Fin 1 → ℤ} {x : X} (hx : x ∈ weightSpace (typeA 1) ζ X μ) (m : ℕ) :
    eAct X m x ∈ weightSpace (typeA 1) ζ X fun j => μ j + 2 * m := by
  simpa [eAct, FinDimModule.smul_def] using dividedE_smul_mem_weightSpace (D := typeA 1) 0 hx m

lemma fAct_mem {μ : Fin 1 → ℤ} {x : X} (hx : x ∈ weightSpace (typeA 1) ζ X μ) (m : ℕ) :
    fAct X m x ∈ weightSpace (typeA 1) ζ X fun j => μ j - 2 * m := by
  simpa [fAct, FinDimModule.smul_def] using dividedF_smul_mem_weightSpace (D := typeA 1) 0 hx m

lemma eAct_eAct (a b : ℕ) (x : X) :
    eAct X a (eAct X b x) = qBinom ζ (a + b) a • eAct X (a + b) x := by
  rw [eAct, eAct, ← Module.End.mul_apply, ← map_mul, ← map_mul, lusztigForm.dividedE_mul_dividedE,
    ofForm_smul, map_smul, LinearMap.smul_apply, map_qBinom, map_pow,
    lusztigForm.evalLaurent_map_laurentQ]
  simp [eAct, CartanDatum.typeA]

lemma fAct_fAct (a b : ℕ) (x : X) :
    fAct X a (fAct X b x) = qBinom ζ (a + b) a • fAct X (a + b) x := by
  rw [fAct, fAct, ← Module.End.mul_apply, ← map_mul, ← map_mul, lusztigForm.dividedF_mul_dividedF,
    ofForm_smul, map_smul, LinearMap.smul_apply, map_qBinom, map_pow,
    lusztigForm.evalLaurent_map_laurentQ]
  simp [fAct, CartanDatum.typeA]

/-- `E^(j) F^(m)` in normal order on a weight vector. -/
lemma eAct_fAct {μ : Fin 1 → ℤ} {x : X} (hx : x ∈ weightSpace (typeA 1) ζ X μ) (j m : ℕ) :
    eAct X j (fAct X m x) = ∑ t ∈ Finset.range (min j m + 1),
      qChoose ζ (μ 0 + j - m) t • fAct X (m - t) (eAct X (j - t) x) := by
  rw [eAct, fAct, ← Module.End.mul_apply, ← map_mul, ← map_mul, lusztigForm.dividedE_mul_dividedF,
    map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  have hk := kBinom_smul_of_mem (eAct_mem hx (j - t)) 0 (2 * (t : ℤ) - j - m) t
  rw [FinDimModule.smul_def] at hk
  rw [hk, map_smul]
  congr 1
  have h1 : t ≤ j := by have := Finset.mem_range.1 ht; omega
  simp only [Nat.cast_sub h1, CartanDatum.typeA, pow_one]
  ring_nf

lemma exists_dividedE_action_eq_zero (hX : IsTypeOne (typeA 1) ζ X) :
    ∃ B, ∀ m, B ≤ m → X.action (ofForm _ ζ (lusztigForm.dividedE (typeA 1) 0 m)) = 0 := by
  classical
  obtain ⟨N, hN⟩ := ((finite_weights (V := X) (D := typeA 1) (ζ := ζ)).image
    fun μ => (μ 0).natAbs).bddAbove
  refine ⟨N + 1, fun m hm => ext_weight hX fun μ x hx => ?_⟩
  by_contra h
  have h1 : weightSpace (typeA 1) ζ X μ ≠ ⊥ := fun e => h (by
    rw [(Submodule.eq_bot_iff _).1 e x hx, map_zero, LinearMap.zero_apply])
  have h2 : weightSpace (typeA 1) ζ X (fun j => μ j + 2 * m) ≠ ⊥ := fun e =>
    h ((Submodule.eq_bot_iff _).1 e _ (eAct_mem hx m))
  have h3 : (μ 0).natAbs ≤ N := hN ⟨μ, h1, rfl⟩
  have h4 : (μ 0 + 2 * (m : ℤ)).natAbs ≤ N := hN ⟨_, h2, rfl⟩
  omega

/-- A bound above which every `E^(m)` acts by zero. -/
def raisingBound (hX : IsTypeOne (typeA 1) ζ X) : ℕ := (exists_dividedE_action_eq_zero hX).choose

lemma eAct_eq_zero_of_le (hX : IsTypeOne (typeA 1) ζ X) {m : ℕ} (h : raisingBound hX ≤ m) :
    eAct X m = 0 :=
  (exists_dividedE_action_eq_zero hX).choose_spec m h

variable (hX : IsTypeOne (typeA 1) ζ X) (hY : IsTypeOne (typeA 1) ζ Y)

/-- The braiding map `x ⊗ y ↦ ∑ c_m s^((a+2m)(b-2m)) F^(m) y ⊗ E^(m) x` of vectors of weights
`a`, `b`. -/
def rMatrixSwap (s : kˣ) : X ⊗[k] Y →ₗ[k] Y ⊗[k] X :=
  cartanSwap hX hY s 1 ∘ₗ ∑ m ∈ Finset.range (raisingBound hX),
    rankOneRCoeff ζ m • TensorProduct.map (eAct X m) (fAct Y m)

lemma rMatrixSwap_tmul {μ ν : Fin 1 → ℤ} {x : X} (hx : x ∈ weightSpace (typeA 1) ζ X μ)
    {y : Y} (hy : y ∈ weightSpace (typeA 1) ζ Y ν) {B : ℕ}
    (hB : ∀ m, B ≤ m → eAct X m x = 0) :
    rMatrixSwap hX hY s (x ⊗ₜ y) = ∑ m ∈ Finset.range B,
      (rankOneRCoeff ζ m * unitZpow s ((μ 0 + 2 * m) * (ν 0 - 2 * m))) •
        (fAct Y m y ⊗ₜ eAct X m x) := by
  have hterm : ∀ m, cartanSwap hX hY s 1 (rankOneRCoeff ζ m • (eAct X m x ⊗ₜ fAct Y m y)) =
      (rankOneRCoeff ζ m * unitZpow s ((μ 0 + 2 * m) * (ν 0 - 2 * m))) •
        (fAct Y m y ⊗ₜ eAct X m x) := fun m => by
    rw [map_smul, cartanSwap_tmul hX hY 1 (eAct_mem hx m) (fAct_mem hy m), smul_smul, one_mul]
  rw [rMatrixSwap, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, TensorProduct.map_tmul, hterm]
  rcases le_total B (raisingBound hX) with h | h
  · refine (Finset.sum_subset (Finset.range_mono h) fun m _ hm => ?_).symm
    rw [hB m (by simpa using hm), TensorProduct.tmul_zero, smul_zero]
  · refine Finset.sum_subset (Finset.range_mono h) fun m _ hm => ?_
    rw [eAct_eq_zero_of_le hX (by simpa using hm), LinearMap.zero_apply, TensorProduct.tmul_zero,
      smul_zero]

/-- A sum over the normal orderings of the terms, by the exponents of the normal form. -/
lemma sum_normalOrder {A : Type*} [AddCommMonoid A] (B r : ℕ) (f : ℕ → ℕ → ℕ → A)
    (hf : ∀ e n t, e + t ≤ r → n < B → B ≤ n + t → f (n + t) (e + t) t = 0) :
    ∑ m ∈ Finset.range B, ∑ j ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (min j m + 1), f m j t =
      ∑ e ∈ Finset.range (r + 1), ∑ n ∈ Finset.range B, ∑ t ∈ Finset.range (r - e + 1),
        f (n + t) (e + t) t := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_of_injOn (fun x => ⟨x.2.1 - x.2.2, x.1 - x.2.2, x.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, j, t⟩ hx ⟨m', j', t'⟩ hx' h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hx hx'
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, h2, rfl⟩ := h
    obtain rfl : m = m' := by omega
    obtain rfl : j = j' := by omega
    rfl
  · rintro ⟨m, j, t⟩ hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hx ⊢
    omega
  · rintro ⟨e, n, t⟩ hx hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    refine hf e n t (by omega) hx.2.1 (le_of_not_gt fun hlt => hne ⟨⟨n + t, e + t, t⟩, ?_, ?_⟩)
    · simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio]
      omega
    · simp
  · rintro ⟨m, j, t⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    rw [show m - t + t = m by omega, show j - t + t = j by omega]

variable (hs : s ^ 2 = ζ)

include hs in
/-- The scalar identity of the commutation with divided powers. -/
lemma sum_swap_coefficient (M n : ℕ) (x u : ℤ) :
    ∑ t ∈ Finset.range (M + 1), rankOneRCoeff ζ (n + t) * qBinom ζ (M + n) (n + t) *
        qChoose ζ x t *
        unitZpow s (2 * ((t : ℤ) * (x + M) - (t : ℤ) * t) - 2 * ((n : ℤ) * t) + u) =
      rankOneRCoeff ζ n * qBinom ζ (M + n) n * unitZpow s (4 * (x * M) + u) := by
  have key : ∀ t ∈ Finset.range (M + 1), rankOneRCoeff ζ (n + t) * qBinom ζ (M + n) (n + t) *
      qChoose ζ x t *
      unitZpow s (2 * ((t : ℤ) * (x + M) - (t : ℤ) * t) - 2 * ((n : ℤ) * t) + u) =
      (rankOneRCoeff ζ n * qBinom ζ (M + n) n * unitZpow s u) *
        (rankOneRCoeff ζ t * qBinom ζ M t * qChoose ζ x t *
          ((ζ ^ ((t : ℤ) * (x + M) - (t : ℤ) * t) : kˣ) : k)) := fun t ht => by
    have hsymm : qBinom ζ (n + t) n = qBinom ζ (n + t) t := by
      have := qBinom_symm ζ (show t ≤ n + t by omega)
      rwa [Nat.add_sub_cancel] at this
    have e : unitZpow s (2 * ((n : ℤ) * t)) *
        unitZpow s (2 * ((t : ℤ) * (x + M) - (t : ℤ) * t) - 2 * ((n : ℤ) * t) + u) =
        unitZpow s (2 * ((t : ℤ) * (x + M) - (t : ℤ) * t)) * unitZpow s u := by
      rw [unitZpow_mul, unitZpow_mul]; congr 1; ring
    have h := qBinom_mul_qBinom_add ζ n (Finset.mem_range_succ_iff.1 ht)
    rw [rankOneRCoeff_add, hsymm, coe_zpow_eq_unitZpow hs, coe_zpow_eq_unitZpow hs]
    linear_combination (rankOneRCoeff ζ n * rankOneRCoeff ζ t * qBinom ζ (n + t) t *
        qBinom ζ (M + n) (n + t) * qChoose ζ x t) * e +
      (rankOneRCoeff ζ n * rankOneRCoeff ζ t * qChoose ζ x t *
        unitZpow s (2 * ((t : ℤ) * (x + M) - (t : ℤ) * t)) * unitZpow s u) * h
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, sum_rankOneRCoeff_mul,
    coe_zpow_eq_unitZpow hs, mul_assoc, unitZpow_mul]
  congr 2; ring

include hs in
/-- The map commutes with the divided powers of `E`. -/
lemma rMatrixSwap_comp_eAct (r : ℕ) :
    rMatrixSwap hX hY s ∘ₗ eAct (X ⊗ Y) r = eAct (Y ⊗ X) r ∘ₗ rMatrixSwap hX hY s := by
  refine ext_weight_tmul hX hY fun μ x hx ν y hy => ?_
  set B := raisingBound hX
  have hB : ∀ z : X, ∀ m, B ≤ m → eAct X m z = 0 := fun z m hm => by
    rw [eAct_eq_zero_of_le hX hm, LinearMap.zero_apply]
  let T : ℕ → ℕ → Y ⊗[k] X := fun e n => fAct Y n (eAct Y e y) ⊗ₜ eAct X (r - e + n) x
  have hL : rMatrixSwap hX hY s (eAct (X ⊗ Y) r (x ⊗ₜ y)) =
      ∑ e ∈ Finset.range (r + 1), ∑ n ∈ Finset.range B,
        (rankOneRCoeff ζ n * qBinom ζ (r - e + n) n *
          unitZpow s (2 * (((r : ℤ) - e) * (ν 0 + e)) +
            (μ 0 + 2 * ((r : ℤ) - e) + 2 * n) * (ν 0 + 2 * e - 2 * n))) • T e n := by
    rw [eAct, action_dividedE_tmul hs x hy r, map_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' : e ≤ r := Finset.mem_range_succ_iff.1 he
    rw [Nat.add_sub_cancel, Nat.sub_sub_self he', map_smul,
      rMatrixSwap_tmul hX hY (eAct_mem hx (r - e)) (eAct_mem hy e) (hB _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [eAct_eAct, TensorProduct.tmul_smul, smul_smul, smul_smul, add_comm n (r - e)]
    congr 1
    rw [mul_left_comm, mul_assoc, mul_assoc (rankOneRCoeff ζ n)]
    congr 1
    rw [← mul_assoc, unitZpow_mul, mul_comm]
    congr 2
    rw [Nat.cast_sub he']
    ring
  have hR : eAct (Y ⊗ X) r (rMatrixSwap hX hY s (x ⊗ₜ y)) =
      ∑ e ∈ Finset.range (r + 1), ∑ n ∈ Finset.range B, ∑ t ∈ Finset.range (r - e + 1),
        (rankOneRCoeff ζ (n + t) * qBinom ζ (r - e + n) (n + t) *
          qChoose ζ (ν 0 + e - n) t *
          unitZpow s ((μ 0 + 2 * n + 2 * t) * (ν 0 - 2 * n - 2 * t) +
            2 * (((e : ℤ) + t) * (μ 0 + 2 * n + t + ((r : ℤ) - e))))) • T e n := by
    let f : ℕ → ℕ → ℕ → Y ⊗[k] X := fun m j t =>
      (rankOneRCoeff ζ m * qBinom ζ (r - j + m) m * qChoose ζ (ν 0 + j - m) t *
        unitZpow s ((μ 0 + 2 * m) * (ν 0 - 2 * m) +
          2 * ((j : ℤ) * (μ 0 + 2 * m + ((r : ℤ) - j))))) •
        (fAct Y (m - t) (eAct Y (j - t) y) ⊗ₜ eAct X (r - j + m) x)
    have hexp : eAct (Y ⊗ X) r (rMatrixSwap hX hY s (x ⊗ₜ y)) =
        ∑ m ∈ Finset.range B, ∑ j ∈ Finset.range (r + 1),
          ∑ t ∈ Finset.range (min j m + 1), f m j t := by
      rw [rMatrixSwap_tmul hX hY hx hy (hB x), map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, eAct, action_dividedE_tmul hs _ (eAct_mem hx m) r, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [eAct_fAct hy, eAct_eAct, TensorProduct.sum_tmul, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [f, TensorProduct.smul_tmul_smul, smul_smul]
      congr 1
      have hp : unitZpow s ((μ 0 + 2 * m) * (ν 0 - 2 * m)) *
          unitZpow s (-2 * ((j : ℤ) * ((r : ℤ) - j)) +
            2 * ((μ 0 + 2 * (m : ℤ) + 2 * ((r : ℤ) - j)) * j)) =
          unitZpow s ((μ 0 + 2 * m) * (ν 0 - 2 * m) +
            2 * ((j : ℤ) * (μ 0 + 2 * m + ((r : ℤ) - j)))) := by
        rw [unitZpow_mul]; congr 1; ring
      have hsymm := qBinom_symm ζ (show m ≤ r - j + m by omega)
      rw [Nat.add_sub_cancel] at hsymm
      rw [hsymm]
      linear_combination
        (rankOneRCoeff ζ m * qBinom ζ (r - j + m) m * qChoose ζ (ν 0 + j - m) t) * hp
    rw [hexp, sum_normalOrder B r f fun e n t he _ hn => ?_]
    · refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun t ht => ?_
      have h1 := Finset.mem_range_succ_iff.1 he
      have h2 := Finset.mem_range_succ_iff.1 ht
      simp only [f, T, Nat.add_sub_cancel]
      rw [show r - (e + t) + (n + t) = r - e + n by omega]
      congr 1
      push_cast
      congr 2 <;> ring_nf
    · simp only [f]
      rw [hB x _ (by omega), TensorProduct.tmul_zero, smul_zero]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hL, hR]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun n _ => ?_
  have he' : e ≤ r := Finset.mem_range_succ_iff.1 he
  rw [← Finset.sum_smul]
  congr 1
  let u : ℤ := (μ 0 + 2 * n) * (ν 0 - 2 * n) + 2 * ((e : ℤ) * (μ 0 + 2 * n + ((r : ℤ) - e)))
  have h := sum_swap_coefficient hs (r - e) n (ν 0 + e - n) u
  rw [Nat.cast_sub he'] at h
  refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr rfl fun t _ => ?_))
  · congr 2; simp only [u]; ring
  · congr 2; simp only [u]; ring

include hs in
/-- The map commutes with the divided powers of `F`. -/
lemma rMatrixSwap_comp_fAct (r : ℕ) :
    rMatrixSwap hX hY s ∘ₗ fAct (X ⊗ Y) r = fAct (Y ⊗ X) r ∘ₗ rMatrixSwap hX hY s := by
  refine ext_weight_tmul hX hY fun μ x hx ν y hy => ?_
  set B := raisingBound hX
  have hB : ∀ z : X, ∀ m, B ≤ m → eAct X m z = 0 := fun z m hm => by
    rw [eAct_eq_zero_of_le hX hm, LinearMap.zero_apply]
  let T : ℕ → ℕ → Y ⊗[k] X := fun e n => fAct Y (r - e + n) y ⊗ₜ fAct X e (eAct X n x)
  have hL : rMatrixSwap hX hY s (fAct (X ⊗ Y) r (x ⊗ₜ y)) =
      ∑ e ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (B + r), ∑ t ∈ Finset.range (r - e + 1),
        (rankOneRCoeff ζ (n + t) * qBinom ζ (r - e + n) (n + t) *
          qChoose ζ (μ 0 + n - e) t *
          unitZpow s (2 * (((e : ℤ) + t) * ((r : ℤ) - e - t)) - 2 * (μ 0 * ((r : ℤ) - e - t)) +
            (μ 0 - 2 * e + 2 * n) * (ν 0 - 2 * ((r : ℤ) - e) - 2 * n))) • T e n := by
    let f : ℕ → ℕ → ℕ → Y ⊗[k] X := fun m j t =>
      (rankOneRCoeff ζ m * qBinom ζ (r - j + m) m * qChoose ζ (μ 0 + m - j) t *
        unitZpow s (2 * ((j : ℤ) * ((r : ℤ) - j)) - 2 * (μ 0 * ((r : ℤ) - j)) +
          (μ 0 - 2 * j + 2 * m) * (ν 0 - 2 * ((r : ℤ) - j) - 2 * m))) •
        (fAct Y (r - j + m) y ⊗ₜ fAct X (j - t) (eAct X (m - t) x))
    have hexp : rMatrixSwap hX hY s (fAct (X ⊗ Y) r (x ⊗ₜ y)) =
        ∑ m ∈ Finset.range (B + r), ∑ j ∈ Finset.range (r + 1),
          ∑ t ∈ Finset.range (min j m + 1), f m j t := by
      rw [fAct, action_dividedF_tmul hs hx y r, map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_smul, rMatrixSwap_tmul hX hY (fAct_mem hx j) (fAct_mem hy (r - j))
        (B := B + r) fun m hm => hB _ m (by omega), Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [eAct_fAct hx, fAct_fAct, TensorProduct.tmul_sum, Finset.smul_sum, Finset.smul_sum,
        min_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [f, TensorProduct.smul_tmul_smul, smul_smul, add_comm m (r - j)]
      congr 1
      have hj' := Finset.mem_range_succ_iff.1 hj
      have hp : unitZpow s (2 * ((j : ℤ) * ((r : ℤ) - j)) + -2 * (μ 0 * ((r : ℤ) - j))) *
          unitZpow s ((μ 0 - 2 * (j : ℤ) + 2 * m) * (ν 0 - 2 * ((r - j : ℕ) : ℤ) - 2 * m)) =
          unitZpow s (2 * ((j : ℤ) * ((r : ℤ) - j)) - 2 * (μ 0 * ((r : ℤ) - j)) +
            (μ 0 - 2 * j + 2 * m) * (ν 0 - 2 * ((r : ℤ) - j) - 2 * m)) := by
        rw [unitZpow_mul, Nat.cast_sub hj']; congr 1; ring
      linear_combination
        (rankOneRCoeff ζ m * qBinom ζ (r - j + m) m * qChoose ζ (μ 0 + m - j) t) * hp
    rw [hexp, sum_normalOrder (B + r) r f fun e n t he _ hn => ?_]
    · refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun t ht => ?_
      have h1 := Finset.mem_range_succ_iff.1 he
      have h2 := Finset.mem_range_succ_iff.1 ht
      simp only [f, T, Nat.add_sub_cancel]
      rw [show r - (e + t) + (n + t) = r - e + n by omega]
      congr 1
      push_cast
      congr 2 <;> ring_nf
    · simp only [f, Nat.add_sub_cancel]
      rw [hB x n (by omega), map_zero, TensorProduct.tmul_zero, smul_zero]
  have hR : fAct (Y ⊗ X) r (rMatrixSwap hX hY s (x ⊗ₜ y)) =
      ∑ e ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (B + r),
        (rankOneRCoeff ζ n * qBinom ζ (r - e + n) n *
          unitZpow s ((μ 0 + 2 * n) * (ν 0 - 2 * n) +
            2 * ((e : ℤ) * ((r : ℤ) - e - ν 0 + 2 * n)))) • T e n := by
    rw [rMatrixSwap_tmul hX hY hx hy (B := B + r) fun m hm => hB _ m (by omega), map_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, fAct, action_dividedF_tmul hs (fAct_mem hy n) _ r, Finset.smul_sum,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' : e ≤ r := Finset.mem_range_succ_iff.1 he
    rw [Nat.add_sub_cancel, Nat.sub_sub_self he', fAct_fAct, smul_smul,
      ← TensorProduct.smul_tmul', smul_smul]
    congr 1
    have hsymm := qBinom_symm ζ (show n ≤ r - e + n by omega)
    rw [Nat.add_sub_cancel] at hsymm
    rw [hsymm, Nat.cast_sub he']
    have hp : unitZpow s ((μ 0 + 2 * n) * (ν 0 - 2 * n)) *
        unitZpow s (2 * (((r : ℤ) - e) * ((r : ℤ) - ((r : ℤ) - e))) +
          -2 * ((ν 0 - 2 * (n : ℤ)) * ((r : ℤ) - ((r : ℤ) - e)))) =
        unitZpow s ((μ 0 + 2 * n) * (ν 0 - 2 * n) +
          2 * ((e : ℤ) * ((r : ℤ) - e - ν 0 + 2 * n))) := by
      rw [unitZpow_mul]; congr 1; ring
    linear_combination (rankOneRCoeff ζ n * qBinom ζ (r - e + n) n) * hp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hL, hR]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun n _ => ?_
  have he' : e ≤ r := Finset.mem_range_succ_iff.1 he
  rw [← Finset.sum_smul]
  congr 1
  let u : ℤ := 2 * ((e : ℤ) * ((r : ℤ) - e)) - 2 * (μ 0 * ((r : ℤ) - e)) +
    (μ 0 - 2 * e + 2 * n) * (ν 0 - 2 * ((r : ℤ) - e) - 2 * n)
  have h := sum_swap_coefficient hs (r - e) n (μ 0 + n - e) u
  rw [Nat.cast_sub he'] at h
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (h.trans ?_)
  · congr 2; simp only [u]; ring
  · congr 2; simp only [u]; ring

include hs in
/-- The map commutes with the action. -/
theorem rMatrixSwap_comp_action (a : LusztigSpecialisation (typeA 1) ζ) :
    rMatrixSwap hX hY s ∘ₗ (X ⊗ Y : FinDimModule k _).action a =
      (Y ⊗ X : FinDimModule k _).action a ∘ₗ rMatrixSwap hX hY s := by
  refine comp_action_of_generators (X := X ⊗ Y) (Y := Y ⊗ X) _ (fun i r => ?_) (fun i r => ?_)
    (fun γ => ?_) a
  · obtain rfl := Subsingleton.elim i 0
    exact rMatrixSwap_comp_eAct hX hY hs r
  · obtain rfl := Subsingleton.elim i 0
    exact rMatrixSwap_comp_fAct hX hY hs r
  · have hγ : γ = Finsupp.single 0 (γ 0) := Finsupp.unique_single γ
    refine ext_weight_tmul hX hY fun μ x hx ν y hy => ?_
    have hB : ∀ m, raisingBound hX ≤ m → eAct X m x = 0 := fun m hm => by
      rw [eAct_eq_zero_of_le hX hm, LinearMap.zero_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hγ,
      action_K_weight (X := X ⊗ Y) hs (tmul_mem_weightSpace hx hy), map_smul,
      rMatrixSwap_tmul hX hY hx hy hB, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, action_K_weight (X := Y ⊗ X) hs
      (tmul_mem_weightSpace (fAct_mem hy m) (eAct_mem hx m)), smul_comm]
    congr 3
    simp only [Pi.add_apply]
    ring

/-- The map is an isomorphism. -/
theorem bijective_rMatrixSwap (s : kˣ) : Function.Bijective (rMatrixSwap hX hY s) := by
  have h1 : Function.Bijective (cartanSwap hX hY s 1) := Function.bijective_iff_has_inverse.2
    ⟨cartanSwap hY hX s (-1), LinearMap.congr_fun (cartanSwap_comp hX hY 1),
      fun z => by simpa using LinearMap.congr_fun (cartanSwap_comp hY hX (s := s) (-1)) z⟩
  set B := raisingBound hX
  let R : X ⊗[k] Y →ₗ[k] X ⊗[k] Y :=
    ∑ m ∈ Finset.range B, rankOneRCoeff ζ m • TensorProduct.map (eAct X m) (fAct Y m)
  let R' : X ⊗[k] Y →ₗ[k] X ⊗[k] Y :=
    ∑ m ∈ Finset.range B, rankOneRCoeffInv ζ m • TensorProduct.map (eAct X m) (fAct Y m)
  have hinv : R ∘ₗ R' = LinearMap.id := TensorProduct.ext' fun x y => by
    let g : ℕ → ℕ → X ⊗[k] Y := fun N t =>
      (rankOneRCoeff ζ (N - t) * rankOneRCoeffInv ζ t * qBinom ζ N t * qBinom ζ N t) •
        (eAct X N x ⊗ₜ fAct Y N y)
    have hg : ∀ m t, rankOneRCoeffInv ζ t • rankOneRCoeff ζ m •
        (eAct X m (eAct X t x) ⊗ₜ[k] fAct Y m (fAct Y t y)) = g (t + m) t := fun m t => by
      have hsymm := qBinom_symm ζ (show t ≤ t + m by omega)
      rw [Nat.add_sub_cancel_left] at hsymm
      simp only [g]
      rw [eAct_eAct, fAct_fAct, TensorProduct.smul_tmul_smul, smul_smul, smul_smul, add_comm m t,
        hsymm, Nat.add_sub_cancel_left]
      congr 1
      ring
    have hz : ∀ N t, B ≤ N → g N t = 0 := fun N t hN => by
      simp only [g]
      rw [eAct_eq_zero_of_le hX hN, LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero]
    have hR : (R ∘ₗ R') (x ⊗ₜ y) =
        ∑ N ∈ Finset.range B, ∑ t ∈ Finset.range (N + 1), g N t := by
      simp only [R, R', LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        TensorProduct.map_tmul, map_sum, map_smul, Finset.smul_sum]
      simp only [hg, Finset.sum_sigma']
      refine (Finset.sum_of_injOn (fun x => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_).symm
      · rintro ⟨N, t⟩ hx ⟨N', t'⟩ hx' h
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hx hx'
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        obtain ⟨rfl, h2⟩ := h
        obtain rfl : N = N' := by omega
        rfl
      · rintro ⟨N, t⟩ hx
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hx ⊢
        omega
      · rintro ⟨t, m⟩ hx hne
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        refine hz _ _ (le_of_not_gt fun hlt => hne ⟨⟨t + m, t⟩, ?_, by simp⟩)
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hlt ⊢
        omega
      · rintro ⟨N, t⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        dsimp only
        rw [show t + (N - t) = N by omega]
    rw [hR, LinearMap.id_apply, Finset.sum_eq_single 0]
    · simp [g, rankOneRCoeffInv, eAct, fAct, lusztigForm.dividedE_zero, lusztigForm.dividedF_zero]
    · intro N _ hN
      simp only [g]
      rw [← Finset.sum_smul, sum_rankOneRCoeff_mul_inv ζ (Nat.one_le_iff_ne_zero.2 hN), zero_smul]
    · intro h0
      rw [Finset.sum_range_one]
      exact hz 0 0 (by simpa using h0)
  have h2 : Function.Bijective R := by
    have hs : Function.Surjective R := fun z => ⟨R' z, LinearMap.congr_fun hinv z⟩
    exact ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩
  exact h1.comp h2

end LusztigSpecialisation

end Canon

end
