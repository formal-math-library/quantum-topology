/-
Tests of the ghosts of central charge -2.
-/
import Canon.Algebra.Vertex.FreeField.FockSpace.Sanity
import Canon.Algebra.Vertex.Virasoro.Field
import Canon.TopologicalTheories.ConformalBlocks.FlatSections.GhostModes
import Canon.Lemmas.FurtherNotions.Ghost.Modes

/-!
# Tests of the ghosts

* The energy-momentum field at a point is a Virasoro field of central charge `-2`; the operators of
  different points commute.
* A vector field acts on the modes of functions by the derivative, and on those of one-forms by the
  Lie derivative, so that `b` has weight one and `c` has weight zero.
* The vector fields which are regular at the points kill the vacuum, and `ξ⁻¹ d/dξ` takes it to
  `-b₋₁ c₋₁ |0⟩`; the modes `b₋ₙ` and `c₋ₙ` raise the energy by `n`.
-/

noncomputable section

open FreeFermion HahnSeries LaurentSeries
open FarTopology.ConformalBlocks.Connection (monomialAt differential)
open CFT.InsertionData (powerTuples)

namespace FurtherNotions.Ghost.Test

variable {ι : Type*}

/-- A product of two modes in terms of the ordered one. -/
theorem bMode_mul_cMode (i : ι) (a k : ℤ) :
    bMode i a * cMode i k = orderedPair i a k + (if 0 ≤ a ∧ a + k = 0 then (1 : ℂ) else 0) • 1 := by
  classical
  have h := bMode_mul_cMode_add i i a k
  rw [orderedPair]
  by_cases ha : a < 0
  · rw [if_pos ha, if_neg (by omega), zero_smul, add_zero]
  · rw [if_neg ha, eq_sub_of_add_eq h]
    by_cases hk : a + k = 0
    · rw [if_pos ⟨rfl, hk⟩, if_pos ⟨by omega, hk⟩, one_smul]
      abel
    · rw [if_neg (by tauto), if_neg (by tauto), zero_smul, add_zero, zero_sub]

/-- The Virasoro operators move the modes `bₖ`. -/
theorem virasoro_mul_bMode (i : ι) (m k : ℤ) :
    virasoro i m * bMode i k = bMode i k * virasoro i m - (k : ℂ) • bMode i (m + k) := by
  classical
  have h := virasoro_mul_bMode_sub i i m k
  rw [if_pos rfl, neg_smul] at h
  rw [eq_add_of_sub_eq h]
  abel

/-- The Virasoro operators move the modes `cₖ`. -/
theorem virasoro_mul_cMode (i : ι) (m k : ℤ) :
    virasoro i m * cMode i k = cMode i k * virasoro i m - ((m : ℂ) + k) • cMode i (m + k) := by
  classical
  have h := virasoro_mul_cMode_sub i i m k
  rw [if_pos rfl, neg_smul] at h
  rw [eq_add_of_sub_eq h]
  abel

/-- The commutator of a Virasoro operator and an ordered product. -/
theorem orderedPair_mul_virasoro (i : ι) (m a k : ℤ) :
    orderedPair i a k * virasoro i m - virasoro i m * orderedPair i a k =
      (a : ℂ) • (bMode i (m + a) * cMode i k) + ((m : ℂ) + k) • (bMode i a * cMode i (m + k)) := by
  have h := bMode_mul_cMode i a k
  rw [eq_sub_of_add_eq h.symm, sub_mul, mul_sub, smul_one_mul, mul_smul_one, sub_sub_sub_cancel_right,
    ← mul_assoc (virasoro i m), virasoro_mul_bMode, sub_mul, mul_assoc (bMode i a) (virasoro i m),
    virasoro_mul_cMode, mul_sub, mul_assoc, smul_mul_assoc, mul_smul_comm]
  abel

/-- A sum of ordered products, with polynomial coefficients, over the finitely many which matter. -/
theorem finite_support_smul_orderedPair (i : ι) (n : ℤ) (v : Fock ι) (p : ℤ → ℂ) :
    (Function.support fun k : ℤ => (k * p k : ℂ) • orderedPair i (n - k) k v).Finite := by
  refine (finite_support_orderedPair i n v).subset fun k hk => ?_
  contrapose! hk
  rw [Function.mem_support, not_not] at hk ⊢
  rw [mul_comm, mul_smul, hk, smul_zero]

/-- The sum of the products `j (m - j)`. -/
theorem sum_range_mul_sub (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℂ) * (m - j)) = ((m : ℂ) ^ 3 - m) / 6 := by
  have h : ∀ N : ℕ, ∑ j ∈ Finset.range N, ((j : ℂ) * (m - j)) =
      m * (N * (N - 1) / 2) - (N * (N - 1) * (2 * N - 1)) / 6 := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [h]
  ring

/-- The coefficient of the central term of the commutator of `L n` and `L m`. -/
def centralTerm (m n k : ℤ) : ℂ :=
  k * ((n - k) * (if 0 ≤ m + (n - k) ∧ m + n = 0 then 1 else 0) +
    (m + k) * if 0 ≤ n - k ∧ m + n = 0 then 1 else 0)

/-- The central term is a finite sum. -/
theorem centralTerm_eq_zero {m n k : ℤ} (h : k < -|m| ∨ |m| < k) : centralTerm m n k = 0 := by
  rw [centralTerm]
  by_cases hmn : m + n = 0
  · obtain rfl : n = -m := by omega
    have := neg_abs_le m
    have := le_abs_self m
    rcases h with h | h
    · rw [if_pos ⟨by omega, hmn⟩, if_pos ⟨by omega, hmn⟩]
      push_cast
      ring
    · rw [if_neg (by omega), if_neg (by omega)]
      simp
  · rw [if_neg (by tauto), if_neg (by tauto)]
    simp

/-- The central term. -/
theorem finsum_centralTerm (m n : ℤ) :
    ∑ᶠ k : ℤ, centralTerm m n k = if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 6 else 0 := by
  split_ifs with hmn
  · obtain rfl : n = -m := by omega
    rcases le_total 0 m with hm | hm
    · obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [finsum_eq_sum_of_support_subset (s := (Finset.range M).image fun j : ℕ => -(j : ℤ)) _
        fun k hk => ?_, Finset.sum_image fun r _ r' _ h => by omega]
      · push_cast
        rw [← sum_range_mul_sub]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.1 hj
        rw [centralTerm, if_pos ⟨by omega, by omega⟩, if_neg (by omega)]
        push_cast
        ring
      · by_contra hmem
        refine hk ?_
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range, not_exists,
          not_and] at hmem
        rw [centralTerm]
        rcases lt_or_ge 0 k with h | h
        · rw [if_neg (by omega), if_neg (by omega)]
          simp
        · have h' : ¬ (-k).toNat < M := fun h' => hmem _ h' (by omega)
          rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
          push_cast
          ring
    · obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hm)
      obtain rfl : m = -M := by omega
      rw [finsum_eq_sum_of_support_subset (s := (Finset.range M).image fun j : ℕ => (j : ℤ)) _
        fun k hk => ?_, Finset.sum_image fun r _ r' _ h => by omega]
      · push_cast
        rw [show ((-M : ℂ) ^ 3 - -M) / 6 = -(((M : ℂ) ^ 3 - M) / 6) by ring, ← sum_range_mul_sub,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.1 hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp [centralTerm]
        · rw [centralTerm, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
          push_cast
          ring
      · by_contra hmem
        refine hk ?_
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range, not_exists,
          not_and] at hmem
        rw [centralTerm]
        rcases lt_or_ge k 0 with h | h
        · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
          push_cast
          ring
        · have h' : ¬ k.toNat < M := fun h' => hmem _ h' (by omega)
          rcases eq_or_ne k M with rfl | hkM
          · push_cast
            simp
          · rw [if_neg (by omega), if_neg (by omega)]
            simp
  · refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    rw [centralTerm, if_neg (by tauto), if_neg (by tauto)]
    simp

/-- **The Virasoro relations**, with the central charge `-2`. -/
theorem virasoro_mul_virasoro_sub (i : ι) (m n : ℤ) :
    virasoro i m * virasoro i n - virasoro i n * virasoro i m =
      ((m - n : ℤ) : ℂ) • virasoro i (m + n) +
        (if m + n = 0 then -2 / 12 * ((m ^ 3 - m : ℤ) : ℂ) else 0) • 1 := by
  refine LinearMap.ext fun v => ?_
  have h1 : ∀ k : ℤ, (k : ℂ) • (orderedPair i (n - k) k * virasoro i m -
      virasoro i m * orderedPair i (n - k) k) v =
        ((k * (n - k) : ℂ) • orderedPair i (m + n - k) k v +
          (k * (m + k) : ℂ) • orderedPair i (n - k) (m + k) v) + centralTerm m n k • v := fun k => by
    rw [orderedPair_mul_virasoro, bMode_mul_cMode, bMode_mul_cMode, centralTerm,
      show m + (n - k) + k = m + n by ring, show n - k + (m + k) = m + n by ring,
      show m + (n - k) = m + n - k by ring]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, Module.End.one_apply, smul_smul]
    push_cast
    module
  have h2 : ∀ k : ℤ, (k * (m + k) : ℂ) • orderedPair i (n - k) (m + k) v =
      (((m + k : ℤ) : ℂ) * ((m + k : ℤ) - m)) • orderedPair i (m + n - (m + k)) (m + k) v :=
    fun k => by
      rw [show m + n - (m + k) = n - k by ring]
      congr 1
      push_cast
      ring
  have h3 : (Function.support fun k : ℤ => (k * (m + k) : ℂ) •
      orderedPair i (n - k) (m + k) v).Finite := by
    rw [funext h2]
    exact (finite_support_smul_orderedPair i (m + n) v fun k => k - m).preimage
      (f := fun k => m + k) (add_right_injective m).injOn
  have h4 : (Function.support fun k : ℤ => centralTerm m n k • v).Finite :=
    (Set.finite_Icc (-|m|) |m|).subset fun k hk => by
      by_contra h
      refine hk ?_
      change centralTerm m n k • v = 0
      rw [centralTerm_eq_zero (by rw [Set.mem_Icc] at h; omega), zero_smul]
  have h5 := finite_support_smul_orderedPair i (m + n) v fun k => n - k
  have h6 : ∑ᶠ k : ℤ, (((m + k : ℤ) : ℂ) * ((m + k : ℤ) - m)) •
      orderedPair i (m + n - (m + k)) (m + k) v =
        ∑ᶠ k : ℤ, ((k : ℂ) * (k - m)) • orderedPair i (m + n - k) k v :=
    finsum_comp_equiv (f := fun k : ℤ => ((k : ℂ) * (k - m)) • orderedPair i (m + n - k) k v)
      (Equiv.addLeft m)
  have h7 : ∑ᶠ k : ℤ, ((k : ℂ) * (n - k)) • orderedPair i (m + n - k) k v +
      ∑ᶠ k : ℤ, ((k : ℂ) * (k - m)) • orderedPair i (m + n - k) k v =
        ((n : ℂ) - m) • virasoro i (m + n) v := by
    rw [← finsum_add_distrib h5 (finite_support_smul_orderedPair i (m + n) v fun k => k - m)]
    change _ = ((n : ℂ) - m) • ∑ᶠ k : ℤ, (k : ℂ) • orderedPair i (m + n - k) k v
    rw [smul_finsum]
    exact finsum_congr fun k => by module
  have h := virasoro_commutator_apply i n (virasoro i m) v
  rw [finsum_congr h1, finsum_add_distrib (h5.union h3 |>.subset (Function.support_add _ _)) h4,
    finsum_add_distrib h5 h3, finsum_congr h2, h6, h7, ← finsum_smul, finsum_centralTerm] at h
  change virasoro i m (virasoro i n v) - virasoro i n (virasoro i m v) =
    ((m - n : ℤ) : ℂ) • virasoro i (m + n) v +
      (if m + n = 0 then -2 / 12 * ((m ^ 3 - m : ℤ) : ℂ) else 0) • v
  rw [← neg_sub, h]
  push_cast
  split_ifs <;> module

/-- The operators of one point commute with those of another. -/
theorem virasoro_mul_virasoro_of_ne {i j : ι} (hij : i ≠ j) (m n : ℤ) :
    virasoro i m * virasoro j n = virasoro j n * virasoro i m := by
  classical
  refine sub_eq_zero.1 (LinearMap.ext fun v => ?_)
  change virasoro i m (virasoro j n v) - virasoro j n (virasoro i m v) = 0
  rw [virasoro_commutator_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  have h1 := virasoro_mul_bMode_sub j i n (m - k)
  have h2 := virasoro_mul_cMode_sub j i n k
  rw [if_neg hij.symm, zero_smul, sub_eq_zero] at h1 h2
  rw [eq_sub_of_add_eq (bMode_mul_cMode i (m - k) k).symm, sub_mul, mul_sub, mul_assoc, ← h2,
    ← mul_assoc, ← h1, mul_assoc, smul_one_mul, mul_smul_one, sub_self, LinearMap.zero_apply,
    smul_zero]

variable [Fintype ι]

/-- The vector field `ξ ^ (n + 1) d/dξ` at one point acts by the Virasoro operator `Lₙ`. -/
theorem energyMomentum_monomialAt_add_one [DecidableEq ι] (i : ι) (n : ℤ) :
    energyMomentum (monomialAt i (n + 1)) = virasoro i n := by
  rw [energyMomentum_monomialAt, add_sub_cancel_right]

/-- The energy-momentum field at a point is a Virasoro field of central charge `-2`, whose mode `Lₙ`
is the operator of `ξ ^ (n + 1) d/dξ`. -/
theorem exists_virasoroField [DecidableEq ι] (i : ι) :
    ∃ T : VirasoroField (Fock ι), T.centralCharge = -2 ∧
      ∀ n, T.mode n = energyMomentum (monomialAt i (n + 1)) := by
  have h : ∀ v : Fock ι, BddBelow (Function.support fun n : ℤ => virasoro i (-n - 2) v) := fun v => by
    obtain ⟨N, hN⟩ := exists_virasoro_apply_eq_zero i v
    refine ⟨-N - 2, fun n hn => ?_⟩
    by_contra h
    exact hn (hN _ (by omega))
  have h' : ∀ n, VertexOperator.ncoeff (VertexOperator.of_coeff (fun n => virasoro i (-n - 2)) h)
      (n + 1) = virasoro i n := fun n => by
    rw [VertexOperator.ncoeff_of_coeff]
    congr 1
    ring
  exact ⟨⟨VertexOperator.of_coeff (fun n => virasoro i (-n - 2)) h, -2, fun m n => by
    simp only [h', virasoro_mul_virasoro_sub]⟩, rfl, fun n =>
      (h' n).trans (energyMomentum_monomialAt_add_one i n).symm⟩

/-- Vector fields at different points act by operators which commute. -/
theorem energyMomentum_mul_energyMomentum_of_ne [DecidableEq ι] {i j : ι} (hij : i ≠ j) (m n : ℤ) :
    energyMomentum (monomialAt i m) * energyMomentum (monomialAt j n) =
      energyMomentum (monomialAt j n) * energyMomentum (monomialAt i m) := by
  simp only [energyMomentum_monomialAt, virasoro_mul_virasoro_of_ne hij]

/-- The commutator with the mode of a function is the mode of its derivative: `b` has weight one. -/
theorem energyMomentum_functionMode (ℓ f : ι → LaurentSeries ℂ) (v : Fock ι) :
    energyMomentum ℓ (functionMode f v) =
      functionMode f (energyMomentum ℓ v) - functionMode (ℓ * differential f) v := by
  have h := LinearMap.congr_fun (energyMomentum_mul_functionMode_sub ℓ f) v
  rw [LinearMap.sub_apply, sub_eq_iff_eq_add'] at h
  exact h.trans (sub_eq_add_neg _ _).symm

/-- The commutator with the mode of a one-form is the mode of its Lie derivative: `c` has weight
zero. -/
theorem energyMomentum_formMode (ℓ w : ι → LaurentSeries ℂ) (v : Fock ι) :
    energyMomentum ℓ (formMode w v) =
      formMode w (energyMomentum ℓ v) - formMode (differential (ℓ * w)) v := by
  have h := LinearMap.congr_fun (energyMomentum_mul_formMode_sub ℓ w) v
  rw [LinearMap.sub_apply, sub_eq_iff_eq_add'] at h
  exact h.trans (sub_eq_add_neg _ _).symm

/-- Vector fields which are regular at the points kill the vacuum. -/
theorem energyMomentum_vacuum_eq_zero {ℓ : ι → LaurentSeries ℂ} (hℓ : ℓ ∈ powerTuples ι) :
    energyMomentum ℓ (vacuum ι) = 0 := by
  rw [energyMomentum_vacuum (M := 0) fun i k hk => hℓ i k (by simpa using hk)]
  simp

/-- The vacuum is not zero. -/
theorem vacuum_ne_zero {ι : Type*} : vacuum ι ≠ 0 :=
  FockSpace.vacuum_ne_zero ℂ ι

variable [DecidableEq ι]

/-- The energy: `ξ d/dξ` multiplies `b₋ₙ v` and `c₋ₙ v` by `n` more than `v`. -/
theorem energyMomentum_monomialAt_one (i : ι) (n : ℤ) {E : ℂ} {v : Fock ι}
    (hv : energyMomentum (monomialAt i 1) v = E • v) :
    energyMomentum (monomialAt i 1) (bMode i (-n) v) = (E + n) • bMode i (-n) v ∧
      energyMomentum (monomialAt i 1) (cMode i (-n) v) = (E + n) • cMode i (-n) v := by
  rw [energyMomentum_monomialAt, sub_self] at hv ⊢
  have hb := LinearMap.congr_fun (virasoro_mul_bMode i 0 (-n)) v
  have hc := LinearMap.congr_fun (virasoro_mul_cMode i 0 (-n)) v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, hv, map_smul,
    zero_add, Int.cast_zero, Int.cast_neg] at hb hc
  exact ⟨hb.trans (by module), hc.trans (by module)⟩

omit [Fintype ι] in
/-- The modes `b₋₁` and `c₋₁` do not kill the vacuum: `c₁ b₋₁ |0⟩ = b₁ c₋₁ |0⟩ = |0⟩`. -/
theorem cMode_bMode_vacuum (i : ι) :
    cMode i 1 (bMode i (-1) (vacuum ι)) = vacuum ι ∧
      bMode i 1 (cMode i (-1) (vacuum ι)) = vacuum ι := by
  have h := LinearMap.congr_fun (bMode_mul_cMode_add i i (-1) 1) (vacuum ι)
  have h' := LinearMap.congr_fun (bMode_mul_cMode_add i i 1 (-1)) (vacuum ι)
  rw [if_pos ⟨rfl, by norm_num⟩, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply]
    at h h'
  rw [cMode_vacuum one_pos, map_zero, zero_add] at h
  rw [bMode_vacuum zero_le_one, map_zero, add_zero] at h'
  exact ⟨h, h'⟩

/-- The vector field `ξ⁻¹ d/dξ` takes the vacuum to `-b₋₁ c₋₁ |0⟩`, which is not zero. -/
theorem energyMomentum_monomialAt_neg_one_vacuum (i : ι) :
    energyMomentum (monomialAt i (-1)) (vacuum ι) = -bMode i (-1) (cMode i (-1) (vacuum ι)) ∧
      energyMomentum (monomialAt i (-1)) (vacuum ι) ≠ 0 := by
  have h : energyMomentum (monomialAt i (-1)) (vacuum ι) =
      -bMode i (-1) (cMode i (-1) (vacuum ι)) := by
    simp [energyMomentum_monomialAt, virasoro_vacuum]
  refine ⟨h, fun h0 => vacuum_ne_zero (ι := ι) ?_⟩
  rw [h, neg_eq_zero] at h0
  have h1 := LinearMap.congr_fun (bMode_mul_bMode_add i i 1 (-1)) (cMode i (-1) (vacuum ι))
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, h0, map_zero,
    zero_add, (cMode_bMode_vacuum i).2, LinearMap.zero_apply] at h1
  rw [← (cMode_bMode_vacuum i).1, h1, map_zero]

/-- The vectors `b₋₁ |0⟩` and `c₋₁ |0⟩` are not zero and have energy one. -/
theorem energyMomentum_monomialAt_one_mode (i : ι) :
    (energyMomentum (monomialAt i 1) (bMode i (-1) (vacuum ι)) = bMode i (-1) (vacuum ι) ∧
      bMode i (-1) (vacuum ι) ≠ 0) ∧
    energyMomentum (monomialAt i 1) (cMode i (-1) (vacuum ι)) = cMode i (-1) (vacuum ι) ∧
      cMode i (-1) (vacuum ι) ≠ 0 := by
  have h := energyMomentum_monomialAt_one i 1 (E := 0) (v := vacuum ι) (by
    simp [energyMomentum_monomialAt, virasoro_vacuum])
  rw [zero_add, Int.cast_one, one_smul, one_smul] at h
  refine ⟨⟨h.1, fun h0 => vacuum_ne_zero (ι := ι) ?_⟩, h.2, fun h0 => vacuum_ne_zero (ι := ι) ?_⟩
  · rw [← (cMode_bMode_vacuum i).1, h0, map_zero]
  · rw [← (cMode_bMode_vacuum i).2, h0, map_zero]

/-- The central charge, read off on the vacuum: `L₂ L₋₂ |0⟩ = -|0⟩`. -/
theorem energyMomentum_energyMomentum_vacuum (i : ι) :
    energyMomentum (monomialAt i 3) (energyMomentum (monomialAt i (-1)) (vacuum ι)) =
      -vacuum ι := by
  have h := LinearMap.congr_fun (virasoro_mul_virasoro_sub i 2 (-2)) (vacuum ι)
  have h0 : ∀ n : ℤ, -1 ≤ n → virasoro i n (vacuum ι) = 0 := fun n hn => by
    rw [virasoro_vacuum, show (-n - 1).toNat = 0 by omega, Finset.range_zero, Finset.sum_empty,
      neg_zero]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply, h0 2 (by norm_num), h0 (2 + -2) (by norm_num), map_zero] at h
  norm_num at h
  rw [energyMomentum_monomialAt, energyMomentum_monomialAt]
  exact h

end FurtherNotions.Ghost.Test

end
