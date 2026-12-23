import Canon.Cluster.CoordinateSeed
import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Published3.Cluster.InjectiveFixedData
import Canon.Published3.Cluster.RankTwoMatrix
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-!
# Tests for the Injectivity Assumption on fixed data

The definition is compared with the official seeds in coordinates and with the conditions on the
matrix of the form that the scattering diagrams of the library use. It holds in type `A₂`, in type
`B₂` with the right multipliers, and for every skew-symmetrizable matrix with principal
coefficients; it fails for a form with a kernel, for wrong multipliers and for a frozen row that is
not integral.
-/

namespace Published3.Cluster.InjectiveFixedData.Sanity

open _root_.Cluster Matrix

variable {ι : Type*} {ex : Finset ι} (d : ι → ℕ+) (b : Matrix ι ex ℤ)

/-- Property. The matrices are those of the seeds in coordinates with these multipliers and these
exchangeable indices for which the map `p*` is injective. -/
theorem iff_coordinateSeed [Finite ι] : IsInjectiveExchangeMatrix d b ↔
    (∃ s : CoordinateSeed ι, s.frozen = {i | i ∉ ex} ∧ (∀ i, s.d i = (d i : ℕ)) ∧
      ∀ i (j : ex), s.ε j i = b i j) ∧ Function.Injective b.mulVec := by
  classical
  have hd (i : ι) : ((d i : ℕ) : ℚ) ≠ 0 := by simp
  constructor
  · intro h
    refine ⟨⟨{
      frozen := {i | i ∉ ex}
      ε := fun i j => if hi : i ∈ ex then (b j ⟨i, hi⟩ : ℚ)
        else if hj : j ∈ ex then -((d j : ℕ) * b i ⟨j, hj⟩ : ℤ) / (d i : ℕ) else 0
      d := fun i => (d i : ℕ)
      integral := fun i j hij => ?_
      d_pos := fun i => by simp
      skew := fun i j => ?_ }, rfl, fun _ => rfl, fun i j => by simp⟩, h.injective⟩
    · by_cases hi : i ∈ ex
      · exact ⟨b j ⟨i, hi⟩, by simp [hi]⟩
      · have hj : j ∈ ex := by by_contra hj; exact hij ⟨hi, hj⟩
        obtain ⟨n, hn⟩ := h.integral i ⟨j, hj⟩
        refine ⟨-n, ?_⟩
        simp only [hi, hj, dite_true, dite_false]
        rw [hn]
        push_cast
        field_simp [hd i]
    · by_cases hi : i ∈ ex <;> by_cases hj : j ∈ ex
      · have h1 := h.skew ⟨j, hj⟩ ⟨i, hi⟩
        simp only [hi, hj, dite_true]
        rw [← neg_div, div_eq_div_iff (hd j) (hd i)]
        have h2 : ((d i : ℕ) : ℚ) * b j ⟨i, hi⟩ = -((d j : ℕ) * b i ⟨j, hj⟩) := by exact_mod_cast h1
        linear_combination h2
      · simp only [hi, hj, dite_true, dite_false]
        push_cast
        field_simp [hd i, hd j]
      · simp only [hi, hj, dite_true, dite_false]
        push_cast
        field_simp [hd i, hd j]
      · simp [hi, hj]
  · rintro ⟨⟨s, hs, hsd, hε⟩, hinj⟩
    refine ⟨fun i j => ?_, fun i j => ?_, hinj⟩
    · have h1 := s.skew j i
      rw [hε, hε, hsd, hsd, ← neg_div, div_eq_div_iff (hd _) (hd _)] at h1
      have h2 : ((d j : ℕ) : ℚ) * b i j = -((d i : ℕ) * b j i) := by linear_combination h1
      exact_mod_cast h2
    · obtain ⟨n, hn⟩ := s.integral i j fun h => by rw [hs] at h; exact h.2 j.2
      have h1 := s.skew j i
      rw [hε, hn, hsd, hsd, ← neg_div, div_eq_div_iff (hd _) (hd _)] at h1
      refine ⟨-n, ?_⟩
      have h2 : ((d j : ℕ) : ℚ) * b i j = (d i : ℕ) * -n := by linear_combination h1
      exact_mod_cast h2

/-- Property. In the coordinates of `Cluster.Wall`, where `M°` has the points `dualBasisPoint d g`,
the matrix becomes that of the form of fixed data with the multipliers `d`; it is skew-symmetric on
the exchangeable indices and injective, as a wall of a scattering diagram needs. -/
theorem iff_form_matrix [Fintype ι] (B : Matrix ι ex ℤ)
    (hB : ∀ j, B.col j = dualBasisPoint d (b.col j)) : IsInjectiveExchangeMatrix d b ↔
      HasMultipliers B d ∧ (∀ i j : ex, B i j = -B j i) ∧ Function.Injective B.mulVec := by
  set L : ι → ℤ := fun i => (multiplierLcm d / d i : ℕ) with hL
  have hD (i : ι) : (d i : ℕ) * L i = (multiplierLcm d : ℤ) := by
    have h : (d i : ℕ) ∣ multiplierLcm d := Finset.dvd_lcm (Finset.mem_univ i)
    rw [hL, ← Nat.cast_mul, Nat.mul_div_cancel' h]
  have hD0 : (multiplierLcm d : ℤ) ≠ 0 := by
    simp [multiplierLcm, Finset.lcm_eq_zero_iff]
  have hL0 (i : ι) : L i ≠ 0 := fun h => hD0 (by rw [← hD i, h, mul_zero])
  have hd0 (i : ι) : ((d i : ℕ) : ℤ) ≠ 0 := by simp
  have hBb (i : ι) (j : ex) : B i j = L i * b i j := congrFun (hB j) i
  have hvec (v : ex → ℤ) (i : ι) : (B *ᵥ v) i = L i * (b *ᵥ v) i := by
    simp [mulVec, dotProduct, hBb, Finset.mul_sum, mul_assoc]
  have hinj : Function.Injective B.mulVec ↔ Function.Injective b.mulVec := by
    refine forall₂_congr fun v w => ?_
    simp only [funext_iff, hvec, mul_right_inj' (hL0 _)]
  have hskew (i j : ex) : B i j = -B j i ↔ (d j : ℕ) * b i j = -((d i : ℕ) * b j i) := by
    rw [hBb, hBb]
    constructor <;> intro h
    · refine mul_left_cancel₀ hD0 ?_
      linear_combination (d i * d j : ℤ) * h - (d j * b i j) * hD i - (d i * b j i) * hD j
    · refine mul_left_cancel₀ (mul_ne_zero (hd0 i) (hd0 j)) ?_
      linear_combination (multiplierLcm d : ℤ) * h + (d j * b i j) * hD i + (d i * b j i) * hD j
  have hmul (i : ι) (j : ex) : (multiplierLcm d : ℤ) ∣ (d j : ℕ) * B i j ↔
      ((d i : ℕ) : ℤ) ∣ (d j : ℕ) * b i j := by
    rw [← hD i, hBb, mul_left_comm, mul_comm ((d i : ℕ) : ℤ), mul_dvd_mul_iff_left (hL0 i)]
  rw [hinj]
  exact ⟨fun h => ⟨fun i j => ⟨⟨b i j, by rw [hBb, ← mul_assoc, hD]⟩, (hmul i j).2 (h.integral i j)⟩,
      fun i j => (hskew i j).2 (h.skew i j), h.injective⟩,
    fun h => ⟨fun i j => (hskew i j).1 (h.2.1 i j), fun i j => (hmul i j).1 (h.1 i j).2, h.2.2⟩⟩

/-- Property. Without frozen indices the map `p*` is injective when the determinant is not zero. -/
theorem injective_of_det_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {a : Matrix κ κ ℤ}
    (ha : a.det ≠ 0) :
    Function.Injective (a.submatrix id fun j : ↥(Finset.univ : Finset κ) => j.1).mulVec := by
  intro v w h
  have e (v) := submatrix_mulVec_equiv a v id (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := κ)))
  have h1 := (e v).symm.trans (h.trans (e w))
  have h2 := eq_zero_of_mulVec_eq_zero ha ((mulVec_sub ..).trans (sub_eq_zero.2 h1))
  exact funext fun j => congrFun (sub_eq_zero.1 h2) j.1

/-- Example. The matrices of rank two, with the multipliers `b` and `c`. -/
theorem rank_two (b c : ℕ+) (m : ℤ) : IsInjectiveExchangeMatrix (ex := Finset.univ) ![b, c]
    ((rankTwoMatrix b c m).submatrix id fun j => j.1) := by
  refine ⟨?_, ?_, injective_of_det_ne_zero ?_⟩
  · rintro ⟨i, -⟩ ⟨j, -⟩
    fin_cases i <;> fin_cases j <;> simp [rankTwoMatrix, Units.smul_def] <;> ring
  · rintro i ⟨j, -⟩
    fin_cases i <;> fin_cases j <;> simp [rankTwoMatrix, Units.smul_def, mul_left_comm]
  · simp [rankTwoMatrix, det_fin_two, Units.smul_def]

/-- Example. Every skew-symmetrizable matrix `a`, with principal coefficients: the identity matrix
of frozen rows makes `p*` injective. -/
theorem principal_coefficients {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℕ+)
    (a : Matrix κ κ ℤ) (ha : ∀ i j, (d j : ℕ) * a i j = -((d i : ℕ) * a j i)) :
    IsInjectiveExchangeMatrix (ex := Finset.univ.map Function.Embedding.inl) (Sum.elim d d)
      ((fromRows a 1).submatrix id fun j => Sum.elim id id j.1) := by
  refine ⟨?_, ?_, fun v w h => ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
    exact ha i j
  · rintro (i | i) ⟨j, hj⟩ <;> obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
    · exact ⟨-a j i, (ha i j).trans (mul_neg _ _).symm⟩
    · rcases eq_or_ne i j with rfl | h
      · simp
      · simp [one_apply, h]
  · ext ⟨j, hj⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
    have e (u : ↥(Finset.univ.map Function.Embedding.inl : Finset (κ ⊕ κ)) → ℤ) :
        (((fromRows a 1).submatrix id fun j => Sum.elim id id j.1) *ᵥ u) (Sum.inr j) =
          u ⟨Sum.inl j, hj⟩ := by
      refine (Finset.sum_eq_single ⟨Sum.inl j, hj⟩ ?_ (by simp)).trans (by simp)
      rintro ⟨i, hi⟩ - hij
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
      have : j ≠ i := fun h => hij (by subst h; rfl)
      simp [one_apply, this]
    exact (e v).symm.trans ((congrFun h (Sum.inr j)).trans (e w))

/-- Non-example. The matrix of type `A₃` without frozen rows, whatever the multipliers: `p*` has a
kernel. -/
theorem not_a3 (d : Fin 3 → ℕ+) : ¬ IsInjectiveExchangeMatrix (ex := Finset.univ) d
    (!![0, 1, 0; -1, 0, 1; 0, -1, 0].submatrix id fun j => j.1) := by
  intro h
  have h1 := @h.injective (fun j => ![1, 0, 1] j.1) 0 (by decide)
  exact absurd (congrFun h1 ⟨0, Finset.mem_univ _⟩) (by decide)

/-- Non-example. With all multipliers equal to `1` a matrix that is not skew-symmetric, here that of
type `B₂`, is not the exchange matrix of fixed data. -/
theorem not_b2 : ¬ IsInjectiveExchangeMatrix (ex := Finset.univ) (fun _ => 1)
    ((rankTwoMatrix 1 2 0).submatrix id fun j => j.1) := fun h =>
  absurd (h.skew ⟨0, Finset.mem_univ _⟩ ⟨1, Finset.mem_univ _⟩) (by decide)

/-- Non-example. One exchangeable index with the multiplier `1` and one frozen index with the
multiplier `2`: the form is not integral on `N × (N_uf ∩ N°)` when the frozen row has the entry `1`,
and it is when the entry is `2`. -/
theorem frozen_row (r : ℤ) (hr : r ≠ 0) : IsInjectiveExchangeMatrix (ex := {(0 : Fin 2)}) ![1, 2]
    (of fun i _ => ![0, r] i) ↔ 2 ∣ r := by
  refine ⟨fun h => by simpa using h.integral 1 ⟨0, by simp⟩, fun h => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.1 hi
    obtain rfl := Finset.mem_singleton.1 hj
    simp
  · rintro i ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.1 hj
    fin_cases i
    · simp
    · simpa using h
  · intro v w hvw
    have h1 := congrFun hvw 1
    ext ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.1 hj
    have h2 : v default = w default := by simpa [mulVec, dotProduct, hr] using h1
    exact h2

end Published3.Cluster.InjectiveFixedData.Sanity
