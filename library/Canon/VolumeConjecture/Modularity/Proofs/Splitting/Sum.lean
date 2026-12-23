/-
The exact splitting of a q-Pochhammer sum at a cusp.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Summand

/-!
# The exact splitting of a sum at a cusp

For `γ x = (a x + b) / (c x + e)`, `x` of denominator `q`, the denominator of `γ x` is `q M` and
the indices of the sum at the root of that order fall into boxes of side `M`, one for each index
`K` of the sum at `exp (-2 π i x)`.  Over any region `S` of `λ` where all symbols are in range
the sum is the sum of the summands at `exp (-2 π i x)` times lattice sums of the exponential of
the splitting, which fall into residues modulo `c`.

## Main definitions

* `VolumeConjecture.ModularityAux.boxResidues`: the points of a box in a region.
* `VolumeConjecture.ModularityAux.boxFract`: the coordinates of an index in its box.

## Main results

* `VolumeConjecture.ModularityAux.cast_den_cusp`, `dvd_den_cusp_sub`,
  `isPrimitiveRoot_cuspRoot`: the order of the root.
* `VolumeConjecture.ModularityAux.sumAt_cusp`: the splitting of the sum.
* `VolumeConjecture.ModularityAux.sum_boxResidues_eq`: the sum over residues modulo `c`.
-/

noncomputable section

open Complex Finset VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {a b e : ℤ} {c : ℕ}

/-- The denominator of the image of a rational number, as numerator and denominator. -/
theorem den_cusp_eq (hdet : a * e - b * c = 1) {x : ℚ} (hpos : 0 < (c : ℚ) * x + e) :
    ((((a : ℚ) * x + b) / (c * x + e)).den : ℤ) = c * x.num + e * x.den := by
  have hq : (0 : ℚ) < x.den := Nat.cast_pos.2 x.den_pos
  have hnum : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hP : 0 < (c : ℤ) * x.num + e * x.den := by
    rw [← Int.cast_pos (R := ℚ)]
    push_cast
    rw [hnum]
    have := mul_pos hpos hq
    linarith
  have hy : ((a : ℚ) * x + b) / (c * x + e) =
      ((a * x.num + b * x.den : ℤ) : ℚ) / ((c * x.num + e * x.den : ℤ) : ℚ) := by
    push_cast
    rw [hnum, ← mul_div_mul_right _ _ hq.ne']
    ring_nf
  rw [hy]
  refine Rat.den_div_eq_of_coprime hP ?_
  rw [← Int.isCoprime_iff_nat_coprime]
  obtain ⟨u, v, huv⟩ : IsCoprime x.num (x.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.2 (by simpa using x.reduced)
  exact ⟨u * e - v * c, v * a - u * b, by
    linear_combination (u * x.num + v * x.den) * hdet + huv⟩

/-- The denominator of the image is the denominator times `M`. -/
theorem cast_den_cusp (hdet : a * e - b * c = 1) {x : ℚ} (hpos : 0 < (c : ℚ) * x + e) :
    ((((a : ℚ) * x + b) / (c * x + e)).den : ℝ) = x.den * ((c : ℝ) * (x : ℝ) + e) := by
  have h := congrArg (fun m : ℤ => (m : ℝ)) (den_cusp_eq hdet hpos)
  have hnum : (x.num : ℝ) = x * x.den := by
    rw [← Rat.cast_intCast, ← Rat.mul_den_eq_num, Rat.cast_mul, Rat.cast_natCast]
  push_cast at h
  rw [h, hnum]
  ring

/-- The denominator of the image is that of `x` times `e`, modulo `c`. -/
theorem dvd_den_cusp_sub (hdet : a * e - b * c = 1) {x : ℚ} (hpos : 0 < (c : ℚ) * x + e) :
    (c : ℤ) ∣ ((((a : ℚ) * x + b) / (c * x + e)).den : ℤ) - e * x.den :=
  ⟨x.num, by rw [den_cusp_eq hdet hpos]; ring⟩

/-- The root at the image is primitive of the order of its denominator. -/
theorem isPrimitiveRoot_cuspRoot (hc : 0 < c) (hdet : a * e - b * c = 1) {x : ℚ}
    (hpos : 0 < (c : ℚ) * x + e) :
    IsPrimitiveRoot (cuspRoot a c ((c : ℝ) * x + e)) (((a : ℚ) * x + b) / (c * x + e)).den := by
  have h : (c : ℝ) * x + e ≠ 0 := by
    have : (0 : ℝ) < ((c * x + e : ℚ) : ℝ) := by exact_mod_cast hpos
    push_cast at this
    exact this.ne'
  rw [cuspRoot_eq hc hdet h, exp_neg]
  have := (isPrimitiveRoot_exp_rat (((a : ℚ) * x + b) / (c * x + e))).inv
  push_cast at this ⊢
  exact this

open scoped Classical in
/-- The residues of the points of the box `K` whose coordinates lie in `S`. -/
def boxResidues (e : ℤ) (M : ℝ) (N : ℕ) (K : Fin n → ℤ) (S : Set (Fin n → ℝ)) :
    Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun i => Finset.Ico (-(e * K i)) (N - e * K i)).filter
    fun σ => boxCoord e M K σ ∈ S

/-- The coordinates of an index in its box. -/
def boxFract (M : ℝ) (k : Fin n → ℤ) (i : Fin n) : ℝ := Int.fract ((k i : ℝ) / M)

variable {D : DilogData n} {M : ℝ} {q N : ℕ} {S : Set (Fin n → ℝ)}

/-- The coordinates of an index given by its box and residues. -/
theorem floor_div_eq {K σ : Fin n → ℤ} {i : Fin n}
    (h : boxCoord e M K σ i ∈ Set.Ico (0 : ℝ) 1) :
    ⌊((σ i + e * K i : ℤ) : ℝ) / M⌋ = K i := by
  obtain ⟨h0, h1⟩ := h
  simp only [boxCoord] at h0 h1
  exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩

/-- The residues of a box in a region inside the unit cube. -/
theorem mem_boxResidues (hM : 0 < M) (hN : (N : ℝ) = q * M)
    (hbox : ∀ y ∈ S, ∀ i, y i ∈ Set.Ico (0 : ℝ) 1) {K : Fin n → ℤ} (hK : K ∈ D.indices q)
    {σ : Fin n → ℤ} : σ ∈ boxResidues e M N K S ↔ boxCoord e M K σ ∈ S := by
  classical
  simp only [boxResidues, mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  intro h i
  obtain ⟨h0, h1⟩ := hbox _ h i
  obtain ⟨hK0, hK1⟩ := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 hK).1 i)
  have hK0' : (0 : ℝ) ≤ K i := Int.cast_nonneg hK0
  have hK1' : (K i : ℝ) + 1 ≤ q := by exact_mod_cast hK1
  simp only [boxCoord] at h0 h1
  have e0 : (0 : ℝ) ≤ ((σ i + e * K i : ℤ) : ℝ) / M := by linarith
  have e1 : ((σ i + e * K i : ℤ) : ℝ) / M < q := by linarith
  rw [le_div_iff₀ hM, zero_mul, Int.cast_nonneg_iff] at e0
  rw [div_lt_iff₀ hM, ← hN, ← Int.cast_natCast (R := ℝ), Int.cast_lt] at e1
  exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

/-- An index in a region where all symbols are in range lies over an index of the box. -/
theorem indices_iff_of_mem (hD : IsSplittable D) (hM : 0 < M) (hN : (N : ℝ) = q * M)
    (hbox : ∀ y ∈ S, ∀ i, y i ∈ Set.Ico (0 : ℝ) 1)
    (hrange : ∀ y ∈ S, ∀ j, (D.term j).realArg y + (D.term j).offset / M ∈ Set.Ico (0 : ℝ) 1)
    {K σ : Fin n → ℤ} (h : boxCoord e M K σ ∈ S) :
    (fun i => σ i + e * K i) ∈ D.indices N ↔ K ∈ D.indices q := by
  have hT : ∀ j, 0 ≤ (D.term j).index N (fun i => σ i + e * K i) ∧
      (D.term j).index N (fun i => σ i + e * K i) < N ↔
        0 ≤ (D.term j).index q K ∧ (D.term j).index q K < q := fun j => by
    obtain ⟨h0, h1⟩ := hrange _ h j
    have hd := index_div_eq (D.term j) hN hM.ne' K σ (e := e)
    rw [hD.offset_eq j] at hd h0 h1
    push_cast at hd h0 h1
    set r := (D.term j).index N fun i => σ i + e * K i
    set L := (D.term j).index q K
    have hf : ⌊(r : ℝ) / M⌋ = L := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [← hf]
    rw [Int.floor_nonneg, Int.floor_lt, le_div_iff₀ hM, zero_mul, div_lt_iff₀ hM,
      Int.cast_natCast, ← hN, Int.cast_nonneg_iff, ← Int.cast_natCast (R := ℝ), Int.cast_lt]
  simp only [DilogData.indices, mem_filter, Fintype.mem_piFinset, Finset.mem_Ico, hT]
  refine and_congr (forall_congr' fun i => ?_) Iff.rfl
  have hf := floor_div_eq (hbox _ h i)
  conv_rhs => rw [← hf]
  rw [Int.floor_nonneg, Int.floor_lt, le_div_iff₀ hM, zero_mul, div_lt_iff₀ hM,
    Int.cast_natCast, ← hN, Int.cast_nonneg_iff, ← Int.cast_natCast (R := ℝ), Int.cast_lt]

open scoped Classical in
/-- **The exact splitting of a sum at a cusp.** -/
theorem sumAt_cusp (hD : IsSplittable D) (hc : 0 < c) (hdet : a * e - b * c = 1) {x : ℝ}
    (hMx : M = c * x + e) (hM : 1 ≤ M) (hN : (N : ℝ) = q * M) (hdvd : (c : ℤ) ∣ N - e * q)
    (hω : IsPrimitiveRoot (cuspRoot a c M) N)
    (hbox : ∀ y ∈ S, ∀ i, y i ∈ Set.Ico (0 : ℝ) 1)
    (hrange : ∀ y ∈ S, ∀ j, (D.term j).realArg y + (D.term j).offset / M ∈ Set.Ico (0 : ℝ) 1) :
    sumAt D N (cuspRoot a c M) =
      ∑ K ∈ D.indices q, summandAt D q K (exp (-(2 * π * I * x))) *
          ∑ σ ∈ boxResidues e M N K S,
            exp (splitExponent D a c e M σ fun i => (boxCoord e M K σ i : ℂ)) +
        ∑ k ∈ D.indices N with boxFract M k ∉ S, summandAt D N k (cuspRoot a c M) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  rw [sumAt, ← sum_filter_add_sum_filter_not (D.indices N) fun k => boxFract M k ∈ S]
  congr 1
  simp only [mul_sum]
  rw [sum_sigma' (D.indices q)]
  refine (sum_bij' (fun p _ i => p.2 i + e * p.1 i)
    (fun k _ => ⟨fun i => ⌊(k i : ℝ) / M⌋, fun i => k i - e * ⌊(k i : ℝ) / M⌋⟩)
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨K, σ⟩ hp
    obtain ⟨hK, hσ⟩ := mem_sigma.1 hp
    have hS := (mem_boxResidues hM0 hN hbox hK).1 hσ
    refine mem_filter.2 ⟨(indices_iff_of_mem hD hM0 hN hbox hrange hS).2 hK, ?_⟩
    convert hS using 1
    funext i
    rw [boxFract, boxCoord, Int.fract, floor_div_eq (hbox _ hS i)]
  · intro k hk
    obtain ⟨hk, hkS⟩ := mem_filter.1 hk
    set K : Fin n → ℤ := fun i => ⌊(k i : ℝ) / M⌋
    set σ : Fin n → ℤ := fun i => k i - e * K i
    have hS : boxCoord e M K σ ∈ S := by
      convert hkS using 1
      funext i
      simp only [boxCoord, boxFract, K, σ, sub_add_cancel]
      exact Int.self_sub_floor _
    have hK : K ∈ D.indices q := (indices_iff_of_mem hD hM0 hN hbox hrange hS).1 (by
      simpa [σ] using hk)
    exact mem_sigma.2 ⟨hK, (mem_boxResidues hM0 hN hbox hK).2 hS⟩
  · rintro ⟨K, σ⟩ hp
    obtain ⟨hK, hσ⟩ := mem_sigma.1 hp
    have hS := (mem_boxResidues hM0 hN hbox hK).1 hσ
    simp [floor_div_eq (hbox _ hS _), -Int.cast_add, -Int.cast_mul]
  · intro k _
    funext i
    simp
  · rintro ⟨K, σ⟩ hp
    obtain ⟨hK, hσ⟩ := mem_sigma.1 hp
    have hS := (mem_boxResidues hM0 hN hbox hK).1 hσ
    exact (summandAt_cusp hD hc hdet hMx hM hN hdvd hω
      ((indices_iff_of_mem hD hM0 hN hbox hrange hS).2 hK)
      (fun j => ((mem_filter.1 hK).2 j).1) (hrange _ hS)).symm

/-- The sum over a box falls into residues modulo `c`, on each of which the residues are fixed. -/
theorem sum_boxResidues_eq (hD : IsSplittable D) (hc : 0 < c) (hdet : a * e - b * c = 1)
    (M : ℝ) (T : Finset (Fin n → ℤ)) (K : Fin n → ℤ) :
    ∑ σ ∈ T, exp (splitExponent D a c e M σ fun i => (boxCoord e M K σ i : ℂ)) =
      ∑ ρ ∈ Fintype.piFinset (fun _ : Fin n => Finset.Ico (0 : ℤ) c),
        ∑ σ ∈ T with (fun i => σ i % (c : ℤ)) = ρ,
          exp (splitExponent D a c e M ρ fun i => (boxCoord e M K σ i : ℂ)) := by
  rw [← sum_fiberwise_of_maps_to (g := fun σ i => σ i % (c : ℤ)) fun σ _ =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2
      ⟨Int.emod_nonneg _ (Int.natCast_ne_zero.2 hc.ne'),
        Int.emod_lt_of_pos _ (Int.natCast_pos.2 hc)⟩]
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun σ hσ => ?_
  refine exp_splitExponent_congr hD hc hdet M (fun i => ?_) _
  rw [← congrFun (mem_filter.1 hσ).2 i]
  exact (Int.mod_modEq _ _).symm

end VolumeConjecture.ModularityAux

end
