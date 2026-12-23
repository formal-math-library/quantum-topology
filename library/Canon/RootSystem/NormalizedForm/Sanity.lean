/-
Tests for the normalized invariant form on the real span of the simple roots.
-/
import Canon.RootSystem.NormalizedForm
import Canon.RootSystem.RealWeightLattice
import Canon.RootSystem.Basic
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.RealForm
import Canon.Lemmas.RootSystem.LeastSymmetrizer
import Canon.Lemmas.RootSystem.RootNorm
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the normalized invariant form

Write `m` for the least symmetrizer, `⟨β, α_i^∨⟩ = ∑ k, a i k * β k` for the pairing with a
simple coroot and `s_i β = β - ⟨β, α_i^∨⟩ α_i` for the simple reflection of `ℝΠ`.

The form has `(α_i, α_j) = d i * a i j / m`; it is symmetric and invariant under the simple
reflections, which generate the Weyl group; it is positive definite exactly when the datum is
of finite type; a simple root with the least symmetrizer has square length `2`, and every root
`α` has square length `2 * d i / m ≥ 2` for some `i`, so that `d_α = (α, α) / 2 = d i / m`.
On an indecomposable datum, every symmetric bilinear form invariant under the simple
reflections is a multiple of it, and it is the only one giving the square length `2` to a
simple root with the least symmetrizer; it depends on the Cartan matrix only, not on the
symmetrizers.  It is the form of `CartanDatum.realForm` divided by `m`, and on the weight
lattice it is the form `CartanDatum.weightForm` of the coordinates on the fundamental weights.

Types `A₁`, `A₂`, `B₂`, `G₂`, for any symmetrizers: the square lengths `2`; `2, 2, 2`;
`2, 4` with `(α_1, α_2) = -2`; `2, 6` with `(α_1, α_2) = -3`; so `d_α` is `1`, `2` or `3`.
In the affine type `A₁⁽¹⁾` the vector `α_0 + α_1` has square length `0`.
-/

namespace QuantumGroup

namespace CartanDatum

namespace NormalizedFormSanity

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-! ### Values on the simple roots -/

/-- Link: the form is the form `CartanDatum.realForm`, with `(α_i, α_j) = d i * a i j`, divided
by the least symmetrizer. -/
theorem normalizedForm_eq_realForm_div (β γ : I → ℝ) :
    C.normalizedForm β γ = C.realForm β γ / ((⨅ k, C.d k : ℕ) : ℝ) := by
  rw [normalizedForm, Matrix.toBilin'_apply, realForm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.of_apply]
    ring

/-- Value: `(α_i, α_j) = d i * a i j / m`. -/
theorem normalizedForm_single_single (i j : I) :
    C.normalizedForm (Pi.single i 1) (Pi.single j 1) =
      (C.d i : ℝ) * (C.cartan i j : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) := by
  rw [normalizedForm_eq_realForm_div, realForm_single_single]

/-- Value: a simple root with the least symmetrizer has square length `2`. -/
theorem normalizedForm_single_self_of_forall_le {i : I} (h : ∀ k, C.d i ≤ C.d k) :
    C.normalizedForm (Pi.single i 1) (Pi.single i 1) = 2 := by
  have hd : (C.d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  rw [normalizedForm_single_single, C.iInf_d_eq h, C.cartan_diag]
  push_cast
  field_simp

/-- Property: there is a simple root of square length `2`, and the square length of each
simple root `α_i` is `2 * d i / m`, at least `2`. -/
theorem normalizedForm_single_self [Nonempty I] :
    (∃ i : I, C.normalizedForm (Pi.single i 1) (Pi.single i 1) = 2) ∧
      ∀ i : I, C.normalizedForm (Pi.single i 1) (Pi.single i 1) =
          2 * (C.d i : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) ∧
        2 ≤ C.normalizedForm (Pi.single i 1) (Pi.single i 1) := by
  obtain ⟨i₀, hi₀⟩ := C.exists_d_eq_iInf
  refine ⟨⟨i₀, normalizedForm_single_self_of_forall_le C fun k => hi₀ ▸ C.iInf_d_le k⟩,
    fun i => ?_⟩
  have hm : (0 : ℝ) < ((⨅ k, C.d k : ℕ) : ℝ) := by exact_mod_cast C.iInf_d_pos
  have hle : (((⨅ k, C.d k : ℕ) : ℝ)) ≤ C.d i := by exact_mod_cast C.iInf_d_le i
  have h : C.normalizedForm (Pi.single i 1) (Pi.single i 1) =
      2 * (C.d i : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) := by
    rw [normalizedForm_single_single, C.cartan_diag]
    push_cast
    ring
  refine ⟨h, ?_⟩
  rw [h, le_div_iff₀ hm]
  linarith

/-! ### Symmetry, invariance, positivity -/

/-- Property: the form is symmetric. -/
theorem normalizedForm_comm (β γ : I → ℝ) : C.normalizedForm β γ = C.normalizedForm γ β := by
  rw [normalizedForm_eq_realForm_div, normalizedForm_eq_realForm_div, realForm_comm]

/-- Property: the form is invariant under the simple reflections
`s_i β = β - ⟨β, α_i^∨⟩ α_i`, and so under the Weyl group, which they generate. -/
theorem normalizedForm_reflection (i : I) (β γ : I → ℝ) :
    C.normalizedForm (β - (∑ k, (C.cartan i k : ℝ) * β k) • Pi.single i 1)
        (γ - (∑ k, (C.cartan i k : ℝ) * γ k) • Pi.single i 1) = C.normalizedForm β γ := by
  rw [normalizedForm_eq_realForm_div, normalizedForm_eq_realForm_div, realForm_reflection]

/-- Property: the form is positive definite exactly when the datum is of finite type, the
case of the semisimple Lie algebras. -/
theorem isFiniteType_iff_normalizedForm_pos :
    C.IsFiniteType ↔ ∀ β : I → ℝ, β ≠ 0 → 0 < C.normalizedForm β β := by
  rw [isFiniteType_iff_realForm_pos]
  refine forall_congr' fun β => forall_congr' fun hβ => ?_
  have : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hβ (Subsingleton.elim _ _)
  have hm : (0 : ℝ) < ((⨅ k, C.d k : ℕ) : ℝ) := by exact_mod_cast C.iInf_d_pos
  rw [normalizedForm_eq_realForm_div, div_pos_iff_of_pos_right hm]

/-- Property: a root `α`, given by its integer coefficients on the simple roots, has the square
length `2 * d i / m` of some simple root, which is at least `2`: `d_α = (α, α) / 2 = d i / m`
is at least `1`. -/
theorem normalizedForm_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) :
    (∃ i, C.normalizedForm (fun k => (β k : ℝ)) (fun k => (β k : ℝ)) =
        2 * (C.d i : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ)) ∧
      2 ≤ C.normalizedForm (fun k => (β k : ℝ)) (fun k => (β k : ℝ)) := by
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  have : Nonempty I := ⟨i⟩
  have h : C.normalizedForm (fun k => (β k : ℝ)) (fun k => (β k : ℝ)) =
      2 * (C.d i : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) := by
    rw [normalizedForm_eq_realForm_div, realForm_intCast, hi]
    push_cast
    rfl
  have hm : (0 : ℝ) < ((⨅ k, C.d k : ℕ) : ℝ) := by exact_mod_cast C.iInf_d_pos
  have hle : (((⨅ k, C.d k : ℕ) : ℝ)) ≤ C.d i := by exact_mod_cast C.iInf_d_le i
  refine ⟨⟨i, h⟩, ?_⟩
  rw [h, le_div_iff₀ hm]
  linarith

/-! ### Uniqueness -/

/-- Property: on an indecomposable datum, every symmetric bilinear form on `ℝΠ` that is
invariant under the simple reflections is a multiple of the normalized invariant form. -/
theorem exists_eq_smul_normalizedForm (hC : C.IsIndecomposable)
    (B : LinearMap.BilinForm ℝ (I → ℝ)) (hsymm : ∀ β γ, B β γ = B γ β)
    (hinv : ∀ i β γ, B (β - (∑ k, (C.cartan i k : ℝ) * β k) • Pi.single i 1)
      (γ - (∑ k, (C.cartan i k : ℝ) * γ k) • Pi.single i 1) = B β γ) :
    ∃ c : ℝ, B = c • C.normalizedForm := by
  obtain ⟨c, hc⟩ := hC.exists_eq_mul_realForm C B hsymm hinv
  have : Nonempty I := hC.1
  have hm : (((⨅ k, C.d k : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast C.iInf_d_pos.ne'
  refine ⟨c * ((⨅ k, C.d k : ℕ) : ℝ), LinearMap.ext fun β => LinearMap.ext fun γ => ?_⟩
  rw [hc, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    normalizedForm_eq_realForm_div]
  field_simp

/-- Property: on an indecomposable datum the normalized invariant form is the only symmetric
bilinear form on `ℝΠ`, invariant under the simple reflections, for which a simple root with the
least symmetrizer has square length `2`. -/
theorem eq_normalizedForm_of_invariant (hC : C.IsIndecomposable)
    (B : LinearMap.BilinForm ℝ (I → ℝ)) (hsymm : ∀ β γ, B β γ = B γ β)
    (hinv : ∀ i β γ, B (β - (∑ k, (C.cartan i k : ℝ) * β k) • Pi.single i 1)
      (γ - (∑ k, (C.cartan i k : ℝ) * γ k) • Pi.single i 1) = B β γ)
    {i : I} (hi : ∀ k, C.d i ≤ C.d k) (h2 : B (Pi.single i 1) (Pi.single i 1) = 2) :
    B = C.normalizedForm := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_normalizedForm C hC B hsymm hinv
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    normalizedForm_single_self_of_forall_le C hi] at h2
  have hc : c = 1 := by linarith
  rw [hc, one_smul]

/-- Property: on an indecomposable datum the form depends on the Cartan matrix only: two
indecomposable data with the same Cartan matrix, whatever their symmetrizers, have the same
normalized invariant form. -/
theorem normalizedForm_eq_of_cartan_eq {C C' : CartanDatum I} (hC : C.IsIndecomposable)
    (h : C.cartan = C'.cartan) : C.normalizedForm = C'.normalizedForm := by
  have : Nonempty I := hC.1
  obtain ⟨i, hi⟩ := C'.exists_d_eq_iInf
  refine (eq_normalizedForm_of_invariant C hC C'.normalizedForm
    (normalizedForm_comm C') (fun j β γ => ?_) (i := ?_) ?_ ?_).symm
  · rw [h]
    exact normalizedForm_reflection C' j β γ
  · exact (C.exists_d_eq_iInf).choose
  · intro k
    rw [(C.exists_d_eq_iInf).choose_spec]
    exact C.iInf_d_le k
  · have hprop := hC.d_mul_eq C'.d (fun a b => by rw [h]; exact C'.symm a b)
    refine normalizedForm_single_self_of_forall_le C' fun k => ?_
    -- the least symmetrizers sit at the same indices
    set j := (C.exists_d_eq_iInf).choose with hj
    have hjmin : ∀ k, C.d j ≤ C.d k := fun k => by
      rw [(C.exists_d_eq_iInf).choose_spec]
      exact C.iInf_d_le k
    have h1 := hprop j k
    have h2 := hjmin k
    have h3 := C.d_pos j
    have h4 : C.d j * C'.d j ≤ C.d j * C'.d k := by
      calc C.d j * C'.d j ≤ C.d k * C'.d j := Nat.mul_le_mul_right _ h2
        _ = C.d j * C'.d k := h1.symm
    exact Nat.le_of_mul_le_mul_left h4 h3

/-! ### Link with the form on the weight lattice -/

/-- Link: on the weight lattice the form is `CartanDatum.weightForm`, the invariant form on
weights given by their coordinates on the fundamental weights: if `ϖ_i` are the fundamental
weights, `(ϖ_i, α_j) = δ_ij d_{α_i}` with `d_{α_i} = d i / m`, and the Cartan matrix is
invertible, then `(∑ i, x i • ϖ_i, ∑ i, y i • ϖ_i) = weightForm x y`. -/
theorem normalizedForm_sum_zsmul [Nonempty I] (hdet : C.cartan.det ≠ 0) {ϖ : I → I → ℝ}
    (hϖ : ∀ i j, C.normalizedForm (ϖ i) (Pi.single j 1) =
      if i = j then (C.d i : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) else 0)
    (x y : I → ℤ) :
    C.normalizedForm (∑ i, x i • ϖ i) (∑ i, y i • ϖ i) = (C.weightForm x y : ℝ) := by
  have hm : (((⨅ k, C.d k : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast C.iInf_d_pos.ne'
  have hindex : (C.index : ℝ) ≠ 0 := by
    rw [index]
    exact_mod_cast hdet
  have hϖ' : ∀ i j, C.realForm (ϖ i) (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0 := by
    intro i j
    have h := hϖ i j
    rw [normalizedForm_eq_realForm_div, div_eq_iff hm] at h
    rw [h]
    split_ifs
    · field_simp
    · rw [zero_mul]
  have h := realForm_sum_zsmul_mul_index C hϖ' x y
  rw [normalizedForm_eq_realForm_div, weightForm]
  push_cast
  rw [← h]
  field_simp

end General

/-! ### Types `A₁` and `A₂` -/

/-- Value: in type `A₁`, for any symmetrizer, the simple root has square length `2`. -/
theorem typeA1_normalizedForm (C : CartanDatum (Fin 1)) :
    C.normalizedForm (Pi.single 0 1) (Pi.single 0 1) = 2 :=
  normalizedForm_single_self_of_forall_le C fun k => by rw [Subsingleton.elim k 0]

/-- Value: in type `A₂` the simple roots and their sum have square length `2`, and
`(α_1, α_2) = -1`. -/
theorem typeA2_normalizedForm :
    (typeA 2).normalizedForm (Pi.single 0 1) (Pi.single 0 1) = 2 ∧
      (typeA 2).normalizedForm (Pi.single 1 1) (Pi.single 1 1) = 2 ∧
      (typeA 2).normalizedForm (Pi.single 0 1) (Pi.single 1 1) = -1 ∧
      (typeA 2).normalizedForm ![1, 1] ![1, 1] = 2 := by
  have hd : ∀ k, (typeA 2).d k = 1 := fun _ => rfl
  have hm : (⨅ k, (typeA 2).d k) = 1 := by
    rw [(typeA 2).iInf_d_eq (i := 0) fun k => by rw [hd, hd], hd]
  have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact normalizedForm_single_self_of_forall_le _ fun k => by rw [hd, hd]
  · exact normalizedForm_single_self_of_forall_le _ fun k => by rw [hd, hd]
  · rw [normalizedForm_single_single, hm, hd, hc]
    norm_num
  · rw [normalizedForm_eq_realForm_div, hm, realForm]
    simp [Fin.sum_univ_two, hd, hc]
    norm_num

/-- Property: in type `A₂` the form is positive definite. -/
theorem typeA2_normalizedForm_pos {β : Fin 2 → ℝ} (hβ : β ≠ 0) :
    0 < (typeA 2).normalizedForm β β :=
  (isFiniteType_iff_normalizedForm_pos _).mp typeA2_isFiniteType_and_isIndecomposable.1 β hβ

/-! ### Types `B₂` and `G₂`, for any symmetrizers -/

/-- Value: in type `B₂`, whatever the symmetrizers, the short simple root `α_1` has square
length `2`, the long simple root `α_2` has square length `4` and `(α_1, α_2) = -2`; the root
`α_1 + α_2` is short and the root `2α_1 + α_2` is long: `d_α` is `1` or `2`. -/
theorem typeB2_normalizedForm (C : CartanDatum (Fin 2)) (hC : C.cartan = !![2, -2; -1, 2]) :
    C.normalizedForm (Pi.single 0 1) (Pi.single 0 1) = 2 ∧
      C.normalizedForm (Pi.single 1 1) (Pi.single 1 1) = 4 ∧
      C.normalizedForm (Pi.single 0 1) (Pi.single 1 1) = -2 ∧
      C.normalizedForm ![1, 1] ![1, 1] = 2 ∧ C.normalizedForm ![2, 1] ![2, 1] = 4 := by
  have hs := C.symm 0 1
  rw [hC] at hs
  have hd1 : C.d 1 = 2 * C.d 0 := by
    have : (C.d 1 : ℤ) = 2 * C.d 0 := by
      simp at hs
      linarith
    exact_mod_cast this
  have hmin : ∀ k, C.d 0 ≤ C.d k := fun k => by
    fin_cases k
    · exact le_rfl
    · change C.d 0 ≤ C.d 1
      omega
  have hm : (⨅ k, C.d k) = C.d 0 := C.iInf_d_eq hmin
  have hd0 : (C.d 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos 0).ne'
  have hd1' : (C.d 1 : ℝ) = 2 * C.d 0 := by exact_mod_cast hd1
  refine ⟨normalizedForm_single_self_of_forall_le C hmin, ?_, ?_, ?_, ?_⟩
  · rw [normalizedForm_single_single, hm, hd1', hC]
    simp
    field_simp
    norm_num
  · rw [normalizedForm_single_single, hm, hC]
    simp
    field_simp
  · rw [normalizedForm_eq_realForm_div, hm, realForm]
    simp [Fin.sum_univ_two, hd1', hC]
    field_simp
    norm_num
  · rw [normalizedForm_eq_realForm_div, hm, realForm]
    simp [Fin.sum_univ_two, hd1', hC]
    field_simp
    norm_num

/-- Value: in type `G₂`, whatever the symmetrizers, the short simple root `α_1` has square
length `2`, the long simple root `α_2` has square length `6` and `(α_1, α_2) = -3`: `d_α` is
`1` or `3`. -/
theorem typeG2_normalizedForm (C : CartanDatum (Fin 2)) (hC : C.cartan = !![2, -3; -1, 2]) :
    C.normalizedForm (Pi.single 0 1) (Pi.single 0 1) = 2 ∧
      C.normalizedForm (Pi.single 1 1) (Pi.single 1 1) = 6 ∧
      C.normalizedForm (Pi.single 0 1) (Pi.single 1 1) = -3 := by
  have hs := C.symm 0 1
  rw [hC] at hs
  have hd1 : C.d 1 = 3 * C.d 0 := by
    have : (C.d 1 : ℤ) = 3 * C.d 0 := by
      simp at hs
      linarith
    exact_mod_cast this
  have hmin : ∀ k, C.d 0 ≤ C.d k := fun k => by
    fin_cases k
    · exact le_rfl
    · change C.d 0 ≤ C.d 1
      omega
  have hm : (⨅ k, C.d k) = C.d 0 := C.iInf_d_eq hmin
  have hd0 : (C.d 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos 0).ne'
  have hd1' : (C.d 1 : ℝ) = 3 * C.d 0 := by exact_mod_cast hd1
  refine ⟨normalizedForm_single_self_of_forall_le C hmin, ?_, ?_⟩
  · rw [normalizedForm_single_single, hm, hd1', hC]
    simp
    field_simp
    norm_num
  · rw [normalizedForm_single_single, hm, hC]
    simp
    field_simp

/-! ### Outside finite type -/

/-- Non-example: in the affine type `A₁⁽¹⁾`, which is not the datum of a simple Lie algebra,
the nonzero vector `α_0 + α_1` has square length `0`: the form is not positive definite. -/
theorem affineA1_normalizedForm : affineA1.normalizedForm ![1, 1] ![1, 1] = 0 := by
  have hd : ∀ k, affineA1.d k = 1 := fun _ => rfl
  have hc : affineA1.cartan = !![2, -2; -2, 2] := rfl
  rw [normalizedForm_eq_realForm_div, realForm]
  simp [Fin.sum_univ_two, hd, hc]

end NormalizedFormSanity

end CartanDatum

end QuantumGroup
