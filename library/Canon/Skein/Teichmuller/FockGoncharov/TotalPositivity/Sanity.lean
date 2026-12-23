import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity

open Matrix Matrix.SpecialLinearGroup

namespace TotalPositivitySanity

section Cartan

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]

/-- The diagonal entries of the Cartan matrix are `2`. -/
theorem fgCartanMatrix_apply_same (b : P.Base) (i : b.support) : b.fgCartanMatrix i i = 2 :=
  b.cartanMatrix_apply_same i

/-- The off-diagonal entries of the Cartan matrix are non-positive. -/
theorem fgCartanMatrix_le_zero [IsDomain R] [Finite ι] (b : P.Base) (i j : b.support) (h : i ≠ j) :
    b.fgCartanMatrix i j ≤ 0 :=
  b.cartanMatrix_le_zero_of_ne j i h.symm

/-- `a_ij = 0` exactly when Mathlib's `(i, j)` entry vanishes (the Dynkin graph is unchanged). -/
theorem fgCartanMatrix_eq_zero_iff [IsDomain R] (b : P.Base) (i j : b.support) :
    b.fgCartanMatrix i j = 0 ↔ b.cartanMatrix i j = 0 :=
  b.cartanMatrix_apply_eq_zero_iff_symm (i := j) (j := i)

end Cartan

/-- A strictly monotone map `Fin k → Fin 2` forces `k ≤ 2`. -/
theorem le_two_of_strictMono {k : ℕ} {r : Fin k → Fin 2} (hr : StrictMono r) : k ≤ 2 := by
  simpa using Fintype.card_le_of_injective r hr.injective

/-- Every map out of `Fin 1` is strictly monotone. -/
theorem strictMono_fin_one (f : Fin 1 → Fin 2) : StrictMono f :=
  fun a b h => absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl b)

/-- A strictly monotone `Fin 2 → Fin 2` sends `0 ↦ 0`. -/
theorem strictMono_zero {r : Fin 2 → Fin 2} (hr : StrictMono r) : r 0 = 0 := by
  have h1 := (r 1).isLt
  have h2 : (r 0).val < (r 1).val := hr (show (0 : Fin 2) < 1 by decide)
  exact Fin.ext (by show (r 0).val = 0; omega)

/-- A strictly monotone `Fin 2 → Fin 2` sends `1 ↦ 1`. -/
theorem strictMono_one {r : Fin 2 → Fin 2} (hr : StrictMono r) : r 1 = 1 := by
  have h1 := (r 1).isLt
  have h2 : (r 0).val < (r 1).val := hr (show (0 : Fin 2) < 1 by decide)
  exact Fin.ext (by show (r 1).val = 1; omega)

/-- A `2 × 2` real matrix with positive entries and determinant is totally positive. -/
theorem isTotallyPositive_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ i j, 0 < A i j)
    (hd : 0 < A.det) : A.IsTotallyPositive := by
  intro k r c hr hc
  have hk := le_two_of_strictMono hr
  interval_cases k
  · rw [det_isEmpty]; norm_num
  · rw [det_unique]; exact h _ _
  · rw [det_fin_two] at hd ⊢
    simp only [submatrix_apply, strictMono_zero hr, strictMono_one hr, strictMono_zero hc,
      strictMono_one hc]
    exact hd

/-- An upper triangular `2 × 2` real matrix with positive upper entries is totally positive
upper triangular. -/
theorem tput_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (h10 : A 1 0 = 0) (h00 : 0 < A 0 0)
    (h01 : 0 < A 0 1) (h11 : 0 < A 1 1) : A.IsTotallyPositiveUpperTriangular := by
  refine ⟨fun i j hij => ?_, fun k r c hr hc hB => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have hk := le_two_of_strictMono hr
    interval_cases k
    · rw [det_isEmpty]; norm_num
    · obtain ⟨B, hBt, hBd⟩ := hB
      rw [det_unique] at hBd ⊢
      simp only [submatrix_apply] at hBd ⊢
      generalize r default = i at hBd ⊢
      generalize c default = j at hBd ⊢
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact absurd (hBt (show id (0 : Fin 2) < id 1 by decide)) hBd
      · exact h11
    · rw [det_fin_two]
      simp only [submatrix_apply, strictMono_zero hr, strictMono_one hr, strictMono_zero hc,
        strictMono_one hc, h10, mul_zero, sub_zero]
      exact mul_pos h00 h11

/-- `!![1, a; 0, 1]` is totally positive upper triangular for `a > 0`. -/
theorem tput_unitri (a : ℝ) (ha : 0 < a) :
    (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsTotallyPositiveUpperTriangular :=
  tput_fin_two (by simp) (by simp) (by simpa using ha) (by simp)

/-- `!![2, 1; 1, 1]` is totally positive. -/
theorem isTotallyPositive_two_one :
    (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsTotallyPositive :=
  isTotallyPositive_fin_two (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num [det_fin_two])

/-- `!![1, 1; 1, 1]` is not totally positive: its determinant vanishes. -/
theorem not_isTotallyPositive_ones :
    ¬ (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsTotallyPositive := fun h => by
  have := h 2 id id strictMono_id strictMono_id
  simp [det_fin_two] at this

/-- The identity is not totally positive: an off-diagonal `1 × 1` minor vanishes. -/
theorem not_isTotallyPositive_one : ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsTotallyPositive :=
  fun h => by
    have := h 1 ![0] ![1] (strictMono_fin_one _) (strictMono_fin_one _)
    rw [det_unique] at this; simp at this

/-- `!![1, 1; 0, 1]` is totally positive upper triangular but not totally positive. -/
theorem tput_unitri_not_isTotallyPositive :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsTotallyPositiveUpperTriangular ∧
      ¬ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsTotallyPositive := by
  refine ⟨tput_unitri 1 one_pos, fun h => ?_⟩
  have := h 1 ![1] ![0] (strictMono_fin_one _) (strictMono_fin_one _)
  rw [det_unique] at this; simp at this

/-- The identity is not totally positive upper triangular: its `(0, 1)` minor is zero although
it is not identically zero on upper triangular matrices. -/
theorem not_tput_one : ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsTotallyPositiveUpperTriangular := by
  rintro ⟨-, h⟩
  have := h 1 ![0] ![1] (strictMono_fin_one _) (strictMono_fin_one _)
    ⟨!![1, 1; 0, 1], (tput_unitri 1 one_pos).1, by rw [det_unique]; simp⟩
  rw [det_unique] at this; simp at this

/-- `!![1, -1; 0, 1]` is not totally positive upper triangular. -/
theorem not_tput_neg :
    ¬ (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsTotallyPositiveUpperTriangular := by
  rintro ⟨-, h⟩
  have := h 1 ![0] ![1] (strictMono_fin_one _) (strictMono_fin_one _)
    ⟨!![1, 1; 0, 1], (tput_unitri 1 one_pos).1, by rw [det_unique]; simp⟩
  rw [det_unique] at this; norm_num at this

/-- Property: in a totally positive upper triangular matrix every entry on or above the diagonal
is positive: these `1 × 1` minors are not identically zero. -/
theorem pos_of_tput {n : Type*} [LinearOrder n] [DecidableEq n] {A : Matrix n n ℝ}
    (h : A.IsTotallyPositiveUpperTriangular) {i j : n} (hij : i ≤ j) : 0 < A i j := by
  have := h.2 1 ![i] ![j] (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    ⟨Matrix.of fun a b => if a ≤ b then 1 else 0, fun a b hab => by
      simp only [Matrix.of_apply]; exact if_neg (not_le.2 hab), by
      rw [det_unique]; simp [hij]⟩
  rw [det_unique] at this
  simpa using this

/-- Non-instance: positivity of the entries on and above the diagonal is not enough. The
matrix with all these entries `1` is not totally positive: its minor on rows `0, 1` and columns
`1, 2` is `0`, while that minor is `1` on the upper triangular matrix
`!![1, 1, 0; 0, 1, 1; 0, 0, 1]`. -/
theorem not_tput_ones_fin_three :
    ¬ (!![1, 1, 1; 0, 1, 1; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℝ).IsTotallyPositiveUpperTriangular := by
  rintro ⟨-, h⟩
  have := h 2 ![0, 1] ![1, 2] (by decide) (by decide)
    ⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all, by
      rw [det_fin_two]; simp⟩
  rw [det_fin_two] at this
  simp at this

/-- A strictly monotone map `Fin k → Fin 3` forces `k ≤ 3`. -/
theorem le_three_of_strictMono {k : ℕ} {r : Fin k → Fin 3} (hr : StrictMono r) : k ≤ 3 := by
  simpa using Fintype.card_le_of_injective r hr.injective

/-- A strictly monotone map `Fin 3 → Fin 3` is the identity. -/
theorem strictMono_fin_three {r : Fin 3 → Fin 3} (hr : StrictMono r) : r = id := by
  have h01 : (r 0).val < (r 1).val := hr (show (0 : Fin 3) < 1 by decide)
  have h12 : (r 1).val < (r 2).val := hr (show (1 : Fin 3) < 2 by decide)
  have h2 := (r 2).isLt
  funext i
  fin_cases i <;> exact Fin.ext (by
    simp only [id]
    first | (show (r 0).val = 0; omega) | (show (r 1).val = 1; omega) | (show (r 2).val = 2; omega))

/-- Instance: the unipotent matrix `!![1, 2, 1; 0, 1, 1; 0, 0, 1]` is totally positive upper
triangular. Its minors are positive except those that vanish on every upper triangular matrix:
the entries below the diagonal and the `2 × 2` minors on rows `0, 2` or `1, 2` and columns
`0, 1`, and on rows `1, 2` and columns `0, 2`. -/
theorem tput_fin_three :
    (!![1, 2, 1; 0, 1, 1; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℝ).IsTotallyPositiveUpperTriangular := by
  refine ⟨fun i j hij => ?_, fun k r c hr hc hB => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have hk := le_three_of_strictMono hr
    obtain ⟨B, hBt, hBd⟩ := hB
    have h10 : B 1 0 = 0 := hBt (show id (0 : Fin 3) < id 1 by decide)
    have h20 : B 2 0 = 0 := hBt (show id (0 : Fin 3) < id 2 by decide)
    have h21 : B 2 1 = 0 := hBt (show id (1 : Fin 3) < id 2 by decide)
    interval_cases k
    · rw [det_isEmpty]; norm_num
    · rw [det_unique] at hBd ⊢
      simp only [submatrix_apply] at hBd ⊢
      generalize r default = i at hBd ⊢
      generalize c default = j at hBd ⊢
      fin_cases i <;> fin_cases j <;> first | (norm_num; done) | exact absurd (by assumption) hBd
    · have hr' : r 0 < r 1 := hr (show (0 : Fin 2) < 1 by decide)
      have hc' : c 0 < c 1 := hc (show (0 : Fin 2) < 1 by decide)
      rw [det_fin_two] at hBd ⊢
      simp only [submatrix_apply] at hBd ⊢
      generalize r 0 = a at hBd hr' ⊢
      generalize r 1 = b at hBd hr' ⊢
      generalize c 0 = x at hBd hc' ⊢
      generalize c 1 = y at hBd hc' ⊢
      fin_cases a <;> fin_cases b <;> first | exact absurd hr' (by decide) | skip
      all_goals fin_cases x <;> fin_cases y <;> first | exact absurd hc' (by decide) | skip
      all_goals first | (norm_num; done) | (exfalso; apply hBd; simp [h10, h20, h21])
    · rw [strictMono_fin_three hr, strictMono_fin_three hc]
      simp [det_fin_three]

/-- The upper unitriangular matrix `!![1, a; 0, 1]`. -/
def unitri (a : ℝ) : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1, a; 0, 1], by simp [det_fin_two]⟩

/-- The lower unitriangular matrix `!![1, 0; a, 1]`. -/
def lunitri (a : ℝ) : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1, 0; a, 1], by simp [det_fin_two]⟩

/-- The diagonal matrix `!![a, 0; 0, a⁻¹]`. -/
noncomputable def d2 (a : ℝ) (ha : a ≠ 0) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![a, 0; 0, a⁻¹], by simp [det_fin_two, ha]⟩

/-- The Weyl element `!![0, -1; 1, 0]`. -/
def weyl : SpecialLinearGroup (Fin 2) ℝ := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

/-- The matrix `!![2, 1; 1, 1]`. -/
def pos2 : SpecialLinearGroup (Fin 2) ℝ := ⟨!![2, 1; 1, 1], by norm_num [det_fin_two]⟩

/-- The `(0, 0)` entry of `diag(a, a⁻¹)` is `a`. -/
theorem d2_00 (a : ℝ) (ha : a ≠ 0) : ((d2 a ha : SpecialLinearGroup (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a := rfl
/-- The `(0, 1)` entry of `diag(a, a⁻¹)` is `0`. -/
theorem d2_01 (a : ℝ) (ha : a ≠ 0) : ((d2 a ha : SpecialLinearGroup (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
/-- The `(1, 0)` entry of `diag(a, a⁻¹)` is `0`. -/
theorem d2_10 (a : ℝ) (ha : a ≠ 0) : ((d2 a ha : SpecialLinearGroup (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
/-- The `(1, 1)` entry of `diag(a, a⁻¹)` is `a⁻¹`. -/
theorem d2_11 (a : ℝ) (ha : a ≠ 0) : ((d2 a ha : SpecialLinearGroup (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ) 1 1 = a⁻¹ := rfl

/-- Diagonal entries of an element of a unipotent subgroup are `1`. -/
theorem diag_eq_one_of_mem {n α : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    [LinearOrder α] {b : n → α} {hb : Function.Injective b} {g : SpecialLinearGroup n ℝ}
    (hg : g ∈ unitriangularSubgroup b hb) (i : n) : (g : Matrix n n ℝ) i i = 1 := by
  obtain ⟨x, hx, rfl⟩ := hg
  exact congrFun (MonoidHom.mem_ker.mp hx) i

/-- An element of a unipotent subgroup is triangular. -/
theorem triangular_of_mem {n α : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    [LinearOrder α] {b : n → α} {hb : Function.Injective b} {g : SpecialLinearGroup n ℝ}
    (hg : g ∈ unitriangularSubgroup b hb) : (g : Matrix n n ℝ).BlockTriangular b := by
  obtain ⟨x, -, rfl⟩ := hg
  exact x.2

/-- Membership in the Cartan group of `SL_2` is vanishing of both off-diagonal entries. -/
theorem mem_cartan_fin_two (g : SpecialLinearGroup (Fin 2) ℝ) :
    g ∈ diagonalCartan ↔ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (g : Matrix (Fin 2) (Fin 2) ℝ).BlockTriangular id := h1
    have h2' : (g : Matrix (Fin 2) (Fin 2) ℝ).BlockTriangular OrderDual.toDual := h2
    exact ⟨h2' (OrderDual.toDual_lt_toDual.mpr (by decide)),
      h1' (show id (0 : Fin 2) < id 1 by decide)⟩
  · rintro ⟨h01, h10⟩
    refine ⟨?_, ?_⟩
    · show (g : Matrix (Fin 2) (Fin 2) ℝ).BlockTriangular id
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · show (g : Matrix (Fin 2) (Fin 2) ℝ).BlockTriangular OrderDual.toDual
      intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      clear hij
      fin_cases i <;> fin_cases j <;> simp_all

/-- `diag(a, a⁻¹)` lies in the Cartan group `H`. -/
theorem d2_mem_cartan (a : ℝ) (ha : a ≠ 0) : d2 a ha ∈ diagonalCartan :=
  (mem_cartan_fin_two _).mpr ⟨rfl, rfl⟩

/-- `!![1, a; 0, 1]` lies in `U⁺`. -/
theorem unitri_mem (a : ℝ) : unitri a ∈ unitriangularSubgroup (id : Fin 2 → Fin 2)
    Function.injective_id := by
  have hB : unitri a ∈ blockTriangularSubgroup (id : Fin 2 → Fin 2) := by
    show ((unitri a : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).BlockTriangular id
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [unitri]
  refine ⟨⟨unitri a, hB⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
  funext i
  fin_cases i <;> simp [diagonalHom, unitri]

/-- `!![1, 0; a, 1]` lies in `U⁻`. -/
theorem lunitri_mem (a : ℝ) : lunitri a ∈ unitriangularSubgroup (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ)
    OrderDual.toDual.injective := by
  have hB : lunitri a ∈ blockTriangularSubgroup (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ) := by
    show ((lunitri a : SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).BlockTriangular OrderDual.toDual
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    clear hij
    fin_cases i <;> fin_cases j <;> simp_all [lunitri]
  refine ⟨⟨lunitri a, hB⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
  funext i
  fin_cases i <;> simp [diagonalHom, lunitri]

/-- `U⁺` is not contained in `B⁻`: `!![1, 1; 0, 1] ∉ B⁻` (upper and lower are not swapped). -/
theorem unitri_not_mem_lowerBorel :
    unitri 1 ∉ (lowerBorel : Subgroup (SpecialLinearGroup (Fin 2) ℝ)) := fun h => by
  have h' : ((unitri 1 : SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).BlockTriangular OrderDual.toDual := h
  have := h' (OrderDual.toDual_lt_toDual.mpr (show (0 : Fin 2) < 1 by decide))
  simp [unitri] at this

/-- `H ⊄ U⁺`: `diag(2, 1/2) ∈ H` but `∉ U⁺`. -/
theorem d2_mem_cartan_not_mem_unipotent :
    d2 2 two_ne_zero ∈ diagonalCartan ∧
      d2 2 two_ne_zero ∉ unitriangularSubgroup (id : Fin 2 → Fin 2) Function.injective_id := by
  refine ⟨d2_mem_cartan _ _, fun h => ?_⟩
  have := diag_eq_one_of_mem h 0
  rw [d2_00] at this
  norm_num at this

/-- `!![1, 1; 0, 1] ∈ U⁺(ℝ>0)`. -/
theorem unitri_mem_positive : unitri 1 ∈ positiveUpperUnipotent :=
  ⟨fun i => diag_eq_one_of_mem (unitri_mem 1) i, tput_unitri 1 one_pos⟩

/-- `1 ∉ U⁺(ℝ>0)`. -/
theorem one_not_mem_positiveUpperUnipotent :
    (1 : SpecialLinearGroup (Fin 2) ℝ) ∉ positiveUpperUnipotent :=
  fun h => not_tput_one h.2

/-- `diag(2, 1/2) ∈ H(ℝ>0)`. -/
theorem d2_mem_positiveCartan : d2 2 two_ne_zero ∈ positiveCartan :=
  ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [d2],
    fun i => by fin_cases i <;> norm_num [d2]⟩

/-- `diag(-1, -1) ∉ H(ℝ>0)`: the diagonal entries are positive, not only non-zero. -/
theorem neg_one_not_mem_positiveCartan :
    (⟨!![-1, 0; 0, -1], by norm_num [Matrix.det_fin_two]⟩ : SpecialLinearGroup (Fin 2) ℝ) ∉
      positiveCartan := fun h => by
  have := h.2 0
  norm_num at this

/-- `!![1, 1; 0, 1] ∉ H(ℝ>0)`, though its diagonal is positive: the matrices are diagonal. -/
theorem unitri_not_mem_positiveCartan :
    (⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩ : SpecialLinearGroup (Fin 2) ℝ) ∉
      positiveCartan := fun h => by
  have := h.1 (show (0 : Fin 2) ≠ 1 by decide)
  norm_num at this

/-- `H(ℝ>0)` is the positive part of the Cartan group `H = B⁺ ∩ B⁻`. -/
theorem mem_positiveCartan_iff {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (g : SpecialLinearGroup n ℝ) :
    g ∈ positiveCartan ↔ g ∈ diagonalCartan ∧ ∀ i, 0 < (g : Matrix n n ℝ) i i := by
  refine and_congr_left fun _ => ⟨fun h => ⟨fun i j hij => h (ne_of_gt hij),
    fun i j hij => h (ne_of_lt (OrderDual.toDual_lt_toDual.mp hij))⟩, fun h i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact h.2 (OrderDual.toDual_lt_toDual.mpr hl)
  · exact h.1 hl

/-- `U⁺(ℝ>0)` lies in the unipotent radical `U⁺` of `B⁺`: it consists of the totally positive
upper triangular matrices of that subgroup. -/
theorem mem_positiveUpperUnipotent_iff {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (g : SpecialLinearGroup n ℝ) :
    g ∈ positiveUpperUnipotent ↔ g ∈ unitriangularSubgroup id Function.injective_id ∧
      (g : Matrix n n ℝ).IsTotallyPositiveUpperTriangular := by
  refine and_congr_left fun hg => ⟨fun h => ⟨⟨g, hg.1⟩, ?_, rfl⟩, fun h i => diag_eq_one_of_mem h i⟩
  exact MonoidHom.mem_ker.mpr (funext h)

/-- `!![1, 0; 1/2, 1] ∈ U⁻(ℝ>0)`: its transpose is in `U⁺(ℝ>0)`. -/
theorem lunitri_mem_positive : (lunitri (1 / 2)).transpose ∈ positiveUpperUnipotent := by
  refine ⟨fun i => by fin_cases i <;> rfl, ?_⟩
  have e : ((lunitri (1 / 2) : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      !![1, 1 / 2; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change ((lunitri (1 / 2) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).IsTotallyPositiveUpperTriangular
  rw [e]
  exact tput_unitri _ (by norm_num)

/-- The Gauss map restricts to the inclusion of `H`: `gaussMap (1, h, 1) = h`. -/
theorem gaussMap_one_one {n R : Type*} [Fintype n] [DecidableEq n] [LinearOrder n] [CommRing R]
    (h : diagonalCartan (n := n) (R := R)) : gaussMap (1, h, 1) = h := by
  simp [gaussMap]

/-- In `SL_2(ℝ)`, the `(0, 0)` entry of `gaussMap (u, h, v)` is `h₀₀`. This fails for the order
`U⁺ H U⁻`, where the entry is `h₀₀ + v₀₁ h₁₁ u₁₀`. -/
theorem gaussMap_apply_zero_zero
    (u : unitriangularSubgroup (R := ℝ) (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ)
      OrderDual.toDual.injective)
    (h : diagonalCartan (n := Fin 2) (R := ℝ))
    (v : unitriangularSubgroup (R := ℝ) (id : Fin 2 → Fin 2) Function.injective_id) :
    ((gaussMap (u, h, v) : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      ((h : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
  have u00 := diag_eq_one_of_mem u.2 0
  have u01 : ((u : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 :=
    triangular_of_mem u.2 (OrderDual.toDual_lt_toDual.mpr (show (0 : Fin 2) < 1 by decide))
  have v00 := diag_eq_one_of_mem v.2 0
  have v10 : ((v : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 :=
    triangular_of_mem v.2 (show id (0 : Fin 2) < id 1 by decide)
  simp only [gaussMap, coe_mul, mul_apply, Fin.sum_univ_two, u00, u01, v00, v10, one_mul,
    zero_mul, mul_one, mul_zero, add_zero]

/-- `!![2, 1; 1, 1] = !![1, 0; 1/2, 1] · diag(2, 1/2) · !![1, 1/2; 0, 1] ∈ G(ℝ>0)`. -/
theorem pos2_mem_positivePart : pos2 ∈ positivePart := by
  refine ⟨(lunitri (1 / 2)).transpose, lunitri_mem_positive, d2 2 two_ne_zero, d2_mem_positiveCartan,
    unitri (1 / 2), ⟨fun i => diag_eq_one_of_mem (unitri_mem _) i, tput_unitri _ (by norm_num)⟩, ?_⟩
  rw [show (lunitri (1 / 2)).transpose.transpose = lunitri (1 / 2) from Subtype.ext (transpose_transpose _)]
  ext i j
  show (pos2 : Matrix (Fin 2) (Fin 2) ℝ) i j = ((lunitri (1 / 2) * d2 2 two_ne_zero *
    unitri (1 / 2) : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
  rw [coe_mul, coe_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [mul_apply, Fin.sum_univ_two, lunitri, d2, unitri, pos2]

/-- `1 ∉ G(ℝ>0)`: the `(0, 1)` entry of `u h v` is `h₀₀ v₀₁ > 0`. -/
theorem one_not_mem_positivePart : (1 : SpecialLinearGroup (Fin 2) ℝ) ∉ positivePart := by
  rintro ⟨u, hu, h, hh, v, hv, he⟩
  have u00 : (u.transpose : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := hu.1 0
  have u01 : (u.transpose : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 :=
    hu.2.1 (show id (0 : Fin 2) < id 1 by decide)
  have h01 : (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := hh.1 (show (0 : Fin 2) ≠ 1 by decide)
  have v01 : 0 < (v : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
    have := hv.2.2 1 ![0] ![1] (strictMono_fin_one _) (strictMono_fin_one _)
      ⟨!![1, 1; 0, 1], (tput_unitri 1 one_pos).1, by rw [det_unique]; simp⟩
    rw [det_unique] at this; simpa using this
  have e := congrFun (congrFun
    (congrArg (fun g : SpecialLinearGroup (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ)) he) 0) 1
  simp only [coe_mul, coe_one, mul_apply, Fin.sum_univ_two, u00, u01, h01,
    one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_mul, zero_mul, add_zero] at e
  have := mul_pos (hh.2 0) v01
  linarith

/-- `diag(2, 1/2)` is regular: only diagonal matrices commute with it. -/
theorem d2_mem_regularPart :
    d2 2 two_ne_zero ∈ (diagonalCartan : Subgroup (SpecialLinearGroup (Fin 2) ℝ)).regularPart := by
  refine ⟨d2_mem_cartan _ _, fun w _ hw => ?_⟩
  have hc : w * d2 2 two_ne_zero = d2 2 two_ne_zero * w := by
    calc w * d2 2 two_ne_zero = w * d2 2 two_ne_zero * w⁻¹ * w := by group
      _ = d2 2 two_ne_zero * w := by rw [hw]
  have e := congrArg (fun g : SpecialLinearGroup (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ)) hc
  have e01 := congrFun (congrFun e 0) 1
  have e10 := congrFun (congrFun e 1) 0
  simp only [coe_mul, mul_apply, Fin.sum_univ_two, d2_00, d2_01, d2_10, d2_11, mul_zero,
    zero_mul, add_zero, zero_add] at e01 e10
  rw [mem_cartan_fin_two]
  exact ⟨by linarith, by linarith⟩

/-- The inverse of the Weyl element is `!![0, 1; -1, 0]`. -/
theorem weyl_inv : ((weyl⁻¹ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![0, 1; -1, 0] := by
  rw [coe_inv, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weyl]

/-- The Weyl element normalises the Cartan group `H` of `SL_2(ℝ)`. -/
theorem weyl_mem_normalizer : weyl ∈ Subgroup.normalizer
    ((diagonalCartan : Subgroup (SpecialLinearGroup (Fin 2) ℝ)) :
      Set (SpecialLinearGroup (Fin 2) ℝ)) := by
  refine Subgroup.mem_normalizer_iff.mpr fun h => ?_
  rw [mem_cartan_fin_two, mem_cartan_fin_two]
  simp only [coe_mul, weyl_inv]
  simp [mul_apply, Fin.sum_univ_two, weyl, vecMul, dotProduct]
  tauto

/-- `1 ∉ H⁰`: the Weyl element fixes it. -/
theorem one_not_mem_regularPart : (1 : SpecialLinearGroup (Fin 2) ℝ) ∉
    (diagonalCartan : Subgroup (SpecialLinearGroup (Fin 2) ℝ)).regularPart := by
  rintro ⟨-, h⟩
  have := (mem_cartan_fin_two _).mp (h weyl weyl_mem_normalizer (by group))
  simp [weyl] at this

/-- `diag(2, 1/2)` is positive hyperbolic. -/
theorem isPositiveHyperbolic_d2 : IsPositiveHyperbolic (d2 2 two_ne_zero) :=
  ⟨1, _, ⟨d2_mem_regularPart, d2_mem_positiveCartan⟩, by group⟩

/-- `1` is not positive hyperbolic (its eigenvalues are not distinct). -/
theorem not_isPositiveHyperbolic_one :
    ¬ IsPositiveHyperbolic (1 : SpecialLinearGroup (Fin 2) ℝ) := by
  rintro ⟨x, h, ⟨hreg, -⟩, hx⟩
  have : h = 1 := by
    rw [show h = x⁻¹ * (x * h * x⁻¹) * x by group, hx]
    group
  subst this
  exact one_not_mem_regularPart hreg

/-- `diag(-2, -1/2)` is not positive hyperbolic (its eigenvalues are negative). -/
theorem not_isPositiveHyperbolic_neg :
    ¬ IsPositiveHyperbolic (d2 (-2) (by norm_num)) := by
  rintro ⟨x, h, ⟨-, -, hpos⟩, hx⟩
  have ht := congrArg
    (fun g : SpecialLinearGroup (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ).trace) hx
  simp only [coe_mul] at ht
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, Matrix.one_mul,
    trace_fin_two, trace_fin_two, d2_00, d2_11] at ht
  linarith [hpos 0, hpos 1]

/-- In `SL_2`, the lift of the simple reflection is `!![0, -1; 1, 0]` (Fock–Goncharov's sign). -/
theorem simpleReflectionLift_sl2 : ((simpleReflectionLift (0 : Fin 1) :
    SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := by
  show Matrix.transvection (1 : Fin 2) 0 (1 : ℤ) * Matrix.transvection 0 1 (-1) *
    Matrix.transvection 1 0 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, Matrix.transvection, single_apply, one_apply]

/-- `s_{SL_2} = -1`. -/
theorem sG_sl2 : ((sG : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![-1, 0; 0, -1] := by
  have hw : longestWord 1 = [0] := by decide
  rw [sG, hw, List.map_singleton, List.prod_singleton, pow_two, coe_mul, simpleReflectionLift_sl2,
    mul_fin_two]
  norm_num

/-- In `SL_3`, the lift `s_1` is `!![0, -1, 0; 1, 0, 0; 0, 0, 1]`. -/
theorem srl_30 : ((simpleReflectionLift (0 : Fin 2) : SpecialLinearGroup (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ) = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by
  show Matrix.transvection (1 : Fin 3) 0 (1 : ℤ) * Matrix.transvection 0 1 (-1) *
    Matrix.transvection 1 0 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_succ, Matrix.transvection, single_apply, one_apply]

/-- In `SL_3`, the lift `s_2` is `!![1, 0, 0; 0, 0, -1; 0, 1, 0]`. -/
theorem srl_31 : ((simpleReflectionLift (1 : Fin 2) : SpecialLinearGroup (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ) = !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by
  show Matrix.transvection (2 : Fin 3) 1 (1 : ℤ) * Matrix.transvection 1 2 (-1) *
    Matrix.transvection 2 1 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_succ, Matrix.transvection, single_apply, one_apply]

/-- `s_{SL_3} = 1`. -/
theorem sG_sl3 : ((sG : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
  have hw : longestWord 2 = [0, 1, 0] := by decide
  rw [sG, hw]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_two,
    coe_mul, srl_30, srl_31]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_succ]

/-- The reduced word of `w_0 ∈ S_3` is `s_1 s_2 s_1`, i.e. `[0, 1, 0]`: catches a `longestWord`
whose blocks `s_k ⋯ s_1` are written in increasing order (giving `s_1 s_1 s_2`, not reduced).
Catalogue: qt-con-the-element-s-g. -/
theorem longestWord_two : longestWord 2 = [0, 1, 0] := by decide

/-- Membership of an element of `SL_2(ℤ)` in `B⁻` is decidable entrywise. -/
instance decidableMemLowerBorelFinTwo (g : SpecialLinearGroup (Fin 2) ℤ) :
    Decidable (g ∈ (lowerBorel : Subgroup (SpecialLinearGroup (Fin 2) ℤ))) := by
  unfold lowerBorel blockTriangularSubgroup
  exact Matrix.decidableBlockTriangular

/-- `T = !![1, 1; 0, 1] ∉ B⁻` in `SL_2(ℤ)`: catches a `lowerBorel` built with the order of `B⁺`
(`id` for `toDual`), so that `B⁻ = B⁺` and the pair is not opposite.
Catalogue: qt-def-opposite-borel-subgroups-and-cartan-subgroup. -/
theorem modularT_not_mem_lowerBorel :
    ModularGroup.T ∉ (lowerBorel : Subgroup (SpecialLinearGroup (Fin 2) ℤ)) := by
  decide

/-- `diag(-2, -1/2)` (regular, with negative eigenvalues) is not positive hyperbolic: catches an
`IsPositiveHyperbolic` that keeps `H⁰` but forgets the positivity `H(ℝ>0)`.
Catalogue: qt-def-positive-hyperbolic-element. -/
theorem not_isPositiveHyperbolic_negDiag : ¬ Matrix.SpecialLinearGroup.IsPositiveHyperbolic
    (⟨!![-2, 0; 0, (-2)⁻¹], by norm_num [Matrix.det_fin_two]⟩ :
      Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  not_isPositiveHyperbolic_neg

/-- `diag(2, 1/2) ∈ H⁰` for the diagonal Cartan group of `SL_2(ℝ)`: catches a `regularPart` that
asks for a trivial stabiliser in `N_G(H)` rather than in `W = N_G(H)/H` (then `H⁰ = ∅`, as `H`
itself fixes every `h ∈ H`).
Catalogue: qt-def-regular-semisimple-elements-of-the-cartan-subgroup. -/
theorem diagTwo_mem_regularPart : (⟨!![2, 0; 0, 2⁻¹], by norm_num [Matrix.det_fin_two]⟩ :
    Matrix.SpecialLinearGroup (Fin 2) ℝ) ∈ (Matrix.SpecialLinearGroup.diagonalCartan :
      Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)).regularPart :=
  d2_mem_regularPart

/-- `!![2, 1; 0, 1/2] ∉ U⁺(ℝ>0)` (it is totally positive upper triangular, but not unipotent):
catches a `positiveUpperUnipotent` taken inside `B⁺` instead of `U⁺`.
Catalogue: qt-not-notation-u-r-0-h-r-0-for-totally-positive-subsets. -/
theorem upperTri_not_mem_positiveUpperUnipotent :
    (⟨!![2, 1; 0, 2⁻¹], by norm_num [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℝ) ∉
      Matrix.SpecialLinearGroup.positiveUpperUnipotent := fun h => by
  have := h.1 0
  norm_num at this

/-- For a root pairing over `ℤ` on `ℤ²` with eight roots (the shape of `B₂`), the entry `a_ij` is
`⟨α_j, α_i^∨⟩`: simple root `j` against simple coroot `i`. Catches an `fgCartanMatrix` equal to
Mathlib's `cartanMatrix` (the transpose dropped), which is wrong as soon as the Cartan matrix is
not symmetric, as for `B₂` (`⟨α, β^∨⟩ = -2`, `⟨β, α^∨⟩ = -1`).
Catalogue: qt-def-cartan-matrix-2. -/
theorem fgCartanMatrix_int_apply (P : RootPairing (Fin 8) ℤ (Fin 2 → ℤ) (Fin 2 → ℤ))
    (b : P.Base) (i j : b.support) : b.fgCartanMatrix i j = P.pairing j i := by
  rw [RootPairing.Base.fgCartanMatrix, Matrix.transpose_apply]
  simpa using b.algebraMap_cartanMatrixIn_apply ℤ j i

end TotalPositivitySanity
