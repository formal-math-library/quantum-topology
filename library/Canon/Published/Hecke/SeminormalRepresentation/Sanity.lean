import Canon.Hopf.Irreducible
import Canon.Published.Hecke.QuantumContent
import Canon.Published.Hecke.SeminormalRepresentation
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Fin.Basic

/-!
# Tests for the seminormal representation

* The convex finite sets of cells are the skew diagrams. For a shape that is not convex, the operators
  do not satisfy the quadratic relation.
* The action of the generators in the printed form, for the relation `σ ^ 2 = (v - v⁻¹) σ + 1`, and
  Young's seminormal form for the symmetric group.
* A row gives the eigenvalue `s q` of the generators and a column the eigenvalue `-s`; the hook with
  three cells gives a representation by explicit matrices with two rows.
* For a Young diagram the Jucys–Murphy elements act by the quantum contents of the cells, and the
  representation is irreducible.
-/

namespace Published.Hecke.SeminormalSanity

open Published.Young Braid.BraidGroup

variable {K : Type*} [Field K] {D : Finset (ℕ × ℕ)} {m : ℕ}

/-! ### The shapes -/

/-- The convex finite sets of cells are the skew diagrams, that is, the differences of two Young
diagrams. -/
theorem ordConnected_iff (D : Finset (ℕ × ℕ)) :
    (D : Set (ℕ × ℕ)).OrdConnected ↔ ∃ μ ν : YoungDiagram, μ ≤ ν ∧ D = ν.cells \ μ.cells := by
  constructor
  · intro hD
    have hlow : IsLowerSet ((D.biUnion Finset.Iic : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro x y hyx hx
      simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Finset.mem_Iic] at hx ⊢
      obtain ⟨d, hd, h⟩ := hx
      exact ⟨d, hd, hyx.trans h⟩
    have hlow' : IsLowerSet (((D.biUnion Finset.Iic).filter fun x => ∀ d ∈ D, ¬ d ≤ x :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro x y hyx hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨hlow hyx hx.1, fun d hd h => hx.2 d hd (h.trans hyx)⟩
    refine ⟨⟨_, hlow'⟩, ⟨_, hlow⟩, Finset.filter_subset _ _, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_filter, not_and,
      not_forall, not_not]
    constructor
    · exact fun hx => ⟨⟨x, hx, le_rfl⟩, fun _ => ⟨x, hx, le_rfl⟩⟩
    · rintro ⟨h, h'⟩
      obtain ⟨d, hd, hdx⟩ := h' h
      obtain ⟨e, he, hxe⟩ := h
      exact hD.out hd he ⟨hdx, hxe⟩
  · rintro ⟨μ, ν, -, rfl⟩
    refine ⟨fun c hc d hd x hx => ?_⟩
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hc hd ⊢
    exact ⟨ν.isLowerSet hx.2 hd.1, fun h => hc.2 (μ.isLowerSet hx.1 h)⟩

/-- The two cells `(0, 0)` and `(1, 1)` do not form a skew diagram. They have the same content, and the
operator of the generator does not satisfy the quadratic relation. -/
theorem not_quadratic {q : K} (hq : q ≠ 0) :
    ¬ (({(0, 0), (1, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected ∧
      seminormalOperator (D := {(0, 0), (1, 1)}) (m := 2) q 0 *
          seminormalOperator (D := {(0, 0), (1, 1)}) (m := 2) q 0 ≠
        (q - 1) • seminormalOperator (D := {(0, 0), (1, 1)}) (m := 2) q 0 + algebraMap K _ q := by
  constructor
  · intro h
    have := h.out (x := (0, 0)) (by simp) (y := (1, 1)) (by simp)
      (show ((0, 1) : ℕ × ℕ) ∈ Set.Icc (0, 0) (1, 1) by decide)
    simp at this
  · have hd : ∀ t : StandardTableau {(0, 0), (1, 1)} 2, axialDistance t.1 0 = 0 := by decide
    obtain ⟨t, -⟩ : ∃ _ : StandardTableau {(0, 0), (1, 1)} 2, True := by decide
    have h : seminormalOperator (D := {(0, 0), (1, 1)}) (m := 2) q 0 = 0 := end_ext fun t ht => by
      rw [seminormalOperator_apply ht, hd ⟨t, ht⟩]
      simp [diagCoeff, offCoeff, quantumInteger_zero]
    rw [h]
    intro h'
    have := congrArg (fun f => f (Finsupp.single t 1) t) h'
    exact hq (by simpa using this.symm)

/-! ### The action of the generators -/

/-- The action of a generator on a basis vector. -/
theorem seminormalRepresentation_T {a b q : K} {s : Kˣ} (hq : IsGeneric q) (ha : a = s * (q - 1))
    (hb : b = s ^ 2 * q) (hD : (D : Set (ℕ × ℕ)).OrdConnected) (t : StandardTableau D m)
    (i : Fin (m - 1)) :
    seminormalRepresentation hq ha hb D hD m (HeckeAlgebraB.T a b i) (Finsupp.single t 1) =
      (s * (q ^ axialDistance t.1 i / quantumInteger q (axialDistance t.1 i))) •
          Finsupp.single t 1 +
        (s * (quantumInteger q (axialDistance t.1 i + 1) /
            quantumInteger q (axialDistance t.1 i))) •
          tableauVector K (t.1.trans (adjSwap m i)) := by
  rw [seminormalRepresentation, HeckeAlgebraB.lift_T, LinearMap.smul_apply, ← tableauVector_val,
    seminormalOperator_apply t.2, smul_add, smul_smul, smul_smul, diagCoeff, offCoeff]

/-- The printed formula in the contents `c_k = v ^ (2 c)`, where `c` is the content of the cell with the
number `k`, for the algebra with the relation `σ ^ 2 = (v - v⁻¹) σ + 1` and `v ^ 2 ≠ 1`. -/
theorem seminormalRepresentation_content (v : Kˣ) (hq : IsGeneric ((v : K) ^ 2))
    (hv : (v : K) ^ 2 ≠ 1) (hD : (D : Set (ℕ × ℕ)).OrdConnected) (t : StandardTableau D m)
    (i : Fin (m - 1)) (c : Fin m → K) (hc : ∀ k, c k = (v : K) ^ (2 * content (t.1.symm k))) :
    let k : Fin m := ⟨i, by omega⟩
    let l : Fin m := ⟨i + 1, by omega⟩
    c k ≠ c l ∧
      seminormalRepresentation (a := (v : K) - (v : K)⁻¹) (b := 1) (s := v⁻¹) hq
          (by simp [pow_two, mul_sub]) (by simp) D hD m
          (HeckeAlgebraB.T _ _ i) (Finsupp.single t 1) =
        (((v : K) - (v : K)⁻¹) * c l / (c l - c k)) • Finsupp.single t 1 +
          (((v : K) * c l - (v : K)⁻¹ * c k) / (c l - c k)) •
            tableauVector K (t.1.trans (adjSwap m i)) := by
  intro k l
  have h0 : (v : K) ≠ 0 := v.ne_zero
  have hd := axialDistance_ne_zero hD t.2 i
  have h1 := hq.2 _ hd
  have h2 : (v : K) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hv
  have h3 : c l = c k * ((v : K) ^ 2) ^ axialDistance t.1 i := by
    rw [hc, hc, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ h0, axialDistance]
    congr 1
    push_cast
    ring
  have h4 : c k ≠ 0 := by rw [hc]; exact zpow_ne_zero _ h0
  have h5 := sub_one_mul_quantumInteger ((v : K) ^ 2) (axialDistance t.1 i)
  have h6 : c l - c k =
      c k * (((v : K) ^ 2 - 1) * quantumInteger ((v : K) ^ 2) (axialDistance t.1 i)) := by
    rw [h5, h3]; ring
  have h7 := sub_one_mul_quantumInteger ((v : K) ^ 2) (axialDistance t.1 i + 1)
  have h8 : c l - c k ≠ 0 := by
    rw [h6]
    exact mul_ne_zero h4 (mul_ne_zero h2 h1)
  refine ⟨fun h => h8 (by rw [h, sub_self]), ?_⟩
  rw [seminormalRepresentation_T, h6, h3]
  congr 2
  · simp only [Units.val_inv_eq_inv_val]
    field_simp
  · rw [zpow_add₀ (pow_ne_zero 2 h0), zpow_one] at h7
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination h7

/-- Young's seminormal form of the symmetric group, at `q = 1`: the vector `v_t` goes to
`d⁻¹ v_t + (1 + d⁻¹) v_t'`. -/
theorem seminormalRepresentation_one [CharZero K] (hq : IsGeneric (1 : K))
    (hD : (D : Set (ℕ × ℕ)).OrdConnected) (t : StandardTableau D m) (i : Fin (m - 1)) :
    seminormalRepresentation (a := 0) (b := 1) (s := 1) hq (by simp) (by simp) D hD m
        (HeckeAlgebraB.T _ _ i) (Finsupp.single t 1) =
      ((axialDistance t.1 i : K)⁻¹) • Finsupp.single t 1 +
        (1 + (axialDistance t.1 i : K)⁻¹) • tableauVector K (t.1.trans (adjSwap m i)) := by
  have h : (axialDistance t.1 i : K) ≠ 0 := Int.cast_ne_zero.2 (axialDistance_ne_zero hD t.2 i)
  have h1 : ∀ d, quantumInteger (1 : K) d = d := fun d => if_pos rfl
  rw [seminormalRepresentation_T, h1, h1, one_zpow, Int.cast_add, Int.cast_one, add_div,
    div_self h, Units.val_one, one_mul, one_mul, one_div]

/-- In a shape contained in one row, consecutive numbers of a standard filling stand next to each other
and cannot be exchanged. -/
theorem axialDistance_row (hD : (D : Set (ℕ × ℕ)).OrdConnected) (h : ∀ c ∈ D, ∀ d ∈ D, c.1 = d.1)
    {t : D ≃ Fin m} (ht : IsStandard t) (i : Fin (m - 1)) :
    axialDistance t i = 1 ∧ ¬ IsStandard (t.trans (adjSwap m i)) := by
  have hr := h _ (t.symm ⟨i, by omega⟩).2 _ (t.symm ⟨i + 1, by omega⟩).2
  have hlt : (t.symm ⟨i, by omega⟩).1.2 < (t.symm ⟨i + 1, by omega⟩).1.2 := by
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h' | h'
    · have := t.symm.injective (Subtype.ext (Prod.ext hr h'.symm))
      simp at this
    · have := ht.1 _ _ hr.symm h'
      simp [Fin.lt_def] at this
  have hnot : ¬ IsStandard (t.trans (adjSwap m i)) := fun h' => by
    have := h'.1 _ _ hr hlt
    simp [adjSwap, Fin.lt_def] at this
  refine ⟨(axialDistance_eq_of_not_isStandard hD ht i hnot).resolve_right fun h' => ?_, hnot⟩
  rw [axialDistance, content, content, hr] at h'
  omega

/-- In a shape contained in one column, consecutive numbers of a standard filling stand below each
other and cannot be exchanged. -/
theorem axialDistance_column (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (h : ∀ c ∈ D, ∀ d ∈ D, c.2 = d.2) {t : D ≃ Fin m} (ht : IsStandard t) (i : Fin (m - 1)) :
    axialDistance t i = -1 ∧ ¬ IsStandard (t.trans (adjSwap m i)) := by
  have hr := h _ (t.symm ⟨i, by omega⟩).2 _ (t.symm ⟨i + 1, by omega⟩).2
  have hlt : (t.symm ⟨i, by omega⟩).1.1 < (t.symm ⟨i + 1, by omega⟩).1.1 := by
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h' | h'
    · have := t.symm.injective (Subtype.ext (Prod.ext h'.symm hr))
      simp at this
    · have := ht.2 _ _ hr.symm h'
      simp [Fin.lt_def] at this
  have hnot : ¬ IsStandard (t.trans (adjSwap m i)) := fun h' => by
    have := h'.2 _ _ hr hlt
    simp [adjSwap, Fin.lt_def] at this
  refine ⟨(axialDistance_eq_of_not_isStandard hD ht i hnot).resolve_left fun h' => ?_, hnot⟩
  rw [axialDistance, content, content, hr] at h'
  omega

/-- For a shape contained in one row the generators act by the eigenvalue `s q`. -/
theorem seminormalRepresentation_row {a b q : K} {s : Kˣ} (hq : IsGeneric q)
    (ha : a = s * (q - 1)) (hb : b = s ^ 2 * q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (h : ∀ c ∈ D, ∀ d ∈ D, c.1 = d.1) (i : Fin (m - 1)) :
    seminormalRepresentation hq ha hb D hD m (HeckeAlgebraB.T a b i) =
      algebraMap K _ (s * q) := by
  refine end_ext fun t ht => ?_
  obtain ⟨h1, h2⟩ := axialDistance_row hD h ht i
  have := seminormalRepresentation_T hq ha hb hD ⟨t, ht⟩ i
  rw [← tableauVector_val, tableauVector_of_not h2, h1, quantumInteger_one] at this
  rw [Module.algebraMap_end_apply]
  simpa using this

/-- For a shape contained in one column the generators act by the eigenvalue `-s`. -/
theorem seminormalRepresentation_column {a b q : K} {s : Kˣ} (hq : IsGeneric q)
    (ha : a = s * (q - 1)) (hb : b = s ^ 2 * q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (h : ∀ c ∈ D, ∀ d ∈ D, c.2 = d.2) (i : Fin (m - 1)) :
    seminormalRepresentation hq ha hb D hD m (HeckeAlgebraB.T a b i) =
      algebraMap K _ (-(s : K)) := by
  refine end_ext fun t ht => ?_
  obtain ⟨h1, h2⟩ := axialDistance_column hD h ht i
  have h3 := seminormalRepresentation_T hq ha hb hD ⟨t, ht⟩ i
  have h4 : q ^ (-1 : ℤ) / quantumInteger q (-1) = -1 := by
    rw [quantumInteger_neg hq.1, quantumInteger_one, mul_one, div_neg,
      div_self (zpow_ne_zero _ hq.1)]
  rw [← tableauVector_val, tableauVector_of_not h2, h1, h4] at h3
  simpa using h3

/-! ### The hook with three cells -/

/-- The hook with three cells has two standard tableaux, with the rows `0 1`, `2` and `0 2`, `1`. They
differ by the exchange of `1` and `2`. -/
theorem exists_hook : ∃ t u : StandardTableau {(0, 0), (0, 1), (1, 0)} 3,
    (∀ x, x = t ∨ x = u) ∧ t ≠ u ∧ t.1.trans (adjSwap 3 1) = u.1 ∧
      axialDistance t.1 0 = 1 ∧ axialDistance t.1 1 = -2 ∧ axialDistance u.1 0 = -1 := by
  decide

/-- In the hook with three cells the numbers `0` and `1` cannot be exchanged. -/
theorem not_isStandard_hook (t : StandardTableau {(0, 0), (0, 1), (1, 0)} 3) :
    ¬ IsStandard (t.1.trans (adjSwap 3 0)) := by
  revert t
  decide

/-- The two-dimensional representation that belongs to the hook with three cells: the matrices of the
two generators. -/
theorem seminormalRepresentation_hook {q : K} (hq : IsGeneric q)
    (hD : (({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).OrdConnected) :
    ∃ t u : StandardTableau {(0, 0), (0, 1), (1, 0)} 3, (∀ x, x = t ∨ x = u) ∧ t ≠ u ∧
      let ρ := seminormalRepresentation (a := q - 1) (b := q) (s := 1) hq (by simp) (by simp) _ hD 3
      let T := HeckeAlgebraB.T (n := 3) (q - 1) q
      let v := Finsupp.single t (1 : K)
      let w := Finsupp.single u (1 : K)
      ρ (T 0) v = q • v ∧ ρ (T 0) w = -w ∧
        ρ (T 1) v = -(1 + q)⁻¹ • v + (q / (1 + q)) • w ∧
        ρ (T 1) w = (q ^ 2 / (1 + q)) • w + ((1 + q + q ^ 2) / (1 + q)) • v := by
  obtain ⟨t, u, h, hne, htu, h5, h1, h6⟩ := exists_hook
  have h3 := not_isStandard_hook t
  have h4 := not_isStandard_hook u
  have hut : u.1.trans (adjSwap 3 1) = t.1 := by
    rw [← htu]
    ext c
    simp [adjSwap]
  have h2 : axialDistance u.1 1 = 2 := by rw [← htu, axialDistance_trans_self, h1, neg_neg]
  refine ⟨t, u, h, hne, ?_⟩
  have e1 : quantumInteger q 1 = 1 := quantumInteger_one q
  have e2 : quantumInteger q 2 = 1 + q := by
    have := quantumInteger_add hq.1 1 1
    simpa [e1] using this
  have e3 : quantumInteger q 3 = 1 + q + q ^ 2 := by
    have := quantumInteger_add hq.1 2 1
    simpa [e1, e2] using this
  have e4 : quantumInteger q (-1) = -q⁻¹ := by
    rw [quantumInteger_neg hq.1, e1, zpow_neg_one, mul_one]
  have e5 : quantumInteger q (-2) = -((q ^ 2)⁻¹ * (1 + q)) := by
    rw [quantumInteger_neg hq.1, e2, zpow_neg]
    norm_cast
  have h0 := hq.1
  have h7 : 1 + q ≠ 0 := e2 ▸ hq.2 2 two_ne_zero
  intro ρ T v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [seminormalRepresentation_T, h5, tableauVector_of_not h3, e1]
    simp [v]
  · rw [seminormalRepresentation_T, h6, tableauVector_of_not h4, e4]
    simp [w, h0]
  · rw [seminormalRepresentation_T, h1, htu, tableauVector_val, show (-2 + 1 : ℤ) = -1 from rfl, e4, e5]
    congr 2
    · rw [zpow_neg]
      simp only [Units.val_one, one_mul]
      norm_cast
      field_simp
    · simp only [Units.val_one, one_mul]
      field_simp
  · rw [seminormalRepresentation_T, h2, hut, tableauVector_val, show (2 + 1 : ℤ) = 3 from rfl, e2, e3]
    simp only [Units.val_one, one_mul]
    norm_cast

/-! ### The Jucys–Murphy elements -/

/-- The relation between the diagonal coefficient and the quantum contents of the two cells. -/
theorem diagCoeff_mul_quantumContent {q : K} (hq : IsGeneric q)
    (hD : (D : Set (ℕ × ℕ)).OrdConnected) {t : D ≃ Fin m} (ht : IsStandard t) (i : Fin (m - 1)) :
    diagCoeff q (axialDistance t i) * quantumContent q (t.symm ⟨i, by omega⟩) +
      quantumContent q (t.symm ⟨i + 1, by omega⟩) *
        (q - 1 - diagCoeff q (axialDistance t i)) + 1 = 0 := by
  have hd := hq.2 _ (axialDistance_ne_zero hD ht i)
  have h1 := quantumInteger_add hq.1 (axialDistance t i) (content (t.symm ⟨i, by omega⟩))
  have h2 := sub_one_mul_quantumInteger q (axialDistance t i)
  have h3 : axialDistance t i + content (t.symm ⟨i, by omega⟩) =
      content (t.symm ⟨i + 1, by omega⟩) := sub_add_cancel _ _
  rw [h3] at h1
  rw [quantumContent, quantumContent, h1, diagCoeff]
  field_simp
  linear_combination (quantumInteger q (axialDistance t i) + q ^ axialDistance t i *
    quantumInteger q (content (t.symm ⟨i, by omega⟩))) * h2

/-- If `L` multiplies the vector of a standard filling by the quantum content of the cell of `i`, then
`q⁻¹ (T_i L T_i + T_i)` multiplies it by the quantum content of the cell of `i + 1`. -/
theorem jucysMurphy_step {q : K} (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i : Fin (m - 1)) {L : Module.End K (StandardTableau D m →₀ K)}
    (hL : ∀ t, IsStandard t → L (tableauVector K t) =
      quantumContent q (t.symm ⟨i, by omega⟩) • tableauVector K t)
    {t : D ≃ Fin m} (ht : IsStandard t) :
    (q⁻¹ • (seminormalOperator q i * L * seminormalOperator q i + seminormalOperator q i) :
        Module.End K (StandardTableau D m →₀ K)) (tableauVector K t) =
      quantumContent q (t.symm ⟨i + 1, by omega⟩) • tableauVector K t := by
  have key := diagCoeff_mul_quantumContent hq hD ht i
  obtain ⟨c, hc, h⟩ := exists_seminormalOperator_apply_trans (K := K) hq hD ht i
  have h' : L (tableauVector K (t.trans (adjSwap m i))) =
      quantumContent q (t.symm ⟨i + 1, by omega⟩) • tableauVector K (t.trans (adjSwap m i)) := by
    by_cases hs : IsStandard (t.trans (adjSwap m i))
    · have := hL _ hs
      rw [symm_trans_adjSwap_apply] at this
      simpa [adjSwap] using this
    · rw [tableauVector_of_not hs, map_zero, smul_zero]
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply,
    seminormalOperator_apply ht, hL t ht, h', h]
  match_scalars
  · linear_combination q⁻¹ * diagCoeff q (axialDistance t i) * key +
      q⁻¹ * quantumContent q (t.symm ⟨i + 1, by omega⟩) * hc +
      quantumContent q (t.symm ⟨i + 1, by omega⟩) * inv_mul_cancel₀ hq.1
  · linear_combination q⁻¹ * offCoeff q (axialDistance t i) * key

/-- In a standard filling of a Young diagram the number `0` stands in the corner. -/
theorem quantumContent_symm_zero (q : K) (μ : YoungDiagram) {t : μ.cells ≃ Fin m}
    (ht : IsStandard t) (hm : 0 < m) : quantumContent q (t.symm ⟨0, hm⟩) = 0 := by
  have h : t.symm ⟨0, hm⟩ = ⟨(0, 0), μ.isLowerSet bot_le (t.symm ⟨0, hm⟩).2⟩ := by
    by_contra hne
    have := ht.lt_of_le μ.isLowerSet.ordConnected
      (c := ⟨(0, 0), μ.isLowerSet bot_le (t.symm ⟨0, hm⟩).2⟩) (d := t.symm ⟨0, hm⟩) bot_le
      (Ne.symm hne)
    simp [Fin.lt_def] at this
  rw [h]
  simp [quantumContent, content, quantumInteger_zero]

/-- In the representation that belongs to a Young diagram, the Jucys–Murphy elements
`L_0 = 0`, `L_{i+1} = q⁻¹ (T_i L_i T_i + T_i)` multiply the vector of a standard tableau by the quantum
contents of its cells. -/
theorem jucysMurphy_eigenvalue {q : K} (hq : IsGeneric q) (μ : YoungDiagram)
    (L : ℕ → HeckeAlgebraB K (q - 1) q m) (h0 : L 0 = 0)
    (hL : ∀ i : Fin (m - 1), L (i + 1) = q⁻¹ • (HeckeAlgebraB.T _ _ i * L i * HeckeAlgebraB.T _ _ i +
      HeckeAlgebraB.T _ _ i)) (t : StandardTableau μ.cells m) (k : Fin m) :
    seminormalRepresentation (s := 1) hq (by simp) (by simp) μ.cells μ.isLowerSet.ordConnected m (L k)
        (Finsupp.single t 1) =
      quantumContent q (t.1.symm k) • Finsupp.single t 1 := by
  rw [← tableauVector_val]
  obtain ⟨k, hk⟩ := k
  obtain ⟨t, ht⟩ := t
  induction k generalizing t with
  | zero => rw [h0, quantumContent_symm_zero q μ ht, map_zero, zero_smul, LinearMap.zero_apply]
  | succ k ih =>
    have hT : seminormalRepresentation (s := 1) hq (by simp) (by simp) μ.cells
        μ.isLowerSet.ordConnected m (HeckeAlgebraB.T (q - 1) q ⟨k, by omega⟩) =
          seminormalOperator q ⟨k, by omega⟩ := by
      rw [seminormalRepresentation, HeckeAlgebraB.lift_T, Units.val_one, one_smul]
    have := jucysMurphy_step hq μ.isLowerSet.ordConnected ⟨k, by omega⟩
      (fun t ht => ih (by omega) t ht) ht
    rw [hL ⟨k, by omega⟩, map_smul, map_add, map_mul, map_mul, hT]
    exact this

/-! ### Irreducibility -/

/-- Two standard fillings of a convex shape with the same contents in the order of the numbers are
equal. -/
theorem eq_of_content_eq (hD : (D : Set (ℕ × ℕ)).OrdConnected) {t u : D ≃ Fin m}
    (ht : IsStandard t) (hu : IsStandard u)
    (h : ∀ k, content (t.symm k) = content (u.symm k)) : t = u := by
  suffices hs : ∀ (k : ℕ) (hk : k < m), t.symm ⟨k, hk⟩ = u.symm ⟨k, hk⟩ from
    Equiv.symm_bijective.injective (Equiv.ext fun k => hs k k.2)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_contra hne
    have key : ∀ {t u : D ≃ Fin m}, IsStandard u → (∀ j < k, ∀ hj : j < m,
        t.symm ⟨j, hj⟩ = u.symm ⟨j, hj⟩) → t.symm ⟨k, hk⟩ ≠ u.symm ⟨k, hk⟩ →
        ¬ (t.symm ⟨k, hk⟩ : ℕ × ℕ) ≤ u.symm ⟨k, hk⟩ := by
      intro t u hu ih hne hle
      have hlt := hu.lt_of_le hD hle hne
      rw [Equiv.apply_symm_apply] at hlt
      have := ih _ hlt (u _).2
      rw [Fin.eta, Equiv.symm_apply_apply, Equiv.symm_apply_eq] at this
      rw [Equiv.apply_symm_apply] at this
      exact hlt.ne this
    have h1 := key hu (fun j hj hj' => ih j hj hj') hne
    have h2 := key ht (fun j hj hj' => (ih j hj hj').symm) (Ne.symm hne)
    have h3 := h ⟨k, hk⟩
    rw [Prod.le_def] at h1 h2
    unfold content at h3
    omega

/-- If both a standard filling of a convex shape and the filling with `i` and `i + 1` exchanged are
standard, then the axial distance is not `-1`. -/
theorem axialDistance_ne_neg_one (hD : (D : Set (ℕ × ℕ)).OrdConnected) {t : D ≃ Fin m}
    (ht : IsStandard t) {i : Fin (m - 1)} (h : IsStandard (t.trans (adjSwap m i))) :
    axialDistance t i ≠ -1 := fun h' => by
  have hne : t.symm ⟨i, by omega⟩ ≠ t.symm ⟨i + 1, by omega⟩ := fun e => by
    simpa using t.symm.injective e
  have h1 : ¬ (t.symm ⟨i, by omega⟩ : ℕ × ℕ) ≤ t.symm ⟨i + 1, by omega⟩ := fun hle => by
    have := h.lt_of_le hD hle hne
    simp [adjSwap, Fin.lt_def] at this
  have h2 : ¬ (t.symm ⟨i + 1, by omega⟩ : ℕ × ℕ) ≤ t.symm ⟨i, by omega⟩ := fun hle => by
    have := ht.lt_of_le hD hle hne.symm
    simp [Fin.lt_def] at this
  rw [Prod.le_def] at h1 h2
  unfold axialDistance content at h'
  omega

/-- A set of standard fillings that is closed under the exchanges of consecutive numbers that keep a
filling standard contains all standard fillings, if it is not empty. -/
theorem mem_of_exchange (S : Set (D ≃ Fin m)) (hS : ∀ t ∈ S, IsStandard t)
    (h : ∀ t ∈ S, ∀ i, IsStandard (t.trans (adjSwap m i)) → t.trans (adjSwap m i) ∈ S)
    (hne : S.Nonempty) {u : D ≃ Fin m} (hu : IsStandard u) : u ∈ S := by
  let f (t : D ≃ Fin m) : ℤ := ∑ k : Fin m, (k : ℤ) * u (t.symm k)
  obtain ⟨t, ht, hmax⟩ := (Set.toFinite S).exists_maximalFor f S hne
  suffices hmono : ∀ i : Fin (m - 1), u (t.symm ⟨i, by omega⟩) < u (t.symm ⟨i + 1, by omega⟩) by
    have h1 : StrictMono fun k => u (t.symm k) := by
      rcases m with _ | m
      · exact fun k => k.elim0
      · exact Fin.strictMono_iff_lt_succ.2 fun i => hmono i
    have h2 : (t.symm.trans u : Fin m ≃ Fin m) = Equiv.refl _ := by
      have := Subsingleton.elim (StrictMono.orderIsoOfSurjective _ h1 (t.symm.trans u).surjective)
        (OrderIso.refl (Fin m))
      exact Equiv.ext fun k => DFunLike.congr_fun this k
    have h3 : t = u := Equiv.ext fun c => by
      have := Equiv.congr_fun h2 (t c)
      simpa using this.symm
    exact h3 ▸ ht
  intro i
  by_contra hle
  have hlt : u (t.symm ⟨i + 1, by omega⟩) < u (t.symm ⟨i, by omega⟩) := by
    refine lt_of_le_of_ne (not_lt.1 hle) fun e => ?_
    simpa using t.symm.injective (u.injective e)
  have key : ∀ c d, t c < t d → u c < u d → adjSwap m i (t c) < adjSwap m i (t d) := by
    intro c d h1 h2
    by_contra h3
    rw [Fin.lt_def] at h1 h3
    rw [val_adjSwap_apply, val_adjSwap_apply] at h3
    have hc : t c = ⟨i, by omega⟩ := by
      rw [Fin.ext_iff]
      split_ifs at h3 <;> simp only <;> omega
    have hd : t d = ⟨i + 1, by omega⟩ := by
      rw [Fin.ext_iff]
      split_ifs at h3 <;> simp only <;> omega
    rw [← hc, ← hd, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hlt
    exact lt_asymm h2 hlt
  have hs : IsStandard (t.trans (adjSwap m i)) :=
    ⟨fun c d h1 h2 => key c d ((hS t ht).1 c d h1 h2) (hu.1 c d h1 h2),
      fun c d h1 h2 => key c d ((hS t ht).2 c d h1 h2) (hu.2 c d h1 h2)⟩
  have hf : f (t.trans (adjSwap m i)) - f t =
      u (t.symm ⟨i, by omega⟩) - u (t.symm ⟨i + 1, by omega⟩) := by
    have h1 : f (t.trans (adjSwap m i)) = ∑ k : Fin m, (adjSwap m i k : ℤ) * u (t.symm k) := by
      rw [← Equiv.sum_comp (adjSwap m i)]
      simp [f, adjSwap]
    rw [h1, ← Finset.sum_sub_distrib, Finset.sum_eq_add (⟨i, by omega⟩ : Fin m) ⟨i + 1, by omega⟩]
    · simp [adjSwap]
      ring
    · simp
    · intro k _ hk
      rw [Ne, Fin.ext_iff, Ne, Fin.ext_iff] at hk
      rw [val_adjSwap_apply, if_neg hk.1, if_neg hk.2, sub_self]
    · simp
    · simp
  have := hmax (h t ht i hs) (by rw [Fin.lt_def] at hlt; omega)
  rw [Fin.lt_def] at hlt
  omega

/-- A finite set of cells has a standard tableau. -/
theorem nonempty_standardTableau (D : Finset (ℕ × ℕ)) : Nonempty (StandardTableau D D.card) := by
  let e := (D.map toLex.toEmbedding).orderIsoOfFin (Finset.card_map _)
  let f : D ≃ (D.map toLex.toEmbedding : Finset (ℕ ×ₗ ℕ)) :=
    toLex.subtypeEquiv fun c => by simp
  refine ⟨⟨f.trans e.symm.toEquiv, fun c d h1 h2 => ?_, fun c d h1 h2 => ?_⟩⟩
  · refine e.symm.lt_iff_lt.2 ?_
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h1, h2⟩)
  · refine e.symm.lt_iff_lt.2 ?_
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h2)

/-- The representation that belongs to a Young diagram is irreducible. -/
theorem isIrreducibleRep {a b q : K} {s : Kˣ} (hq : IsGeneric q) (ha : a = s * (q - 1))
    (hb : b = s ^ 2 * q) (μ : YoungDiagram) :
    Hopf.IsIrreducibleRep (seminormalRepresentation hq ha hb μ.cells μ.isLowerSet.ordConnected
      μ.cells.card) := by
  classical
  have hD : (μ.cells : Set (ℕ × ℕ)).OrdConnected := μ.isLowerSet.ordConnected
  have := nonempty_standardTableau μ.cells
  refine ⟨inferInstance, fun W hW => or_iff_not_imp_left.2 fun hne => ?_⟩
  have hT : ∀ i, ∀ w ∈ W, seminormalOperator q i w ∈ W := fun i w hw => by
    have := W.smul_mem ((s⁻¹ : Kˣ) : K) (hW (HeckeAlgebraB.T a b i) w hw)
    rwa [seminormalRepresentation, HeckeAlgebraB.lift_T, LinearMap.smul_apply, smul_smul,
      Units.inv_mul, one_smul] at this
  have hL : ∀ (k : ℕ) (hk : k < μ.cells.card), ∃ L : Module.End K (StandardTableau μ.cells _ →₀ K),
      (∀ w ∈ W, L w ∈ W) ∧ ∀ t, IsStandard t → L (tableauVector K t) =
        quantumContent q (t.symm ⟨k, hk⟩) • tableauVector K t := by
    intro k
    induction k with
    | zero =>
      exact fun hk => ⟨0, fun w _ => W.zero_mem, fun t ht => by
        rw [quantumContent_symm_zero q μ ht, zero_smul, LinearMap.zero_apply]⟩
    | succ k ih =>
      intro hk
      obtain ⟨L, h1, h2⟩ := ih (by omega)
      exact ⟨_, fun w hw => W.smul_mem _ (W.add_mem (hT _ _ (h1 _ (hT _ _ hw))) (hT _ _ hw)),
        fun t ht => jucysMurphy_step hq hD ⟨k, by omega⟩ h2 ht⟩
  have hv : ∀ n, ∀ w ∈ W, w ≠ 0 → w.support.card = n →
      ∃ t, IsStandard t ∧ tableauVector K t ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw h0 hn
      obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.2 h0
      by_cases h : ∀ u ∈ w.support, u = t
      · refine ⟨t.1, t.2, ?_⟩
        have hwt : w = Finsupp.single t (w t) := by
          ext u
          by_cases hu : u = t
          · rw [hu, Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne hu]
            exact Finsupp.notMem_support_iff.1 fun hu' => hu (h u hu')
        have := W.smul_mem (w t)⁻¹ hw
        rw [hwt, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul,
          inv_mul_cancel₀ (Finsupp.mem_support_iff.1 ht)] at this
        rwa [tableauVector_val]
      · push Not at h
        obtain ⟨u, hu, hut⟩ := h
        obtain ⟨k, hk⟩ : ∃ k, content (t.1.symm k) ≠ content (u.1.symm k) := by
          by_contra h
          push Not at h
          exact hut (Subtype.ext (eq_of_content_eq hD t.2 u.2 h).symm)
        obtain ⟨L, h1, h2⟩ := hL k k.2
        have h3 : ∀ (f : StandardTableau μ.cells _ →₀ K) x,
            L f x = quantumContent q (x.1.symm k) * f x := fun f x => by
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
          | single y c =>
            have := h2 y.1 y.2
            rw [tableauVector_val] at this
            rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, this]
            by_cases hxy : y = x
            · subst hxy; simp [mul_comm]
            · simp [hxy]
        have h4 : ∀ x, (L w - quantumContent q (u.1.symm k) • w) x =
            (quantumContent q (x.1.symm k) - quantumContent q (u.1.symm k)) * w x := fun x => by
          rw [Finsupp.sub_apply, h3, Finsupp.smul_apply, smul_eq_mul, sub_mul]
        refine ih _ ?_ (L w - quantumContent q (u.1.symm k) • w)
          (W.sub_mem (h1 w hw) (W.smul_mem _ hw)) (fun h => ?_) rfl
        · rw [← hn]
          refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
          · rw [Finsupp.mem_support_iff, h4] at hx
            exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hx)
          · have := Finsupp.mem_support_iff.1 (h hu)
            rw [h4, sub_self, zero_mul] at this
            exact this rfl
        · have := congrArg (fun f => f t) h
          simp only [h4, Finsupp.zero_apply, mul_eq_zero, sub_eq_zero] at this
          rcases this with h' | h'
          · have h5 := quantumInteger_add hq.1 (content (t.1.symm k))
              (content (u.1.symm k) - content (t.1.symm k))
            rw [add_sub_cancel] at h5
            exact mul_ne_zero (zpow_ne_zero _ hq.1) (hq.2 _ (sub_ne_zero.2 hk.symm))
              (left_eq_add.1 (h'.trans h5))
          · exact Finsupp.mem_support_iff.1 ht h'
  obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨t, ht, htW⟩ := hv _ w hw hw0 rfl
  have hall : ∀ u, IsStandard u → tableauVector K u ∈ W := fun u hu =>
    (mem_of_exchange {t | IsStandard t ∧ tableauVector K t ∈ W} (fun _ h => h.1)
      (fun t h i hi => ⟨hi, by
        have h1 := W.sub_mem (hT i _ h.2) (W.smul_mem (diagCoeff q (axialDistance t i)) h.2)
        rw [seminormalOperator_apply h.1, add_sub_cancel_left] at h1
        refine (W.smul_mem_iff ?_).1 h1
        refine div_ne_zero (hq.2 _ ?_) (hq.2 _ (axialDistance_ne_zero hD h.1 i))
        have := axialDistance_ne_neg_one hD h.1 hi
        omega⟩) ⟨t, ht, htW⟩ hu).2
  refine eq_top_iff.2 fun f _ => ?_
  induction f using Finsupp.induction_linear with
  | zero => exact W.zero_mem
  | add f g hf hg => exact W.add_mem (hf trivial) (hg trivial)
  | single y c =>
    have := W.smul_mem c (hall y.1 y.2)
    rwa [tableauVector_val, Finsupp.smul_single, smul_eq_mul, mul_one] at this

end Published.Hecke.SeminormalSanity
