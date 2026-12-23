/-
Tests for the matrix units of the Hecke algebra.
-/
import Canon.Lemmas.Published5.PathIdempotent
import Canon.Lemmas.Published5.YoungTwin
import Canon.Published5.SeminormalRep.Sanity

/-!
# Tests for the matrix units of the Hecke algebra

The matrix units multiply as elementary matrices and are a basis of the Hecke algebra, they factor
through the Young idempotents, and the path idempotents obey the branching rule. They are minimal
idempotents and joint eigenvectors of the Jucys–Murphy elements, the one of a row is the symmetriser
and the one of a column the antisymmetriser, with the usual formulas on two strands.
-/

namespace Published5.HeckeMatrixUnitSanity

open HeckeAlgebraB.Seminormal SeminormalRepSanity

variable {k : Type*} [Field k] {t : k} {m : ℕ} {μ : YoungDiagram}

/-- Matrix units of different shapes annihilate each other. -/
theorem mul_eq_zero_of_shape_ne (ht : IsGeneric t) (hμ : μ.card = m) {ν : YoungDiagram}
    (hν : ν.card = m) (h : μ ≠ ν) (S T : StandardYoungTableau μ) (S' T' : StandardYoungTableau ν) :
    matrixUnit ht.isUnit hμ S T * matrixUnit ht.isUnit hν S' T' = 0 :=
  matrixUnit_mul_of_shape_ne ht hμ hν S T S' T' h

/-- The matrix unit at `S`, `T` sends the basis vector of `T` to a nonzero multiple of the one of
`S`. -/
theorem matrixUnit_single (ht : IsGeneric t) (hμ : μ.card = m) (S T : StandardYoungTableau μ) :
    ∃ c : k, c ≠ 0 ∧ seminormalRep ht hμ (matrixUnit ht.isUnit hμ S T) (Finsupp.single T 1) =
      Finsupp.single S c := by
  obtain ⟨c, hc, h⟩ := exists_seminormalRep_matrixUnit ht hμ S T
  exact ⟨c, hc, by rw [h]; simp⟩

/-- **The path idempotents are minimal idempotents.** -/
theorem minimal (ht : IsGeneric t) (hμ : μ.card = m) (T : StandardYoungTableau μ)
    (x : HeckeAlgebraB k (t - 1) t m) :
    matrixUnit ht.isUnit hμ T T * x * matrixUnit ht.isUnit hμ T T =
      seminormalRep ht hμ x (Finsupp.single T 1) T • matrixUnit ht.isUnit hμ T T := by
  refine eq_of_seminormalRep_eq ht fun ν hν => ?_
  rw [map_mul, map_mul, map_smul]
  by_cases h : ν = μ
  · subst h
    simp only [seminormalRep_matrixUnit_self]
    refine Finsupp.lhom_ext' fun U => LinearMap.ext_ring ?_
    by_cases hU : U = T
    · subst hU
      simp
    · simp [hU]
  · rw [seminormalRep_matrixUnit_of_ne ht hμ T T hν h, mul_zero, smul_zero]

/-- On a matrix unit the Jucys–Murphy elements act by the quantum integers of the contents of the
first tableau. -/
theorem jm_mul (ht : IsGeneric t) (hμ : μ.card = m) (S T : StandardYoungTableau μ) (j : ℕ)
    (hj : j < m) : jm t m j * matrixUnit ht.isUnit hμ S T =
      qInt t (entryContent S (j + 1)) • matrixUnit ht.isUnit hμ S T := by
  have h : jm t m j * matrixUnit ht.isUnit hμ S S =
      qInt t (entryContent S (j + 1)) • matrixUnit ht.isUnit hμ S S := by
    refine eq_of_seminormalRep_eq ht fun ν hν => ?_
    rw [map_mul, map_smul]
    by_cases h : ν = μ
    · subst h
      rw [seminormalRep_matrixUnit_self]
      refine Finsupp.lhom_ext' fun U => LinearMap.ext_ring ?_
      by_cases hU : U = S
      · subst hU
        simp [jm_single ht hν j hj U]
      · simp [hU]
    · rw [seminormalRep_matrixUnit_of_ne ht hμ S S hν h, mul_zero, smul_zero]
  rw [← matrixUnit_mul_matrixUnit ht hμ S S T, ← mul_assoc, h, smul_mul_assoc]

/-- The path idempotent of a row is the symmetriser: the generators multiply it by `t`. -/
theorem T_mul_row (ht : IsGeneric t) (hμ : μ.card = m) (h : μ.colLen 0 ≤ 1)
    (T : StandardYoungTableau μ) (i : Fin (m - 1)) :
    HeckeAlgebraB.T (t - 1) t i * matrixUnit ht.isUnit hμ T T = t • matrixUnit ht.isUnit hμ T T :=
  T_mul_matrixUnit_of_row ht hμ h T i

/-- The path idempotent of a column is the antisymmetriser: the generators multiply it by `-1`. -/
theorem T_mul_column (ht : IsGeneric t) (hμ : μ.card = m) (h : μ.rowLen 0 ≤ 1)
    (T : StandardYoungTableau μ) (i : Fin (m - 1)) :
    HeckeAlgebraB.T (t - 1) t i * matrixUnit ht.isUnit hμ T T = -matrixUnit ht.isUnit hμ T T :=
  T_mul_matrixUnit_of_column ht hμ h T i

/-- **The matrix units are a basis of the Hecke algebra** and multiply as elementary matrices. -/
theorem exists_basis (ht : IsGeneric t) :
    ∃ b : Module.Basis (Σ μ : {μ : YoungDiagram // μ.card = m},
        StandardYoungTableau μ.1 × StandardYoungTableau μ.1) k (HeckeAlgebraB k (t - 1) t m),
      (∀ i, b i = matrixUnit ht.isUnit i.1.2 i.2.1 i.2.2) ∧
        (∀ μ S T U, b ⟨μ, S, T⟩ * b ⟨μ, T, U⟩ = b ⟨μ, S, U⟩) ∧
        ∀ i j, (⟨i.1, i.2.2⟩ : Σ μ : {μ : YoungDiagram // μ.card = m}, StandardYoungTableau μ.1) ≠
          ⟨j.1, j.2.1⟩ → b i * b j = 0 := by
  have : Finite {μ : YoungDiagram // μ.card = m} := (fintypeYD m).finite
  have : ∀ μ, Finite (StandardYoungTableau μ) := Tableau.finite
  choose c hc hrep using fun i : Σ μ : {μ : YoungDiagram // μ.card = m},
    StandardYoungTableau μ.1 × StandardYoungTableau μ.1 =>
      exists_seminormalRep_matrixUnit ht i.1.2 i.2.1 i.2.2
  have h : Module.DualBases
      (fun i : Σ μ : {μ : YoungDiagram // μ.card = m},
        StandardYoungTableau μ.1 × StandardYoungTableau μ.1 =>
          matrixUnit ht.isUnit i.1.2 i.2.1 i.2.2)
      (fun i => (c i)⁻¹ • (Finsupp.lapply i.2.1 ∘ₗ
        LinearMap.applyₗ (Finsupp.single i.2.2 (1 : k)) ∘ₗ
          (seminormalRep ht i.1.2).toLinearMap)) :=
    { eval_same := fun i => by simp [hrep, hc]
      eval_of_ne := by
        rintro ⟨⟨μ, hμ⟩, S, T⟩ ⟨⟨ν, hν⟩, S', T'⟩ h
        by_cases h1 : μ = ν
        · subst h1
          have h2 : S = S' → T ≠ T' := fun hS hT => h (by rw [hS, hT])
          have h3 := hrep ⟨⟨μ, hν⟩, S', T'⟩
          dsimp only at h3
          by_cases hT : T = T'
          · simp [h3, hT, Finsupp.single_eq_of_ne fun hS => h2 hS hT]
          · simp [h3, Finsupp.single_eq_of_ne fun h => hT h.symm]
        · simp [seminormalRep_matrixUnit_of_ne ht hν S' T' hμ h1]
      total := fun h => eq_of_seminormalRep_eq ht fun μ hμ =>
        Finsupp.lhom_ext' fun T => LinearMap.ext_ring (Finsupp.ext fun S =>
          mul_left_cancel₀ (inv_ne_zero (hc ⟨⟨μ, hμ⟩, S, T⟩)) (h ⟨⟨μ, hμ⟩, S, T⟩)) }
  have hb := fun i => congrFun h.coe_basis i
  refine ⟨h.basis, hb, fun μ S T U => ?_, ?_⟩
  · rw [hb, hb, hb, matrixUnit_mul_matrixUnit ht]
  · rintro ⟨⟨μ, hμ⟩, S, T⟩ ⟨⟨ν, hν⟩, S', T'⟩ h1
    rw [hb, hb]
    by_cases h2 : μ = ν
    · subst h2
      exact matrixUnit_mul_of_ne ht hμ S T' fun h3 => h1 (congrArg (Sigma.mk _) h3)
    · exact matrixUnit_mul_of_shape_ne ht hμ hν S T S' T' h2

/-- A diagram with two cells is a row or a column. -/
theorem cells_of_card_two (hμ : μ.card = 2) :
    μ.cells = {(0, 0), (0, 1)} ∨ μ.cells = {(0, 0), (1, 0)} := by
  obtain ⟨a, b, hab, hc⟩ := Finset.card_eq_two.1 hμ
  have ha : a ∈ μ := by rw [← YoungDiagram.mem_cells, hc]; simp
  have hb : b ∈ μ := by rw [← YoungDiagram.mem_cells, hc]; simp
  have h0 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ha
  have h1 : (0, 1) ∈ μ ∨ (1, 0) ∈ μ := by
    have h : a.2 ≠ 0 ∨ b.2 ≠ 0 ∨ a.1 ≠ 0 ∨ b.1 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hab (Prod.ext (h.2.2.1.trans h.2.2.2.symm) (h.1.trans h.2.1.symm))
    rcases h with h | h | h | h
    · exact Or.inl (μ.up_left_mem (Nat.zero_le _) (Nat.one_le_iff_ne_zero.2 h) ha)
    · exact Or.inl (μ.up_left_mem (Nat.zero_le _) (Nat.one_le_iff_ne_zero.2 h) hb)
    · exact Or.inr (μ.up_left_mem (Nat.one_le_iff_ne_zero.2 h) (Nat.zero_le _) ha)
    · exact Or.inr (μ.up_left_mem (Nat.one_le_iff_ne_zero.2 h) (Nat.zero_le _) hb)
  rcases h1 with h1 | h1
  · exact Or.inl (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h0 (Finset.singleton_subset_iff.2 h1)) hμ.le).symm
  · exact Or.inr (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h0 (Finset.singleton_subset_iff.2 h1)) hμ.le).symm

/-- On a diagram with one standard tableau its path idempotent acts as the identity. -/
theorem action_eq_one (ht : IsGeneric t) (hμ : μ.card = m) (T : StandardYoungTableau μ)
    (h : ∀ S, S = T) : seminormalRep ht hμ (matrixUnit ht.isUnit hμ T T) = 1 := by
  rw [seminormalRep_matrixUnit_self]
  refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
  rw [h S]
  simp

/-- Two standard tableaux with two cells are equal. -/
theorem eq_of_card_two (hμ : μ.card = 2) (S T : StandardYoungTableau μ) : S = T := by
  obtain ⟨c, hc0, hle, hc⟩ : ∃ c : ℕ × ℕ, (0, 0) ≠ c ∧ (0, 0) ≤ c ∧ μ.cells = {(0, 0), c} := by
    rcases cells_of_card_two hμ with h | h
    exacts [⟨(0, 1), by simp, by decide, h⟩, ⟨(1, 0), by simp, by decide, h⟩]
  have m0 : (0, 0) ∈ μ := by rw [← YoungDiagram.mem_cells, hc]; simp
  have m1 : c ∈ μ := by rw [← YoungDiagram.mem_cells, hc]; simp
  have key : ∀ T : StandardYoungTableau μ, T.entry 0 0 = 1 ∧ T.entry c.1 c.2 = 2 := fun T => by
    have h1 := Tableau.entry_le_entry T m1 hle
    have h2 : T.entry 0 0 ≠ T.entry c.1 c.2 := fun h => hc0 (Tableau.eq_of_entry_eq T m0 m1 h)
    have h3 := Tableau.entry_pos_le T m0
    have h4 := Tableau.entry_pos_le T m1
    simp only at h1 h3
    omega
  refine Tableau.ext_entry fun i j => ?_
  by_cases h : (i, j) ∈ μ
  · rw [← YoungDiagram.mem_cells, hc, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [(key S).1, (key T).1]
    · subst h
      exact (key S).2.trans (key T).2.symm
  · rw [(Tableau.entry_eq_zero_iff S i j).2 h, (Tableau.entry_eq_zero_iff T i j).2 h]

/-- **Two strands.** The path idempotent of the row with two cells is `(1 + T) / (1 + t)`. -/
theorem two_cells_row (ht : IsGeneric t) (hμ : μ.card = 2) (h : (0, 1) ∈ μ)
    (T : StandardYoungTableau μ) :
    matrixUnit ht.isUnit hμ T T = (1 + t)⁻¹ • (1 + HeckeAlgebraB.T (t - 1) t (0 : Fin 1)) := by
  have h1 := ht.one_add_ne_zero
  have hcells : μ.cells = {(0, 0), (0, 1)} := (cells_of_card_two hμ).resolve_right fun h' => by
    rw [← YoungDiagram.mem_cells, h'] at h
    simp at h
  refine eq_of_seminormalRep_eq ht fun ν hν => ?_
  rw [map_smul, map_add, map_one]
  rcases cells_of_card_two hν with h' | h'
  · obtain rfl : ν = μ := YoungDiagram.ext (h'.trans hcells.symm)
    rw [action_eq_one ht hμ T fun S => eq_of_card_two hμ S T, T_of_row ht hν (fun c hc => by
      rw [← YoungDiagram.mem_cells, h'] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> rfl), ← one_smul k (1 : Module.End k _), smul_smul, mul_one,
      ← add_smul, smul_smul, inv_mul_cancel₀ h1]
  · rw [seminormalRep_matrixUnit_of_ne ht hμ T T hν (fun e => by
      rw [e, hcells] at h'
      exact absurd h' (by decide)), T_of_column ht hν (fun c hc => by
      rw [← YoungDiagram.mem_cells, h'] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> rfl)]
    exact LinearMap.ext fun v => by simp

/-- **Two strands.** The path idempotent of the column with two cells is `(t - T) / (1 + t)`. -/
theorem two_cells_column (ht : IsGeneric t) (hμ : μ.card = 2) (h : (1, 0) ∈ μ)
    (T : StandardYoungTableau μ) :
    matrixUnit ht.isUnit hμ T T = (1 + t)⁻¹ • (t • 1 - HeckeAlgebraB.T (t - 1) t (0 : Fin 1)) := by
  have h1 := ht.one_add_ne_zero
  have hcells : μ.cells = {(0, 0), (1, 0)} := (cells_of_card_two hμ).resolve_left fun h' => by
    rw [← YoungDiagram.mem_cells, h'] at h
    simp at h
  refine eq_of_seminormalRep_eq ht fun ν hν => ?_
  rw [map_smul, map_sub, map_smul, map_one]
  rcases cells_of_card_two hν with h' | h'
  · rw [seminormalRep_matrixUnit_of_ne ht hμ T T hν (fun e => by
      rw [e, hcells] at h'
      exact absurd h' (by decide)), T_of_row ht hν (fun c hc => by
      rw [← YoungDiagram.mem_cells, h'] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> rfl)]
    exact LinearMap.ext fun v => by simp
  · obtain rfl : ν = μ := YoungDiagram.ext (h'.trans hcells.symm)
    rw [action_eq_one ht hμ T fun S => eq_of_card_two hμ S T, T_of_column ht hν (fun c hc => by
      rw [← YoungDiagram.mem_cells, h'] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> rfl)]
    refine LinearMap.ext fun v => ?_
    simp only [Module.End.one_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      sub_neg_eq_add]
    rw [show t • v + v = (1 + t) • v by module, smul_smul, inv_mul_cancel₀ h1, one_smul]

/-- A standard tableau with one more cell prolongs another one if they have the same numbers on the
smaller diagram. -/
theorem trunc_cellSeq_eq_iff (hμ : μ.card = m) (T : StandardYoungTableau μ) {ν : YoungDiagram}
    (hν : ν.card = m + 1) (U : StandardYoungTableau ν) :
    (Tableau.cellSeq hν U).trunc = Tableau.cellSeq hμ T ↔
      ∀ c ∈ μ, U.entry c.1 c.2 = T.entry c.1 c.2 := by
  constructor
  · intro h c hc
    obtain ⟨j, rfl⟩ := ((Tableau.isStd_cell T hμ).mem_iff c).1 hc
    have h1 : Tableau.cell U hν j.castSucc = Tableau.cell T hμ j :=
      congrArg (fun V : YoungDiagram.Std m => V.box j) h
    rw [← h1, Tableau.entry_cell, h1, Tableau.entry_cell, Fin.val_castSucc]
  · intro h
    refine YoungDiagram.Std.ext fun j => ?_
    have h1 : U.entry (Tableau.cell T hμ j).1 (Tableau.cell T hμ j).2 = j + 1 :=
      (h _ (Tableau.cell_mem T hμ j)).trans (Tableau.entry_cell T hμ j)
    refine Tableau.cell_eq U hν j.castSucc (by_contra fun h2 => ?_) h1
    exact Nat.succ_ne_zero _ (h1.symm.trans ((Tableau.entry_eq_zero_iff U _ _).2 h2))

/-- **The branching rule.** On one more strand the path idempotent of a tableau is the sum of those
of the tableaux that prolong it: it fixes these and annihilates the others. -/
theorem branching (ht : IsGeneric t) (hμ : μ.card = m) (T : StandardYoungTableau μ)
    {ν : YoungDiagram} (hν : ν.card = m + 1) (U : StandardYoungTableau ν) :
    HeckeAlgebraB.incl (t - 1) t (Nat.le_succ m) (matrixUnit ht.isUnit hμ T T) *
        matrixUnit ht.isUnit hν U U =
      if ∀ c ∈ μ, U.entry c.1 c.2 = T.entry c.1 c.2 then matrixUnit ht.isUnit hν U U else 0 := by
  rw [← pathIdempotent_cellSeq ht hμ, ← pathIdempotent_cellSeq ht hν, incl_pathIdempotent,
    Finset.sum_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (Tableau.cellSeq hν U) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (trunc_cellSeq_eq_iff hμ T hν U).2 h⟩) fun V _ hV =>
        pathIdempotent_mul_of_ne ht hV, pathIdempotent_mul_self]
  · refine Finset.sum_eq_zero fun V hV => pathIdempotent_mul_of_ne ht fun e =>
      h ((trunc_cellSeq_eq_iff hμ T hν U).1 ?_)
    rw [← e, (Finset.mem_filter.1 hV).2]

/-- **The factors of the matrix units.** The element that leads from the points of `μ` along one
tableau and the one that leads back along another compose to the Young idempotent of `μ` if the two
tableaux agree, and to zero otherwise. -/
theorem ofShape_mul_toShape [Invertible t] (ht : IsGeneric t) (hμ : μ.card = m)
    (S T : StandardYoungTableau μ) [Decidable (S = T)] :
    ofShape t (Tableau.cellSeq hμ S) * toShape t (Tableau.cellSeq hμ T) =
      if S = T then youngIdempotent t hμ else 0 := by
  obtain ⟨u, rfl⟩ := exists_unit_eq ht
  have ha := (isGeneric_iff_admissible u).1 ht
  obtain rfl : u.invertible = ‹Invertible (u : k)› := Subsingleton.elim _ _
  split_ifs with h
  · subst h
    rw [Published5.ofShape_mul_toShape (quantumUnits_of_admissible ha m),
      youngIdempotent_congr (Tableau.shape_cellSeq hμ S)]
  · exact ofShape_mul_toShape_of_ne ha fun e => h (Tableau.cellSeq_injective hμ e)

/-- **The Young idempotent is idempotent.** -/
theorem isIdempotentElem_youngIdempotent [Invertible t] (ht : IsGeneric t) (hμ : μ.card = m) :
    IsIdempotentElem (youngIdempotent t hμ) := by
  obtain ⟨u, rfl⟩ := exists_unit_eq ht
  obtain rfl : u.invertible = ‹Invertible (u : k)› := Subsingleton.elim _ _
  exact youngIdempotent_mul_self
    (quantumUnits_of_admissible ((isGeneric_iff_admissible u).1 ht) m) hμ

/-- **The other form of the Young idempotent.** The Hecke algebra whose generators satisfy
`x σ - x⁻¹ σ⁻¹ = x ^ N - x ^ (-N)` is the one with `t = x ^ (2 N)`, up to a power of `x` at the
generators, and its Young idempotent `HeckeAlgebra.youngIdempotent` is the one of the matrix
units. -/
theorem exists_equiv_youngIdempotent (x : kˣ) (N : ℕ) (μ : YoungDiagram) :
    ∃ e : HeckeAlgebra.SlNParam x N μ.card ≃ₐ[k] HeckeAlgebraB k (((x ^ (2 * N) : kˣ) : k) - 1)
        ((x ^ (2 * N) : kˣ) : k) μ.card,
      (∀ i, e (HeckeAlgebra.generator x N μ.card i) =
          (((x ^ (N + 1))⁻¹ : kˣ) : k) • HeckeAlgebraB.T _ _ i) ∧
        e (HeckeAlgebra.youngIdempotent x N μ) =
          youngIdempotent ((x ^ (2 * N) : kˣ) : k) (μ := μ) rfl := by
  obtain ⟨e, he⟩ := exists_equiv_generator x N μ.card
  exact ⟨e, he, map_youngIdempotent (ψ := e.toAlgHom) he⟩

end Published5.HeckeMatrixUnitSanity
