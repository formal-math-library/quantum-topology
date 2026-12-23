import Canon.Skein.Homfly.Idempotent
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

noncomputable section

open YoungDiagram HeckeAlgebra
open BraidGroup (sigma sigmaOfNat fullTwist halfTwist permWord windingBraid)
open scoped Classical

namespace IdempotentSanity

variable {Λ : Type*} [CommRing Λ]

/-- The single-row diagram `(n)`. -/
def rowDiagram (n : ℕ) : YoungDiagram :=
  ofRowLens [n] (List.Pairwise.sortedGE (List.pairwise_singleton _ _))

/-- The single-column diagram `(1, …, 1)` with `n` rows. -/
def colDiagram (n : ℕ) : YoungDiagram :=
  ofRowLens (List.replicate n 1)
    (List.Pairwise.sortedGE (List.pairwise_replicate.2 (Or.inr le_rfl)))

/-- The hook diagram `(2, 1)`. -/
def hook21 : YoungDiagram := ofRowLens [2, 1] (by decide)

theorem mem_rowDiagram {n : ℕ} {c : ℕ × ℕ} : c ∈ rowDiagram n ↔ c.1 = 0 ∧ c.2 < n := by
  rcases c with ⟨_ | i, j⟩ <;> simp [rowDiagram, mem_ofRowLens]

theorem mem_colDiagram {n : ℕ} {c : ℕ × ℕ} : c ∈ colDiagram n ↔ c.1 < n ∧ c.2 = 0 := by
  simp [colDiagram, mem_ofRowLens]

theorem mem_hook21 {c : ℕ × ℕ} : c ∈ hook21 ↔ c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 0) := by
  rcases c with ⟨_ | _ | i, _ | _ | j⟩ <;> simp [hook21, mem_ofRowLens]

theorem card_rowDiagram (n : ℕ) : (rowDiagram n).cells.card = n := by
  have : (rowDiagram n).cells = ({0} : Finset ℕ) ×ˢ Finset.range n := by
    ext ⟨i, j⟩
    simp only [mem_cells, mem_rowDiagram, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_range]
  simp only [this, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]

theorem card_colDiagram (n : ℕ) : (colDiagram n).cells.card = n := by
  have : (colDiagram n).cells = Finset.range n ×ˢ ({0} : Finset ℕ) := by
    ext ⟨i, j⟩
    simp only [mem_cells, mem_colDiagram, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_range]
  simp only [this, Finset.card_product, Finset.card_singleton, Finset.card_range, mul_one]

theorem card_hook21 : hook21.cells.card = 3 := by
  have : hook21.cells = {(0, 0), (0, 1), (1, 0)} := by
    ext c; simp [mem_hook21]
  rw [this]; decide

theorem readingEquiv_eq {μ : YoungDiagram} {n : ℕ} (h : μ.cells.card = n) (f : Fin n → ℕ × ℕ)
    (hf : ∀ a, f a ∈ μ) (hmono : StrictMono fun a => toLex (f a)) (a : Fin n) :
    ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ) = f a := by
  have key := Finset.orderEmbOfFin_unique ((Finset.card_map _).trans h)
    (s := μ.cells.map toLex.toEmbedding) (f := fun a => toLex (f a))
    (fun a => by simpa using hf a) hmono
  rw [readingEquiv, Finset.coe_orderIsoOfFin_apply, ← key]
  rfl

theorem reading_rowDiagram {n m : ℕ} (h : (rowDiagram n).cells.card = m) (a : Fin m) :
    ofLex ((rowDiagram n).readingEquiv h a : ℕ ×ₗ ℕ) = (0, (a : ℕ)) :=
  readingEquiv_eq h (fun a => (0, (a : ℕ)))
    (fun a => mem_rowDiagram.2 ⟨rfl, by have := a.isLt; have := card_rowDiagram n; omega⟩)
    (fun _ _ hab => Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hab⟩)) a

theorem reading_colDiagram {n m : ℕ} (h : (colDiagram n).cells.card = m) (a : Fin m) :
    ofLex ((colDiagram n).readingEquiv h a : ℕ ×ₗ ℕ) = ((a : ℕ), 0) :=
  readingEquiv_eq h (fun a => ((a : ℕ), 0))
    (fun a => mem_colDiagram.2 ⟨by have := a.isLt; have := card_colDiagram n; omega, rfl⟩)
    (fun _ _ hab => Prod.Lex.toLex_lt_toLex.2 (Or.inl hab)) a

theorem reading_rowDiagram_transpose {n m : ℕ} (h : (rowDiagram n).transpose.cells.card = m)
    (a : Fin m) : ofLex ((rowDiagram n).transpose.readingEquiv h a : ℕ ×ₗ ℕ) = ((a : ℕ), 0) :=
  readingEquiv_eq h (fun a => ((a : ℕ), 0))
    (fun a => by
      have := a.isLt; have := card_rowDiagram n; rw [card_cells_transpose] at h
      simp [mem_rowDiagram]; omega)
    (fun _ _ hab => Prod.Lex.toLex_lt_toLex.2 (Or.inl hab)) a

theorem reading_colDiagram_transpose {n m : ℕ} (h : (colDiagram n).transpose.cells.card = m)
    (a : Fin m) : ofLex ((colDiagram n).transpose.readingEquiv h a : ℕ ×ₗ ℕ) = (0, (a : ℕ)) :=
  readingEquiv_eq h (fun a => (0, (a : ℕ)))
    (fun a => by
      have := a.isLt; have := card_colDiagram n; rw [card_cells_transpose] at h
      simp [mem_colDiagram]; omega)
    (fun _ _ hab => Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hab⟩)) a

theorem reading_hook21 (h : hook21.cells.card = 3) (a : Fin 3) :
    ofLex (hook21.readingEquiv h a : ℕ ×ₗ ℕ) = ![(0, 0), (0, 1), (1, 0)] a := by
  refine readingEquiv_eq h _ (fun a => by fin_cases a <;> simp [mem_hook21]) ?_ a
  rw [Fin.strictMono_iff_lt_succ]
  intro i; fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]

theorem reading_hook21_transpose (h : hook21.transpose.cells.card = 3) (a : Fin 3) :
    ofLex (hook21.transpose.readingEquiv h a : ℕ ×ₗ ℕ) = ![(0, 0), (0, 1), (1, 0)] a := by
  refine readingEquiv_eq h _ (fun a => by fin_cases a <;> simp [mem_hook21]) ?_ a
  rw [Fin.strictMono_iff_lt_succ]
  intro i; fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]

theorem rowStabilizer_row (n : ℕ) (h : (rowDiagram n).cells.card = n) :
    (rowDiagram n).rowStabilizer h = ⊤ :=
  eq_top_iff.2 fun _ _ a => by rw [reading_rowDiagram, reading_rowDiagram]

theorem rowStabilizer_col (n : ℕ) (h : (colDiagram n).cells.card = n) :
    (colDiagram n).rowStabilizer h = ⊥ := by
  refine eq_bot_iff.2 fun σ hσ => ?_
  rw [Subgroup.mem_bot]
  ext a
  have := (show ∀ a, _ = _ from hσ) a
  rw [reading_colDiagram, reading_colDiagram] at this
  simpa using this

theorem rowStabilizer_row_transpose (n : ℕ) (h : (rowDiagram n).transpose.cells.card = n) :
    (rowDiagram n).transpose.rowStabilizer h = ⊥ := by
  refine eq_bot_iff.2 fun σ hσ => ?_
  rw [Subgroup.mem_bot]
  ext a
  have := (show ∀ a, _ = _ from hσ) a
  rw [reading_rowDiagram_transpose, reading_rowDiagram_transpose] at this
  simpa using this

theorem rowStabilizer_col_transpose (n : ℕ) (h : (colDiagram n).transpose.cells.card = n) :
    (colDiagram n).transpose.rowStabilizer h = ⊤ :=
  eq_top_iff.2 fun _ _ a => by rw [reading_colDiagram_transpose, reading_colDiagram_transpose]

theorem columnStabilizer_row (n : ℕ) (h : (rowDiagram n).cells.card = n) :
    (rowDiagram n).columnStabilizer h = ⊥ := by
  refine eq_bot_iff.2 fun σ hσ => ?_
  rw [Subgroup.mem_bot]
  ext a
  have := (show ∀ a, _ = _ from hσ) a
  rw [reading_rowDiagram, reading_rowDiagram] at this
  simpa using this

theorem columnStabilizer_col (n : ℕ) (h : (colDiagram n).cells.card = n) :
    (colDiagram n).columnStabilizer h = ⊤ :=
  eq_top_iff.2 fun _ _ a => by rw [reading_colDiagram, reading_colDiagram]

/-- `R((2, 1)) = {1, (0 1)}`: strings `0, 1` form the first row. -/
theorem filter_rowStabilizer_hook21 :
    Finset.univ.filter (· ∈ hook21.rowStabilizer card_hook21) = {1, Equiv.swap 0 1} := by
  have hR : ∀ ρ, ρ ∈ hook21.rowStabilizer card_hook21 ↔ ρ = 1 ∨ ρ = Equiv.swap 0 1 := by
    intro ρ
    change (∀ a, _ = _) ↔ _
    simp only [reading_hook21]
    revert ρ
    decide
  ext ρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR, Finset.mem_insert,
    Finset.mem_singleton]

/-- `C((2, 1)) = {1, (0 2)}`: strings `0, 2` form the first column. -/
theorem filter_columnStabilizer_hook21 :
    Finset.univ.filter (· ∈ hook21.columnStabilizer card_hook21) = {1, Equiv.swap 0 2} := by
  have hC : ∀ ρ, ρ ∈ hook21.columnStabilizer card_hook21 ↔ ρ = 1 ∨ ρ = Equiv.swap 0 2 := by
    intro ρ
    change (∀ a, _ = _) ↔ _
    simp only [reading_hook21]
    revert ρ
    decide
  ext ρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hC, Finset.mem_insert,
    Finset.mem_singleton]

theorem univ_perm_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

theorem one_ne_swap_two : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide

theorem one_ne_swap_three : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide

theorem length_one_two : (1 : Equiv.Perm (Fin 2)).length = 0 := by decide
theorem length_swap_two : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)).length = 1 := by decide
theorem length_one_three : (1 : Equiv.Perm (Fin 3)).length = 0 := by decide
theorem length_swap_three : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).length = 1 := by decide

/-- `σ₁` of `B_2`, `B_3` (0-indexed `0`), and `σ₂` of `B_3`. -/
abbrev i20 : Fin (2 - 1) := ⟨0, by decide⟩
/-- The index `0 : Fin (3 - 1)`. -/
abbrev i30 : Fin (3 - 1) := ⟨0, by decide⟩
/-- The index `1 : Fin (3 - 1)`. -/
abbrev i31 : Fin (3 - 1) := ⟨1, by decide⟩

theorem permBraid_one_two : BraidGroup.permBraid (1 : Equiv.Perm (Fin 2)) = 1 := by
  have h : permWord (1 : Equiv.Perm (Fin 2)) = [] := by decide
  rw [BraidGroup.permBraid, h, List.map_nil, List.prod_nil]

theorem permBraid_one_three : BraidGroup.permBraid (1 : Equiv.Perm (Fin 3)) = 1 := by
  have h : permWord (1 : Equiv.Perm (Fin 3)) = [] := by decide
  rw [BraidGroup.permBraid, h, List.map_nil, List.prod_nil]

theorem permBraid_swap_two : BraidGroup.permBraid (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) =
    sigma i20 := by
  have h : permWord (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = [0] := by decide
  rw [BraidGroup.permBraid, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  rfl

theorem permBraid_swap01_three : BraidGroup.permBraid (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) =
    sigma i30 := by
  have h : permWord (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = [0] := by decide
  rw [BraidGroup.permBraid, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  rfl

theorem permBraid_swap12_three : BraidGroup.permBraid (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
    sigma i31 := by
  have h : permWord (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = [1] := by decide
  rw [BraidGroup.permBraid, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  rfl

theorem fullTwist_one : fullTwist 1 = 1 := by
  have : halfTwist 1 = 1 := rfl
  rw [fullTwist, this, one_pow]

theorem fullTwist_two : fullTwist 2 = sigma i20 * sigma i20 := by
  have hfr : List.finRange (2 - 1) = [i20] := rfl
  rw [fullTwist, halfTwist, hfr, pow_two]
  simp

/-- The defining relation `x⁻¹ σ_i − x σ_i⁻¹ = z`, read in `H_n`. -/
theorem quadratic_rel {x : Λˣ} {z : Λ} {n : ℕ} (i : Fin (n - 1)) :
    algebraMap Λ (HeckeAlgebra Λ x z n) ↑x⁻¹ * T i -
      algebraMap Λ _ ↑x * ofBraid (BraidGroup.sigma i)⁻¹ = algebraMap Λ _ z := by
  have h := RingQuot.mkAlgHom_rel Λ (Rel.quadratic (Λ := Λ) (x := x) (z := z) i)
  rw [map_sub, map_smul, map_smul, AlgHom.commutes, Algebra.smul_def, Algebra.smul_def] at h
  exact h

theorem sigma_inv_mul_T {x : Λˣ} {z : Λ} {n : ℕ} (i : Fin (n - 1)) :
    (ofBraid (BraidGroup.sigma i)⁻¹ * T i : HeckeAlgebra Λ x z n) = 1 := by
  rw [← ofBraid_sigma, ← map_mul, inv_mul_cancel, map_one]

/-- `σ_i² = x z σ_i + x²` in `H_n(x, z)`. -/
theorem T_mul_T {x : Λˣ} {z : Λ} {n : ℕ} (i : Fin (n - 1)) :
    (T i * T i : HeckeAlgebra Λ x z n) =
      algebraMap Λ _ ((x : Λ) * z) * T i + algebraMap Λ _ ((x : Λ) * x) := by
  have hX : algebraMap Λ (HeckeAlgebra Λ x z n) ↑x * algebraMap Λ _ ↑x⁻¹ = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [map_mul, map_mul, ← quadratic_rel (x := x) (z := z) i]
  calc T i * T i = algebraMap Λ _ ↑x * algebraMap Λ _ ↑x⁻¹ * (T i * T i) -
        algebraMap Λ _ ↑x * algebraMap Λ _ ↑x * (ofBraid (BraidGroup.sigma i)⁻¹ * T i) +
        algebraMap Λ _ ↑x * algebraMap Λ _ ↑x := by
        rw [hX, sigma_inv_mul_T]; noncomm_ring
    _ = _ := by noncomm_ring

/-- `σ_i (1 + c σ_i) = d (1 + c σ_i)` when `1 + c x z = d c` and `c x² = d`. -/
theorem T_mul_one_add {x : Λˣ} {z : Λ} {n : ℕ} (i : Fin (n - 1)) (c d : Λ)
    (h1 : 1 + c * (x * z) = d * c) (h2 : c * (x * x) = d) :
    (T i * (1 + c • T i) : HeckeAlgebra Λ x z n) = d • (1 + c • T i) := by
  have hsq := T_mul_T (x := x) (z := z) (n := n) i
  simp only [Algebra.smul_def]
  have hc : T i * algebraMap Λ (HeckeAlgebra Λ x z n) c = algebraMap Λ _ c * T i :=
    (Algebra.commutes _ _).symm
  calc T i * (1 + algebraMap Λ _ c * T i)
      = T i + algebraMap Λ _ c * (T i * T i) := by rw [mul_add, mul_one, ← mul_assoc, hc,
        mul_assoc]
    _ = algebraMap Λ _ (1 + c * (x * z)) * T i + algebraMap Λ _ (c * (x * x)) := by
        rw [hsq]; simp only [map_add, map_mul, map_one]; noncomm_ring
    _ = algebraMap Λ _ d * (1 + algebraMap Λ _ c * T i) := by
        rw [h1, h2]; simp only [map_mul]; noncomm_ring

/-- `a_2 = 1 + x⁻¹ s σ_1` in `H_2`. -/
theorem rowQuasiIdempotent_two (x s : Λˣ) :
    rowQuasiIdempotent x s 2 = 1 + (↑(x⁻¹ * s) : Λ) • T i20 := by
  rw [rowQuasiIdempotent, univ_perm_two, Finset.sum_pair one_ne_swap_two, length_one_two,
    length_swap_two, permBraid_one_two, permBraid_swap_two, pow_zero, pow_one, one_smul, map_one,
    ofBraid_sigma]

/-- `b_2 = 1 − x⁻¹ s⁻¹ σ_1` in `H_2`. -/
theorem columnQuasiIdempotent_two (x s : Λˣ) :
    columnQuasiIdempotent x s 2 = 1 + (-(↑(x⁻¹ * s⁻¹) : Λ)) • T i20 := by
  rw [columnQuasiIdempotent, univ_perm_two, Finset.sum_pair one_ne_swap_two, length_one_two,
    length_swap_two, permBraid_one_two, permBraid_swap_two, pow_zero, pow_one, one_smul, map_one,
    ofBraid_sigma]

theorem scalar_a (x s : Λˣ) :
    1 + (↑(x⁻¹ * s) : Λ) * (x * ((s : Λ) - ↑s⁻¹)) = rootB x s * ↑(x⁻¹ * s) ∧
      (↑(x⁻¹ * s) : Λ) * (x * x) = rootB x s := by
  have hx := Units.inv_mul x
  have hs := Units.mul_inv s
  simp only [Units.val_mul, rootB]
  constructor
  · linear_combination (-((s : Λ) * ↑s⁻¹)) * hx - hs
  · linear_combination ((x : Λ) * s) * hx

theorem scalar_b (x s : Λˣ) :
    1 + (-(↑(x⁻¹ * s⁻¹) : Λ)) * (x * ((s : Λ) - ↑s⁻¹)) = rootA x s * -(↑(x⁻¹ * s⁻¹) : Λ) ∧
      (-(↑(x⁻¹ * s⁻¹) : Λ)) * (x * x) = rootA x s := by
  have hx := Units.inv_mul x
  have hs := Units.inv_mul s
  simp only [Units.val_mul, rootA]
  constructor
  · linear_combination (-((↑s⁻¹ : Λ) * s)) * hx - hs
  · linear_combination (-((x : Λ) * ↑s⁻¹)) * hx

/-- Degenerate: `E_0 = 1` (`S_0 = {1}`, and `ω_1` is the empty braid). -/
theorem permBraidSum_zero (x : Λˣ) (z : Λ) : permBraidSum x z 0 = 1 := by
  rw [permBraidSum, show (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} by decide,
    Finset.sum_singleton, show BraidGroup.permBraid (1 : Equiv.Perm (Fin 0)) = 1 from rfl,
    map_one]

/-- `E_2 = 1 + σ_1`: the two positive permutation braids of `S_2` are `1` and `σ_1`. -/
theorem permBraidSum_two (x : Λˣ) (z : Λ) : permBraidSum x z 2 = 1 + T i20 := by
  rw [permBraidSum, univ_perm_two, Finset.sum_pair one_ne_swap_two, permBraid_one_two,
    permBraid_swap_two, map_one, ofBraid_sigma]

/-- Classical case: at `x = s = 1`, `a_n` is `E_n` (a plain sum of permutation braids). -/
theorem rowQuasiIdempotent_one_one (n : ℕ) :
    rowQuasiIdempotent (1 : Λˣ) 1 n = permBraidSum (1 : Λˣ) ((↑(1 : Λˣ) : Λ) - ↑(1 : Λˣ)⁻¹) n := by
  simp only [rowQuasiIdempotent, permBraidSum, inv_one, mul_one, Units.val_one, one_pow, one_smul]

/-- Lemma 4.3 for `n = 2`: `σ_1 a_2 = b a_2` (`a_n` absorbs `σ_i` as `φ_b`). -/
theorem T_mul_rowQuasiIdempotent_two (x s : Λˣ) :
    T i20 * rowQuasiIdempotent x s 2 = rootB x s • rowQuasiIdempotent x s 2 := by
  rw [rowQuasiIdempotent_two]
  exact T_mul_one_add _ _ _ (scalar_a x s).1 (scalar_a x s).2

/-- Lemma 4.3 for `n = 2`: `σ_1 b_2 = a b_2` (`b_n` absorbs `σ_i` as `φ_a`). -/
theorem T_mul_columnQuasiIdempotent_two (x s : Λˣ) :
    T i20 * columnQuasiIdempotent x s 2 = rootA x s • columnQuasiIdempotent x s 2 := by
  rw [columnQuasiIdempotent_two]
  exact T_mul_one_add _ _ _ (scalar_b x s).1 (scalar_b x s).2

/-- Classical case: at `x = s = 1`, `b_n` is the alternating sum `Σ_π (−1)^{l(π)} ω_π`. -/
theorem columnQuasiIdempotent_one_one (n : ℕ) :
    columnQuasiIdempotent (1 : Λˣ) 1 n =
      ∑ π : Equiv.Perm (Fin n), (-1 : Λ) ^ π.length • ofBraid (BraidGroup.permBraid π) := by
  simp only [columnQuasiIdempotent, inv_one, mul_one, Units.val_one]

/-- Degenerate: `a_1 = b_1 = 1` (`S_1 = {1}`, and `ω_1` is the trivial braid). -/
theorem rowQuasiIdempotent_columnQuasiIdempotent_one (x s : Λˣ) :
    rowQuasiIdempotent x s 1 = 1 ∧ columnQuasiIdempotent x s 1 = 1 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
  have hl : (1 : Equiv.Perm (Fin 1)).length = 0 := by decide
  have hp : BraidGroup.permBraid (1 : Equiv.Perm (Fin 1)) = 1 := rfl
  constructor <;>
  · simp only [rowQuasiIdempotent, columnQuasiIdempotent, hu, Finset.sum_singleton, hl, hp,
      pow_zero, one_smul, map_one]

theorem scalarHom_T {x : Λˣ} {z : Λ} {n : ℕ} (u : Λˣ) (hu : (↑x⁻¹ : Λ) * u - x * ↑u⁻¹ = z)
    (i : Fin (n - 1)) : scalarHom (n := n) u hu (T i) = u := by
  have hσ : BraidGroup.constHom n u (sigma i) = u := PresentedGroup.toGroup.of _
  change RingQuot.liftAlgHom Λ _ (RingQuot.mkAlgHom Λ _ (MonoidAlgebra.of Λ _ (sigma i))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp only [MonoidAlgebra.lift_of, MonoidHom.comp_apply, Units.coeHom_apply, hσ]

/-- `φ_a(σ_i) = a = −x s⁻¹` and `φ_b(σ_i) = b = x s`, for every generator of `H_3`. -/
theorem scalarHomA_T_scalarHomB_T (x s : Λˣ) (i : Fin (3 - 1)) :
    scalarHomA x s 3 (T i) = rootA x s ∧ scalarHomB x s 3 (T i) = rootB x s := by
  refine ⟨?_, ?_⟩
  · rw [scalarHomA, scalarHom_T, Units.val_neg, Units.val_mul, rootA]
  · rw [scalarHomB, scalarHom_T, Units.val_mul, rootB]

/-- `φ_a(a_2) = 0` and `φ_b(b_2) = 0`: each quasi-idempotent is killed by the other character. -/
theorem scalarHomA_rowQuasiIdempotent_two (x s : Λˣ) :
    scalarHomA x s 2 (rowQuasiIdempotent x s 2) = 0 ∧
      scalarHomB x s 2 (columnQuasiIdempotent x s 2) = 0 := by
  have hx := Units.inv_mul x
  have hs := Units.inv_mul s
  have hs' := Units.mul_inv s
  refine ⟨?_, ?_⟩
  · rw [rowQuasiIdempotent_two, map_add, map_one, map_smul, scalarHomA, scalarHom_T,
      smul_eq_mul]
    simp only [Units.val_neg, Units.val_mul]
    linear_combination (-((s : Λ) * ↑s⁻¹)) * hx - hs'
  · rw [columnQuasiIdempotent_two, map_add, map_one, map_smul, scalarHomB, scalarHom_T,
      smul_eq_mul]
    simp only [Units.val_mul]
    linear_combination (-((↑s⁻¹ : Λ) * s)) * hx - hs

theorem youngElementA_of_top (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) (x s : Λˣ)
    (ht : μ.rowStabilizer h = ⊤) : youngElementA μ h x s = rowQuasiIdempotent x s n := by
  rw [youngElementA, Finset.filter_true_of_mem (fun ρ _ => by rw [ht]; exact Subgroup.mem_top ρ)]
  rfl

theorem youngElementB_of_top (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) (x s : Λˣ)
    (ht : μ.rowStabilizer h = ⊤) : youngElementB μ h x s = columnQuasiIdempotent x s n := by
  rw [youngElementB, Finset.filter_true_of_mem (fun ρ _ => by rw [ht]; exact Subgroup.mem_top ρ)]
  rfl

theorem filter_bot {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) [DecidablePred (· ∈ G)]
    (hG : G = ⊥) : Finset.univ.filter (· ∈ G) = {1} := by
  ext ρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hG,
    Subgroup.mem_bot]

theorem youngElementA_of_bot {μ : YoungDiagram} {n : ℕ} (h : μ.cells.card = n) (x s : Λˣ)
    (hb : μ.rowStabilizer h = ⊥) (hp : BraidGroup.permBraid (1 : Equiv.Perm (Fin n)) = 1)
    (hl : (1 : Equiv.Perm (Fin n)).length = 0) : youngElementA μ h x s = 1 := by
  rw [youngElementA, filter_bot _ hb, Finset.sum_singleton, hl, hp, pow_zero, one_smul, map_one]

theorem youngElementB_of_bot {μ : YoungDiagram} {n : ℕ} (h : μ.cells.card = n) (x s : Λˣ)
    (hb : μ.rowStabilizer h = ⊥) (hp : BraidGroup.permBraid (1 : Equiv.Perm (Fin n)) = 1)
    (hl : (1 : Equiv.Perm (Fin n)).length = 0) : youngElementB μ h x s = 1 := by
  rw [youngElementB, filter_bot _ hb, Finset.sum_singleton, hl, hp, pow_zero, one_smul, map_one]

/-- `E_{(2)}(a) = a_2` and `E_{(2)}(b) = b_2`: one row carries the whole quasi-idempotent. -/
theorem youngElement_rowDiagram_two (x s : Λˣ) :
    youngElementA (rowDiagram 2) (card_rowDiagram 2) x s = rowQuasiIdempotent x s 2 ∧
      youngElementB (rowDiagram 2) (card_rowDiagram 2) x s = columnQuasiIdempotent x s 2 :=
  ⟨youngElementA_of_top _ _ _ _ (rowStabilizer_row 2 _),
    youngElementB_of_top _ _ _ _ (rowStabilizer_row 2 _)⟩

/-- `E_{(1,1)}(a) = 1`: rows of length one carry `a_1 = 1`, not `a_2`. -/
theorem youngElementA_colDiagram_two (x s : Λˣ) :
    youngElementA (colDiagram 2) (card_colDiagram 2) x s = 1 :=
  youngElementA_of_bot _ _ _ (rowStabilizer_col 2 _) permBraid_one_two length_one_two

/-- `E_λ(a), E_λ(b) ∈ H(λ)` for every `λ`. -/
theorem youngElement_mem_youngSubspace (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n)
    (x s : Λˣ) : youngElementA μ h x s ∈ youngSubspace μ h x ((s : Λ) - ↑s⁻¹) ∧
      youngElementB μ h x s ∈ youngSubspace μ h x ((s : Λ) - ↑s⁻¹) :=
  ⟨Submodule.sum_mem _ fun ρ hρ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨ρ, (Finset.mem_filter.1 hρ).2, rfl⟩),
    Submodule.sum_mem _ fun ρ hρ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨ρ, (Finset.mem_filter.1 hρ).2, rfl⟩)⟩

/-- `H((1, 1)) = Λ · 1` in `H_2`: the row stabiliser of a column is trivial. -/
theorem youngSubspace_colDiagram_two (x : Λˣ) (z : Λ) :
    youngSubspace (colDiagram 2) (card_colDiagram 2) x z = Submodule.span Λ {1} := by
  rw [youngSubspace, rowStabilizer_col 2, Subgroup.coe_bot, Set.image_singleton,
    permBraid_one_two, map_one]

/-- `σ_1 ∈ H((2))` in `H_2`. -/
theorem T_mem_youngSubspace_rowDiagram_two (x : Λˣ) (z : Λ) :
    T i20 ∈ youngSubspace (rowDiagram 2) (card_rowDiagram 2) x z :=
  Submodule.subset_span ⟨Equiv.swap 0 1, by rw [rowStabilizer_row 2]; exact Subgroup.mem_top _,
    by beta_reduce; rw [permBraid_swap_two, ofBraid_sigma]⟩

theorem youngColumnPart_rowDiagram_two (x s : Λˣ) :
    youngColumnPart (rowDiagram 2) (card_rowDiagram 2) x s = 1 := by
  rw [youngColumnPart, youngElementB_of_bot _ _ _ (rowStabilizer_row_transpose 2 _)
    permBraid_one_two length_one_two, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem transposeReading_spec (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) (a : Fin n) :
    ofLex (μ.transpose.readingEquiv ((card_cells_transpose μ).trans h)
        (μ.transposeReading h a) : ℕ ×ₗ ℕ) = (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).swap := by
  simp [transposeReading]

theorem transposeReading_colDiagram_two :
    (colDiagram 2).transposeReading (card_colDiagram 2) = 1 := by
  ext a
  have h1 := transposeReading_spec (colDiagram 2) (card_colDiagram 2) a
  rw [reading_colDiagram_transpose, reading_colDiagram] at h1
  simpa using h1

theorem transposeReading_hook21 : hook21.transposeReading card_hook21 = Equiv.swap 1 2 := by
  ext a
  have h1 := transposeReading_spec hook21 card_hook21 a
  rw [reading_hook21_transpose, reading_hook21] at h1
  generalize hook21.transposeReading card_hook21 a = b at h1
  fin_cases a <;> fin_cases b <;> simp_all
  decide

/-- `S(β)(E^O_{(1,1)}) = b_2`: the one column of `(1, 1)` carries `b_2`. -/
theorem youngColumnPart_colDiagram_two (x s : Λˣ) :
    youngColumnPart (colDiagram 2) (card_colDiagram 2) x s = columnQuasiIdempotent x s 2 := by
  rw [youngColumnPart, transposeReading_colDiagram_two, permBraid_one_two, inv_one, map_one,
    one_mul, mul_one, youngElementB_of_top _ _ _ _ (rowStabilizer_col_transpose 2 _)]

/-- For `λ = (2, 1)`, `S(β)(E^O_λ)` symmetrises the first column (strings `0, 2`): it absorbs the
exchange `σ_2 σ_1 σ_2⁻¹` of those strings with eigenvalue `a`. -/
theorem youngColumnPart_hook21 (x s : Λˣ) :
    (ofBraid (sigma i31 * sigma i30 * (sigma i31)⁻¹) *
        youngColumnPart hook21 card_hook21 x s : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) 3) =
      rootA x s • youngColumnPart hook21 card_hook21 x s := by
  have hR : ∀ ρ, ρ ∈ hook21.transpose.rowStabilizer ((card_cells_transpose hook21).trans
      card_hook21) ↔ ρ = 1 ∨ ρ = Equiv.swap 0 1 := by
    intro ρ
    change (∀ a, _ = _) ↔ _
    simp only [reading_hook21_transpose]
    revert ρ
    decide
  have hF : Finset.univ.filter (· ∈ hook21.transpose.rowStabilizer
      ((card_cells_transpose hook21).trans card_hook21)) = {1, Equiv.swap 0 1} := by
    ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR, Finset.mem_insert,
      Finset.mem_singleton]
  have hE : youngElementB hook21.transpose ((card_cells_transpose hook21).trans card_hook21) x s =
      (1 + (-(↑(x⁻¹ * s⁻¹) : Λ)) • T i30 : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) 3) := by
    rw [youngElementB, hF, Finset.sum_pair one_ne_swap_three, length_one_three,
      length_swap_three, permBraid_one_three, permBraid_swap01_three, pow_zero, pow_one,
      one_smul, map_one, ofBraid_sigma]
  have habs := T_mul_one_add (n := 3) i30 _ _ (scalar_b x s).1 (scalar_b x s).2
  have hWW := sigma_inv_mul_T (x := x) (z := (s : Λ) - ↑s⁻¹) i31
  rw [youngColumnPart, transposeReading_hook21, permBraid_swap12_three, hE, map_mul, map_mul,
    ofBraid_sigma, ofBraid_sigma]
  simp only [mul_assoc]
  rw [← mul_assoc (ofBraid (sigma i31)⁻¹) (T i31), hWW, one_mul, ← mul_assoc (T i30), habs,
    smul_mul_assoc, mul_smul_comm]

/-- `e_{(2)} = a_2` and `e_{(1,1)} = b_2`. -/
theorem youngQuasiIdempotent_two (x s : Λˣ) :
    youngQuasiIdempotentHomfly (rowDiagram 2) (card_rowDiagram 2) x s = rowQuasiIdempotent x s 2 ∧
      youngQuasiIdempotentHomfly (colDiagram 2) (card_colDiagram 2) x s =
        columnQuasiIdempotent x s 2 := by
  refine ⟨?_, ?_⟩
  · rw [youngQuasiIdempotentHomfly, youngColumnPart_rowDiagram_two, mul_one,
      (youngElement_rowDiagram_two x s).1]
  · rw [youngQuasiIdempotentHomfly, youngColumnPart_colDiagram_two, youngElementA_colDiagram_two,
      one_mul]

/-- `e_{(2)}² = (1 + s²) e_{(2)}`: `e_λ` is a quasi-idempotent with a unit-free scalar. -/
theorem youngQuasiIdempotent_sq_rowDiagram_two (x s : Λˣ) :
    youngQuasiIdempotentHomfly (rowDiagram 2) (card_rowDiagram 2) x s *
        youngQuasiIdempotentHomfly (rowDiagram 2) (card_rowDiagram 2) x s =
      (1 + (s : Λ) ^ 2) • youngQuasiIdempotentHomfly (rowDiagram 2) (card_rowDiagram 2) x s := by
  rw [(youngQuasiIdempotent_two x s).1]
  have habs := T_mul_rowQuasiIdempotent_two x s
  have hc : (1 : Λ) + ↑(x⁻¹ * s) * rootB x s = 1 + (s : Λ) ^ 2 := by
    simp only [Units.val_mul, rootB]
    linear_combination ((s : Λ) * s) * Units.inv_mul x
  calc rowQuasiIdempotent x s 2 * rowQuasiIdempotent x s 2
      = (1 + (↑(x⁻¹ * s) : Λ) • T i20) * rowQuasiIdempotent x s 2 := by
        rw [← rowQuasiIdempotent_two]
    _ = rowQuasiIdempotent x s 2 + (↑(x⁻¹ * s) : Λ) • (T i20 * rowQuasiIdempotent x s 2) := by
        rw [add_mul, one_mul, smul_mul_assoc]
    _ = _ := by rw [habs, smul_smul, ← hc, add_smul, one_smul]

/-- Degenerate: `e_λ = 1` whenever `|λ| = 0`. -/
theorem youngQuasiIdempotent_zero (μ : YoungDiagram) (h : μ.cells.card = 0) (x s : Λˣ) :
    youngQuasiIdempotentHomfly μ h x s = 1 := by
  have hp : BraidGroup.permBraid (1 : Equiv.Perm (Fin 0)) = 1 := rfl
  have hl : (1 : Equiv.Perm (Fin 0)).length = 0 := by decide
  rw [youngQuasiIdempotentHomfly, youngColumnPart,
    youngElementA_of_bot h x s (Subgroup.eq_bot_of_subsingleton _) hp hl,
    youngElementB_of_bot _ x s (Subgroup.eq_bot_of_subsingleton _) hp hl, one_mul, mul_one,
    ← map_mul, mul_inv_cancel, map_one]

/-- For `λ = (2, 1)`, `σ_1 e_λ = b e_λ`: in `e_λ = E_λ(a) · (column part)` the row factor
`E_λ(a) = 1 + x⁻¹ s σ_1` stands on the left and absorbs `σ_1` (Lemma 4.3 for its row `a_2`). -/
theorem T_mul_youngQuasiIdempotent_hook21 (x s : Λˣ) :
    (T i30 * youngQuasiIdempotentHomfly hook21 card_hook21 x s :
        HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) 3) =
      rootB x s • youngQuasiIdempotentHomfly hook21 card_hook21 x s := by
  have hE : youngElementA hook21 card_hook21 x s =
      (1 + (↑(x⁻¹ * s) : Λ) • T i30 : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) 3) := by
    rw [youngElementA, filter_rowStabilizer_hook21, Finset.sum_pair one_ne_swap_three,
      length_one_three, length_swap_three, permBraid_one_three, permBraid_swap01_three,
      pow_zero, pow_one, one_smul, map_one, ofBraid_sigma]
  rw [youngQuasiIdempotentHomfly, hE, ← mul_assoc,
    T_mul_one_add (n := 3) i30 _ _ (scalar_a x s).1 (scalar_a x s).2, smul_mul_assoc]

/-- Theorem 5.5 for `n = 1`: `F_1 = x v⁻¹`, the single string with one positive curl. -/
theorem fullCurl_one (x v : Λˣ) (z : Λ) :
    fullCurl (x := x) (z := z) v 1 = ((x : Λ) * ↑v⁻¹) • 1 := by
  rw [fullCurl, fullTwist_one, map_one, pow_one]

theorem fullCurl_two (x v : Λˣ) (z : Λ) :
    fullCurl (x := x) (z := z) v 2 = ((x : Λ) * ↑v⁻¹) ^ 2 • (T i20 * T i20) := by
  rw [fullCurl, fullTwist_two, map_mul, ofBraid_sigma]

/-- Theorem 5.5 for `λ = (2)` and `λ = (1, 1)`: `F_2 e_λ = x⁴ v⁻² s^{n_λ} e_λ` with
`n_{(2)} = 2`, `n_{(1,1)} = −2`. -/
theorem fullCurl_mul_two (x v s : Λˣ) :
    fullCurl v 2 * rowQuasiIdempotent x s 2 =
        ((x : Λ) ^ 4 * (↑v⁻¹ : Λ) ^ 2 * (s : Λ) ^ 2) • rowQuasiIdempotent x s 2 ∧
      fullCurl v 2 * columnQuasiIdempotent x s 2 =
        ((x : Λ) ^ 4 * (↑v⁻¹ : Λ) ^ 2 * (↑s⁻¹ : Λ) ^ 2) • columnQuasiIdempotent x s 2 := by
  have hx := Units.inv_mul x
  refine ⟨?_, ?_⟩
  · rw [fullCurl_two, smul_mul_assoc, mul_assoc, T_mul_rowQuasiIdempotent_two, mul_smul_comm,
      T_mul_rowQuasiIdempotent_two, smul_smul, smul_smul]
    congr 1
    simp only [rootB]; ring
  · rw [fullCurl_two, smul_mul_assoc, mul_assoc, T_mul_columnQuasiIdempotent_two, mul_smul_comm,
      T_mul_columnQuasiIdempotent_two, smul_smul, smul_smul]
    congr 1
    simp only [rootA]; ring

theorem windingBraid_zero_one_two : windingBraid (0 : Fin 2) 1 = sigma i20 * sigma i20 := by
  simp only [windingBraid, Fin.val_zero, Fin.val_one, Nat.sub_zero, List.range'_one,
    List.reverse_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- `T_1 ⊗ 1 = x v⁻¹` (one curl on the first string) in `H_2`. -/
theorem curlTangle_zero_two (x v : Λˣ) (z : Λ) :
    curlTangle (x := x) (z := z) v (0 : Fin 2) = ((x : Λ) * ↑v⁻¹) • 1 := by
  rw [curlTangle]
  congr 2
  simp [windingBraid]

/-- The recursive formula `F_2 = (T_1 ⊗ 1) T_2`. -/
theorem fullCurl_two_eq_curlTangle (x v : Λˣ) (z : Λ) :
    fullCurl (x := x) (z := z) v 2 = curlTangle v 0 * curlTangle v 1 := by
  rw [curlTangle_zero_two, fullCurl_two, curlTangle]
  have : (⟨0, Nat.zero_lt_of_lt (1 : Fin 2).isLt⟩ : Fin 2) = 0 := rfl
  rw [this, windingBraid_zero_one_two, map_mul, ofBraid_sigma, smul_mul_smul_comm, one_mul,
    pow_two]

/-- `j@j = 1`: string `j` crosses nothing. -/
theorem windingBraid_self {n : ℕ} (j : Fin n) : windingBraid j j = 1 := by
  simp [windingBraid]

/-- The skein relation of the telescoping, `j@i = z ω(i j) + j@(i+1)`, for `n = 2`, `i = 0`,
`j = 1`, in `H_2(1, z)`. -/
theorem windingBraid_skein_two (z : Λ) :
    (ofBraid (windingBraid (0 : Fin 2) 1) : HeckeAlgebra Λ 1 z 2) =
      z • ofBraid (BraidGroup.transpositionBraid 0 1) + ofBraid (windingBraid (1 : Fin 2) 1) := by
  rw [windingBraid_zero_one_two, windingBraid_self, BraidGroup.transpositionBraid,
    permBraid_swap_two, map_mul, map_one, ofBraid_sigma, T_mul_T]
  simp only [Units.val_one, one_mul, mul_one, map_one, Algebra.smul_def]

/-- `Y_{(2)} = 1 + (0 1)`: the symmetriser of `S_2`. -/
theorem youngSymmetrizer_rowDiagram_two (k : Type*) [CommRing k] :
    youngSymmetrizerFin k (rowDiagram 2) (card_rowDiagram 2) =
      1 + MonoidAlgebra.of k _ (Equiv.swap 0 1) := by
  rw [youngSymmetrizerFin, Finset.filter_true_of_mem (fun ρ _ => by
      rw [rowStabilizer_row 2]; exact Subgroup.mem_top ρ),
    filter_bot _ (columnStabilizer_row 2 _), univ_perm_two, Finset.sum_pair one_ne_swap_two,
    Finset.sum_singleton, map_one]
  simp

/-- `Y_{(1,1)} = 1 − (0 1)`: the antisymmetriser of `S_2`. -/
theorem youngSymmetrizer_colDiagram_two (k : Type*) [CommRing k] :
    youngSymmetrizerFin k (colDiagram 2) (card_colDiagram 2) =
      1 - MonoidAlgebra.of k _ (Equiv.swap 0 1) := by
  rw [youngSymmetrizerFin, filter_bot _ (rowStabilizer_col 2 _),
    Finset.filter_true_of_mem (fun ρ _ => by
      rw [columnStabilizer_col 2]; exact Subgroup.mem_top ρ),
    univ_perm_two, Finset.sum_pair one_ne_swap_two, Finset.sum_singleton, map_one,
    Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]
  simp [sub_eq_add_neg]

/-- Degenerate: `Y_∅ = 1` in `k[S_0]`. -/
theorem youngSymmetrizer_bot (k : Type*) [CommRing k] :
    youngSymmetrizerFin k ⊥ (n := 0) (by simp) = 1 := by
  unfold youngSymmetrizerFin
  rw [filter_bot _ (Subgroup.eq_bot_of_subsingleton _),
    filter_bot _ (Subgroup.eq_bot_of_subsingleton _), Finset.sum_singleton, Finset.sum_singleton,
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul, map_one, mul_one]

/-- `Y_{(2,1)} = 1 + (0 1) − (0 2) − (0 1)(0 2)`, with `R = {1, (0 1)}` and `C = {1, (0 2)}`:
the last term is `(0 1) · (0 2)`, so the row sum stands on the left (the reverse order,
`(Σ sgn C)(Σ R)`, has `(0 2)(0 1)` there instead). -/
theorem youngSymmetrizer_hook21 (k : Type*) [CommRing k] :
    youngSymmetrizerFin k hook21 card_hook21 =
      1 + MonoidAlgebra.of k _ (Equiv.swap 0 1) - MonoidAlgebra.of k _ (Equiv.swap 0 2) -
        MonoidAlgebra.of k _ (Equiv.swap 0 1 * Equiv.swap 0 2) := by
  rw [youngSymmetrizerFin, filter_rowStabilizer_hook21, filter_columnStabilizer_hook21,
    Finset.sum_pair one_ne_swap_three, Finset.sum_pair (by decide),
    Equiv.Perm.sign_one, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 2 by decide)]
  simp only [map_one, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul,
    neg_smul, mul_add, add_mul, one_mul, mul_one, mul_neg, ← map_mul]
  abel

end IdempotentSanity
