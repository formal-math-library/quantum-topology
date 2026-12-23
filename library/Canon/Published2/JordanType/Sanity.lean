import Canon.LinearAlgebra.TwoBlockJordanType
import Canon.Published2.JordanType
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of the nilpotent operator of a Young diagram

* The values on the basis.
* The ranks of the powers, which determine the Jordan type: the `k`-th power has as its rank the
  number of the cells with at least `k` cells on their left.
* The order of nilpotency is the length of the first row.
* Two rows of length `m` give an endomorphism of Jordan type `(m, m)`.
-/

namespace Published2.JordanType.Sanity

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {μ : YoungDiagram}

/-- The basis vector of a cell goes to that of the next cell of the row. -/
theorem nilpotent_apply (b : Module.Basis μ.cells R V) (i j : ℕ) (h : (i, j + 1) ∈ μ.cells)
    (h' : (i, j) ∈ μ.cells) : nilpotent b (b ⟨(i, j), h'⟩) = b ⟨(i, j + 1), h⟩ := by
  rw [nilpotent, Module.Basis.constr_basis, dif_pos h]

/-- The basis vector of the last cell of a row goes to zero. -/
theorem nilpotent_apply_last (b : Module.Basis μ.cells R V) (i j : ℕ) (h : (i, j + 1) ∉ μ.cells)
    (h' : (i, j) ∈ μ.cells) : nilpotent b (b ⟨(i, j), h'⟩) = 0 := by
  rw [nilpotent, Module.Basis.constr_basis, dif_neg h]

/-- The powers of the operator on the basis. -/
private theorem pow_apply (b : Module.Basis μ.cells R V) (k : ℕ) (c : μ.cells) :
    (nilpotent b ^ k) (b c) =
      if h : (c.1.1, c.1.2 + k) ∈ μ.cells then b ⟨_, h⟩ else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    split_ifs with h1 h2 h2
    · exact nilpotent_apply b _ _ h2 h1
    · exact nilpotent_apply_last b _ _ h2 h1
    · exact absurd (μ.up_left_mem le_rfl (by lia) h2) h1
    · exact map_zero _

/-- The rank of a power is the number of the cells with at least `k` cells on their left. -/
theorem finrank_range_pow {K : Type*} [Field K] [Module K V] (b : Module.Basis μ.cells K V) (k : ℕ) :
    Module.finrank K (LinearMap.range (nilpotent b ^ k)) = (μ.cells.filter (k ≤ ·.2)).card := by
  have hr : LinearMap.range (nilpotent b ^ k) =
      Submodule.span K (Set.range fun c : {c : μ.cells // k ≤ c.1.2} => b c) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, pow_apply]
      split_ifs with h
      · exact Submodule.subset_span ⟨⟨⟨_, h⟩, Nat.le_add_left _ _⟩, rfl⟩
      · exact zero_mem _
    · rintro _ ⟨⟨⟨⟨i, j⟩, hc⟩, hk : k ≤ j⟩, rfl⟩
      have hc' : (i, j - k) ∈ μ.cells := μ.up_left_mem le_rfl (Nat.sub_le _ _) hc
      refine ⟨b ⟨_, hc'⟩, ⟨_, rfl⟩, ?_⟩
      rw [pow_apply]
      simp [Nat.sub_add_cancel hk, hc]
  rw [hr]
  refine (finrank_span_eq_card (b.linearIndependent.comp
    (fun c : {c : μ.cells // k ≤ c.1.2} => (c : μ.cells)) Subtype.val_injective)).trans ?_
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    ⟨fun c => ⟨c.1.1, Finset.mem_filter.2 ⟨c.1.2, c.2⟩⟩,
      fun c => ⟨⟨c.1, (Finset.mem_filter.1 c.2).1⟩, (Finset.mem_filter.1 c.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩

/-- The power by the length of the first row vanishes, and no smaller one. -/
theorem pow_eq_zero_iff [Nontrivial R] (b : Module.Basis μ.cells R V) (k : ℕ) :
    nilpotent b ^ k = 0 ↔ μ.rowLen 0 ≤ k := by
  constructor
  · intro h
    by_contra hk
    have hc : (0, k) ∈ μ.cells := YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 hk)
    have h0 := LinearMap.congr_fun h (b ⟨(0, 0), μ.up_left_mem le_rfl (Nat.zero_le _) hc⟩)
    rw [pow_apply, dif_pos (by simpa using hc)] at h0
    exact b.ne_zero _ h0
  · refine fun h => b.ext fun c => ?_
    rw [pow_apply, dif_neg fun hc => ?_, LinearMap.zero_apply]
    have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hc
    have h2 := μ.rowLen_anti 0 c.1.1 (Nat.zero_le _)
    lia

/-- A diagram with two rows of length `m` gives the Jordan type `(m, m)`. -/
theorem hasTwoBlockJordanType {K : Type*} [Field K] [Module K V] (m : ℕ)
    (hμ : ∀ i j, (i, j) ∈ μ.cells ↔ i < 2 ∧ j < m) (b : Module.Basis μ.cells K V) :
    Module.End.HasTwoBlockJordanType (nilpotent b) m := by
  let e : μ.cells ≃ Fin 2 × Fin m :=
    { toFun := fun c => (⟨c.1.1, ((hμ _ _).1 c.2).1⟩, ⟨m - 1 - c.1.2, by
        have := ((hμ _ _).1 c.2).2
        lia⟩)
      invFun := fun x => ⟨(x.1, m - 1 - x.2), (hμ _ _).2 ⟨x.1.2, by lia⟩⟩
      left_inv := fun c => by
        have := ((hμ _ _).1 c.2).2
        ext <;> simp; lia
      right_inv := fun x => by
        ext <;> simp; lia }
  refine ⟨b.reindex e, fun i j hj => ?_, fun i j j' hj => ?_⟩
  · rw [Module.Basis.reindex_apply]
    refine nilpotent_apply_last b _ _ (fun h => ?_) _
    have := ((hμ _ _).1 h).2
    lia
  · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    have h1 : m - 1 - (j' : ℕ) + 1 = m - 1 - j := by lia
    have h2 : ((i : ℕ), m - 1 - (j' : ℕ) + 1) ∈ μ.cells := (hμ _ _).2 ⟨i.2, by lia⟩
    exact (nilpotent_apply b _ _ h2 _).trans (congrArg b (Subtype.ext (Prod.ext rfl h1)))

end Published2.JordanType.Sanity
